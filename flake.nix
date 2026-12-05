{
  # Pinned, hermetic build environment for the Buri Shen gates (END-TO-END-PLAN E2E-03).
  #
  # Identity evidence only: a reproducible build shows that the same pinned
  # inputs produce the same bytes. It never shows that any compiler, checker or
  # runtime preserves semantics. Theorem validity is decided by the installed
  # Rocq 9.3.0 (`rocqchk`, `make prove`), never by this file. Nix does not
  # supply that prover. The Coq 8.18.0 Ubuntu deb extract is retired.
  #
  # Pinned inputs (all fixed-output, verified by hash before use):
  #   * nixpkgs: nixos-24.11 channel release 719113, git revision
  #     50ab793786d9de88ee30ec4e4c24fb4236fc2674 (narHash in flake.lock).
  #     Supplies only the launcher/runtime: glibc, gmp, python3, make, coreutils.
  #   * Shen-Scheme v0.52 linux-x64 release archive. This is a PREBUILT BINARY
  #     pinned by sha256 (the same digest as scripts/bootstrap and
  #     toolchain.lock.json); it is not rebuilt from source here. The from-source
  #     rebuild of shen-scheme and Chez Scheme is an open obligation (docs/BUILD.md).
  #   * PR 117 typechecker overlay t-star.shen at shen-sources commit
  #     ec16a9fa4fc2e87e2aa336fb1ae30e8ac2266394 (sha256 as in scripts/bootstrap).
  description = "Buri: pinned Shen toolchain; proofs use installed Rocq 9.3";

  inputs.nixpkgs.url =
    "https://releases.nixos.org/nixos/24.11/nixos-24.11.719113.50ab793786d9/nixexprs.tar.xz";

  outputs = { self, nixpkgs }:
    let
      lib = nixpkgs.lib;
      nixpkgsRevision = "50ab793786d9de88ee30ec4e4c24fb4236fc2674";
      toolchain = builtins.fromJSON (builtins.readFile ./toolchain.lock.json);
      bootstrapScript = builtins.readFile ./scripts/bootstrap;

      # Target systems. Only x86_64-linux has a pinned Shen binary in Nix.
      # aarch64-linux is declared but not built here. Host bootstrap on Linux
      # aarch64 runs the same linux-x64 archive under qemu-x86_64.
      targetSystems = {
        x86_64-linux = "pinned-binaries";
        aarch64-linux = "declared-unbuilt";
      };

      # Source given to hermetic builds: the flake's tracked tree, minus local
      # tool links and build products.
      source = lib.cleanSourceWith {
        src = self;
        filter = path: type:
          let base = baseNameOf path; in
          !(base == ".tools" || base == "_build" || base == ".git" || base == "ci-extra-ca.crt"
            || lib.hasPrefix "result" base);
      };

      forX86 = f: f (import nixpkgs { system = "x86_64-linux"; });

      x86 = forX86 (pkgs:
        let
          shenSha = toolchain.host_archive_sha256."linux-x64";
          overlaySha = toolchain.overlay_sha256;
          _sameShenHash = assert lib.hasInfix shenSha bootstrapScript; true;
          _sameOverlayHash = assert lib.hasInfix overlaySha bootstrapScript; true;
          _rocqIs93 = assert toolchain.rocq.version == "9.3.0"; true;

          shenArchive = assert _sameShenHash && _rocqIs93; pkgs.fetchurl {
            name = "shen-scheme-v0.52-linux-x64-bin.tar.gz";
            url = "${toolchain.host}/releases/download/${toolchain.release}/shen-scheme-${toolchain.release}-linux-x64-bin.tar.gz";
            sha256 = shenSha;
          };

          tStarOverlay = assert _sameOverlayHash; pkgs.fetchurl {
            name = "t-star-pr117.shen";
            url = "https://raw.githubusercontent.com/Shen-Language/shen-sources/${toolchain.required_kernel_commit}/${toolchain.overlay_path}";
            sha256 = overlaySha;
          };

          loader = "${pkgs.glibc}/lib/ld-linux-x86-64.so.2";
          libraryPath = "${pkgs.gmp}/lib:${pkgs.glibc}/lib";

          # Shen-Scheme: archive extracted unmodified under dist/; bin/shen-scheme
          # is a launcher. scripts/shen clears SHEN_SCHEME_HOME, so the launcher
          # sets it to the pinned library directory: the same directory the
          # binary would find relative to its own path on a host install.
          shenHost = pkgs.runCommand "buri-shen-scheme-v0.52" { } ''
            mkdir -p $out/dist $out/bin
            tar xzf ${shenArchive} --no-same-owner -C $out/dist
            real=$out/dist/shen-scheme-v0.52-linux-bin/bin/shen-scheme
            test -x "$real"
            cat > $out/bin/shen-scheme <<EOF
            #!${pkgs.runtimeShell}
            export SHEN_SCHEME_HOME=$out/dist/shen-scheme-v0.52-linux-bin/lib/shen-scheme
            exec ${loader} --library-path ${libraryPath} $real "\$@"
            EOF
            chmod +x $out/bin/shen-scheme
          '';

          launcher = builtins.toJSON {
            schema = "buri-launcher-1";
            route = "nix";
            nixpkgs_revision = nixpkgsRevision;
            loader = loader;
            library_path = lib.splitString ":" libraryPath;
            shen_payload = "${shenHost}/dist/shen-scheme-v0.52-linux-bin";
            shen_executable = "${shenHost}/dist/shen-scheme-v0.52-linux-bin/bin/shen-scheme";
          };

          # The `.tools` layout scripts/shen already expects. No Rocq payload.
          dotTools = pkgs.runCommand "buri-dot-tools" { } ''
            mkdir -p $out
            printf '%s\n' ${shenHost}/bin/shen-scheme > $out/host-path
            cp ${tStarOverlay} $out/t-star-pr117.shen
            ln -s ${shenHost} $out/host
            cat > $out/launcher.json <<'EOF'
            ${launcher}
            EOF
          '';

          gateTools = with pkgs; [
            bash coreutils diffutils findutils gnugrep gnused gawk gnumake python3
          ];

          gate = name: targets: pkgs.stdenvNoCC.mkDerivation {
            name = "buri-${name}";
            src = source;
            nativeBuildInputs = gateTools;
            dontConfigure = true;
            dontFixup = true;
            # Fixed locale and time zone; the gates must not depend on them.
            LC_ALL = "C";
            TZ = "UTC";
            buildPhase = ''
              runHook preBuild
              ln -s ${dotTools} .tools
              ${lib.concatMapStringsSep "\n" (t: "make ${t}") targets}
              make manifest-test
              python3 scripts/build-manifest.py write _build/manifest.json
              runHook postBuild
            '';
            installPhase = ''
              mkdir -p $out
              cp -r _build $out/_build
            '';
          };

          # Proof replay needs the installed Rocq 9.3.0. This derivation runs
          # the Shen tests only.
          testGate = gate "test" [ "test" ];
        in {
          packages = {
            inherit shenArchive tStarOverlay shenHost dotTools;
            test = testGate;
            gates = testGate;
            default = testGate;
          };
          checks = {
            test = testGate;
          };
          devShells.default = pkgs.mkShell {
            packages = gateTools ++ [ pkgs.git ];
            LC_ALL = "C";
            TZ = "UTC";
            BURI_NIX_TOOLS = "${dotTools}";
            shellHook = ''
              if [ -L .tools ] || [ ! -e .tools ]; then
                ln -sfn ${dotTools} .tools
                echo "buri: .tools -> ${dotTools} (pinned nix Shen toolchain; Rocq 9.3 is not included)"
              else
                echo "buri: existing .tools directory kept (bootstrap route); nix tools at $BURI_NIX_TOOLS"
              fi
            '';
          };
        });

      # aarch64-linux: declared target. Host bootstrap uses qemu for the x64 pin.
      aarch64 = let pkgs = import nixpkgs { system = "aarch64-linux"; }; in {
        devShells.default = pkgs.mkShell {
          packages = with pkgs; [ coreutils gnumake python3 git ];
          shellHook = ''
            echo "buri: aarch64-linux has no Nix derivation for the pinned Shen binary. Host bootstrap runs the linux-x64 archive under qemu-x86_64. Proofs need an installed Rocq 9.3.0." >&2
          '';
        };
      };
    in {
      lib = { inherit targetSystems nixpkgsRevision; };
      packages.x86_64-linux = x86.packages;
      checks.x86_64-linux = x86.checks;
      devShells.x86_64-linux = x86.devShells;
      devShells.aarch64-linux = aarch64.devShells;
    };
}

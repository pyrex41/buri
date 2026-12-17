(* XXH3_64bits with seed 0 and the default secret. Shen/JIT v0.16 hashes a
   string or a symbol name with XXH3_64bits (objects.c hash_bytes, xxHash
   0.8.3). The 4-to-8-byte mix is the header's XXH3_rrmxmx, which rotates;
   the 0.2 spec's shifts are not what the binary runs. *)
From Stdlib Require Import List ZArith NArith Nat Bool.
Import ListNotations.
Module JitXXH3.
Local Open Scope Z_scope.

Definition w64 (z : Z) : Z := Z.land z 18446744073709551615.
Definition w32 (z : Z) : Z := Z.land z 4294967295.
Definition prime32_1 : Z := 2654435761.
Definition prime32_2 : Z := 2246822519.
Definition prime32_3 : Z := 3266489917.
Definition prime64_1 : Z := 11400714785074694791.
Definition prime64_2 : Z := 14029467366897019727.
Definition prime64_3 : Z := 1609587929392839161.
Definition prime64_4 : Z := 9650029242287828579.
Definition prime64_5 : Z := 2870177450012600261.
Definition prime_mx1 : Z := 1609587791953885689.
Definition prime_mx2 : Z := 11507291218515648293.

Definition rotl64 (x n : Z) : Z :=
  let x := w64 x in w64 (Z.lor (Z.shiftl x n) (Z.shiftr x (64 - n))).
Definition bswap32 (x : Z) : Z :=
  let x := w32 x in
  Z.lor (Z.shiftl (Z.land x 255) 24)
   (Z.lor (Z.shiftl (Z.land (Z.shiftr x 8) 255) 16)
     (Z.lor (Z.shiftl (Z.land (Z.shiftr x 16) 255) 8) (Z.shiftr x 24))).
Definition bswap64 (x : Z) : Z :=
  let x := w64 x in Z.lor (Z.shiftl (bswap32 (w32 x)) 32) (bswap32 (Z.shiftr x 32)).
Definition avalanche (x : Z) : Z :=
  let x := w64 (Z.lxor x (Z.shiftr x 37)) in
  let x := w64 (x * prime_mx1) in w64 (Z.lxor x (Z.shiftr x 32)).
Definition avalanche64 (x : Z) : Z :=
  let x := w64 (Z.lxor x (Z.shiftr x 33)) in
  let x := w64 (x * prime64_2) in
  let x := w64 (Z.lxor x (Z.shiftr x 29)) in
  let x := w64 (x * prime64_3) in w64 (Z.lxor x (Z.shiftr x 32)).
Definition rrmxmx (h len : Z) : Z :=
  let h := w64 h in
  let h := w64 (Z.lxor h (Z.lxor (rotl64 h 49) (rotl64 h 24))) in
  let h := w64 (h * prime_mx2) in
  let h := w64 (Z.lxor h (w64 (Z.shiftr h 35 + len))) in
  let h := w64 (h * prime_mx2) in w64 (Z.lxor h (Z.shiftr h 28)).
Definition mul_fold (a b : Z) : Z :=
  let p := w64 a * w64 b in w64 (Z.lxor (w64 p) (Z.shiftr p 64)).

Definition nthz (t : list N) (i : nat) : Z := Z.land (Z.of_N (nth i t 0%N)) 255.
Definition le32 (t : list N) (i : nat) : Z :=
  Z.lor (nthz t i)
   (Z.lor (Z.shiftl (nthz t (S i)) 8)
     (Z.lor (Z.shiftl (nthz t (S (S i))) 16) (Z.shiftl (nthz t (S (S (S i)))) 24))).
Definition le64 (t : list N) (i : nat) : Z :=
  Z.lor (le32 t i) (Z.shiftl (le32 t (i + 4)%nat) 32).

Definition secret : list N := [184%N; 254%N; 108%N; 57%N; 35%N; 164%N; 75%N; 190%N; 124%N; 1%N; 129%N; 44%N; 247%N; 33%N; 173%N; 28%N; 222%N; 212%N; 109%N; 233%N; 131%N; 144%N; 151%N; 219%N; 114%N; 64%N; 164%N; 164%N; 183%N; 179%N; 103%N; 31%N; 203%N; 121%N; 230%N; 78%N; 204%N; 192%N; 229%N; 120%N; 130%N; 90%N; 208%N; 125%N; 204%N; 255%N; 114%N; 33%N; 184%N; 8%N; 70%N; 116%N; 247%N; 67%N; 36%N; 142%N; 224%N; 53%N; 144%N; 230%N; 129%N; 58%N; 38%N; 76%N; 60%N; 40%N; 82%N; 187%N; 145%N; 195%N; 0%N; 203%N; 136%N; 208%N; 101%N; 139%N; 27%N; 83%N; 46%N; 163%N; 113%N; 100%N; 72%N; 151%N; 162%N; 13%N; 249%N; 78%N; 56%N; 25%N; 239%N; 70%N; 169%N; 222%N; 172%N; 216%N; 168%N; 250%N; 118%N; 63%N; 227%N; 156%N; 52%N; 63%N; 249%N; 220%N; 187%N; 199%N; 199%N; 11%N; 79%N; 29%N; 138%N; 81%N; 224%N; 75%N; 205%N; 180%N; 89%N; 49%N; 200%N; 159%N; 126%N; 201%N; 217%N; 120%N; 115%N; 100%N; 234%N; 197%N; 172%N; 131%N; 52%N; 211%N; 235%N; 195%N; 197%N; 129%N; 160%N; 255%N; 250%N; 19%N; 99%N; 235%N; 23%N; 13%N; 221%N; 81%N; 183%N; 240%N; 218%N; 73%N; 211%N; 22%N; 85%N; 38%N; 41%N; 212%N; 104%N; 158%N; 43%N; 22%N; 190%N; 88%N; 125%N; 71%N; 161%N; 252%N; 143%N; 248%N; 184%N; 209%N; 122%N; 208%N; 49%N; 206%N; 69%N; 203%N; 58%N; 143%N; 149%N; 22%N; 4%N; 40%N; 175%N; 215%N; 251%N; 202%N; 187%N; 75%N; 64%N; 126%N].

Definition mix_step (data : list N) (off soff : nat) : Z :=
  mul_fold (Z.lxor (le64 data off) (le64 secret soff))
           (Z.lxor (le64 data (off + 8)%nat) (w64 (le64 secret (soff + 8)%nat))).

Fixpoint acc_down (data : list N) (n i left : nat) (acc : Z) : Z :=
  match left with
  | O => acc
  | S k =>
      let acc := w64 (acc + mix_step data (i * 16)%nat (i * 32)%nat) in
      let acc := w64 (acc + mix_step data (n - i * 16 - 16)%nat (i * 32 + 16)%nat) in
      acc_down data n (i - 1)%nat k acc
  end.
Fixpoint add_at (data : list N) (i nleft : nat) (soff : nat -> nat) (acc : Z) : Z :=
  match nleft with
  | O => acc
  | S k => add_at data (S i) k soff (w64 (acc + mix_step data (i * 16)%nat (soff i)))
  end.

Definition xxh3_mid (data : list N) (n : nat) : Z :=
  let base := w64 (Z.of_nat n * prime64_1) in
  if Nat.leb n 128 then
    let rounds := (((n - 1) / 32) + 1)%nat in
    avalanche (acc_down data n (rounds - 1)%nat rounds base)
  else
    let acc := avalanche (add_at data 0%nat 8%nat (fun i => (i * 16)%nat) base) in
    let acc := add_at data 8%nat ((n / 16) - 8)%nat (fun i => ((i - 8) * 16 + 3)%nat) acc in
    avalanche (w64 (acc + mix_step data (n - 16)%nat 119%nat)).

Fixpoint set_nth (n : nat) (a : Z) (l : list Z) : list Z :=
  match n, l with
  | O, _ :: r => a :: r
  | S n, x :: r => x :: set_nth n a r
  | _, _ => l end.
Definition acc0 : list Z :=
  [prime32_3; prime64_1; prime64_2; prime64_3; prime64_4; prime32_2; prime64_5; prime32_1].
Definition lane (data : list N) (base soff i : nat) (acc : list Z) : list Z :=
  let stripe := le64 data (base + i * 8)%nat in
  let value := w64 (Z.lxor stripe (le64 secret (soff + i * 8)%nat)) in
  let prod := w64 (w32 value * Z.shiftr value 32) in
  let j := Nat.lxor i 1 in
  let acc := set_nth j (w64 (nth j acc 0 + stripe)) acc in
  set_nth i (w64 (nth i acc 0 + prod)) acc.
Fixpoint lanes (data : list N) (base soff i : nat) (acc : list Z) : list Z :=
  match i with O => acc | S k => lanes data base soff k (lane data base soff k acc) end.
Definition stripe (data : list N) (base soff : nat) (acc : list Z) : list Z :=
  lanes data base soff 8%nat acc.
Definition scramble_one (i : nat) (acc : list Z) : Z :=
  let a := nth i acc 0 in
  w64 (w64 (Z.lxor (w64 (Z.lxor a (Z.shiftr a 47))) (le64 secret (128 + i * 8)%nat)) * prime32_1).
Definition scramble (acc : list Z) : list Z :=
  map (fun i => scramble_one i acc) [0;1;2;3;4;5;6;7]%nat.
Fixpoint stripes (data : list N) (base nleft soff : nat) (acc : list Z) : list Z :=
  match nleft with
  | O => acc
  | S k => stripes data (base + 64)%nat k (soff + 8)%nat (stripe data base soff acc)
  end.
Definition block_round (data : list N) (base : nat) (acc : list Z) : list Z :=
  scramble (stripes data base 16%nat 0%nat acc).
Fixpoint blocks (data : list N) (off nleft : nat) (acc : list Z) : list Z :=
  match nleft with
  | O => acc
  | S k => blocks data (off + 1024)%nat k (block_round data off acc)
  end.
Fixpoint merge (acc : list Z) (i : nat) (result : Z) : Z :=
  match i with
  | O => result
  | S k =>
      let result := merge acc k result in
      let a := w64 (Z.lxor (nth (k * 2)%nat acc 0) (le64 secret (11 + k * 16)%nat)) in
      let b := w64 (Z.lxor (nth (k * 2 + 1)%nat acc 0) (le64 secret (11 + k * 16 + 8)%nat)) in
      w64 (result + mul_fold a b)
  end.

Definition xxh3_large (data : list N) (n : nat) : Z :=
  let nblocks := ((n - 1) / 1024)%nat in
  let acc := blocks data 0%nat nblocks acc0 in
  let off := (nblocks * 1024)%nat in
  let nfull := ((n - off - 1) / 64)%nat in
  let acc := stripes data off nfull 0%nat acc in
  let acc := stripe data (n - 64)%nat (192 - 71)%nat acc in
  avalanche (merge acc 4%nat (w64 (Z.of_nat n * prime64_1))).

Definition xxh3_64 (data : list N) : Z :=
  let n := List.length data in
  if Nat.eqb n 0 then avalanche64 (Z.lxor (le64 secret 56%nat) (le64 secret 64%nat))
  else if Nat.leb n 3 then
    let c := Z.lor (nthz data (n - 1)%nat)
              (Z.lor (Z.shiftl (Z.of_nat n) 8)
                (Z.lor (Z.shiftl (nthz data 0%nat) 16) (Z.shiftl (nthz data (n / 2)%nat) 24))) in
    avalanche64 (Z.lxor (w64 (Z.lxor (le32 secret 0%nat) (le32 secret 4%nat))) c)
  else if Nat.leb n 8 then
    let input1 := le32 data 0%nat in let input2 := le32 data (n - 4)%nat in
    let bitflip := w64 (Z.lxor (le64 secret 8%nat) (le64 secret 16%nat)) in
    let input64 := w64 (Z.of_N (Z.to_N input2) + Z.shiftl input1 32) in
    rrmxmx (Z.lxor input64 bitflip) (Z.of_nat n)
  else if Nat.leb n 16 then
    let lo := w64 (Z.lxor (le64 data 0%nat) (w64 (Z.lxor (le64 secret 24%nat) (le64 secret 32%nat)))) in
    let hi := w64 (Z.lxor (le64 data (n - 8)%nat) (w64 (Z.lxor (le64 secret 40%nat) (le64 secret 48%nat)))) in
    avalanche (w64 (Z.of_nat n + bswap64 lo + hi + mul_fold lo hi))
  else if Nat.leb n 240 then xxh3_mid data n
  else xxh3_large data n.

Definition bytes_of (s : list N) : list N := s.

Theorem xxh3_empty : xxh3_64 [] = 3244421341483603138.
Proof. vm_compute. reflexivity. Qed.
Theorem xxh3_a : xxh3_64 [97%N] = 16629034431890738719.
Proof. vm_compute. reflexivity. Qed.
Theorem xxh3_abcd : xxh3_64 [97%N; 98%N; 99%N; 100%N] = 7248448420886124688.
Proof. vm_compute. reflexivity. Qed.
Theorem xxh3_17 :
  xxh3_64 [48%N; 49%N; 50%N; 51%N; 52%N; 53%N; 54%N; 55%N; 56%N; 57%N; 97%N; 98%N; 99%N; 100%N; 101%N; 102%N; 48%N]
  = 14496563308363210804.
Proof. vm_compute. reflexivity. Qed.
End JitXXH3.

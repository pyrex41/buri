"""External CLI oracles. No compiler code is imported here."""
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import hegel
from hegel import generators as g

def invoke(app, *args, code=0):
    p = subprocess.run(["out/" + app, *map(str,args)], text=True,
                       capture_output=True, timeout=5)
    assert p.returncode == code, (p.args, p.returncode, p.stdout, p.stderr)
    return p.stdout.strip()

def money(cents):
    return f"${cents // 100}.{cents % 100:02d}"

def quote(n):
    usage = 4 * min(max(n-100,0),900) + 2 * min(max(n-1000,0),9000) + max(n-10000,0)
    return f"{n} units    base $19.00    usage {money(usage)}    total {money(usage+1900)}"

def gate(rows):
    n = len(rows)
    errors = sum(status >= 500 for status,ms in rows)
    slow = sum(ms > 500 for status,ms in rows)
    peak = max((ms for status,ms in rows),default=0)
    label = ("insufficient" if n < 20 else "errors-over-budget" if errors * 100 > n
             else "latency-over-budget" if slow * 20 > n else "pass")
    data.write_text("".join(f"{s}\t{m}\r\n" for s,m in rows))
    result = invoke("gate",data,code=int(label != "pass"))
    assert result == f"{label}    requests {n}    5xx {errors}    slow {slow}    peak {peak} ms", rows

count = 0
def check(tc):
    global count
    units = tc.draw(g.lists(g.integers(0,999999999),min_size=1,max_size=15))
    assert invoke("quote",*units).splitlines() == list(map(quote,units))
    adjusted = sum(min(2*x + 3,100) for x in units)
    assert invoke("ledger",*units) == f"{len(units)} entries    adjusted total {adjusted}"
    n = tc.draw(g.integers(0,200))
    bad = tc.draw(g.integers(0,3))
    late = tc.draw(g.integers(0,12))
    gate([(500 if i < bad else 499, 501 if i < late else 500) for i in range(n)])
    count += 1

with TemporaryDirectory() as tmp:
    data = Path(tmp) / "traffic"
    for text in ("200 10 4","500 -1","200","099 0","600 25","200 abcd","200 1000000000"):
        data.write_text(text)
        invoke("gate",data,code=2)
    for n in (0,1,99,100,101,999,1000,1001,9999,10000,10001,999999999):
        assert invoke("quote",n) == quote(n)
    gate([(200,500)]*95+[(200,501)]*4+[(500,501)])
    gate([(200,500)]*94+[(200,501)]*6)
    hegel.run(check, test_cases=250, seed=417)
    print("PASS CLI cases",count,"plus fixed boundaries and malformed records")

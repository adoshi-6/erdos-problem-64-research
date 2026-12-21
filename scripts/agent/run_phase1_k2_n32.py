import sys, os, time, subprocess, random
from concurrent.futures import ThreadPoolExecutor
from pysms.graph_builder import GraphEncodingBuilder
from pysms.counters import counterFunction

os.makedirs("/root/sms_runs/phase1", exist_ok=True)

def build_lean_k2_cnf(n, cnf_path):
    b = GraphEncodingBuilder(n)
    for v in range(n):
        d = 2 if v < 2 else 3
        inc = [b.var_edge(v, u) for u in range(n) if u != v]
        counterFunction(inc, d, b, b, atLeast=d, atMost=d, type="sequential")
    nvars = b.id() - 1
    with open(cnf_path, "w") as f:
        f.write(f"p cnf {nvars} {len(b)}\n")
        for cl in b:
            f.write(" ".join(map(str, cl)) + " 0\n")
    return nvars, len(b)

n = int(sys.argv[1])
workers = int(sys.argv[2]) if len(sys.argv) > 2 else 3  # keep 1 core free!
max_len = 32 if n >= 32 else 16

cnf = f"/root/sms_runs/phase1/k2_lean_n{n}.cnf"
cubes_file = f"/root/sms_runs/phase1/k2_lean_n{n}.cubes"
log_file = f"/root/sms_runs/phase1/k2_lean_n{n}.log"

nv, nc = build_lean_k2_cnf(n, cnf)
print(f"[{time.strftime('%Y-%m-%d %H:%M:%S')}] Built {cnf}: n={n}, maxL={max_len}, vars={nv}, cls={nc}, workers={workers}", flush=True)

t0 = time.time()
cmd_cube = [
    "/root/sms/.venv/bin/smsg",
    "-v", str(n),
    "--dimacs", cnf,
    "--initial-partition", "2", str(n - 2),
    "-c",
    "--pow2-max-len", str(max_len),
    "--pow2-freq", "1",
    "--proofix-learned-clauses-prerun", "30000",
    "--proofix-learned-clauses", "5000",
    "--proofix-num-cubes-assignment-cutoff", "96",
    "--graph-format", "2",
]
p = subprocess.run(cmd_cube, capture_output=True, text=True)
dt_cube = time.time() - t0
if p.returncode == 10:
    print(f"SAT FOUND DURING CUBING in {dt_cube:.2f}s!", flush=True)
    print(p.stdout, flush=True)
    with open(log_file, "w") as lf:
        lf.write(f"SAT during cubing n={n} dt={dt_cube:.2f}s\n" + p.stdout)
    sys.exit(0)
cubes = [ln.strip() for ln in p.stdout.splitlines() if ln.startswith("a ")]
print(f"[{time.strftime('%Y-%m-%d %H:%M:%S')}] Proofix cubing: rc={p.returncode}, cubes={len(cubes)} in {dt_cube:.2f}s", flush=True)
if not cubes:
    print(p.stdout[-1000:], flush=True)
    with open(log_file, "w") as lf:
        lf.write(f"UNSAT during cubing n={n} rc={p.returncode} dt={dt_cube:.2f}s\n" + p.stdout)
    sys.exit(0)

random.seed(42)
random.shuffle(cubes)
with open(cubes_file, "w") as f:
    for c in cubes:
        f.write(c + "\n")
num_cubes = len(cubes)

pt = subprocess.run([
    "/root/sms/.venv/bin/smsg", "-v", str(n), "--dimacs", cnf,
    "--initial-partition", "2", str(n - 2), "-c",
    "--pow2-max-len", str(max_len), "--pow2-freq", "1",
    "--cube-file-test", cubes_file
], capture_output=True, text=True)
ok_test = ("Result: 20" in pt.stdout)
print(f"Cube completeness test: ok={ok_test} (rc={pt.returncode})", flush=True)

chunk = (num_cubes + workers - 1) // workers
def solve_range(worker_id, lo, hi):
    cmd = [
        "/root/sms/.venv/bin/smsg",
        "-v", str(n),
        "--dimacs", cnf,
        "--initial-partition", "2", str(n - 2),
        "-c",
        "--pow2-max-len", str(max_len),
        "--pow2-freq", "1",
        "--cube-file", cubes_file,
        "--cubes-range", str(lo), str(hi),
        "--graph-format", "2",
    ]
    tw = time.time()
    pw = subprocess.run(cmd, capture_output=True, text=True)
    dtw = time.time() - tw
    sols = 0
    for ln in pw.stdout.splitlines():
        if "Number of graphs:" in ln:
            sols = int(ln.split(":")[-1].strip())
    print(f"[{time.strftime('%Y-%m-%d %H:%M:%S')}] worker {worker_id} [{lo}..{hi}]: rc={pw.returncode}, sols={sols}, time={dtw:.2f}s", flush=True)
    if sols > 0 or pw.returncode not in (0, 20):
        print(f"--- worker {worker_id} STDOUT ---\n{pw.stdout}", flush=True)
    return pw.returncode, sols, dtw, pw.stdout

ranges = []
for w in range(workers):
    lo = w * chunk + 1
    hi = min((w + 1) * chunk, num_cubes)
    if lo <= hi:
        ranges.append((w, lo, hi))

with ThreadPoolExecutor(max_workers=workers) as ex:
    results = list(ex.map(lambda args: solve_range(*args), ranges))

dt_total = time.time() - t0
total_sols = sum(r[1] for r in results)
summary = f"=== k=2 n={n} (maxL={max_len}, {workers} cores, {num_cubes} cubes, complete={ok_test}): total_sols={total_sols}, wall={dt_total:.2f}s ==="
print(summary, flush=True)
with open(log_file, "w") as lf:
    lf.write(summary + "\n")
    for r in results:
        lf.write(f"rc={r[0]} sols={r[1]} dt={r[2]:.2f}s\n")
        if r[1] > 0:
            lf.write(r[3] + "\n")

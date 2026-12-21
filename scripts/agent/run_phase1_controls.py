import sys, os, time, subprocess
from pysms.graph_builder import GraphEncodingBuilder
from pysms.counters import counterFunction

os.makedirs("/root/sms_runs/phase1", exist_ok=True)

def build_cnf(n, degs, cnf_path, triangle_free=False):
    b = GraphEncodingBuilder(n)
    for v in range(n):
        d = degs[v]
        inc = [b.var_edge(v, u) for u in range(n) if u != v]
        counterFunction(inc, d, b, b, atLeast=d, atMost=d, type="sequential")
    if triangle_free:
        for u in range(n):
            for v in range(u + 1, n):
                for w in range(v + 1, n):
                    b.append([-b.var_edge(u, v), -b.var_edge(v, w), -b.var_edge(u, w)])
    nvars = b.id() - 1
    with open(cnf_path, "w") as f:
        f.write(f"p cnf {nvars} {len(b)}\n")
        for cl in b:
            f.write(" ".join(map(str, cl)) + " 0\n")
    return nvars, len(b)

def parse_g6(s):
    s = s.strip()
    n = ord(s[0]) - 63
    bits = []
    for c in s[1:]:
        v = ord(c) - 63
        for b in range(5, -1, -1):
            bits.append((v >> b) & 1)
    adj = [set() for _ in range(n)]
    k = 0
    for j in range(1, n):
        for i in range(j):
            if bits[k]:
                adj[i].add(j); adj[j].add(i)
            k += 1
    return n, adj

def has_cycle_len(n, adj, L):
    for s in range(n - L + 1):
        vis = [False] * n
        vis[s] = True
        def dfs(u, depth):
            if depth == L:
                return s in adj[u]
            for v in adj[u]:
                if v > s and not vis[v]:
                    vis[v] = True
                    if dfs(v, depth + 1):
                        return True
                    vis[v] = False
            return False
        if dfs(s, 1):
            return True
    return False

def run_smsg(n, cnf, max_len, all_graphs=False, init_part=None, freq=1, hide=True):
    cmd = ["/root/sms/.venv/bin/smsg", "-v", str(n), "--dimacs", cnf, "-c",
           "--pow2-max-len", str(max_len), "--pow2-freq", str(freq), "--graph-format", "2"]
    if init_part:
        cmd.extend(["--initial-partition"] + [str(x) for x in init_part])
    if all_graphs:
        cmd.append("-a")
    if hide:
        cmd.append("--hide-graphs")
    t0 = time.time()
    p = subprocess.run(cmd, capture_output=True, text=True)
    dt = time.time() - t0
    sols = 0
    graphs = []
    for ln in p.stdout.splitlines():
        if "Number of graphs:" in ln:
            sols = int(ln.split(":")[-1].strip())
        elif not hide and len(ln) > 0 and ord(ln[0]) == n + 63:
            graphs.append(ln.strip())
    return sols, dt, p.returncode, graphs, " ".join(cmd)

print("=== CONTROL 1: k=2 {C4, C8}-FREE CONNECTED COUNTS (n=16,18,20,22,24) ===", flush=True)
expected_k2 = {16: 0, 18: 0, 20: 3, 22: 32, 24: 533}
for n in [16, 18, 20, 22, 24]:
    cnf = f"/root/sms_runs/phase1/k2_n{n}.cnf"
    build_cnf(n, [2, 2] + [3]*(n-2), cnf, triangle_free=False)
    sols, dt, rc, _, cmd = run_smsg(n, cnf, max_len=8, all_graphs=True, init_part=[2, n-2], freq=1, hide=True)
    ok = (sols == expected_k2[n])
    print(f"  k=2 n={n:2d}: found={sols:4d} (expected {expected_k2[n]:3d}) match={ok} in {dt:6.2f}s (rc={rc})", flush=True)

print("\n=== CONTROL 2: CUBIC n=24 {C4, C8}-FREE (NO GIRTH RESTRICTION -> MUST BE 4 MARKSTROM) ===", flush=True)
cnf24 = "/root/sms_runs/phase1/cubic_any_n24.cnf"
build_cnf(24, [3]*24, cnf24, triangle_free=False)
sols24, dt24, rc24, g6s24, cmd24 = run_smsg(24, cnf24, max_len=8, all_graphs=True, init_part=None, freq=1, hide=False)
print(f"  Cubic n=24 {{C4,C8}}-free (no girth): found={sols24} (expected 4) in {dt24:.2f}s (rc={rc24})", flush=True)
for idx, g6 in enumerate(g6s24):
    nn, adj = parse_g6(g6)
    c4 = has_cycle_len(nn, adj, 4)
    c8 = has_cycle_len(nn, adj, 8)
    c16 = has_cycle_len(nn, adj, 16)
    print(f"    M24[{idx}] g6={g6}: C4={c4}, C8={c8}, C16={c16}", flush=True)

print("\n=== CONTROL 3: CUBIC n=24,26,28,30,32 WITH vs WITHOUT GIRTH>=5 ===", flush=True)
for n in [24, 26, 28, 30, 32]:
    maxL = 32 if n >= 32 else 16
    cnf_no = f"/root/sms_runs/phase1/cubic_nog5_n{n}.cnf"
    cnf_g5 = f"/root/sms_runs/phase1/cubic_g5_n{n}.cnf"
    build_cnf(n, [3]*n, cnf_no, triangle_free=False)
    build_cnf(n, [3]*n, cnf_g5, triangle_free=True)
    s_no, t_no, rc_no, _, _ = run_smsg(n, cnf_no, max_len=maxL, all_graphs=False, freq=1, hide=True)
    s_g5, t_g5, rc_g5, _, _ = run_smsg(n, cnf_g5, max_len=maxL, all_graphs=False, freq=1, hide=True)
    print(f"  Cubic n={n:2d} (maxL={maxL:2d}): no_g5={s_no} ({t_no:6.2f}s, rc={rc_no}) | g5={s_g5} ({t_g5:6.2f}s, rc={rc_g5}) | agree={s_no == s_g5}", flush=True)

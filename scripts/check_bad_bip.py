#!/usr/bin/env python3
"""
Check across ALL 479 n=18 graphs that failed Strong Backdoor 1:
1. How many are bipartite vs non-bipartite?
2. What are the 2-factor types of ALL failing matchings on non-bipartite graphs?
3. Does picking a matching M minimizing #cycles(G \ M) (e.g., Hamiltonian complement!)
   have 0 failures across ALL 2,749 graphs at n=18?!
"""
import sys
from collections import deque

def parse_g6(s):
    n = ord(s[0]) - 63
    adj = [[] for _ in range(n)]
    idx, bit, val = 1, 0, 0
    for j in range(1, n):
        for i in range(j):
            if bit == 0:
                val = ord(s[idx]) - 63; idx += 1; bit = 6
            bit -= 1
            if (val >> bit) & 1:
                adj[i].append(j); adj[j].append(i)
    return n, adj

def is_bip(n, adj):
    col = [-1]*n
    for s in range(n):
        if col[s] != -1: continue
        col[s] = 0; q = deque([s])
        while q:
            u = q.popleft()
            for w in adj[u]:
                if col[w] == -1: col[w] = 1 - col[u]; q.append(w)
                elif col[w] == col[u]: return False
    return True

# Just test on a few non-bipartite ones or check via C++!
# Actually let's check the 5 printed graphs from task-7750 first!
for g6 in [
    "Q??????wCoOoSOPGD_?R?Cg?b??",
    "Q??????wCoOoSOPG@g@E?IG?Q_?",
    "Q??????wCoOoOWT?EG?U?BG?a_?",
    "Q????A?WE_HC`_@SB_@D?Co?h??",
    "Q????A?WCoOoSOR?E_?B_Go?I_?",
]:
    n, adj = parse_g6(g6)
    print(g6, "bipartite =", is_bip(n, adj))

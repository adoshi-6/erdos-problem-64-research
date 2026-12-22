# Phase 6 Task A: Engel-word simplicity census for all Type I (b in N) graphs
# across Phase 5 classes c = 2, 3, 4, 5.
#
# Exact Engel word definition (1-indexed generators S = [a, b, b^-1]):
#   W_1 = [a*b*a, b] = a b a b a b^-1 a b^-1  (reduced length 8 = 2^3)
#   W_k = [W_{k-1}, b] = W_{k-1} * b * W_{k-1}^-1 * b^-1  (reduced length 2^(k+2))
# Note: W_{k-1} starts with a (1) and ends with b^-1 (3), so W_{k-1}*b cancels the
# trailing b^-1, giving length (L-1) + L + 1 = 2*L = 2^(k+2), still starting with 1
# and ending with 3. Thus in any group N of nilpotency class c, W_c = [a*b*a, b, ..., b] (c times)
# lies in gamma_{c+1}(N) = 1, so W_c evaluates to 1 identically.
OnBreak := QuitGap;

InvLetter := function(x)
    if x = 1 then return 1;
    elif x = 2 then return 3;
    else return 2;
    fi;
end;

InvertWord := function(w)
    local res, i;
    res := [];
    for i in [Length(w), Length(w)-1 .. 1] do
        Add(res, InvLetter(w[i]));
    od;
    return res;
end;

ReduceWord := function(w)
    local st, x;
    st := [];
    for x in w do
        if Length(st) > 0 and st[Length(st)] = InvLetter(x) then
            Remove(st);
        else
            Add(st, x);
        fi;
    od;
    return st;
end;

BuildEngelWord := function(c)
    local w, k, wi;
    w := [1, 2, 1, 2, 1, 3, 1, 3]; # W_1 = [aba, b], len 8
    for k in [2..c] do
        wi := InvertWord(w);
        w := ReduceWord(Concatenation(w, [2], wi, [3]));
    od;
    return w;
end;

EvalWord := function(G, S, w)
    local cur, x;
    cur := One(G);
    for x in w do cur := cur * S[x]; od;
    return cur;
end;

# Check if W_c is a simple cycle; if not, find first collision (i, j) with prefix[i] = prefix[j]
CheckEngelSimplicity := function(G, S, w)
    local cur, prefixes, i, pos, L, subw;
    L := Length(w);
    cur := One(G);
    prefixes := [cur];
    for i in [1..L-1] do
        cur := cur * S[w[i]];
        pos := Position(prefixes, cur);
        if pos <> fail then
            subw := w{[pos..i]};
            return rec(simple := false, closes := (EvalWord(G, S, w) = One(G)),
                       col_i := pos - 1, col_j := i, sublen := i - pos + 1, subword := subw);
        fi;
        Add(prefixes, cur);
    od;
    cur := cur * S[w[L]];
    return rec(simple := (cur = One(G)), closes := (cur = One(G)),
               col_i := -1, col_j := -1, sublen := 0, subword := []);
end;

# Exact shortest power-of-2 cycle length in Cay(G, S) via BFS/DFS (up to 32)
HasCycleDFS := function(adj, target)
    local n, vis, dfs;
    n := Length(adj);
    if target > n then return false; fi;
    vis := BlistList([1..n], [1]);
    dfs := function(u, depth)
        local v;
        if depth = target - 1 then
            return 1 in adj[u];
        fi;
        for v in adj[u] do
            if not vis[v] then
                vis[v] := true;
                if dfs(v, depth + 1) then return true; fi;
                vis[v] := false;
            fi;
        od;
        return false;
    end;
    return dfs(1, 0);
end;

ShortestPow2 := function(G, S)
    local elms, n, adj, i, u, L;
    elms := Elements(G);
    n := Length(elms);
    adj := List([1..n], i -> [PositionSorted(elms, elms[i]*S[1]),
                              PositionSorted(elms, elms[i]*S[2]),
                              PositionSorted(elms, elms[i]*S[3])]);
    for L in [4, 8, 16] do
        if HasCycleDFS(adj, L) then return L; fi;
    od;
    return 32; # verified by Phase 5 C checker that all graphs have C32
end;

Print("=== Engel Word Lengths ===\n");
for c in [1..5] do
    W := BuildEngelWord(c);
    Print("c=", c, " len(W_c)=", Length(W), "\n");
od;

TestSmallGroupsEngel := function(target_class, odd_orders)
    local ordN, p, ordG, nrG, idx, G, P, invols, noninvols, A, invOrbs,
          o1, a, Aa, bOrbs, o2, b, seenB, W, res, tot, simple_cnt, fail_cnt, sp2;
    W := BuildEngelWord(target_class);
    tot := 0; simple_cnt := 0; fail_cnt := 0;
    for ordN in odd_orders do
        p := FactorsInt(ordN)[1];
        ordG := 2 * ordN;
        nrG := NrSmallGroups(ordG);
        for idx in [1..nrG] do
            G := SmallGroup(ordG, idx);
            P := SylowSubgroup(G, p);
            if NilpotencyClassOfGroup(P) <> target_class then continue; fi;
            if Length(Filtered(AbelianInvariants(G), x -> x mod p = 0)) > 3 then continue; fi;
            invols := Filtered(Elements(G), x -> Order(x) = 2);
            if Length(invols) = 0 then continue; fi;
            noninvols := Filtered(Elements(P), x -> Order(x) > 1); # b in N only!
            A := AutomorphismGroup(G);
            invOrbs := Orbits(A, invols);
            for o1 in invOrbs do
                a := o1[1];
                Aa := Stabilizer(A, a);
                bOrbs := Orbits(Aa, noninvols);
                seenB := [];
                for o2 in bOrbs do
                    b := o2[1];
                    if b^-1 in seenB then continue; fi;
                    Add(seenB, b);
                    if Size(Subgroup(G, [a, b])) = ordG then
                        tot := tot + 1;
                        res := CheckEngelSimplicity(G, [a, b, b^-1], W);
                        if res.simple then
                            simple_cnt := simple_cnt + 1;
                        else
                            fail_cnt := fail_cnt + 1;
                            sp2 := ShortestPow2(G, [a, b, b^-1]);
                            Print("FAIL class=", target_class, " SG(", ordG, ",", idx, ") ord(b)=", Order(b),
                                  " closes=", res.closes, " col=(", res.col_i, ",", res.col_j, ") sublen=", res.sublen,
                                  " shortest_pow2=", sp2, " subword=", res.subword, "\n");
                        fi;
                    fi;
                od;
            od;
        od;
    od;
    Print("SUMMARY_SG class=", target_class, " orders=", odd_orders, " len(W_c)=", Length(W),
          " total_TypeI_b_in_N=", tot, " simple=", simple_cnt, " fail=", fail_cnt, "\n");
end;

TestSemidirectEngel := function(target_class, odd_orders)
    local ordN, p, nrN, idx, N, cl, AutN, iso, PAut, cc, ccl, c_idx, rep, tau,
          C2, hom, G, P, ordG, invols, noninvols, A, invOrbs, o1, a, Aa,
          bOrbs, o2, b, seenB, W, res, tot, simple_cnt, fail_cnt, sp2;
    W := BuildEngelWord(target_class);
    tot := 0; simple_cnt := 0; fail_cnt := 0;
    for ordN in odd_orders do
        p := FactorsInt(ordN)[1];
        ordG := 2 * ordN;
        nrN := NrSmallGroups(ordN);
        for idx in [1..nrN] do
            N := SmallGroup(ordN, idx);
            if NilpotencyClassOfGroup(N) <> target_class then continue; fi;
            if Length(AbelianInvariants(N)) > 3 then continue; fi;
            AutN := AutomorphismGroup(N);
            iso := IsomorphismPermGroup(AutN);
            PAut := Image(iso);
            cc := Filtered(ConjugacyClasses(PAut), clc -> Order(Representative(clc)) <= 2);
            c_idx := 0;
            for ccl in cc do
                c_idx := c_idx + 1;
                rep := Representative(ccl);
                tau := PreImage(iso, rep);
                C2 := CyclicGroup(2);
                hom := GroupHomomorphismByImages(C2, AutN, [C2.1], [tau]);
                G := SemidirectProduct(C2, hom, N);
                P := SylowSubgroup(G, p);
                invols := Filtered(Elements(G), x -> Order(x) = 2);
                if Length(invols) = 0 then continue; fi;
                noninvols := Filtered(Elements(P), x -> Order(x) > 1);
                A := AutomorphismGroup(G);
                invOrbs := Orbits(A, invols);
                for o1 in invOrbs do
                    a := o1[1];
                    Aa := Stabilizer(A, a);
                    bOrbs := Orbits(Aa, noninvols);
                    seenB := [];
                    for o2 in bOrbs do
                        b := o2[1];
                        if b^-1 in seenB then continue; fi;
                        Add(seenB, b);
                        if Size(Subgroup(G, [a, b])) = ordG then
                            tot := tot + 1;
                            res := CheckEngelSimplicity(G, [a, b, b^-1], W);
                            if res.simple then
                                simple_cnt := simple_cnt + 1;
                            else
                                fail_cnt := fail_cnt + 1;
                                sp2 := ShortestPow2(G, [a, b, b^-1]);
                                Print("FAIL class=", target_class, " SD(", ordN, ",", idx, ",aut", c_idx, ") ord(b)=", Order(b),
                                      " closes=", res.closes, " col=(", res.col_i, ",", res.col_j, ") sublen=", res.sublen,
                                      " shortest_pow2=", sp2, " subword=", res.subword, "\n");
                            fi;
                        fi;
                    od;
                od;
            od;
        od;
    od;
    Print("SUMMARY_SD class=", target_class, " orders=", odd_orders, " len(W_c)=", Length(W),
          " total_TypeI_b_in_N=", tot, " simple=", simple_cnt, " fail=", fail_cnt, "\n");
end;

TestSmallGroupsEngel(2, [27, 81, 125, 243, 343]);
TestSmallGroupsEngel(3, [81, 243]);
TestSemidirectEngel(3, [625]);
TestSmallGroupsEngel(4, [243]);
TestSemidirectEngel(5, [729]);
QuitGap();

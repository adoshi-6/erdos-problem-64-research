# Phase 6 Task C (degree-4 test): Test Burkhart Lemma 1.2 on degree-4 Cayley graphs
# of even-order groups with odd abelian normal A (specifically testing 4||G| & 5||A|
# and coset-involution collapse) directly in GAP!
OnBreak := QuitGap;

# Exact SFE check for small groups (n <= 80) at cycle length 4 and 8 directly in GAP
HasSFE_Small := function(G, S)
    local elms, n, idPos, adj, i, u, s, vis, cyc, found, dfs, CheckCyc, L;
    elms := Elements(G);
    n := Length(elms);
    if Length(S) < 4 then return 0; fi; # degree < 4 => SFE impossible!
    idPos := PositionSorted(elms, One(G));
    adj := List([1..n], i -> Set(List(S, s -> PositionSorted(elms, elms[i] * s))));

    CheckCyc := function(vlist)
        local len, diffs, a, b, d, vals, x, cnt;
        len := Length(vlist);
        if 2 * len - 1 > n then return false; fi;
        diffs := [];
        for a in vlist do
            for b in vlist do
                Add(diffs, elms[a] * elms[b]^-1);
            od;
        od;
        Sort(diffs);
        # check if any element appears with multiplicity 1
        i := 1;
        while i <= Length(diffs) do
            cnt := 1;
            while i + cnt <= Length(diffs) and diffs[i + cnt] = diffs[i] do
                cnt := cnt + 1;
            od;
            if cnt = 1 then return true; fi;
            i := i + cnt;
        od;
        return false;
    end;

    for L in [4, 8] do
        if 2 * L - 1 > n then continue; fi;
        vis := BlistList([1..n], [idPos]);
        cyc := [idPos];
        found := false;
        dfs := function(u_idx, depth)
            local v;
            if found then return; fi;
            if depth = L - 1 then
                if idPos in adj[u_idx] then
                    if CheckCyc(cyc) then found := true; fi;
                fi;
                return;
            fi;
            for v in adj[u_idx] do
                if not vis[v] then
                    vis[v] := true;
                    Add(cyc, v);
                    dfs(v, depth + 1);
                    Remove(cyc);
                    vis[v] := false;
                    if found then return; fi;
                fi;
            od;
        end;
        dfs(idPos, 0);
        if found then return L; fi;
    od;
    return 0;
end;

Print("=== Degree-4 Even-Order SFE Lifting Audit (n in [20, 40, 60], 4||G| & 5||A|) ===\n");
tot := 0; q_sfe := 0; ok := 0; fail_col0 := 0; fail_col1 := 0;
for n in [20, 40, 60] do
    for idx in [1..NrSmallGroups(n)] do
        G := SmallGroup(n, idx);
        if not IsSolvableGroup(G) then continue; fi;
        # Find odd abelian normal A with 5 | |A|
        As := Filtered(MinimalNormalSubgroups(G), M -> IsOddInt(Size(M)) and IsAbelian(M) and Size(M) mod 5 = 0);
        if Length(As) = 0 then continue; fi;
        # Sample degree-4 symmetric generating sets {s, s^-1, t, t^-1} (two non-involution pairs)
        noninv := Filtered(Elements(G), x -> Order(x) > 2);
        A_aut := AutomorphismGroup(G);
        orbs1 := Orbits(A_aut, noninv);
        for o1 in orbs1 do
            s := o1[1];
            As1 := Stabilizer(A_aut, s);
            orbs2 := Orbits(As1, Filtered(noninv, x -> x <> s and x <> s^-1));
            for o2 in orbs2 do
                t := o2[1];
                if Size(Subgroup(G, [s, t])) <> n then continue; fi;
                S := [s, s^-1, t, t^-1];
                for A in As do
                    nat := NaturalHomomorphismByNormalSubgroup(G, A);
                    Q := Image(nat);
                    Sbar := Filtered(Set(List(S, x -> Image(nat, x))), y -> y <> One(Q));
                    tot := tot + 1;
                    qs := HasSFE_Small(Q, Sbar);
                    if qs > 0 then
                        q_sfe := q_sfe + 1;
                        cs := HasSFE_Small(G, S);
                        col := 0;
                        if Order(Image(nat, s)) = 2 or Order(Image(nat, t)) = 2 then col := 1; fi;
                        if cs > 0 then
                            ok := ok + 1;
                        else
                            if col = 0 then fail_col0 := fail_col0 + 1;
                            else fail_col1 := fail_col1 + 1; fi;
                            Print("DEG4_LIFT_FAIL SG(", n, ",", idx, ") |A|=", Size(A),
                                  " ord(s)=", Order(s), " ord(t)=", Order(t),
                                  " col=", col, " qsfe=", qs, " csfe=", cs, "\n");
                        fi;
                    fi;
                od;
            od;
        od;
    od;
od;
Print("DEG4_SUMMARY total=", tot, " q_sfe=", q_sfe, " lift_ok=", ok,
      " fail_col0=", fail_col0, " fail_col1=", fail_col1, "\n");
QuitGap();

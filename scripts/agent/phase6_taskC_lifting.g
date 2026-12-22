# Phase 6 Task C: Even-order Symmetric Figure-Eight Lifting-Lemma Computational Audit
# Tests: for each group G, each odd-order abelian normal subgroup A (minimal normal,
# odd part of Z(G), and gamma_c(N) for N x| C_2), and each cubic generating set S:
#   if Cay(G/A, S_bar) has an SFE, does Cay(G, S) have an SFE?
# Separates Case 1 (no coset-involution collapse) and Case 2 (some non-involution s in S
# maps to an involution s_bar in G/A), and flags (4 | |G| and 5 | |A|) (Burkhart Use 3).
OnBreak := QuitGap;

ExportGraph := function(tag_id, G, S, meta_str)
    local elms, n, idPos, perm, row, u, s, nb;
    elms := Elements(G);
    n := Length(elms);
    idPos := PositionSorted(elms, One(G));
    perm := [1..n];
    perm[1] := idPos;
    perm[idPos] := 1;
    Print("GRAPH ", tag_id, " ", n, " ", Length(S), " ", meta_str, "\n");
    for row in [1..n] do
        u := elms[perm[row]];
        for s in S do
            nb := perm[PositionSorted(elms, u * s)] - 1;
            Print(nb, " ");
        od;
        Print("\n");
    od;
end;

OddAbelianNormalSubgroups := function(G)
    local subs, M, Z, Zodd, p, P, lcs, L, res, A;
    subs := [];
    # 1. All minimal normal subgroups of odd order (automatically elementary abelian)
    for M in MinimalNormalSubgroups(G) do
        if IsOddInt(Size(M)) and IsAbelian(M) and Size(M) > 1 then
            Add(subs, M);
        fi;
    od;
    # 2. Odd part of Z(G)
    Z := Center(G);
    if Size(Z) > 1 then
        Zodd := Subgroup(G, Filtered(GeneratorsOfGroup(Z), x -> IsOddInt(Order(x))));
        # Better: Hall odd subgroup of abelian Z
        Zodd := HallSubgroup(Z, Filtered(Set(FactorsInt(Size(Z))), q -> q > 2));
        if Size(Zodd) > 1 then Add(subs, Zodd); fi;
    fi;
    # 3. If |G| = 2 * p^k (p odd), also include gamma_c(N) = last nontrivial lower central term of Syl_p(G)
    if Size(G) mod 2 = 0 and Size(G) mod 4 <> 0 then
        p := Set(FactorsInt(Size(G) / 2));
        if Length(p) = 1 then
            P := SylowSubgroup(G, p[1]);
            lcs := LowerCentralSeriesOfGroup(P);
            if Length(lcs) >= 2 then
                L := lcs[Length(lcs) - 1];
                if Size(L) > 1 and IsAbelian(L) and IsNormal(G, L) then
                    Add(subs, L);
                fi;
            fi;
        fi;
    fi;
    # Deduplicate by equality
    res := [];
    for A in subs do
        if not ForAny(res, B -> B = A) then Add(res, A); fi;
    od;
    return res;
end;

ProcessGroupForLifting := function(gid_str, G)
    local ordG, subs, invols, noninvols, A_aut, invOrbs, o1, a, Aa,
          bOrbs, o2, b, bi, seenB, otherInvols, Aab, remInvols, cOrbs, o3, c,
          Slist, S, gidx, s_idx, A, nat, Q, Sbar, collapse, div45,
          cov_id, quot_id, meta, s;
    subs := OddAbelianNormalSubgroups(G);
    if Length(subs) = 0 then return 0; fi;
    ordG := Size(G);
    invols := Filtered(Elements(G), x -> Order(x) = 2);
    if Length(invols) = 0 then return 0; fi;
    noninvols := Filtered(Elements(G), x -> Order(x) > 2);
    A_aut := AutomorphismGroup(G);
    invOrbs := Orbits(A_aut, invols);
    Slist := [];
    for o1 in invOrbs do
        a := o1[1];
        Aa := Stabilizer(A_aut, a);
        bOrbs := Orbits(Aa, noninvols);
        seenB := [];
        for o2 in bOrbs do
            b := o2[1];
            bi := b^-1;
            if bi in seenB then continue; fi;
            Add(seenB, b);
            if Size(Subgroup(G, [a, b])) = ordG then
                Add(Slist, ["TypeI", [a, b, bi]]);
            fi;
        od;
        if Length(invols) >= 3 then
            otherInvols := Filtered(invols, x -> x <> a);
            bOrbs := Orbits(Aa, otherInvols);
            for o2 in bOrbs do
                b := o2[1];
                Aab := Stabilizer(Aa, b);
                remInvols := Filtered(otherInvols, x -> x <> b);
                cOrbs := Orbits(Aab, remInvols);
                for o3 in cOrbs do
                    c := o3[1];
                    if Size(Subgroup(G, [a, b, c])) = ordG then
                        Add(Slist, ["TypeII", [a, b, c]]);
                    fi;
                od;
            od;
        fi;
    od;
    for gidx in [1..Length(Slist)] do
        S := Slist[gidx][2];
        cov_id := Concatenation("COV__", gid_str, "__S", String(gidx));
        ExportGraph(cov_id, G, S, Slist[gidx][1]);
        for s_idx in [1..Length(subs)] do
            A := subs[s_idx];
            nat := NaturalHomomorphismByNormalSubgroup(G, A);
            Q := Image(nat);
            Sbar := Filtered(Set(List(S, x -> Image(nat, x))), y -> y <> One(Q));
            # Check if any non-involution s in S maps to an involution in Q
            collapse := 0;
            for s in S do
                if Order(s) > 2 and Order(Image(nat, s)) = 2 then
                    collapse := 1;
                fi;
            od;
            div45 := 0;
            if (ordG mod 4 = 0) and (Size(A) mod 5 = 0) then div45 := 1; fi;
            quot_id := Concatenation("QUOT__", gid_str, "__S", String(gidx), "__A", String(s_idx));
            meta := Concatenation(Slist[gidx][1], "_ordA", String(Size(A)),
                                  "_col", String(collapse), "_d45_", String(div45));
            ExportGraph(quot_id, Q, Sbar, meta);
        od;
    od;
    return Length(Slist) * Length(subs);
end;

HasAbelianIndex2 := function(G)
    local M;
    for M in MaximalSubgroupClassReps(G) do
        if Index(G, M) = 2 and IsAbelian(M) then return true; fi;
    od;
    return false;
end;

totPairs := 0;

# 1. Abelian-by-C2 groups of even order <= 200 + ALL groups of order divisible by 20 up to 200 (to stress-test 4||G| & 5||A|!)
for n in [6, 8 .. 200] do
    for idx in [1..NrSmallGroups(n)] do
        G := SmallGroup(n, idx);
        if not (HasAbelianIndex2(G) or (n mod 20 = 0)) then continue; fi;
        if Length(AbelianInvariants(G)) > 3 then continue; fi;
        totPairs := totPairs + ProcessGroupForLifting(Concatenation("G", String(n), "_", String(idx)), G);
    od;
od;

# 2. Phase 5 census groups (classes 2, 3, 4 in SmallGroups, plus class 3 |N|=625 and class 5 |N|=729)
specs := [ [2, [27, 81, 125, 243, 343]], [3, [81, 243]], [4, [243]] ];
for sp in specs do
    tcl := sp[1];
    for ordN in sp[2] do
        p := FactorsInt(ordN)[1];
        ordG := 2 * ordN;
        for idx in [1..NrSmallGroups(ordG)] do
            G := SmallGroup(ordG, idx);
            P := SylowSubgroup(G, p);
            if NilpotencyClassOfGroup(P) <> tcl then continue; fi;
            if Length(Filtered(AbelianInvariants(G), x -> x mod p = 0)) > 3 then continue; fi;
            totPairs := totPairs + ProcessGroupForLifting(Concatenation("P5_", String(ordG), "_", String(idx), "_c", String(tcl)), G);
        od;
    od;
od;

sd_specs := [ [3, 625], [5, 729] ];
for sp in sd_specs do
    tcl := sp[1]; ordN := sp[2];
    for idx in [1..NrSmallGroups(ordN)] do
        N := SmallGroup(ordN, idx);
        if NilpotencyClassOfGroup(N) <> tcl then continue; fi;
        if Length(AbelianInvariants(N)) > 3 then continue; fi;
        AutN := AutomorphismGroup(N);
        iso := IsomorphismPermGroup(AutN);
        PAut := Image(iso);
        cc := Filtered(ConjugacyClasses(PAut), clc -> Order(Representative(clc)) <= 2);
        c_idx := 0;
        for ccl in cc do
            c_idx := c_idx + 1;
            tau := PreImage(iso, Representative(ccl));
            C2 := CyclicGroup(2);
            hom := GroupHomomorphismByImages(C2, AutN, [C2.1], [tau]);
            G := SemidirectProduct(C2, hom, N);
            totPairs := totPairs + ProcessGroupForLifting(Concatenation("SD_", String(ordN), "_", String(idx), "_a", String(c_idx), "_c", String(tcl)), G);
        od;
    od;
od;

PrintTo("*errout*", "# DONE_TASKC total_GS_A_triples=", totPairs, "\n");
Print("END\n");
QuitGap();

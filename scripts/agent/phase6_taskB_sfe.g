# Phase 6 Task B: Export all connected cubic Cayley graphs (up to Aut(G) orbits)
# for (1) all abelian-by-C2 groups of even order <= 200, and
# (2) all Phase 5 census groups (classes 2, 3, 4, 5),
# with vertex 0 = One(G) for exact SFE checking in phase6_sfe_checker.
OnBreak := QuitGap;

ExportCayleyForSFE := function(gid_str, G, gtype, S, gdesc)
    local elms, n, idPos, perm, row, u, s, nb;
    elms := Elements(G);
    n := Length(elms);
    idPos := PositionSorted(elms, One(G));
    perm := [1..n];
    perm[1] := idPos;
    perm[idPos] := 1;
    Print("GRAPH ", gid_str, " ", n, " ", Length(S), " ", gtype, "_", gdesc, "\n");
    for row in [1..n] do
        u := elms[perm[row]];
        for s in S do
            nb := perm[PositionSorted(elms, u * s)] - 1;
            Print(nb, " ");
        od;
        Print("\n");
    od;
end;

EnumGroupCubic := function(gid_str, G)
    local ordG, invols, noninvols, A, invOrbs, o1, a, Aa,
          bOrbs, o2, b, bi, seenB, otherInvols, Aab, remInvols, cOrbs, o3, c,
          genIdx, cnt1, cnt2, desc;
    ordG := Size(G);
    invols := Filtered(Elements(G), x -> Order(x) = 2);
    if Length(invols) = 0 then return [0, 0]; fi;
    noninvols := Filtered(Elements(G), x -> Order(x) > 2);
    A := AutomorphismGroup(G);
    invOrbs := Orbits(A, invols);
    genIdx := 0; cnt1 := 0; cnt2 := 0;
    for o1 in invOrbs do
        a := o1[1];
        Aa := Stabilizer(A, a);
        # Type I
        bOrbs := Orbits(Aa, noninvols);
        seenB := [];
        for o2 in bOrbs do
            b := o2[1];
            bi := b^-1;
            if bi in seenB then continue; fi;
            Add(seenB, b);
            if Size(Subgroup(G, [a, b])) = ordG then
                genIdx := genIdx + 1; cnt1 := cnt1 + 1;
                desc := Concatenation("T1_", String(genIdx), "_ord", String(Order(b)));
                ExportCayleyForSFE(gid_str, G, "TypeI", [a, b, bi], desc);
            fi;
        od;
        # Type II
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
                        genIdx := genIdx + 1; cnt2 := cnt2 + 1;
                        desc := Concatenation("T2_", String(genIdx));
                        ExportCayleyForSFE(gid_str, G, "TypeII", [a, b, c], desc);
                    fi;
                od;
            od;
        fi;
    od;
    return [cnt1, cnt2];
end;

HasAbelianIndex2 := function(G)
    local M;
    for M in MaximalSubgroupClassReps(G) do
        if Index(G, M) = 2 and IsAbelian(M) then return true; fi;
    od;
    return false;
end;

if MODE = "AB_BY_C2" then
    totG := 0; tot1 := 0; tot2 := 0;
    for n in [4, 6 .. 200] do
        nr := NrSmallGroups(n);
        for idx in [1..nr] do
            G := SmallGroup(n, idx);
            if not HasAbelianIndex2(G) then continue; fi;
            if Length(AbelianInvariants(G)) > 3 then continue; fi;
            totG := totG + 1;
            res := EnumGroupCubic(Concatenation("ABC2_", String(n), "_", String(idx)), G);
            tot1 := tot1 + res[1]; tot2 := tot2 + res[2];
        od;
    od;
    PrintTo("*errout*", "# DONE_AB_BY_C2 groups=", totG, " TypeI=", tot1, " TypeII=", tot2, "\n");
    Print("END\n");
elif MODE = "PHASE5_ALL" then
    # SmallGroups part: (class, orders)
    specs := [ [2, [27, 81, 125, 243, 343]], [3, [81, 243]], [4, [243]] ];
    totG := 0; tot1 := 0; tot2 := 0;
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
                totG := totG + 1;
                res := EnumGroupCubic(Concatenation("SG_", String(ordG), "_", String(idx), "_c", String(tcl)), G);
                tot1 := tot1 + res[1]; tot2 := tot2 + res[2];
            od;
        od;
    od;
    # Semidirect part: (3, 625) and (5, 729)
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
                totG := totG + 1;
                res := EnumGroupCubic(Concatenation("SD_", String(ordN), "_", String(idx), "_aut", String(c_idx), "_c", String(tcl)), G);
                tot1 := tot1 + res[1]; tot2 := tot2 + res[2];
            od;
        od;
    od;
    PrintTo("*errout*", "# DONE_PHASE5_ALL groups=", totG, " TypeI=", tot1, " TypeII=", tot2, "\n");
    Print("END\n");
fi;
QuitGap();

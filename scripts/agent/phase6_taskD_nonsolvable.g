# Phase 6 Task D: Non-solvable simple groups cubic Cayley census (data only)
# Enumerates all connected cubic Cayley graphs up to Aut(G)-orbits on:
#   A5 (60), L2(7) (168), A6 (360), L2(8) (504), L2(11) (660), L2(13) (1092),
#   L2(17) (2448), A7 (2520), L2(19) (3420), L2(16) (4080), L3(3) (5616),
#   U3(3) (6048), L2(23) (6072), M11 (7920).
# Exports adjacency lists to phase6_cycle_checker_big with pair-product-order metadata!
OnBreak := QuitGap;

IsPow2Int := function(m)
    if m < 2 then return false; fi;
    while m mod 2 = 0 do m := m / 2; od;
    return m = 1;
end;

ExportBigCayley := function(gid_str, G, gtype, S, gdesc)
    local elms, n, i, u;
    elms := Elements(G);
    n := Length(elms);
    Print("GRAPH ", gid_str, " ", n, " ", gtype, " ", gdesc, "\n");
    for i in [1..n] do
        u := elms[i];
        Print(PositionSorted(elms, u * S[1]) - 1, " ",
              PositionSorted(elms, u * S[2]) - 1, " ",
              PositionSorted(elms, u * S[3]) - 1, "\n");
    od;
end;

RunNonSolvableGroup := function(name, G)
    local ordG, invols, noninvols, A, invOrbs, o1, a, Aa,
          bOrbs, o2, b, bi, seenB, otherInvols, Aab, remInvols, cOrbs, o3, c,
          cnt1, cnt2, np1, np2, ob, oab, oac, obc, allnp, desc;
    ordG := Size(G);
    invols := Filtered(Elements(G), x -> Order(x) = 2);
    noninvols := Filtered(Elements(G), x -> Order(x) > 2);
    A := AutomorphismGroup(G);
    invOrbs := Orbits(A, invols);
    cnt1 := 0; cnt2 := 0; np1 := 0; np2 := 0;
    PrintTo("*errout*", "# START ", name, " order=", ordG, " #invols=", Length(invols),
            " invOrbs=", Length(invOrbs), "\n");
    for o1 in invOrbs do
        a := o1[1];
        Aa := Stabilizer(A, a);
        # Type I: {a, b, b^-1}
        bOrbs := Orbits(Aa, noninvols);
        seenB := [];
        for o2 in bOrbs do
            b := o2[1];
            bi := b^-1;
            if bi in seenB then continue; fi;
            Add(seenB, b);
            if Size(Subgroup(G, [a, b])) = ordG then
                cnt1 := cnt1 + 1;
                ob := Order(b);
                oab := Order(a * b);
                allnp := 1;
                if IsPow2Int(ob) or IsPow2Int(oab) then allnp := 0; fi;
                if allnp = 1 then np1 := np1 + 1; fi;
                desc := Concatenation("T1_", String(cnt1), "_ob", String(ob),
                                      "_oab", String(oab), "_np", String(allnp));
                ExportBigCayley(name, G, "TypeI", [a, b, bi], desc);
            fi;
        od;
        # Type II: {a, b, c}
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
                        cnt2 := cnt2 + 1;
                        oab := Order(a * b);
                        oac := Order(a * c);
                        obc := Order(b * c);
                        allnp := 1;
                        if IsPow2Int(oab) or IsPow2Int(oac) or IsPow2Int(obc) then allnp := 0; fi;
                        if allnp = 1 then np2 := np2 + 1; fi;
                        desc := Concatenation("T2_", String(cnt2), "_p", String(oab),
                                              "_", String(oac), "_", String(obc), "_np", String(allnp));
                        ExportBigCayley(name, G, "TypeII", [a, b, c], desc);
                    fi;
                od;
            od;
        fi;
    od;
    PrintTo("*errout*", "# DONE ", name, " order=", ordG, " TypeI=", cnt1, " (all_nonpow2=", np1,
            ") TypeII=", cnt2, " (all_nonpow2=", np2, ")\n");
end;

groups := [
    ["A5", AlternatingGroup(5)],
    ["L2_7", PSL(2, 7)],
    ["A6", AlternatingGroup(6)],
    ["L2_8", PSL(2, 8)],
    ["L2_11", PSL(2, 11)],
    ["L2_13", PSL(2, 13)],
    ["L2_17", PSL(2, 17)],
    ["A7", AlternatingGroup(7)]
];

for entry in groups do
    RunNonSolvableGroup(entry[1], entry[2]);
od;
Print("END\n");
QuitGap();

# Sprint Day 1 (v2): Non-Cayley Schreier Coset Graph Counterexample Hunter
# Uses ODD-ORDER subgroups H <= G (so EVERY involution of G acts fixed-point-freely on G/H!)
# of index n in [50..220] in A6, L2(8), L2(11), L2(13), L2(17), A7, M11!
OnBreak := QuitGap;

ExportSchreier := function(gid, n, meta, s1, s2, s3)
    local u;
    Print("GRAPH ", gid, " ", n, " ", meta, "\n");
    for u in [1..n] do
        Print(u^s1 - 1, " ", u^s2 - 1, " ", u^s3 - 1, "\n");
    od;
end;

SampleOddSubSchreier := function(gname, G, n_samples)
    local ccs, cc, H, idx, phi, P, fpf_inv, fpf_non,
          tr, a, b, c, bi, cnt, sub_idx;
    ccs := ConjugacyClassesSubgroups(G);
    sub_idx := 0;
    for cc in ccs do
        H := Representative(cc);
        if Size(H) = 1 or not IsOddInt(Size(H)) then continue; fi;
        idx := Index(G, H);
        if idx < 50 or idx > 220 or (idx mod 2 = 1) then continue; fi;
        sub_idx := sub_idx + 1;
        phi := ActionHomomorphism(G, RightCosets(G, H), OnRight);
        P := Image(phi);
        fpf_inv := Filtered(Elements(P), x -> Order(x) = 2 and NrMovedPoints(x) = idx);
        fpf_non := Filtered(Elements(P), x -> Order(x) > 2 and NrMovedPoints(x) = idx and NrMovedPoints(x^2) = idx);
        PrintTo("*errout*", "# SCHREIER ", gname, " sub#", sub_idx, " |H|=", Size(H), " index=", idx,
                " |fpf_inv|=", Length(fpf_inv), " |fpf_non|=", Length(fpf_non), "\n");
        if Length(fpf_inv) = 0 then continue; fi;
        cnt := 0;
        if Length(fpf_non) > 0 then
            for tr in [1..n_samples] do
                a := Random(fpf_inv);
                b := Random(fpf_non);
                bi := b^-1;
                if NrMovedPoints(a * b) < idx or NrMovedPoints(a * bi) < idx then continue; fi;
                if IsTransitive(Subgroup(P, [a, b]), [1..idx]) then
                    cnt := cnt + 1;
                    ExportSchreier(Concatenation(gname, "_H", String(Size(H)), "_s", String(sub_idx)), idx,
                                   Concatenation("T1_", String(cnt)), a, b, bi);
                fi;
            od;
        fi;
        if Length(fpf_inv) >= 3 then
            for tr in [1..n_samples] do
                a := Random(fpf_inv);
                b := Random(fpf_inv);
                c := Random(fpf_inv);
                if a = b or a = c or b = c then continue; fi;
                if NrMovedPoints(a * b) < idx or NrMovedPoints(a * c) < idx or NrMovedPoints(b * c) < idx then continue; fi;
                if IsTransitive(Subgroup(P, [a, b, c]), [1..idx]) then
                    cnt := cnt + 1;
                    ExportSchreier(Concatenation(gname, "_H", String(Size(H)), "_s", String(sub_idx)), idx,
                                   Concatenation("T2_", String(cnt)), a, b, c);
                fi;
            od;
        fi;
        PrintTo("*errout*", "# DONE_SUB ", gname, " sub#", sub_idx, " exported=", cnt, "\n");
    od;
end;

SampleOddSubSchreier("A6", AlternatingGroup(6), 1000);
SampleOddSubSchreier("L2_8", PSL(2, 8), 1000);
SampleOddSubSchreier("L2_11", PSL(2, 11), 1000);
SampleOddSubSchreier("L2_13", PSL(2, 13), 1000);
SampleOddSubSchreier("L2_17", PSL(2, 17), 1000);
SampleOddSubSchreier("A7", AlternatingGroup(7), 1000);
Print("END\n");
QuitGap();

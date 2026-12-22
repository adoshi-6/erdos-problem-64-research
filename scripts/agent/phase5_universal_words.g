# Phase 5: Universal word check across Class 2, 3, 4 + inspect {C4,C8,C16}-free alerts
OnBreak := QuitGap;

# Check if a word (list of indices in 1..3) is a simple cycle in Cay(G, S)
WordIsSimpleCycle := function(G, S, w)
    local cur, seen, step;
    cur := One(G);
    seen := [cur];
    for step in [1..Length(w)-1] do
        cur := cur * S[w[step]];
        if cur in seen then return false; fi;
        Add(seen, cur);
    od;
    cur := cur * S[w[Length(w)]];
    return cur = One(G);
end;

# Universal candidate words (1-indexed: Type I S=[a, b, b^-1], Type II S=[a, b, c])
# W_c1 = [1,2,1,2,1,2,1,3,1,3,1,2,1,3,1,3]  (class 2 Type I, b in N)
# W_c2 = [1,2,2,2,2,1,3,3,1,3,3,3,3,1,2,2]  (class 2 Type I, b in nontrivial coset)
# W_ab8 = [1,2,1,3,1,2,1,3]                 (length 8: [a,b] = 1? no, (ab a b^-1)^2)
# W16_T2 = [1,2,3,2,3,1,2,3,1,3,2,3,2,1,3,2] (class 2 Type II, Heis tau1)
W_c1 := [1,2,1,2,1,2,1,3,1,3,1,2,1,3,1,3];
W_c2 := [1,2,2,2,2,1,3,3,1,3,3,3,3,1,2,2];
W_c2_alt := [1,2,2,1,3,3,1,3,3,1,2,2,1,3,3,2];
W16_T2 := [1,2,3,2,3,1,2,3,1,3,2,3,2,1,3,2];

# Also test commutator-of-commutator length-16 words for Type I:
# (a b a b^-1)^2 (a b^-1 a b)^2 -> length 16
W_t1_comm := [1,2,1,3,1,2,1,3,1,3,1,2,1,3,1,2];
# (a b^2 a b^-2)^2 -> length 12; a b a b a b^-1 a b^-1 ...
# Class-2 Type I general law: let x = a b a in N (if b in N), y = b in N.
# In class 2, [x, y] is central, so [x, y] commutes with x and y:
# x y x^-1 y^-1 * y x y^-1 x^-1 = 1 (trivial); what about [x, y] * y = y * [x, y]?
# x y x^-1 y^-1 y = y x y^-1 x^-1 y -> x y x^-1 = y x y^-1 x^-1 y -> x y x^-1 y^-1 x y x^-1 y^-1? No:
# [x, y] = x y x^-1 y^-1. Since [x, y] commutes with y:
# (x y x^-1 y^-1) y (y x y^-1 x^-1) y^-1 = 1 => x y x^-1 y x y^-1 x^-1 y^-1 = 1!
# Substitute x = a b a, x^-1 = a b^-1 a:
# (a b a) b (a b^-1 a) b (a b a) b^-1 (a b^-1 a) b^-1 -> length 16!
# Wait: that's [1,2,1,2, 1,3,1,2, 1,2,1,3, 1,3,1,3] = W_c1 (up to cyclic shift)!

CheckClass2Words := function(odd_orders)
    local ordN, p, ordG, nrG, idx, G, P, cl, invols, noninvols, A, invOrbs,
          o1, a, Aa, bOrbs, o2, b, bi, seenB, otherInvols, Aab, remInvols, cOrbs, o3, c,
          t1_tot, t1_wc1, t1_wc2, t1_either, t1_miss,
          t2_tot, t2_w16, t2_miss, perms, perm, hit, S;
    t1_tot := 0; t1_wc1 := 0; t1_wc2 := 0; t1_either := 0; t1_miss := 0;
    t2_tot := 0; t2_w16 := 0; t2_miss := 0;
    perms := [[1,2,3],[1,3,2],[2,1,3],[2,3,1],[3,1,2],[3,2,1]];
    for ordN in odd_orders do
        p := FactorsInt(ordN)[1];
        ordG := 2 * ordN;
        nrG := NrSmallGroups(ordG);
        for idx in [1..nrG] do
            G := SmallGroup(ordG, idx);
            P := SylowSubgroup(G, p);
            if NilpotencyClassOfGroup(P) <> 2 then continue; fi;
            if Length(Filtered(AbelianInvariants(G), x -> x mod p = 0)) > 3 then continue; fi;
            invols := Filtered(Elements(G), x -> Order(x) = 2);
            if Length(invols) = 0 then continue; fi;
            noninvols := Filtered(Elements(G), x -> Order(x) > 2);
            A := AutomorphismGroup(G);
            invOrbs := Orbits(A, invols);
            for o1 in invOrbs do
                a := o1[1];
                Aa := Stabilizer(A, a);
                bOrbs := Orbits(Aa, noninvols);
                seenB := [];
                for o2 in bOrbs do
                    b := o2[1];
                    bi := b^-1;
                    if bi in seenB then continue; fi;
                    Add(seenB, b);
                    if Size(Subgroup(G, [a, b])) = ordG then
                        t1_tot := t1_tot + 1;
                        S := [a, b, bi];
                        if WordIsSimpleCycle(G, S, W_c1) then t1_wc1 := t1_wc1 + 1; fi;
                        if WordIsSimpleCycle(G, S, W_c2) then t1_wc2 := t1_wc2 + 1; fi;
                        if WordIsSimpleCycle(G, S, W_c1) or WordIsSimpleCycle(G, S, W_c2) then
                            t1_either := t1_either + 1;
                        else
                            t1_miss := t1_miss + 1;
                            Print("T1_MISS SG(", ordG, ",", idx, ") ord(b)=", Order(b), " b_in_P=", (b in P), "\n");
                        fi;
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
                                t2_tot := t2_tot + 1;
                                S := [a, b, c];
                                hit := false;
                                for perm in perms do
                                    if WordIsSimpleCycle(G, [S[perm[1]], S[perm[2]], S[perm[3]]], W16_T2) then
                                        hit := true; break;
                                    fi;
                                od;
                                if hit then
                                    t2_w16 := t2_w16 + 1;
                                else
                                    t2_miss := t2_miss + 1;
                                    Print("T2_MISS SG(", ordG, ",", idx, ")\n");
                                fi;
                            fi;
                        od;
                    od;
                fi;
            od;
        od;
    od;
    Print("CLASS2_WORDS TypeI: total=", t1_tot, " W_c1=", t1_wc1, " W_c2=", t1_wc2, " either=", t1_either, " miss=", t1_miss, "\n");
    Print("CLASS2_WORDS TypeII: total=", t2_tot, " W16_T2=", t2_w16, " miss=", t2_miss, "\n");
end;

Print("=== 1. Inspecting {C4,C8,C16}-free Alert Groups ===\n");
for idx in [5, 39] do
    G := SmallGroup(486, idx);
    P := SylowSubgroup(G, 3);
    Print("SG(486,", idx, "): ", StructureDescription(G),
          " | P=Sylow3: ", StructureDescription(P),
          " class=", NilpotencyClassOfGroup(P),
          " derivedLen(G)=", DerivedLength(G),
          " AbelianInv(G)=", AbelianInvariants(G),
          " #invols=", Length(Filtered(Elements(G), x -> Order(x)=2)), "\n");
od;

Print("=== 2. Checking Universal Words W_c1, W_c2, W16_T2 on ALL 80 Class-2 Cayley graphs ===\n");
CheckClass2Words([27, 81, 125, 243, 343]);
QuitGap();

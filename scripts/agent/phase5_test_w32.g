# Quick test: does W32_c3 = W_c1 * b * W_c1^-1 * b^-1 (length 32) give a simple 32-cycle
# on the Class-3 {C4,C8,C16}-free alert SG(486, 5)?
OnBreak := QuitGap;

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

# W_c1 = [1,2,1,2,1,2,1,3,1,3,1,2,1,3,1,3] (ends in 3 = b^-1)
# W_c1 * b = [1,2,1,2,1,2,1,3,1,3,1,2,1,3,1] (len 15)
# W_c1^-1  = [2,1,2,1,3,1,2,1,2,1,3,1,3,1,3,1] (len 16)
# W32_c3   = W_c1 * b * W_c1^-1 * b^-1 (len 32)
W32_c3 := [1,2,1,2,1,2,1,3,1,3,1,2,1,3,1, 2,1,2,1,3,1,2,1,2,1,3,1,3,1,3,1, 3];
Print("Length(W32_c3) = ", Length(W32_c3), "\n");

G := SmallGroup(486, 5);
P := SylowSubgroup(G, 3);
invols := Filtered(Elements(G), x -> Order(x) = 2);
noninvols := Filtered(Elements(G), x -> Order(x) > 2);
A := AutomorphismGroup(G);
for o1 in Orbits(A, invols) do
    a := o1[1];
    Aa := Stabilizer(A, a);
    seenB := [];
    for o2 in Orbits(Aa, noninvols) do
        b := o2[1];
        if b^-1 in seenB then continue; fi;
        Add(seenB, b);
        if Size(Subgroup(G, [a, b])) = 486 then
            Print("SG(486,5) TypeI ord(b)=", Order(b), " b_in_P=", (b in P),
                  " W32_c3_simple=", WordIsSimpleCycle(G, [a, b, b^-1], W32_c3), "\n");
        fi;
    od;
od;

G4 := SmallGroup(486, 39);
P4 := SylowSubgroup(G4, 3);
invols := Filtered(Elements(G4), x -> Order(x) = 2);
noninvols := Filtered(Elements(G4), x -> Order(x) > 2);
A := AutomorphismGroup(G4);
for o1 in Orbits(A, invols) do
    a := o1[1];
    Aa := Stabilizer(A, a);
    seenB := [];
    for o2 in Orbits(Aa, noninvols) do
        b := o2[1];
        if b^-1 in seenB then continue; fi;
        Add(seenB, b);
        if Size(Subgroup(G4, [a, b])) = 486 then
            Print("SG(486,39) TypeI ord(b)=", Order(b), " b_in_P=", (b in P4),
                  " W32_c3_simple=", WordIsSimpleCycle(G4, [a, b, b^-1], W32_c3), "\n");
        fi;
    od;
od;
QuitGap();

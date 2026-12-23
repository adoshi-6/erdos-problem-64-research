# schreier_hunter_v3.g (Sprint Day 6 Early-Start: Larger Non-Cayley Schreier Coset Graphs)
# Enumerate non-normal odd-order subgroups H <= G of index 60..360 in L2(19), L2(23), M11, A8
# and sample triples of fixed-point-free involutions generating G.
# Output adjacency lists to /tmp/schreier_v3_graphs.txt for exact C cycle checking (C4..C256).

out := OutputTextFile("/tmp/schreier_v3_graphs.txt", false);
SetPrintFormattingStatus(out, false);

groups := [
  ["L2_19", PSL(2, 19)],
  ["L2_23", PSL(2, 23)],
  ["M11",   MathieuGroup(11)]
];

total_emitted := 0;

for pair in groups do
  gname := pair[1];
  G := pair[2];
  ordG := Size(G);
  Print("=== Group ", gname, " (order ", ordG, ") ===\n");
  # Find conjugacy classes of involutions
  invs := Filtered(Elements(G), x -> Order(x) = 2);
  Print("  Total involutions: ", Length(invs), "\n");
  if Length(invs) < 3 then continue; fi;

  ccs := ConjugacyClassesSubgroups(G);
  odd_subs := [];
  for cc in ccs do
    H := Representative(cc);
    if IsOddInt(Size(H)) and not IsNormal(G, H) then
      idx := Index(G, H);
      if idx >= 60 and idx <= 360 and IsEvenInt(idx) then
        Add(odd_subs, H);
      fi;
    fi;
  od;
  Print("  Non-normal odd-order subgroups with even index in [60,360]: ", Length(odd_subs), "\n");

  for h_idx in [1..Length(odd_subs)] do
    H := odd_subs[h_idx];
    n := Index(G, H);
    act := FactorCosetAction(G, H);
    # Sample up to 600 connected cubic Schreier graphs per subgroup (fix first involution up to conj!)
    inv1 := invs[1];
    p1 := Image(act, inv1);
    if NrMovedPoints(p1) <> n then continue; fi;

    emitted_h := 0;
    tries := 0;
    seen := [];
    while emitted_h < 400 and tries < 3000 do
      tries := tries + 1;
      inv2 := Random(invs);
      if inv2 = inv1 then continue; fi;
      inv3 := Random(invs);
      if inv3 = inv1 or inv3 = inv2 then continue; fi;
      # Check distinct coset edges (simple graph: no parallel edges)
      p2 := Image(act, inv2);
      p3 := Image(act, inv3);
      if p1 = p2 or p1 = p3 or p2 = p3 then continue; fi;
      # Check no vertex has p1(v)=p2(v) or p1(v)=p3(v) or p2(v)=p3(v)
      ok := true;
      for v in [1..n] do
        a := v^p1; b := v^p2; c := v^p3;
        if a = b or a = c or b = c then ok := false; break; fi;
      od;
      if not ok then continue; fi;
      # Check transitivity (connected!)
      if not IsTransitive(Group(p1, p2, p3), [1..n]) then continue; fi;
      # Emit!
      emitted_h := emitted_h + 1;
      total_emitted := total_emitted + 1;
      AppendTo(out, "G ", gname, "_H", h_idx, "_", emitted_h, " ", n, "\n");
      for v in [1..n] do
        AppendTo(out, v^p1 - 1, " ", v^p2 - 1, " ", v^p3 - 1, "\n");
      od;
    od;
    Print("    H", h_idx, " (|H|=", Size(H), ", n=", n, "): emitted ", emitted_h, " graphs\n");
  od;
od;

CloseStream(out);
Print("TOTAL_EMITTED=", total_emitted, "\n");
QUIT;

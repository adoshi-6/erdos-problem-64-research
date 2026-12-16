import C3Theorem1

/-!
# Axiom Audit

Run `lake env lean AxiomCheck.lean` after `lake build C3Theorem1` to print the axioms
used by every headline theorem and statement-audit lemma referenced in the paper.
Expected output for every declaration: `[propext, Classical.choice, Quot.sound]`.
-/

#print axioms C3Theorem1.minimal_is_three_core_critical
#print axioms C3Theorem1.minimal_c4_free
#print axioms C3Theorem1.girth_ge_five_of_trifree_c4free
#print axioms C3Theorem1.girth_ge_six_of_bipartite_c4free
#print axioms C3Theorem1.theorem1_main
#print axioms C3Theorem1.theorem1_linear_L
#print axioms C3Theorem1.theorem1_linear_H
#print axioms C3Theorem1.corollary1_minimal_trifree
#print axioms C3Theorem1.corollary2_minimal_bipartite
#print axioms C3Theorem1.K4_isThreeCoreCritical
#print axioms C3Theorem1.G6_isThreeCoreCritical
#print axioms C3Theorem1.theorem1_mutation_tight_at_g3
#print axioms C3Theorem1.theorem1_mutation_needs_girth_hypothesis
#print axioms C3Theorem1.K5_not_isThreeCoreCritical
#print axioms C3Theorem1.theorem1_mutation_needs_criticality_hypothesis
#print axioms C3Theorem1.connected_cubic_isThreeCoreCritical
#print axioms C3Theorem1.petersen_isThreeCoreCritical
#print axioms C3Theorem1.petersen_girth_ge_five

import UnionClosed.Main

/-! Prints the theorems, the statements fixed before the proofs, and the axioms used. -/

open UnionClosed

#check @degree_three
#check @degree_two
#check @no_nesting
#print DegreeThree
#print DegreeTwo
#print Antichain
#check statement_one
#check statement_two
#check statement_three
#print axioms degree_three
#print axioms degree_two
#print axioms no_nesting

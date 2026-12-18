module
public import PaperClaims
public import Speissegger.Proof

@[expose] public section
set_option autoImplicit false

theorem Speissegger.Paper.verified : Speissegger.Paper.Claims :=
  Speissegger.Paper.of_statement Speissegger.main

#print axioms Speissegger.Paper.verified

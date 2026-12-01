import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_721
open PEqualNP.ProofComplexity PEqualNP.Search

abbrev V := Fin 4 × Fin 3
abbrev F := PHP 4 3
def row (p : Fin 4) : Clause V := Finset.univ.image (fun h => ((p,h),true))
def col (p q : Fin 4) (h : Fin 3) : Clause V := {((p,h),false),((q,h),false)}
theorem atLine (l : List (CPLine V)) (k : Nat) (b : k < l.length) : l[k] ∈ l :=
  List.getElem_mem b
def pStart : List (CPLine V) := []
theorem dStart : IsCPDerivation F pStart := .nil

def l0 : CPLine V := clauseCP (row 0)
def p0 := l0 :: pStart
theorem d0 : IsCPDerivation F p0 :=
  .ax (row 0) dStart (Or.inl ⟨0, rfl⟩)

def l1 : CPLine V := clauseCP (row 1)
def p1 := l1 :: p0
theorem d1 : IsCPDerivation F p1 :=
  .ax (row 1) d0 (Or.inl ⟨1, rfl⟩)

def l2 : CPLine V := clauseCP (row 2)
def p2 := l2 :: p1
theorem d2 : IsCPDerivation F p2 :=
  .ax (row 2) d1 (Or.inl ⟨2, rfl⟩)

def l3 : CPLine V := clauseCP (row 3)
def p3 := l3 :: p2
theorem d3 : IsCPDerivation F p3 :=
  .ax (row 3) d2 (Or.inl ⟨3, rfl⟩)

def l4 : CPLine V := clauseCP (col 0 1 0)
def p4 := l4 :: p3
theorem d4 : IsCPDerivation F p4 :=
  .ax (col 0 1 0) d3 (Or.inr ⟨0, 1, 0, by decide, rfl⟩)

def l5 : CPLine V := clauseCP (col 0 2 0)
def p5 := l5 :: p4
theorem d5 : IsCPDerivation F p5 :=
  .ax (col 0 2 0) d4 (Or.inr ⟨0, 2, 0, by decide, rfl⟩)

def l6 : CPLine V := clauseCP (col 0 3 0)
def p6 := l6 :: p5
theorem d6 : IsCPDerivation F p6 :=
  .ax (col 0 3 0) d5 (Or.inr ⟨0, 3, 0, by decide, rfl⟩)

def l7 : CPLine V := clauseCP (col 1 2 0)
def p7 := l7 :: p6
theorem d7 : IsCPDerivation F p7 :=
  .ax (col 1 2 0) d6 (Or.inr ⟨1, 2, 0, by decide, rfl⟩)

def l8 : CPLine V := clauseCP (col 1 3 0)
def p8 := l8 :: p7
theorem d8 : IsCPDerivation F p8 :=
  .ax (col 1 3 0) d7 (Or.inr ⟨1, 3, 0, by decide, rfl⟩)

def l9 : CPLine V := clauseCP (col 2 3 0)
def p9 := l9 :: p8
theorem d9 : IsCPDerivation F p9 :=
  .ax (col 2 3 0) d8 (Or.inr ⟨2, 3, 0, by decide, rfl⟩)

def l10 : CPLine V := (l4.1 + l5.1, l4.2 + l5.2)
def p10 := l10 :: p9
theorem d10 : IsCPDerivation F p10 :=
  .add (e := l4) (e' := l5) d9 (atLine p9 5 (by decide)) (atLine p9 4 (by decide))

def l11 : CPLine V := (l10.1 + l7.1, l10.2 + l7.2)
def p11 := l11 :: p10
theorem d11 : IsCPDerivation F p11 :=
  .add (e := l10) (e' := l7) d10 (atLine p10 0 (by decide)) (atLine p10 3 (by decide))

def l12 : CPLine V := (fun v => l11.1 v / 2, -((-l11.2) / 2))
def p12 := l12 :: p11
theorem d12 : IsCPDerivation F p12 :=
  .div (e := l11) 2 d11 (atLine p11 0 (by decide)) (by decide) (by decide +kernel)

def l13 : CPLine V := ((2 : ℤ) • l12.1, (2 : ℤ) * l12.2)
def p13 := l13 :: p12
theorem d13 : IsCPDerivation F p13 :=
  .mul (e := l12) 2 d12 (atLine p12 0 (by decide))

def l14 : CPLine V := (l13.1 + l6.1, l13.2 + l6.2)
def p14 := l14 :: p13
theorem d14 : IsCPDerivation F p14 :=
  .add (e := l13) (e' := l6) d13 (atLine p13 0 (by decide)) (atLine p13 7 (by decide))

def l15 : CPLine V := (l14.1 + l8.1, l14.2 + l8.2)
def p15 := l15 :: p14
theorem d15 : IsCPDerivation F p15 :=
  .add (e := l14) (e' := l8) d14 (atLine p14 0 (by decide)) (atLine p14 6 (by decide))

def l16 : CPLine V := (l15.1 + l9.1, l15.2 + l9.2)
def p16 := l16 :: p15
theorem d16 : IsCPDerivation F p16 :=
  .add (e := l15) (e' := l9) d15 (atLine p15 0 (by decide)) (atLine p15 6 (by decide))

def l17 : CPLine V := (fun v => l16.1 v / 3, -((-l16.2) / 3))
def p17 := l17 :: p16
theorem d17 : IsCPDerivation F p17 :=
  .div (e := l16) 3 d16 (atLine p16 0 (by decide)) (by decide) (by decide +kernel)

def l18 : CPLine V := clauseCP (col 0 1 1)
def p18 := l18 :: p17
theorem d18 : IsCPDerivation F p18 :=
  .ax (col 0 1 1) d17 (Or.inr ⟨0, 1, 1, by decide, rfl⟩)

def l19 : CPLine V := clauseCP (col 0 2 1)
def p19 := l19 :: p18
theorem d19 : IsCPDerivation F p19 :=
  .ax (col 0 2 1) d18 (Or.inr ⟨0, 2, 1, by decide, rfl⟩)

def l20 : CPLine V := clauseCP (col 0 3 1)
def p20 := l20 :: p19
theorem d20 : IsCPDerivation F p20 :=
  .ax (col 0 3 1) d19 (Or.inr ⟨0, 3, 1, by decide, rfl⟩)

def l21 : CPLine V := clauseCP (col 1 2 1)
def p21 := l21 :: p20
theorem d21 : IsCPDerivation F p21 :=
  .ax (col 1 2 1) d20 (Or.inr ⟨1, 2, 1, by decide, rfl⟩)

def l22 : CPLine V := clauseCP (col 1 3 1)
def p22 := l22 :: p21
theorem d22 : IsCPDerivation F p22 :=
  .ax (col 1 3 1) d21 (Or.inr ⟨1, 3, 1, by decide, rfl⟩)

def l23 : CPLine V := clauseCP (col 2 3 1)
def p23 := l23 :: p22
theorem d23 : IsCPDerivation F p23 :=
  .ax (col 2 3 1) d22 (Or.inr ⟨2, 3, 1, by decide, rfl⟩)

def l24 : CPLine V := (l18.1 + l19.1, l18.2 + l19.2)
def p24 := l24 :: p23
theorem d24 : IsCPDerivation F p24 :=
  .add (e := l18) (e' := l19) d23 (atLine p23 5 (by decide)) (atLine p23 4 (by decide))

def l25 : CPLine V := (l24.1 + l21.1, l24.2 + l21.2)
def p25 := l25 :: p24
theorem d25 : IsCPDerivation F p25 :=
  .add (e := l24) (e' := l21) d24 (atLine p24 0 (by decide)) (atLine p24 3 (by decide))

def l26 : CPLine V := (fun v => l25.1 v / 2, -((-l25.2) / 2))
def p26 := l26 :: p25
theorem d26 : IsCPDerivation F p26 :=
  .div (e := l25) 2 d25 (atLine p25 0 (by decide)) (by decide) (by decide +kernel)

def l27 : CPLine V := ((2 : ℤ) • l26.1, (2 : ℤ) * l26.2)
def p27 := l27 :: p26
theorem d27 : IsCPDerivation F p27 :=
  .mul (e := l26) 2 d26 (atLine p26 0 (by decide))

def l28 : CPLine V := (l27.1 + l20.1, l27.2 + l20.2)
def p28 := l28 :: p27
theorem d28 : IsCPDerivation F p28 :=
  .add (e := l27) (e' := l20) d27 (atLine p27 0 (by decide)) (atLine p27 7 (by decide))

def l29 : CPLine V := (l28.1 + l22.1, l28.2 + l22.2)
def p29 := l29 :: p28
theorem d29 : IsCPDerivation F p29 :=
  .add (e := l28) (e' := l22) d28 (atLine p28 0 (by decide)) (atLine p28 6 (by decide))

def l30 : CPLine V := (l29.1 + l23.1, l29.2 + l23.2)
def p30 := l30 :: p29
theorem d30 : IsCPDerivation F p30 :=
  .add (e := l29) (e' := l23) d29 (atLine p29 0 (by decide)) (atLine p29 6 (by decide))

def l31 : CPLine V := (fun v => l30.1 v / 3, -((-l30.2) / 3))
def p31 := l31 :: p30
theorem d31 : IsCPDerivation F p31 :=
  .div (e := l30) 3 d30 (atLine p30 0 (by decide)) (by decide) (by decide +kernel)

def l32 : CPLine V := clauseCP (col 0 1 2)
def p32 := l32 :: p31
theorem d32 : IsCPDerivation F p32 :=
  .ax (col 0 1 2) d31 (Or.inr ⟨0, 1, 2, by decide, rfl⟩)

def l33 : CPLine V := clauseCP (col 0 2 2)
def p33 := l33 :: p32
theorem d33 : IsCPDerivation F p33 :=
  .ax (col 0 2 2) d32 (Or.inr ⟨0, 2, 2, by decide, rfl⟩)

def l34 : CPLine V := clauseCP (col 0 3 2)
def p34 := l34 :: p33
theorem d34 : IsCPDerivation F p34 :=
  .ax (col 0 3 2) d33 (Or.inr ⟨0, 3, 2, by decide, rfl⟩)

def l35 : CPLine V := clauseCP (col 1 2 2)
def p35 := l35 :: p34
theorem d35 : IsCPDerivation F p35 :=
  .ax (col 1 2 2) d34 (Or.inr ⟨1, 2, 2, by decide, rfl⟩)

def l36 : CPLine V := clauseCP (col 1 3 2)
def p36 := l36 :: p35
theorem d36 : IsCPDerivation F p36 :=
  .ax (col 1 3 2) d35 (Or.inr ⟨1, 3, 2, by decide, rfl⟩)

def l37 : CPLine V := clauseCP (col 2 3 2)
def p37 := l37 :: p36
theorem d37 : IsCPDerivation F p37 :=
  .ax (col 2 3 2) d36 (Or.inr ⟨2, 3, 2, by decide, rfl⟩)

def l38 : CPLine V := (l32.1 + l33.1, l32.2 + l33.2)
def p38 := l38 :: p37
theorem d38 : IsCPDerivation F p38 :=
  .add (e := l32) (e' := l33) d37 (atLine p37 5 (by decide)) (atLine p37 4 (by decide))

def l39 : CPLine V := (l38.1 + l35.1, l38.2 + l35.2)
def p39 := l39 :: p38
theorem d39 : IsCPDerivation F p39 :=
  .add (e := l38) (e' := l35) d38 (atLine p38 0 (by decide)) (atLine p38 3 (by decide))

def l40 : CPLine V := (fun v => l39.1 v / 2, -((-l39.2) / 2))
def p40 := l40 :: p39
theorem d40 : IsCPDerivation F p40 :=
  .div (e := l39) 2 d39 (atLine p39 0 (by decide)) (by decide) (by decide +kernel)

def l41 : CPLine V := ((2 : ℤ) • l40.1, (2 : ℤ) * l40.2)
def p41 := l41 :: p40
theorem d41 : IsCPDerivation F p41 :=
  .mul (e := l40) 2 d40 (atLine p40 0 (by decide))

def l42 : CPLine V := (l41.1 + l34.1, l41.2 + l34.2)
def p42 := l42 :: p41
theorem d42 : IsCPDerivation F p42 :=
  .add (e := l41) (e' := l34) d41 (atLine p41 0 (by decide)) (atLine p41 7 (by decide))

def l43 : CPLine V := (l42.1 + l36.1, l42.2 + l36.2)
def p43 := l43 :: p42
theorem d43 : IsCPDerivation F p43 :=
  .add (e := l42) (e' := l36) d42 (atLine p42 0 (by decide)) (atLine p42 6 (by decide))

def l44 : CPLine V := (l43.1 + l37.1, l43.2 + l37.2)
def p44 := l44 :: p43
theorem d44 : IsCPDerivation F p44 :=
  .add (e := l43) (e' := l37) d43 (atLine p43 0 (by decide)) (atLine p43 6 (by decide))

def l45 : CPLine V := (fun v => l44.1 v / 3, -((-l44.2) / 3))
def p45 := l45 :: p44
theorem d45 : IsCPDerivation F p45 :=
  .div (e := l44) 3 d44 (atLine p44 0 (by decide)) (by decide) (by decide +kernel)

def l46 : CPLine V := (l0.1 + l1.1, l0.2 + l1.2)
def p46 := l46 :: p45
theorem d46 : IsCPDerivation F p46 :=
  .add (e := l0) (e' := l1) d45 (atLine p45 45 (by decide)) (atLine p45 44 (by decide))

def l47 : CPLine V := (l46.1 + l2.1, l46.2 + l2.2)
def p47 := l47 :: p46
theorem d47 : IsCPDerivation F p47 :=
  .add (e := l46) (e' := l2) d46 (atLine p46 0 (by decide)) (atLine p46 44 (by decide))

def l48 : CPLine V := (l47.1 + l3.1, l47.2 + l3.2)
def p48 := l48 :: p47
theorem d48 : IsCPDerivation F p48 :=
  .add (e := l47) (e' := l3) d47 (atLine p47 0 (by decide)) (atLine p47 44 (by decide))

def l49 : CPLine V := (l48.1 + l17.1, l48.2 + l17.2)
def p49 := l49 :: p48
theorem d49 : IsCPDerivation F p49 :=
  .add (e := l48) (e' := l17) d48 (atLine p48 0 (by decide)) (atLine p48 31 (by decide))

def l50 : CPLine V := (l49.1 + l31.1, l49.2 + l31.2)
def p50 := l50 :: p49
theorem d50 : IsCPDerivation F p50 :=
  .add (e := l49) (e' := l31) d49 (atLine p49 0 (by decide)) (atLine p49 18 (by decide))

def l51 : CPLine V := (l50.1 + l45.1, l50.2 + l45.2)
def p51 := l51 :: p50
theorem d51 : IsCPDerivation F p51 :=
  .add (e := l50) (e' := l45) d50 (atLine p50 0 (by decide)) (atLine p50 5 (by decide))

theorem contradiction : l51 = ((0 : V → ℤ), 1) := by
  apply Prod.ext
  · apply funext
    exact of_decide_eq_true (by decide +kernel : decide (∀ v : V, l51.1 v = 0) = true)
  · decide +kernel

theorem done : ∃ π : List (PEqualNP.Search.CPLine (Fin (3 + 1) × Fin 3)), PEqualNP.Search.IsCPRefutation (PEqualNP.ProofComplexity.PHP (3 + 1) 3) π ∧ π.length ≤ 52 := by
  refine ⟨p51, ⟨d51, ?_⟩, by decide +kernel⟩
  rw [← contradiction]
  exact List.Mem.head _

end PEqualNP.Outside.L_pcx_721

theorem PEqualNP.Outside.L_pcx_721 :
    (∃ π : List (PEqualNP.Search.CPLine (Fin (3 + 1) × Fin 3)), PEqualNP.Search.IsCPRefutation (PEqualNP.ProofComplexity.PHP (3 + 1) 3) π ∧ π.length ≤ 52) := PEqualNP.Outside.L_pcx_721.done

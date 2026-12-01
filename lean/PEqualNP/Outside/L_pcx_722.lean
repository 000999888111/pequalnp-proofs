import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_722
open PEqualNP.ProofComplexity PEqualNP.Search

abbrev V := Fin 5 × Fin 4
abbrev F := PHP 5 4
def row (p : Fin 5) : Clause V := Finset.univ.image (fun h => ((p,h),true))
def col (p q : Fin 5) (h : Fin 4) : Clause V := {((p,h),false),((q,h),false)}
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

def l4 : CPLine V := clauseCP (row 4)
def p4 := l4 :: p3
theorem d4 : IsCPDerivation F p4 :=
  .ax (row 4) d3 (Or.inl ⟨4, rfl⟩)

def l5 : CPLine V := clauseCP (col 0 1 0)
def p5 := l5 :: p4
theorem d5 : IsCPDerivation F p5 :=
  .ax (col 0 1 0) d4 (Or.inr ⟨0, 1, 0, by decide, rfl⟩)

def l6 : CPLine V := clauseCP (col 0 2 0)
def p6 := l6 :: p5
theorem d6 : IsCPDerivation F p6 :=
  .ax (col 0 2 0) d5 (Or.inr ⟨0, 2, 0, by decide, rfl⟩)

def l7 : CPLine V := clauseCP (col 0 3 0)
def p7 := l7 :: p6
theorem d7 : IsCPDerivation F p7 :=
  .ax (col 0 3 0) d6 (Or.inr ⟨0, 3, 0, by decide, rfl⟩)

def l8 : CPLine V := clauseCP (col 0 4 0)
def p8 := l8 :: p7
theorem d8 : IsCPDerivation F p8 :=
  .ax (col 0 4 0) d7 (Or.inr ⟨0, 4, 0, by decide, rfl⟩)

def l9 : CPLine V := clauseCP (col 1 2 0)
def p9 := l9 :: p8
theorem d9 : IsCPDerivation F p9 :=
  .ax (col 1 2 0) d8 (Or.inr ⟨1, 2, 0, by decide, rfl⟩)

def l10 : CPLine V := clauseCP (col 1 3 0)
def p10 := l10 :: p9
theorem d10 : IsCPDerivation F p10 :=
  .ax (col 1 3 0) d9 (Or.inr ⟨1, 3, 0, by decide, rfl⟩)

def l11 : CPLine V := clauseCP (col 1 4 0)
def p11 := l11 :: p10
theorem d11 : IsCPDerivation F p11 :=
  .ax (col 1 4 0) d10 (Or.inr ⟨1, 4, 0, by decide, rfl⟩)

def l12 : CPLine V := clauseCP (col 2 3 0)
def p12 := l12 :: p11
theorem d12 : IsCPDerivation F p12 :=
  .ax (col 2 3 0) d11 (Or.inr ⟨2, 3, 0, by decide, rfl⟩)

def l13 : CPLine V := clauseCP (col 2 4 0)
def p13 := l13 :: p12
theorem d13 : IsCPDerivation F p13 :=
  .ax (col 2 4 0) d12 (Or.inr ⟨2, 4, 0, by decide, rfl⟩)

def l14 : CPLine V := clauseCP (col 3 4 0)
def p14 := l14 :: p13
theorem d14 : IsCPDerivation F p14 :=
  .ax (col 3 4 0) d13 (Or.inr ⟨3, 4, 0, by decide, rfl⟩)

def l15 : CPLine V := (l5.1 + l6.1, l5.2 + l6.2)
def p15 := l15 :: p14
theorem d15 : IsCPDerivation F p15 :=
  .add (e := l5) (e' := l6) d14 (atLine p14 9 (by decide)) (atLine p14 8 (by decide))

def l16 : CPLine V := (l15.1 + l9.1, l15.2 + l9.2)
def p16 := l16 :: p15
theorem d16 : IsCPDerivation F p16 :=
  .add (e := l15) (e' := l9) d15 (atLine p15 0 (by decide)) (atLine p15 6 (by decide))

def l17 : CPLine V := (fun v => l16.1 v / 2, -((-l16.2) / 2))
def p17 := l17 :: p16
theorem d17 : IsCPDerivation F p17 :=
  .div (e := l16) 2 d16 (atLine p16 0 (by decide)) (by decide) (by decide +kernel)

def l18 : CPLine V := ((2 : ℤ) • l17.1, (2 : ℤ) * l17.2)
def p18 := l18 :: p17
theorem d18 : IsCPDerivation F p18 :=
  .mul (e := l17) 2 d17 (atLine p17 0 (by decide))

def l19 : CPLine V := (l18.1 + l7.1, l18.2 + l7.2)
def p19 := l19 :: p18
theorem d19 : IsCPDerivation F p19 :=
  .add (e := l18) (e' := l7) d18 (atLine p18 0 (by decide)) (atLine p18 11 (by decide))

def l20 : CPLine V := (l19.1 + l10.1, l19.2 + l10.2)
def p20 := l20 :: p19
theorem d20 : IsCPDerivation F p20 :=
  .add (e := l19) (e' := l10) d19 (atLine p19 0 (by decide)) (atLine p19 9 (by decide))

def l21 : CPLine V := (l20.1 + l12.1, l20.2 + l12.2)
def p21 := l21 :: p20
theorem d21 : IsCPDerivation F p21 :=
  .add (e := l20) (e' := l12) d20 (atLine p20 0 (by decide)) (atLine p20 8 (by decide))

def l22 : CPLine V := (fun v => l21.1 v / 3, -((-l21.2) / 3))
def p22 := l22 :: p21
theorem d22 : IsCPDerivation F p22 :=
  .div (e := l21) 3 d21 (atLine p21 0 (by decide)) (by decide) (by decide +kernel)

def l23 : CPLine V := ((3 : ℤ) • l22.1, (3 : ℤ) * l22.2)
def p23 := l23 :: p22
theorem d23 : IsCPDerivation F p23 :=
  .mul (e := l22) 3 d22 (atLine p22 0 (by decide))

def l24 : CPLine V := (l23.1 + l8.1, l23.2 + l8.2)
def p24 := l24 :: p23
theorem d24 : IsCPDerivation F p24 :=
  .add (e := l23) (e' := l8) d23 (atLine p23 0 (by decide)) (atLine p23 15 (by decide))

def l25 : CPLine V := (l24.1 + l11.1, l24.2 + l11.2)
def p25 := l25 :: p24
theorem d25 : IsCPDerivation F p25 :=
  .add (e := l24) (e' := l11) d24 (atLine p24 0 (by decide)) (atLine p24 13 (by decide))

def l26 : CPLine V := (l25.1 + l13.1, l25.2 + l13.2)
def p26 := l26 :: p25
theorem d26 : IsCPDerivation F p26 :=
  .add (e := l25) (e' := l13) d25 (atLine p25 0 (by decide)) (atLine p25 12 (by decide))

def l27 : CPLine V := (l26.1 + l14.1, l26.2 + l14.2)
def p27 := l27 :: p26
theorem d27 : IsCPDerivation F p27 :=
  .add (e := l26) (e' := l14) d26 (atLine p26 0 (by decide)) (atLine p26 12 (by decide))

def l28 : CPLine V := (fun v => l27.1 v / 4, -((-l27.2) / 4))
def p28 := l28 :: p27
theorem d28 : IsCPDerivation F p28 :=
  .div (e := l27) 4 d27 (atLine p27 0 (by decide)) (by decide) (by decide +kernel)

def l29 : CPLine V := clauseCP (col 0 1 1)
def p29 := l29 :: p28
theorem d29 : IsCPDerivation F p29 :=
  .ax (col 0 1 1) d28 (Or.inr ⟨0, 1, 1, by decide, rfl⟩)

def l30 : CPLine V := clauseCP (col 0 2 1)
def p30 := l30 :: p29
theorem d30 : IsCPDerivation F p30 :=
  .ax (col 0 2 1) d29 (Or.inr ⟨0, 2, 1, by decide, rfl⟩)

def l31 : CPLine V := clauseCP (col 0 3 1)
def p31 := l31 :: p30
theorem d31 : IsCPDerivation F p31 :=
  .ax (col 0 3 1) d30 (Or.inr ⟨0, 3, 1, by decide, rfl⟩)

def l32 : CPLine V := clauseCP (col 0 4 1)
def p32 := l32 :: p31
theorem d32 : IsCPDerivation F p32 :=
  .ax (col 0 4 1) d31 (Or.inr ⟨0, 4, 1, by decide, rfl⟩)

def l33 : CPLine V := clauseCP (col 1 2 1)
def p33 := l33 :: p32
theorem d33 : IsCPDerivation F p33 :=
  .ax (col 1 2 1) d32 (Or.inr ⟨1, 2, 1, by decide, rfl⟩)

def l34 : CPLine V := clauseCP (col 1 3 1)
def p34 := l34 :: p33
theorem d34 : IsCPDerivation F p34 :=
  .ax (col 1 3 1) d33 (Or.inr ⟨1, 3, 1, by decide, rfl⟩)

def l35 : CPLine V := clauseCP (col 1 4 1)
def p35 := l35 :: p34
theorem d35 : IsCPDerivation F p35 :=
  .ax (col 1 4 1) d34 (Or.inr ⟨1, 4, 1, by decide, rfl⟩)

def l36 : CPLine V := clauseCP (col 2 3 1)
def p36 := l36 :: p35
theorem d36 : IsCPDerivation F p36 :=
  .ax (col 2 3 1) d35 (Or.inr ⟨2, 3, 1, by decide, rfl⟩)

def l37 : CPLine V := clauseCP (col 2 4 1)
def p37 := l37 :: p36
theorem d37 : IsCPDerivation F p37 :=
  .ax (col 2 4 1) d36 (Or.inr ⟨2, 4, 1, by decide, rfl⟩)

def l38 : CPLine V := clauseCP (col 3 4 1)
def p38 := l38 :: p37
theorem d38 : IsCPDerivation F p38 :=
  .ax (col 3 4 1) d37 (Or.inr ⟨3, 4, 1, by decide, rfl⟩)

def l39 : CPLine V := (l29.1 + l30.1, l29.2 + l30.2)
def p39 := l39 :: p38
theorem d39 : IsCPDerivation F p39 :=
  .add (e := l29) (e' := l30) d38 (atLine p38 9 (by decide)) (atLine p38 8 (by decide))

def l40 : CPLine V := (l39.1 + l33.1, l39.2 + l33.2)
def p40 := l40 :: p39
theorem d40 : IsCPDerivation F p40 :=
  .add (e := l39) (e' := l33) d39 (atLine p39 0 (by decide)) (atLine p39 6 (by decide))

def l41 : CPLine V := (fun v => l40.1 v / 2, -((-l40.2) / 2))
def p41 := l41 :: p40
theorem d41 : IsCPDerivation F p41 :=
  .div (e := l40) 2 d40 (atLine p40 0 (by decide)) (by decide) (by decide +kernel)

def l42 : CPLine V := ((2 : ℤ) • l41.1, (2 : ℤ) * l41.2)
def p42 := l42 :: p41
theorem d42 : IsCPDerivation F p42 :=
  .mul (e := l41) 2 d41 (atLine p41 0 (by decide))

def l43 : CPLine V := (l42.1 + l31.1, l42.2 + l31.2)
def p43 := l43 :: p42
theorem d43 : IsCPDerivation F p43 :=
  .add (e := l42) (e' := l31) d42 (atLine p42 0 (by decide)) (atLine p42 11 (by decide))

def l44 : CPLine V := (l43.1 + l34.1, l43.2 + l34.2)
def p44 := l44 :: p43
theorem d44 : IsCPDerivation F p44 :=
  .add (e := l43) (e' := l34) d43 (atLine p43 0 (by decide)) (atLine p43 9 (by decide))

def l45 : CPLine V := (l44.1 + l36.1, l44.2 + l36.2)
def p45 := l45 :: p44
theorem d45 : IsCPDerivation F p45 :=
  .add (e := l44) (e' := l36) d44 (atLine p44 0 (by decide)) (atLine p44 8 (by decide))

def l46 : CPLine V := (fun v => l45.1 v / 3, -((-l45.2) / 3))
def p46 := l46 :: p45
theorem d46 : IsCPDerivation F p46 :=
  .div (e := l45) 3 d45 (atLine p45 0 (by decide)) (by decide) (by decide +kernel)

def l47 : CPLine V := ((3 : ℤ) • l46.1, (3 : ℤ) * l46.2)
def p47 := l47 :: p46
theorem d47 : IsCPDerivation F p47 :=
  .mul (e := l46) 3 d46 (atLine p46 0 (by decide))

def l48 : CPLine V := (l47.1 + l32.1, l47.2 + l32.2)
def p48 := l48 :: p47
theorem d48 : IsCPDerivation F p48 :=
  .add (e := l47) (e' := l32) d47 (atLine p47 0 (by decide)) (atLine p47 15 (by decide))

def l49 : CPLine V := (l48.1 + l35.1, l48.2 + l35.2)
def p49 := l49 :: p48
theorem d49 : IsCPDerivation F p49 :=
  .add (e := l48) (e' := l35) d48 (atLine p48 0 (by decide)) (atLine p48 13 (by decide))

def l50 : CPLine V := (l49.1 + l37.1, l49.2 + l37.2)
def p50 := l50 :: p49
theorem d50 : IsCPDerivation F p50 :=
  .add (e := l49) (e' := l37) d49 (atLine p49 0 (by decide)) (atLine p49 12 (by decide))

def l51 : CPLine V := (l50.1 + l38.1, l50.2 + l38.2)
def p51 := l51 :: p50
theorem d51 : IsCPDerivation F p51 :=
  .add (e := l50) (e' := l38) d50 (atLine p50 0 (by decide)) (atLine p50 12 (by decide))

def l52 : CPLine V := (fun v => l51.1 v / 4, -((-l51.2) / 4))
def p52 := l52 :: p51
theorem d52 : IsCPDerivation F p52 :=
  .div (e := l51) 4 d51 (atLine p51 0 (by decide)) (by decide) (by decide +kernel)

def l53 : CPLine V := clauseCP (col 0 1 2)
def p53 := l53 :: p52
theorem d53 : IsCPDerivation F p53 :=
  .ax (col 0 1 2) d52 (Or.inr ⟨0, 1, 2, by decide, rfl⟩)

def l54 : CPLine V := clauseCP (col 0 2 2)
def p54 := l54 :: p53
theorem d54 : IsCPDerivation F p54 :=
  .ax (col 0 2 2) d53 (Or.inr ⟨0, 2, 2, by decide, rfl⟩)

def l55 : CPLine V := clauseCP (col 0 3 2)
def p55 := l55 :: p54
theorem d55 : IsCPDerivation F p55 :=
  .ax (col 0 3 2) d54 (Or.inr ⟨0, 3, 2, by decide, rfl⟩)

def l56 : CPLine V := clauseCP (col 0 4 2)
def p56 := l56 :: p55
theorem d56 : IsCPDerivation F p56 :=
  .ax (col 0 4 2) d55 (Or.inr ⟨0, 4, 2, by decide, rfl⟩)

def l57 : CPLine V := clauseCP (col 1 2 2)
def p57 := l57 :: p56
theorem d57 : IsCPDerivation F p57 :=
  .ax (col 1 2 2) d56 (Or.inr ⟨1, 2, 2, by decide, rfl⟩)

def l58 : CPLine V := clauseCP (col 1 3 2)
def p58 := l58 :: p57
theorem d58 : IsCPDerivation F p58 :=
  .ax (col 1 3 2) d57 (Or.inr ⟨1, 3, 2, by decide, rfl⟩)

def l59 : CPLine V := clauseCP (col 1 4 2)
def p59 := l59 :: p58
theorem d59 : IsCPDerivation F p59 :=
  .ax (col 1 4 2) d58 (Or.inr ⟨1, 4, 2, by decide, rfl⟩)

def l60 : CPLine V := clauseCP (col 2 3 2)
def p60 := l60 :: p59
theorem d60 : IsCPDerivation F p60 :=
  .ax (col 2 3 2) d59 (Or.inr ⟨2, 3, 2, by decide, rfl⟩)

def l61 : CPLine V := clauseCP (col 2 4 2)
def p61 := l61 :: p60
theorem d61 : IsCPDerivation F p61 :=
  .ax (col 2 4 2) d60 (Or.inr ⟨2, 4, 2, by decide, rfl⟩)

def l62 : CPLine V := clauseCP (col 3 4 2)
def p62 := l62 :: p61
theorem d62 : IsCPDerivation F p62 :=
  .ax (col 3 4 2) d61 (Or.inr ⟨3, 4, 2, by decide, rfl⟩)

def l63 : CPLine V := (l53.1 + l54.1, l53.2 + l54.2)
def p63 := l63 :: p62
theorem d63 : IsCPDerivation F p63 :=
  .add (e := l53) (e' := l54) d62 (atLine p62 9 (by decide)) (atLine p62 8 (by decide))

def l64 : CPLine V := (l63.1 + l57.1, l63.2 + l57.2)
def p64 := l64 :: p63
theorem d64 : IsCPDerivation F p64 :=
  .add (e := l63) (e' := l57) d63 (atLine p63 0 (by decide)) (atLine p63 6 (by decide))

def l65 : CPLine V := (fun v => l64.1 v / 2, -((-l64.2) / 2))
def p65 := l65 :: p64
theorem d65 : IsCPDerivation F p65 :=
  .div (e := l64) 2 d64 (atLine p64 0 (by decide)) (by decide) (by decide +kernel)

def l66 : CPLine V := ((2 : ℤ) • l65.1, (2 : ℤ) * l65.2)
def p66 := l66 :: p65
theorem d66 : IsCPDerivation F p66 :=
  .mul (e := l65) 2 d65 (atLine p65 0 (by decide))

def l67 : CPLine V := (l66.1 + l55.1, l66.2 + l55.2)
def p67 := l67 :: p66
theorem d67 : IsCPDerivation F p67 :=
  .add (e := l66) (e' := l55) d66 (atLine p66 0 (by decide)) (atLine p66 11 (by decide))

def l68 : CPLine V := (l67.1 + l58.1, l67.2 + l58.2)
def p68 := l68 :: p67
theorem d68 : IsCPDerivation F p68 :=
  .add (e := l67) (e' := l58) d67 (atLine p67 0 (by decide)) (atLine p67 9 (by decide))

def l69 : CPLine V := (l68.1 + l60.1, l68.2 + l60.2)
def p69 := l69 :: p68
theorem d69 : IsCPDerivation F p69 :=
  .add (e := l68) (e' := l60) d68 (atLine p68 0 (by decide)) (atLine p68 8 (by decide))

def l70 : CPLine V := (fun v => l69.1 v / 3, -((-l69.2) / 3))
def p70 := l70 :: p69
theorem d70 : IsCPDerivation F p70 :=
  .div (e := l69) 3 d69 (atLine p69 0 (by decide)) (by decide) (by decide +kernel)

def l71 : CPLine V := ((3 : ℤ) • l70.1, (3 : ℤ) * l70.2)
def p71 := l71 :: p70
theorem d71 : IsCPDerivation F p71 :=
  .mul (e := l70) 3 d70 (atLine p70 0 (by decide))

def l72 : CPLine V := (l71.1 + l56.1, l71.2 + l56.2)
def p72 := l72 :: p71
theorem d72 : IsCPDerivation F p72 :=
  .add (e := l71) (e' := l56) d71 (atLine p71 0 (by decide)) (atLine p71 15 (by decide))

def l73 : CPLine V := (l72.1 + l59.1, l72.2 + l59.2)
def p73 := l73 :: p72
theorem d73 : IsCPDerivation F p73 :=
  .add (e := l72) (e' := l59) d72 (atLine p72 0 (by decide)) (atLine p72 13 (by decide))

def l74 : CPLine V := (l73.1 + l61.1, l73.2 + l61.2)
def p74 := l74 :: p73
theorem d74 : IsCPDerivation F p74 :=
  .add (e := l73) (e' := l61) d73 (atLine p73 0 (by decide)) (atLine p73 12 (by decide))

def l75 : CPLine V := (l74.1 + l62.1, l74.2 + l62.2)
def p75 := l75 :: p74
theorem d75 : IsCPDerivation F p75 :=
  .add (e := l74) (e' := l62) d74 (atLine p74 0 (by decide)) (atLine p74 12 (by decide))

def l76 : CPLine V := (fun v => l75.1 v / 4, -((-l75.2) / 4))
def p76 := l76 :: p75
theorem d76 : IsCPDerivation F p76 :=
  .div (e := l75) 4 d75 (atLine p75 0 (by decide)) (by decide) (by decide +kernel)

def l77 : CPLine V := clauseCP (col 0 1 3)
def p77 := l77 :: p76
theorem d77 : IsCPDerivation F p77 :=
  .ax (col 0 1 3) d76 (Or.inr ⟨0, 1, 3, by decide, rfl⟩)

def l78 : CPLine V := clauseCP (col 0 2 3)
def p78 := l78 :: p77
theorem d78 : IsCPDerivation F p78 :=
  .ax (col 0 2 3) d77 (Or.inr ⟨0, 2, 3, by decide, rfl⟩)

def l79 : CPLine V := clauseCP (col 0 3 3)
def p79 := l79 :: p78
theorem d79 : IsCPDerivation F p79 :=
  .ax (col 0 3 3) d78 (Or.inr ⟨0, 3, 3, by decide, rfl⟩)

def l80 : CPLine V := clauseCP (col 0 4 3)
def p80 := l80 :: p79
theorem d80 : IsCPDerivation F p80 :=
  .ax (col 0 4 3) d79 (Or.inr ⟨0, 4, 3, by decide, rfl⟩)

def l81 : CPLine V := clauseCP (col 1 2 3)
def p81 := l81 :: p80
theorem d81 : IsCPDerivation F p81 :=
  .ax (col 1 2 3) d80 (Or.inr ⟨1, 2, 3, by decide, rfl⟩)

def l82 : CPLine V := clauseCP (col 1 3 3)
def p82 := l82 :: p81
theorem d82 : IsCPDerivation F p82 :=
  .ax (col 1 3 3) d81 (Or.inr ⟨1, 3, 3, by decide, rfl⟩)

def l83 : CPLine V := clauseCP (col 1 4 3)
def p83 := l83 :: p82
theorem d83 : IsCPDerivation F p83 :=
  .ax (col 1 4 3) d82 (Or.inr ⟨1, 4, 3, by decide, rfl⟩)

def l84 : CPLine V := clauseCP (col 2 3 3)
def p84 := l84 :: p83
theorem d84 : IsCPDerivation F p84 :=
  .ax (col 2 3 3) d83 (Or.inr ⟨2, 3, 3, by decide, rfl⟩)

def l85 : CPLine V := clauseCP (col 2 4 3)
def p85 := l85 :: p84
theorem d85 : IsCPDerivation F p85 :=
  .ax (col 2 4 3) d84 (Or.inr ⟨2, 4, 3, by decide, rfl⟩)

def l86 : CPLine V := clauseCP (col 3 4 3)
def p86 := l86 :: p85
theorem d86 : IsCPDerivation F p86 :=
  .ax (col 3 4 3) d85 (Or.inr ⟨3, 4, 3, by decide, rfl⟩)

def l87 : CPLine V := (l77.1 + l78.1, l77.2 + l78.2)
def p87 := l87 :: p86
theorem d87 : IsCPDerivation F p87 :=
  .add (e := l77) (e' := l78) d86 (atLine p86 9 (by decide)) (atLine p86 8 (by decide))

def l88 : CPLine V := (l87.1 + l81.1, l87.2 + l81.2)
def p88 := l88 :: p87
theorem d88 : IsCPDerivation F p88 :=
  .add (e := l87) (e' := l81) d87 (atLine p87 0 (by decide)) (atLine p87 6 (by decide))

def l89 : CPLine V := (fun v => l88.1 v / 2, -((-l88.2) / 2))
def p89 := l89 :: p88
theorem d89 : IsCPDerivation F p89 :=
  .div (e := l88) 2 d88 (atLine p88 0 (by decide)) (by decide) (by decide +kernel)

def l90 : CPLine V := ((2 : ℤ) • l89.1, (2 : ℤ) * l89.2)
def p90 := l90 :: p89
theorem d90 : IsCPDerivation F p90 :=
  .mul (e := l89) 2 d89 (atLine p89 0 (by decide))

def l91 : CPLine V := (l90.1 + l79.1, l90.2 + l79.2)
def p91 := l91 :: p90
theorem d91 : IsCPDerivation F p91 :=
  .add (e := l90) (e' := l79) d90 (atLine p90 0 (by decide)) (atLine p90 11 (by decide))

def l92 : CPLine V := (l91.1 + l82.1, l91.2 + l82.2)
def p92 := l92 :: p91
theorem d92 : IsCPDerivation F p92 :=
  .add (e := l91) (e' := l82) d91 (atLine p91 0 (by decide)) (atLine p91 9 (by decide))

def l93 : CPLine V := (l92.1 + l84.1, l92.2 + l84.2)
def p93 := l93 :: p92
theorem d93 : IsCPDerivation F p93 :=
  .add (e := l92) (e' := l84) d92 (atLine p92 0 (by decide)) (atLine p92 8 (by decide))

def l94 : CPLine V := (fun v => l93.1 v / 3, -((-l93.2) / 3))
def p94 := l94 :: p93
theorem d94 : IsCPDerivation F p94 :=
  .div (e := l93) 3 d93 (atLine p93 0 (by decide)) (by decide) (by decide +kernel)

def l95 : CPLine V := ((3 : ℤ) • l94.1, (3 : ℤ) * l94.2)
def p95 := l95 :: p94
theorem d95 : IsCPDerivation F p95 :=
  .mul (e := l94) 3 d94 (atLine p94 0 (by decide))

def l96 : CPLine V := (l95.1 + l80.1, l95.2 + l80.2)
def p96 := l96 :: p95
theorem d96 : IsCPDerivation F p96 :=
  .add (e := l95) (e' := l80) d95 (atLine p95 0 (by decide)) (atLine p95 15 (by decide))

def l97 : CPLine V := (l96.1 + l83.1, l96.2 + l83.2)
def p97 := l97 :: p96
theorem d97 : IsCPDerivation F p97 :=
  .add (e := l96) (e' := l83) d96 (atLine p96 0 (by decide)) (atLine p96 13 (by decide))

def l98 : CPLine V := (l97.1 + l85.1, l97.2 + l85.2)
def p98 := l98 :: p97
theorem d98 : IsCPDerivation F p98 :=
  .add (e := l97) (e' := l85) d97 (atLine p97 0 (by decide)) (atLine p97 12 (by decide))

def l99 : CPLine V := (l98.1 + l86.1, l98.2 + l86.2)
def p99 := l99 :: p98
theorem d99 : IsCPDerivation F p99 :=
  .add (e := l98) (e' := l86) d98 (atLine p98 0 (by decide)) (atLine p98 12 (by decide))

def l100 : CPLine V := (fun v => l99.1 v / 4, -((-l99.2) / 4))
def p100 := l100 :: p99
theorem d100 : IsCPDerivation F p100 :=
  .div (e := l99) 4 d99 (atLine p99 0 (by decide)) (by decide) (by decide +kernel)

def l101 : CPLine V := (l0.1 + l1.1, l0.2 + l1.2)
def p101 := l101 :: p100
theorem d101 : IsCPDerivation F p101 :=
  .add (e := l0) (e' := l1) d100 (atLine p100 100 (by decide)) (atLine p100 99 (by decide))

def l102 : CPLine V := (l101.1 + l2.1, l101.2 + l2.2)
def p102 := l102 :: p101
theorem d102 : IsCPDerivation F p102 :=
  .add (e := l101) (e' := l2) d101 (atLine p101 0 (by decide)) (atLine p101 99 (by decide))

def l103 : CPLine V := (l102.1 + l3.1, l102.2 + l3.2)
def p103 := l103 :: p102
theorem d103 : IsCPDerivation F p103 :=
  .add (e := l102) (e' := l3) d102 (atLine p102 0 (by decide)) (atLine p102 99 (by decide))

def l104 : CPLine V := (l103.1 + l4.1, l103.2 + l4.2)
def p104 := l104 :: p103
theorem d104 : IsCPDerivation F p104 :=
  .add (e := l103) (e' := l4) d103 (atLine p103 0 (by decide)) (atLine p103 99 (by decide))

def l105 : CPLine V := (l104.1 + l28.1, l104.2 + l28.2)
def p105 := l105 :: p104
theorem d105 : IsCPDerivation F p105 :=
  .add (e := l104) (e' := l28) d104 (atLine p104 0 (by decide)) (atLine p104 76 (by decide))

def l106 : CPLine V := (l105.1 + l52.1, l105.2 + l52.2)
def p106 := l106 :: p105
theorem d106 : IsCPDerivation F p106 :=
  .add (e := l105) (e' := l52) d105 (atLine p105 0 (by decide)) (atLine p105 53 (by decide))

def l107 : CPLine V := (l106.1 + l76.1, l106.2 + l76.2)
def p107 := l107 :: p106
theorem d107 : IsCPDerivation F p107 :=
  .add (e := l106) (e' := l76) d106 (atLine p106 0 (by decide)) (atLine p106 30 (by decide))

def l108 : CPLine V := (l107.1 + l100.1, l107.2 + l100.2)
def p108 := l108 :: p107
theorem d108 : IsCPDerivation F p108 :=
  .add (e := l107) (e' := l100) d107 (atLine p107 0 (by decide)) (atLine p107 7 (by decide))

theorem contradiction : l108 = ((0 : V → ℤ), 1) := by
  apply Prod.ext
  · apply funext
    exact of_decide_eq_true (by decide +kernel : decide (∀ v : V, l108.1 v = 0) = true)
  · decide +kernel

theorem done : ∃ π : List (PEqualNP.Search.CPLine (Fin (4 + 1) × Fin 4)), PEqualNP.Search.IsCPRefutation (PEqualNP.ProofComplexity.PHP (4 + 1) 4) π ∧ π.length ≤ 109 := by
  refine ⟨p108, ⟨d108, ?_⟩, by decide +kernel⟩
  rw [← contradiction]
  exact List.Mem.head _

end PEqualNP.Outside.L_pcx_722

theorem PEqualNP.Outside.L_pcx_722 :
    (∃ π : List (PEqualNP.Search.CPLine (Fin (4 + 1) × Fin 4)), PEqualNP.Search.IsCPRefutation (PEqualNP.ProofComplexity.PHP (4 + 1) 4) π ∧ π.length ≤ 109) := PEqualNP.Outside.L_pcx_722.done

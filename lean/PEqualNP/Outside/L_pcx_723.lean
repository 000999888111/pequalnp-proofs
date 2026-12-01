import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_723
open PEqualNP.ProofComplexity PEqualNP.Search

abbrev V := Fin 6 × Fin 5
abbrev F := PHP 6 5
def row (p : Fin 6) : Clause V := Finset.univ.image (fun h => ((p,h),true))
def col (p q : Fin 6) (h : Fin 5) : Clause V := {((p,h),false),((q,h),false)}
set_option maxRecDepth 8192 in
theorem atLine (l : List (CPLine V)) (k : Nat) (b : k < l.length) : l[k] ∈ l :=
  List.getElem_mem b
def pStart : List (CPLine V) := []
set_option maxRecDepth 8192 in
theorem dStart : IsCPDerivation F pStart := .nil

def l0 : CPLine V := clauseCP (row 0)
def p0 := l0 :: pStart
set_option maxRecDepth 8192 in
theorem d0 : IsCPDerivation F p0 :=
  .ax (row 0) dStart (Or.inl ⟨0, rfl⟩)

def l1 : CPLine V := clauseCP (row 1)
def p1 := l1 :: p0
set_option maxRecDepth 8192 in
theorem d1 : IsCPDerivation F p1 :=
  .ax (row 1) d0 (Or.inl ⟨1, rfl⟩)

def l2 : CPLine V := clauseCP (row 2)
def p2 := l2 :: p1
set_option maxRecDepth 8192 in
theorem d2 : IsCPDerivation F p2 :=
  .ax (row 2) d1 (Or.inl ⟨2, rfl⟩)

def l3 : CPLine V := clauseCP (row 3)
def p3 := l3 :: p2
set_option maxRecDepth 8192 in
theorem d3 : IsCPDerivation F p3 :=
  .ax (row 3) d2 (Or.inl ⟨3, rfl⟩)

def l4 : CPLine V := clauseCP (row 4)
def p4 := l4 :: p3
set_option maxRecDepth 8192 in
theorem d4 : IsCPDerivation F p4 :=
  .ax (row 4) d3 (Or.inl ⟨4, rfl⟩)

def l5 : CPLine V := clauseCP (row 5)
def p5 := l5 :: p4
set_option maxRecDepth 8192 in
theorem d5 : IsCPDerivation F p5 :=
  .ax (row 5) d4 (Or.inl ⟨5, rfl⟩)

def l6 : CPLine V := clauseCP (col 0 1 0)
def p6 := l6 :: p5
set_option maxRecDepth 8192 in
theorem d6 : IsCPDerivation F p6 :=
  .ax (col 0 1 0) d5 (Or.inr ⟨0, 1, 0, by decide, rfl⟩)

def l7 : CPLine V := clauseCP (col 0 2 0)
def p7 := l7 :: p6
set_option maxRecDepth 8192 in
theorem d7 : IsCPDerivation F p7 :=
  .ax (col 0 2 0) d6 (Or.inr ⟨0, 2, 0, by decide, rfl⟩)

def l8 : CPLine V := clauseCP (col 0 3 0)
def p8 := l8 :: p7
set_option maxRecDepth 8192 in
theorem d8 : IsCPDerivation F p8 :=
  .ax (col 0 3 0) d7 (Or.inr ⟨0, 3, 0, by decide, rfl⟩)

def l9 : CPLine V := clauseCP (col 0 4 0)
def p9 := l9 :: p8
set_option maxRecDepth 8192 in
theorem d9 : IsCPDerivation F p9 :=
  .ax (col 0 4 0) d8 (Or.inr ⟨0, 4, 0, by decide, rfl⟩)

def l10 : CPLine V := clauseCP (col 0 5 0)
def p10 := l10 :: p9
set_option maxRecDepth 8192 in
theorem d10 : IsCPDerivation F p10 :=
  .ax (col 0 5 0) d9 (Or.inr ⟨0, 5, 0, by decide, rfl⟩)

def l11 : CPLine V := clauseCP (col 1 2 0)
def p11 := l11 :: p10
set_option maxRecDepth 8192 in
theorem d11 : IsCPDerivation F p11 :=
  .ax (col 1 2 0) d10 (Or.inr ⟨1, 2, 0, by decide, rfl⟩)

def l12 : CPLine V := clauseCP (col 1 3 0)
def p12 := l12 :: p11
set_option maxRecDepth 8192 in
theorem d12 : IsCPDerivation F p12 :=
  .ax (col 1 3 0) d11 (Or.inr ⟨1, 3, 0, by decide, rfl⟩)

def l13 : CPLine V := clauseCP (col 1 4 0)
def p13 := l13 :: p12
set_option maxRecDepth 8192 in
theorem d13 : IsCPDerivation F p13 :=
  .ax (col 1 4 0) d12 (Or.inr ⟨1, 4, 0, by decide, rfl⟩)

def l14 : CPLine V := clauseCP (col 1 5 0)
def p14 := l14 :: p13
set_option maxRecDepth 8192 in
theorem d14 : IsCPDerivation F p14 :=
  .ax (col 1 5 0) d13 (Or.inr ⟨1, 5, 0, by decide, rfl⟩)

def l15 : CPLine V := clauseCP (col 2 3 0)
def p15 := l15 :: p14
set_option maxRecDepth 8192 in
theorem d15 : IsCPDerivation F p15 :=
  .ax (col 2 3 0) d14 (Or.inr ⟨2, 3, 0, by decide, rfl⟩)

def l16 : CPLine V := clauseCP (col 2 4 0)
def p16 := l16 :: p15
set_option maxRecDepth 8192 in
theorem d16 : IsCPDerivation F p16 :=
  .ax (col 2 4 0) d15 (Or.inr ⟨2, 4, 0, by decide, rfl⟩)

def l17 : CPLine V := clauseCP (col 2 5 0)
def p17 := l17 :: p16
set_option maxRecDepth 8192 in
theorem d17 : IsCPDerivation F p17 :=
  .ax (col 2 5 0) d16 (Or.inr ⟨2, 5, 0, by decide, rfl⟩)

def l18 : CPLine V := clauseCP (col 3 4 0)
def p18 := l18 :: p17
set_option maxRecDepth 8192 in
theorem d18 : IsCPDerivation F p18 :=
  .ax (col 3 4 0) d17 (Or.inr ⟨3, 4, 0, by decide, rfl⟩)

def l19 : CPLine V := clauseCP (col 3 5 0)
def p19 := l19 :: p18
set_option maxRecDepth 8192 in
theorem d19 : IsCPDerivation F p19 :=
  .ax (col 3 5 0) d18 (Or.inr ⟨3, 5, 0, by decide, rfl⟩)

def l20 : CPLine V := clauseCP (col 4 5 0)
def p20 := l20 :: p19
set_option maxRecDepth 8192 in
theorem d20 : IsCPDerivation F p20 :=
  .ax (col 4 5 0) d19 (Or.inr ⟨4, 5, 0, by decide, rfl⟩)

def l21 : CPLine V := (l6.1 + l7.1, l6.2 + l7.2)
def p21 := l21 :: p20
set_option maxRecDepth 8192 in
theorem d21 : IsCPDerivation F p21 :=
  .add (e := l6) (e' := l7) d20 (atLine p20 14 (by decide)) (atLine p20 13 (by decide))

def l22 : CPLine V := (l21.1 + l11.1, l21.2 + l11.2)
def p22 := l22 :: p21
set_option maxRecDepth 8192 in
theorem d22 : IsCPDerivation F p22 :=
  .add (e := l21) (e' := l11) d21 (atLine p21 0 (by decide)) (atLine p21 10 (by decide))

def l23 : CPLine V := (fun v => l22.1 v / 2, -((-l22.2) / 2))
def p23 := l23 :: p22
set_option maxRecDepth 8192 in
theorem d23 : IsCPDerivation F p23 :=
  .div (e := l22) 2 d22 (atLine p22 0 (by decide)) (by decide) (by decide +kernel)

def l24 : CPLine V := ((2 : ℤ) • l23.1, (2 : ℤ) * l23.2)
def p24 := l24 :: p23
set_option maxRecDepth 8192 in
theorem d24 : IsCPDerivation F p24 :=
  .mul (e := l23) 2 d23 (atLine p23 0 (by decide))

def l25 : CPLine V := (l24.1 + l8.1, l24.2 + l8.2)
def p25 := l25 :: p24
set_option maxRecDepth 8192 in
theorem d25 : IsCPDerivation F p25 :=
  .add (e := l24) (e' := l8) d24 (atLine p24 0 (by decide)) (atLine p24 16 (by decide))

def l26 : CPLine V := (l25.1 + l12.1, l25.2 + l12.2)
def p26 := l26 :: p25
set_option maxRecDepth 8192 in
theorem d26 : IsCPDerivation F p26 :=
  .add (e := l25) (e' := l12) d25 (atLine p25 0 (by decide)) (atLine p25 13 (by decide))

def l27 : CPLine V := (l26.1 + l15.1, l26.2 + l15.2)
def p27 := l27 :: p26
set_option maxRecDepth 8192 in
theorem d27 : IsCPDerivation F p27 :=
  .add (e := l26) (e' := l15) d26 (atLine p26 0 (by decide)) (atLine p26 11 (by decide))

def l28 : CPLine V := (fun v => l27.1 v / 3, -((-l27.2) / 3))
def p28 := l28 :: p27
set_option maxRecDepth 8192 in
theorem d28 : IsCPDerivation F p28 :=
  .div (e := l27) 3 d27 (atLine p27 0 (by decide)) (by decide) (by decide +kernel)

def l29 : CPLine V := ((3 : ℤ) • l28.1, (3 : ℤ) * l28.2)
def p29 := l29 :: p28
set_option maxRecDepth 8192 in
theorem d29 : IsCPDerivation F p29 :=
  .mul (e := l28) 3 d28 (atLine p28 0 (by decide))

def l30 : CPLine V := (l29.1 + l9.1, l29.2 + l9.2)
def p30 := l30 :: p29
set_option maxRecDepth 8192 in
theorem d30 : IsCPDerivation F p30 :=
  .add (e := l29) (e' := l9) d29 (atLine p29 0 (by decide)) (atLine p29 20 (by decide))

def l31 : CPLine V := (l30.1 + l13.1, l30.2 + l13.2)
def p31 := l31 :: p30
set_option maxRecDepth 8192 in
theorem d31 : IsCPDerivation F p31 :=
  .add (e := l30) (e' := l13) d30 (atLine p30 0 (by decide)) (atLine p30 17 (by decide))

def l32 : CPLine V := (l31.1 + l16.1, l31.2 + l16.2)
def p32 := l32 :: p31
set_option maxRecDepth 8192 in
theorem d32 : IsCPDerivation F p32 :=
  .add (e := l31) (e' := l16) d31 (atLine p31 0 (by decide)) (atLine p31 15 (by decide))

def l33 : CPLine V := (l32.1 + l18.1, l32.2 + l18.2)
def p33 := l33 :: p32
set_option maxRecDepth 8192 in
theorem d33 : IsCPDerivation F p33 :=
  .add (e := l32) (e' := l18) d32 (atLine p32 0 (by decide)) (atLine p32 14 (by decide))

def l34 : CPLine V := (fun v => l33.1 v / 4, -((-l33.2) / 4))
def p34 := l34 :: p33
set_option maxRecDepth 8192 in
theorem d34 : IsCPDerivation F p34 :=
  .div (e := l33) 4 d33 (atLine p33 0 (by decide)) (by decide) (by decide +kernel)

def l35 : CPLine V := ((4 : ℤ) • l34.1, (4 : ℤ) * l34.2)
def p35 := l35 :: p34
set_option maxRecDepth 8192 in
theorem d35 : IsCPDerivation F p35 :=
  .mul (e := l34) 4 d34 (atLine p34 0 (by decide))

def l36 : CPLine V := (l35.1 + l10.1, l35.2 + l10.2)
def p36 := l36 :: p35
set_option maxRecDepth 8192 in
theorem d36 : IsCPDerivation F p36 :=
  .add (e := l35) (e' := l10) d35 (atLine p35 0 (by decide)) (atLine p35 25 (by decide))

def l37 : CPLine V := (l36.1 + l14.1, l36.2 + l14.2)
def p37 := l37 :: p36
set_option maxRecDepth 8192 in
theorem d37 : IsCPDerivation F p37 :=
  .add (e := l36) (e' := l14) d36 (atLine p36 0 (by decide)) (atLine p36 22 (by decide))

def l38 : CPLine V := (l37.1 + l17.1, l37.2 + l17.2)
def p38 := l38 :: p37
set_option maxRecDepth 8192 in
theorem d38 : IsCPDerivation F p38 :=
  .add (e := l37) (e' := l17) d37 (atLine p37 0 (by decide)) (atLine p37 20 (by decide))

def l39 : CPLine V := (l38.1 + l19.1, l38.2 + l19.2)
def p39 := l39 :: p38
set_option maxRecDepth 8192 in
theorem d39 : IsCPDerivation F p39 :=
  .add (e := l38) (e' := l19) d38 (atLine p38 0 (by decide)) (atLine p38 19 (by decide))

def l40 : CPLine V := (l39.1 + l20.1, l39.2 + l20.2)
def p40 := l40 :: p39
set_option maxRecDepth 8192 in
theorem d40 : IsCPDerivation F p40 :=
  .add (e := l39) (e' := l20) d39 (atLine p39 0 (by decide)) (atLine p39 19 (by decide))

def l41 : CPLine V := (fun v => l40.1 v / 5, -((-l40.2) / 5))
def p41 := l41 :: p40
set_option maxRecDepth 8192 in
theorem d41 : IsCPDerivation F p41 :=
  .div (e := l40) 5 d40 (atLine p40 0 (by decide)) (by decide) (by decide +kernel)

def l42 : CPLine V := clauseCP (col 0 1 1)
def p42 := l42 :: p41
set_option maxRecDepth 8192 in
theorem d42 : IsCPDerivation F p42 :=
  .ax (col 0 1 1) d41 (Or.inr ⟨0, 1, 1, by decide, rfl⟩)

def l43 : CPLine V := clauseCP (col 0 2 1)
def p43 := l43 :: p42
set_option maxRecDepth 8192 in
theorem d43 : IsCPDerivation F p43 :=
  .ax (col 0 2 1) d42 (Or.inr ⟨0, 2, 1, by decide, rfl⟩)

def l44 : CPLine V := clauseCP (col 0 3 1)
def p44 := l44 :: p43
set_option maxRecDepth 8192 in
theorem d44 : IsCPDerivation F p44 :=
  .ax (col 0 3 1) d43 (Or.inr ⟨0, 3, 1, by decide, rfl⟩)

def l45 : CPLine V := clauseCP (col 0 4 1)
def p45 := l45 :: p44
set_option maxRecDepth 8192 in
theorem d45 : IsCPDerivation F p45 :=
  .ax (col 0 4 1) d44 (Or.inr ⟨0, 4, 1, by decide, rfl⟩)

def l46 : CPLine V := clauseCP (col 0 5 1)
def p46 := l46 :: p45
set_option maxRecDepth 8192 in
theorem d46 : IsCPDerivation F p46 :=
  .ax (col 0 5 1) d45 (Or.inr ⟨0, 5, 1, by decide, rfl⟩)

def l47 : CPLine V := clauseCP (col 1 2 1)
def p47 := l47 :: p46
set_option maxRecDepth 8192 in
theorem d47 : IsCPDerivation F p47 :=
  .ax (col 1 2 1) d46 (Or.inr ⟨1, 2, 1, by decide, rfl⟩)

def l48 : CPLine V := clauseCP (col 1 3 1)
def p48 := l48 :: p47
set_option maxRecDepth 8192 in
theorem d48 : IsCPDerivation F p48 :=
  .ax (col 1 3 1) d47 (Or.inr ⟨1, 3, 1, by decide, rfl⟩)

def l49 : CPLine V := clauseCP (col 1 4 1)
def p49 := l49 :: p48
set_option maxRecDepth 8192 in
theorem d49 : IsCPDerivation F p49 :=
  .ax (col 1 4 1) d48 (Or.inr ⟨1, 4, 1, by decide, rfl⟩)

def l50 : CPLine V := clauseCP (col 1 5 1)
def p50 := l50 :: p49
set_option maxRecDepth 8192 in
theorem d50 : IsCPDerivation F p50 :=
  .ax (col 1 5 1) d49 (Or.inr ⟨1, 5, 1, by decide, rfl⟩)

def l51 : CPLine V := clauseCP (col 2 3 1)
def p51 := l51 :: p50
set_option maxRecDepth 8192 in
theorem d51 : IsCPDerivation F p51 :=
  .ax (col 2 3 1) d50 (Or.inr ⟨2, 3, 1, by decide, rfl⟩)

def l52 : CPLine V := clauseCP (col 2 4 1)
def p52 := l52 :: p51
set_option maxRecDepth 8192 in
theorem d52 : IsCPDerivation F p52 :=
  .ax (col 2 4 1) d51 (Or.inr ⟨2, 4, 1, by decide, rfl⟩)

def l53 : CPLine V := clauseCP (col 2 5 1)
def p53 := l53 :: p52
set_option maxRecDepth 8192 in
theorem d53 : IsCPDerivation F p53 :=
  .ax (col 2 5 1) d52 (Or.inr ⟨2, 5, 1, by decide, rfl⟩)

def l54 : CPLine V := clauseCP (col 3 4 1)
def p54 := l54 :: p53
set_option maxRecDepth 8192 in
theorem d54 : IsCPDerivation F p54 :=
  .ax (col 3 4 1) d53 (Or.inr ⟨3, 4, 1, by decide, rfl⟩)

def l55 : CPLine V := clauseCP (col 3 5 1)
def p55 := l55 :: p54
set_option maxRecDepth 8192 in
theorem d55 : IsCPDerivation F p55 :=
  .ax (col 3 5 1) d54 (Or.inr ⟨3, 5, 1, by decide, rfl⟩)

def l56 : CPLine V := clauseCP (col 4 5 1)
def p56 := l56 :: p55
set_option maxRecDepth 8192 in
theorem d56 : IsCPDerivation F p56 :=
  .ax (col 4 5 1) d55 (Or.inr ⟨4, 5, 1, by decide, rfl⟩)

def l57 : CPLine V := (l42.1 + l43.1, l42.2 + l43.2)
def p57 := l57 :: p56
set_option maxRecDepth 8192 in
theorem d57 : IsCPDerivation F p57 :=
  .add (e := l42) (e' := l43) d56 (atLine p56 14 (by decide)) (atLine p56 13 (by decide))

def l58 : CPLine V := (l57.1 + l47.1, l57.2 + l47.2)
def p58 := l58 :: p57
set_option maxRecDepth 8192 in
theorem d58 : IsCPDerivation F p58 :=
  .add (e := l57) (e' := l47) d57 (atLine p57 0 (by decide)) (atLine p57 10 (by decide))

def l59 : CPLine V := (fun v => l58.1 v / 2, -((-l58.2) / 2))
def p59 := l59 :: p58
set_option maxRecDepth 8192 in
theorem d59 : IsCPDerivation F p59 :=
  .div (e := l58) 2 d58 (atLine p58 0 (by decide)) (by decide) (by decide +kernel)

def l60 : CPLine V := ((2 : ℤ) • l59.1, (2 : ℤ) * l59.2)
def p60 := l60 :: p59
set_option maxRecDepth 8192 in
theorem d60 : IsCPDerivation F p60 :=
  .mul (e := l59) 2 d59 (atLine p59 0 (by decide))

def l61 : CPLine V := (l60.1 + l44.1, l60.2 + l44.2)
def p61 := l61 :: p60
set_option maxRecDepth 8192 in
theorem d61 : IsCPDerivation F p61 :=
  .add (e := l60) (e' := l44) d60 (atLine p60 0 (by decide)) (atLine p60 16 (by decide))

def l62 : CPLine V := (l61.1 + l48.1, l61.2 + l48.2)
def p62 := l62 :: p61
set_option maxRecDepth 8192 in
theorem d62 : IsCPDerivation F p62 :=
  .add (e := l61) (e' := l48) d61 (atLine p61 0 (by decide)) (atLine p61 13 (by decide))

def l63 : CPLine V := (l62.1 + l51.1, l62.2 + l51.2)
def p63 := l63 :: p62
set_option maxRecDepth 8192 in
theorem d63 : IsCPDerivation F p63 :=
  .add (e := l62) (e' := l51) d62 (atLine p62 0 (by decide)) (atLine p62 11 (by decide))

def l64 : CPLine V := (fun v => l63.1 v / 3, -((-l63.2) / 3))
def p64 := l64 :: p63
set_option maxRecDepth 8192 in
theorem d64 : IsCPDerivation F p64 :=
  .div (e := l63) 3 d63 (atLine p63 0 (by decide)) (by decide) (by decide +kernel)

def l65 : CPLine V := ((3 : ℤ) • l64.1, (3 : ℤ) * l64.2)
def p65 := l65 :: p64
set_option maxRecDepth 8192 in
theorem d65 : IsCPDerivation F p65 :=
  .mul (e := l64) 3 d64 (atLine p64 0 (by decide))

def l66 : CPLine V := (l65.1 + l45.1, l65.2 + l45.2)
def p66 := l66 :: p65
set_option maxRecDepth 8192 in
theorem d66 : IsCPDerivation F p66 :=
  .add (e := l65) (e' := l45) d65 (atLine p65 0 (by decide)) (atLine p65 20 (by decide))

def l67 : CPLine V := (l66.1 + l49.1, l66.2 + l49.2)
def p67 := l67 :: p66
set_option maxRecDepth 8192 in
theorem d67 : IsCPDerivation F p67 :=
  .add (e := l66) (e' := l49) d66 (atLine p66 0 (by decide)) (atLine p66 17 (by decide))

def l68 : CPLine V := (l67.1 + l52.1, l67.2 + l52.2)
def p68 := l68 :: p67
set_option maxRecDepth 8192 in
theorem d68 : IsCPDerivation F p68 :=
  .add (e := l67) (e' := l52) d67 (atLine p67 0 (by decide)) (atLine p67 15 (by decide))

def l69 : CPLine V := (l68.1 + l54.1, l68.2 + l54.2)
def p69 := l69 :: p68
set_option maxRecDepth 8192 in
theorem d69 : IsCPDerivation F p69 :=
  .add (e := l68) (e' := l54) d68 (atLine p68 0 (by decide)) (atLine p68 14 (by decide))

def l70 : CPLine V := (fun v => l69.1 v / 4, -((-l69.2) / 4))
def p70 := l70 :: p69
set_option maxRecDepth 8192 in
theorem d70 : IsCPDerivation F p70 :=
  .div (e := l69) 4 d69 (atLine p69 0 (by decide)) (by decide) (by decide +kernel)

def l71 : CPLine V := ((4 : ℤ) • l70.1, (4 : ℤ) * l70.2)
def p71 := l71 :: p70
set_option maxRecDepth 8192 in
theorem d71 : IsCPDerivation F p71 :=
  .mul (e := l70) 4 d70 (atLine p70 0 (by decide))

def l72 : CPLine V := (l71.1 + l46.1, l71.2 + l46.2)
def p72 := l72 :: p71
set_option maxRecDepth 8192 in
theorem d72 : IsCPDerivation F p72 :=
  .add (e := l71) (e' := l46) d71 (atLine p71 0 (by decide)) (atLine p71 25 (by decide))

def l73 : CPLine V := (l72.1 + l50.1, l72.2 + l50.2)
def p73 := l73 :: p72
set_option maxRecDepth 8192 in
theorem d73 : IsCPDerivation F p73 :=
  .add (e := l72) (e' := l50) d72 (atLine p72 0 (by decide)) (atLine p72 22 (by decide))

def l74 : CPLine V := (l73.1 + l53.1, l73.2 + l53.2)
def p74 := l74 :: p73
set_option maxRecDepth 8192 in
theorem d74 : IsCPDerivation F p74 :=
  .add (e := l73) (e' := l53) d73 (atLine p73 0 (by decide)) (atLine p73 20 (by decide))

def l75 : CPLine V := (l74.1 + l55.1, l74.2 + l55.2)
def p75 := l75 :: p74
set_option maxRecDepth 8192 in
theorem d75 : IsCPDerivation F p75 :=
  .add (e := l74) (e' := l55) d74 (atLine p74 0 (by decide)) (atLine p74 19 (by decide))

def l76 : CPLine V := (l75.1 + l56.1, l75.2 + l56.2)
def p76 := l76 :: p75
set_option maxRecDepth 8192 in
theorem d76 : IsCPDerivation F p76 :=
  .add (e := l75) (e' := l56) d75 (atLine p75 0 (by decide)) (atLine p75 19 (by decide))

def l77 : CPLine V := (fun v => l76.1 v / 5, -((-l76.2) / 5))
def p77 := l77 :: p76
set_option maxRecDepth 8192 in
theorem d77 : IsCPDerivation F p77 :=
  .div (e := l76) 5 d76 (atLine p76 0 (by decide)) (by decide) (by decide +kernel)

def l78 : CPLine V := clauseCP (col 0 1 2)
def p78 := l78 :: p77
set_option maxRecDepth 8192 in
theorem d78 : IsCPDerivation F p78 :=
  .ax (col 0 1 2) d77 (Or.inr ⟨0, 1, 2, by decide, rfl⟩)

def l79 : CPLine V := clauseCP (col 0 2 2)
def p79 := l79 :: p78
set_option maxRecDepth 8192 in
theorem d79 : IsCPDerivation F p79 :=
  .ax (col 0 2 2) d78 (Or.inr ⟨0, 2, 2, by decide, rfl⟩)

def l80 : CPLine V := clauseCP (col 0 3 2)
def p80 := l80 :: p79
set_option maxRecDepth 8192 in
theorem d80 : IsCPDerivation F p80 :=
  .ax (col 0 3 2) d79 (Or.inr ⟨0, 3, 2, by decide, rfl⟩)

def l81 : CPLine V := clauseCP (col 0 4 2)
def p81 := l81 :: p80
set_option maxRecDepth 8192 in
theorem d81 : IsCPDerivation F p81 :=
  .ax (col 0 4 2) d80 (Or.inr ⟨0, 4, 2, by decide, rfl⟩)

def l82 : CPLine V := clauseCP (col 0 5 2)
def p82 := l82 :: p81
set_option maxRecDepth 8192 in
theorem d82 : IsCPDerivation F p82 :=
  .ax (col 0 5 2) d81 (Or.inr ⟨0, 5, 2, by decide, rfl⟩)

def l83 : CPLine V := clauseCP (col 1 2 2)
def p83 := l83 :: p82
set_option maxRecDepth 8192 in
theorem d83 : IsCPDerivation F p83 :=
  .ax (col 1 2 2) d82 (Or.inr ⟨1, 2, 2, by decide, rfl⟩)

def l84 : CPLine V := clauseCP (col 1 3 2)
def p84 := l84 :: p83
set_option maxRecDepth 8192 in
theorem d84 : IsCPDerivation F p84 :=
  .ax (col 1 3 2) d83 (Or.inr ⟨1, 3, 2, by decide, rfl⟩)

def l85 : CPLine V := clauseCP (col 1 4 2)
def p85 := l85 :: p84
set_option maxRecDepth 8192 in
theorem d85 : IsCPDerivation F p85 :=
  .ax (col 1 4 2) d84 (Or.inr ⟨1, 4, 2, by decide, rfl⟩)

def l86 : CPLine V := clauseCP (col 1 5 2)
def p86 := l86 :: p85
set_option maxRecDepth 8192 in
theorem d86 : IsCPDerivation F p86 :=
  .ax (col 1 5 2) d85 (Or.inr ⟨1, 5, 2, by decide, rfl⟩)

def l87 : CPLine V := clauseCP (col 2 3 2)
def p87 := l87 :: p86
set_option maxRecDepth 8192 in
theorem d87 : IsCPDerivation F p87 :=
  .ax (col 2 3 2) d86 (Or.inr ⟨2, 3, 2, by decide, rfl⟩)

def l88 : CPLine V := clauseCP (col 2 4 2)
def p88 := l88 :: p87
set_option maxRecDepth 8192 in
theorem d88 : IsCPDerivation F p88 :=
  .ax (col 2 4 2) d87 (Or.inr ⟨2, 4, 2, by decide, rfl⟩)

def l89 : CPLine V := clauseCP (col 2 5 2)
def p89 := l89 :: p88
set_option maxRecDepth 8192 in
theorem d89 : IsCPDerivation F p89 :=
  .ax (col 2 5 2) d88 (Or.inr ⟨2, 5, 2, by decide, rfl⟩)

def l90 : CPLine V := clauseCP (col 3 4 2)
def p90 := l90 :: p89
set_option maxRecDepth 8192 in
theorem d90 : IsCPDerivation F p90 :=
  .ax (col 3 4 2) d89 (Or.inr ⟨3, 4, 2, by decide, rfl⟩)

def l91 : CPLine V := clauseCP (col 3 5 2)
def p91 := l91 :: p90
set_option maxRecDepth 8192 in
theorem d91 : IsCPDerivation F p91 :=
  .ax (col 3 5 2) d90 (Or.inr ⟨3, 5, 2, by decide, rfl⟩)

def l92 : CPLine V := clauseCP (col 4 5 2)
def p92 := l92 :: p91
set_option maxRecDepth 8192 in
theorem d92 : IsCPDerivation F p92 :=
  .ax (col 4 5 2) d91 (Or.inr ⟨4, 5, 2, by decide, rfl⟩)

def l93 : CPLine V := (l78.1 + l79.1, l78.2 + l79.2)
def p93 := l93 :: p92
set_option maxRecDepth 8192 in
theorem d93 : IsCPDerivation F p93 :=
  .add (e := l78) (e' := l79) d92 (atLine p92 14 (by decide)) (atLine p92 13 (by decide))

def l94 : CPLine V := (l93.1 + l83.1, l93.2 + l83.2)
def p94 := l94 :: p93
set_option maxRecDepth 8192 in
theorem d94 : IsCPDerivation F p94 :=
  .add (e := l93) (e' := l83) d93 (atLine p93 0 (by decide)) (atLine p93 10 (by decide))

def l95 : CPLine V := (fun v => l94.1 v / 2, -((-l94.2) / 2))
def p95 := l95 :: p94
set_option maxRecDepth 8192 in
theorem d95 : IsCPDerivation F p95 :=
  .div (e := l94) 2 d94 (atLine p94 0 (by decide)) (by decide) (by decide +kernel)

def l96 : CPLine V := ((2 : ℤ) • l95.1, (2 : ℤ) * l95.2)
def p96 := l96 :: p95
set_option maxRecDepth 8192 in
theorem d96 : IsCPDerivation F p96 :=
  .mul (e := l95) 2 d95 (atLine p95 0 (by decide))

def l97 : CPLine V := (l96.1 + l80.1, l96.2 + l80.2)
def p97 := l97 :: p96
set_option maxRecDepth 8192 in
theorem d97 : IsCPDerivation F p97 :=
  .add (e := l96) (e' := l80) d96 (atLine p96 0 (by decide)) (atLine p96 16 (by decide))

def l98 : CPLine V := (l97.1 + l84.1, l97.2 + l84.2)
def p98 := l98 :: p97
set_option maxRecDepth 8192 in
theorem d98 : IsCPDerivation F p98 :=
  .add (e := l97) (e' := l84) d97 (atLine p97 0 (by decide)) (atLine p97 13 (by decide))

def l99 : CPLine V := (l98.1 + l87.1, l98.2 + l87.2)
def p99 := l99 :: p98
set_option maxRecDepth 8192 in
theorem d99 : IsCPDerivation F p99 :=
  .add (e := l98) (e' := l87) d98 (atLine p98 0 (by decide)) (atLine p98 11 (by decide))

def l100 : CPLine V := (fun v => l99.1 v / 3, -((-l99.2) / 3))
def p100 := l100 :: p99
set_option maxRecDepth 8192 in
theorem d100 : IsCPDerivation F p100 :=
  .div (e := l99) 3 d99 (atLine p99 0 (by decide)) (by decide) (by decide +kernel)

def l101 : CPLine V := ((3 : ℤ) • l100.1, (3 : ℤ) * l100.2)
def p101 := l101 :: p100
set_option maxRecDepth 8192 in
theorem d101 : IsCPDerivation F p101 :=
  .mul (e := l100) 3 d100 (atLine p100 0 (by decide))

def l102 : CPLine V := (l101.1 + l81.1, l101.2 + l81.2)
def p102 := l102 :: p101
set_option maxRecDepth 8192 in
theorem d102 : IsCPDerivation F p102 :=
  .add (e := l101) (e' := l81) d101 (atLine p101 0 (by decide)) (atLine p101 20 (by decide))

def l103 : CPLine V := (l102.1 + l85.1, l102.2 + l85.2)
def p103 := l103 :: p102
set_option maxRecDepth 8192 in
theorem d103 : IsCPDerivation F p103 :=
  .add (e := l102) (e' := l85) d102 (atLine p102 0 (by decide)) (atLine p102 17 (by decide))

def l104 : CPLine V := (l103.1 + l88.1, l103.2 + l88.2)
def p104 := l104 :: p103
set_option maxRecDepth 8192 in
theorem d104 : IsCPDerivation F p104 :=
  .add (e := l103) (e' := l88) d103 (atLine p103 0 (by decide)) (atLine p103 15 (by decide))

def l105 : CPLine V := (l104.1 + l90.1, l104.2 + l90.2)
def p105 := l105 :: p104
set_option maxRecDepth 8192 in
theorem d105 : IsCPDerivation F p105 :=
  .add (e := l104) (e' := l90) d104 (atLine p104 0 (by decide)) (atLine p104 14 (by decide))

def l106 : CPLine V := (fun v => l105.1 v / 4, -((-l105.2) / 4))
def p106 := l106 :: p105
set_option maxRecDepth 8192 in
theorem d106 : IsCPDerivation F p106 :=
  .div (e := l105) 4 d105 (atLine p105 0 (by decide)) (by decide) (by decide +kernel)

def l107 : CPLine V := ((4 : ℤ) • l106.1, (4 : ℤ) * l106.2)
def p107 := l107 :: p106
set_option maxRecDepth 8192 in
theorem d107 : IsCPDerivation F p107 :=
  .mul (e := l106) 4 d106 (atLine p106 0 (by decide))

def l108 : CPLine V := (l107.1 + l82.1, l107.2 + l82.2)
def p108 := l108 :: p107
set_option maxRecDepth 8192 in
theorem d108 : IsCPDerivation F p108 :=
  .add (e := l107) (e' := l82) d107 (atLine p107 0 (by decide)) (atLine p107 25 (by decide))

def l109 : CPLine V := (l108.1 + l86.1, l108.2 + l86.2)
def p109 := l109 :: p108
set_option maxRecDepth 8192 in
theorem d109 : IsCPDerivation F p109 :=
  .add (e := l108) (e' := l86) d108 (atLine p108 0 (by decide)) (atLine p108 22 (by decide))

def l110 : CPLine V := (l109.1 + l89.1, l109.2 + l89.2)
def p110 := l110 :: p109
set_option maxRecDepth 8192 in
theorem d110 : IsCPDerivation F p110 :=
  .add (e := l109) (e' := l89) d109 (atLine p109 0 (by decide)) (atLine p109 20 (by decide))

def l111 : CPLine V := (l110.1 + l91.1, l110.2 + l91.2)
def p111 := l111 :: p110
set_option maxRecDepth 8192 in
theorem d111 : IsCPDerivation F p111 :=
  .add (e := l110) (e' := l91) d110 (atLine p110 0 (by decide)) (atLine p110 19 (by decide))

def l112 : CPLine V := (l111.1 + l92.1, l111.2 + l92.2)
def p112 := l112 :: p111
set_option maxRecDepth 8192 in
theorem d112 : IsCPDerivation F p112 :=
  .add (e := l111) (e' := l92) d111 (atLine p111 0 (by decide)) (atLine p111 19 (by decide))

def l113 : CPLine V := (fun v => l112.1 v / 5, -((-l112.2) / 5))
def p113 := l113 :: p112
set_option maxRecDepth 8192 in
theorem d113 : IsCPDerivation F p113 :=
  .div (e := l112) 5 d112 (atLine p112 0 (by decide)) (by decide) (by decide +kernel)

def l114 : CPLine V := clauseCP (col 0 1 3)
def p114 := l114 :: p113
set_option maxRecDepth 8192 in
theorem d114 : IsCPDerivation F p114 :=
  .ax (col 0 1 3) d113 (Or.inr ⟨0, 1, 3, by decide, rfl⟩)

def l115 : CPLine V := clauseCP (col 0 2 3)
def p115 := l115 :: p114
set_option maxRecDepth 8192 in
theorem d115 : IsCPDerivation F p115 :=
  .ax (col 0 2 3) d114 (Or.inr ⟨0, 2, 3, by decide, rfl⟩)

def l116 : CPLine V := clauseCP (col 0 3 3)
def p116 := l116 :: p115
set_option maxRecDepth 8192 in
theorem d116 : IsCPDerivation F p116 :=
  .ax (col 0 3 3) d115 (Or.inr ⟨0, 3, 3, by decide, rfl⟩)

def l117 : CPLine V := clauseCP (col 0 4 3)
def p117 := l117 :: p116
set_option maxRecDepth 8192 in
theorem d117 : IsCPDerivation F p117 :=
  .ax (col 0 4 3) d116 (Or.inr ⟨0, 4, 3, by decide, rfl⟩)

def l118 : CPLine V := clauseCP (col 0 5 3)
def p118 := l118 :: p117
set_option maxRecDepth 8192 in
theorem d118 : IsCPDerivation F p118 :=
  .ax (col 0 5 3) d117 (Or.inr ⟨0, 5, 3, by decide, rfl⟩)

def l119 : CPLine V := clauseCP (col 1 2 3)
def p119 := l119 :: p118
set_option maxRecDepth 8192 in
theorem d119 : IsCPDerivation F p119 :=
  .ax (col 1 2 3) d118 (Or.inr ⟨1, 2, 3, by decide, rfl⟩)

def l120 : CPLine V := clauseCP (col 1 3 3)
def p120 := l120 :: p119
set_option maxRecDepth 8192 in
theorem d120 : IsCPDerivation F p120 :=
  .ax (col 1 3 3) d119 (Or.inr ⟨1, 3, 3, by decide, rfl⟩)

def l121 : CPLine V := clauseCP (col 1 4 3)
def p121 := l121 :: p120
set_option maxRecDepth 8192 in
theorem d121 : IsCPDerivation F p121 :=
  .ax (col 1 4 3) d120 (Or.inr ⟨1, 4, 3, by decide, rfl⟩)

def l122 : CPLine V := clauseCP (col 1 5 3)
def p122 := l122 :: p121
set_option maxRecDepth 8192 in
theorem d122 : IsCPDerivation F p122 :=
  .ax (col 1 5 3) d121 (Or.inr ⟨1, 5, 3, by decide, rfl⟩)

def l123 : CPLine V := clauseCP (col 2 3 3)
def p123 := l123 :: p122
set_option maxRecDepth 8192 in
theorem d123 : IsCPDerivation F p123 :=
  .ax (col 2 3 3) d122 (Or.inr ⟨2, 3, 3, by decide, rfl⟩)

def l124 : CPLine V := clauseCP (col 2 4 3)
def p124 := l124 :: p123
set_option maxRecDepth 8192 in
theorem d124 : IsCPDerivation F p124 :=
  .ax (col 2 4 3) d123 (Or.inr ⟨2, 4, 3, by decide, rfl⟩)

def l125 : CPLine V := clauseCP (col 2 5 3)
def p125 := l125 :: p124
set_option maxRecDepth 8192 in
theorem d125 : IsCPDerivation F p125 :=
  .ax (col 2 5 3) d124 (Or.inr ⟨2, 5, 3, by decide, rfl⟩)

def l126 : CPLine V := clauseCP (col 3 4 3)
def p126 := l126 :: p125
set_option maxRecDepth 8192 in
theorem d126 : IsCPDerivation F p126 :=
  .ax (col 3 4 3) d125 (Or.inr ⟨3, 4, 3, by decide, rfl⟩)

def l127 : CPLine V := clauseCP (col 3 5 3)
def p127 := l127 :: p126
set_option maxRecDepth 8192 in
theorem d127 : IsCPDerivation F p127 :=
  .ax (col 3 5 3) d126 (Or.inr ⟨3, 5, 3, by decide, rfl⟩)

def l128 : CPLine V := clauseCP (col 4 5 3)
def p128 := l128 :: p127
set_option maxRecDepth 8192 in
theorem d128 : IsCPDerivation F p128 :=
  .ax (col 4 5 3) d127 (Or.inr ⟨4, 5, 3, by decide, rfl⟩)

def l129 : CPLine V := (l114.1 + l115.1, l114.2 + l115.2)
def p129 := l129 :: p128
set_option maxRecDepth 8192 in
theorem d129 : IsCPDerivation F p129 :=
  .add (e := l114) (e' := l115) d128 (atLine p128 14 (by decide)) (atLine p128 13 (by decide))

def l130 : CPLine V := (l129.1 + l119.1, l129.2 + l119.2)
def p130 := l130 :: p129
set_option maxRecDepth 8192 in
theorem d130 : IsCPDerivation F p130 :=
  .add (e := l129) (e' := l119) d129 (atLine p129 0 (by decide)) (atLine p129 10 (by decide))

def l131 : CPLine V := (fun v => l130.1 v / 2, -((-l130.2) / 2))
def p131 := l131 :: p130
set_option maxRecDepth 8192 in
theorem d131 : IsCPDerivation F p131 :=
  .div (e := l130) 2 d130 (atLine p130 0 (by decide)) (by decide) (by decide +kernel)

def l132 : CPLine V := ((2 : ℤ) • l131.1, (2 : ℤ) * l131.2)
def p132 := l132 :: p131
set_option maxRecDepth 8192 in
theorem d132 : IsCPDerivation F p132 :=
  .mul (e := l131) 2 d131 (atLine p131 0 (by decide))

def l133 : CPLine V := (l132.1 + l116.1, l132.2 + l116.2)
def p133 := l133 :: p132
set_option maxRecDepth 8192 in
theorem d133 : IsCPDerivation F p133 :=
  .add (e := l132) (e' := l116) d132 (atLine p132 0 (by decide)) (atLine p132 16 (by decide))

def l134 : CPLine V := (l133.1 + l120.1, l133.2 + l120.2)
def p134 := l134 :: p133
set_option maxRecDepth 8192 in
theorem d134 : IsCPDerivation F p134 :=
  .add (e := l133) (e' := l120) d133 (atLine p133 0 (by decide)) (atLine p133 13 (by decide))

def l135 : CPLine V := (l134.1 + l123.1, l134.2 + l123.2)
def p135 := l135 :: p134
set_option maxRecDepth 8192 in
theorem d135 : IsCPDerivation F p135 :=
  .add (e := l134) (e' := l123) d134 (atLine p134 0 (by decide)) (atLine p134 11 (by decide))

def l136 : CPLine V := (fun v => l135.1 v / 3, -((-l135.2) / 3))
def p136 := l136 :: p135
set_option maxRecDepth 8192 in
theorem d136 : IsCPDerivation F p136 :=
  .div (e := l135) 3 d135 (atLine p135 0 (by decide)) (by decide) (by decide +kernel)

def l137 : CPLine V := ((3 : ℤ) • l136.1, (3 : ℤ) * l136.2)
def p137 := l137 :: p136
set_option maxRecDepth 8192 in
theorem d137 : IsCPDerivation F p137 :=
  .mul (e := l136) 3 d136 (atLine p136 0 (by decide))

def l138 : CPLine V := (l137.1 + l117.1, l137.2 + l117.2)
def p138 := l138 :: p137
set_option maxRecDepth 8192 in
theorem d138 : IsCPDerivation F p138 :=
  .add (e := l137) (e' := l117) d137 (atLine p137 0 (by decide)) (atLine p137 20 (by decide))

def l139 : CPLine V := (l138.1 + l121.1, l138.2 + l121.2)
def p139 := l139 :: p138
set_option maxRecDepth 8192 in
theorem d139 : IsCPDerivation F p139 :=
  .add (e := l138) (e' := l121) d138 (atLine p138 0 (by decide)) (atLine p138 17 (by decide))

def l140 : CPLine V := (l139.1 + l124.1, l139.2 + l124.2)
def p140 := l140 :: p139
set_option maxRecDepth 8192 in
theorem d140 : IsCPDerivation F p140 :=
  .add (e := l139) (e' := l124) d139 (atLine p139 0 (by decide)) (atLine p139 15 (by decide))

def l141 : CPLine V := (l140.1 + l126.1, l140.2 + l126.2)
def p141 := l141 :: p140
set_option maxRecDepth 8192 in
theorem d141 : IsCPDerivation F p141 :=
  .add (e := l140) (e' := l126) d140 (atLine p140 0 (by decide)) (atLine p140 14 (by decide))

def l142 : CPLine V := (fun v => l141.1 v / 4, -((-l141.2) / 4))
def p142 := l142 :: p141
set_option maxRecDepth 8192 in
theorem d142 : IsCPDerivation F p142 :=
  .div (e := l141) 4 d141 (atLine p141 0 (by decide)) (by decide) (by decide +kernel)

def l143 : CPLine V := ((4 : ℤ) • l142.1, (4 : ℤ) * l142.2)
def p143 := l143 :: p142
set_option maxRecDepth 8192 in
theorem d143 : IsCPDerivation F p143 :=
  .mul (e := l142) 4 d142 (atLine p142 0 (by decide))

def l144 : CPLine V := (l143.1 + l118.1, l143.2 + l118.2)
def p144 := l144 :: p143
set_option maxRecDepth 8192 in
theorem d144 : IsCPDerivation F p144 :=
  .add (e := l143) (e' := l118) d143 (atLine p143 0 (by decide)) (atLine p143 25 (by decide))

def l145 : CPLine V := (l144.1 + l122.1, l144.2 + l122.2)
def p145 := l145 :: p144
set_option maxRecDepth 8192 in
theorem d145 : IsCPDerivation F p145 :=
  .add (e := l144) (e' := l122) d144 (atLine p144 0 (by decide)) (atLine p144 22 (by decide))

def l146 : CPLine V := (l145.1 + l125.1, l145.2 + l125.2)
def p146 := l146 :: p145
set_option maxRecDepth 8192 in
theorem d146 : IsCPDerivation F p146 :=
  .add (e := l145) (e' := l125) d145 (atLine p145 0 (by decide)) (atLine p145 20 (by decide))

def l147 : CPLine V := (l146.1 + l127.1, l146.2 + l127.2)
def p147 := l147 :: p146
set_option maxRecDepth 8192 in
theorem d147 : IsCPDerivation F p147 :=
  .add (e := l146) (e' := l127) d146 (atLine p146 0 (by decide)) (atLine p146 19 (by decide))

def l148 : CPLine V := (l147.1 + l128.1, l147.2 + l128.2)
def p148 := l148 :: p147
set_option maxRecDepth 8192 in
theorem d148 : IsCPDerivation F p148 :=
  .add (e := l147) (e' := l128) d147 (atLine p147 0 (by decide)) (atLine p147 19 (by decide))

def l149 : CPLine V := (fun v => l148.1 v / 5, -((-l148.2) / 5))
def p149 := l149 :: p148
set_option maxRecDepth 8192 in
theorem d149 : IsCPDerivation F p149 :=
  .div (e := l148) 5 d148 (atLine p148 0 (by decide)) (by decide) (by decide +kernel)

def l150 : CPLine V := clauseCP (col 0 1 4)
def p150 := l150 :: p149
set_option maxRecDepth 8192 in
theorem d150 : IsCPDerivation F p150 :=
  .ax (col 0 1 4) d149 (Or.inr ⟨0, 1, 4, by decide, rfl⟩)

def l151 : CPLine V := clauseCP (col 0 2 4)
def p151 := l151 :: p150
set_option maxRecDepth 8192 in
theorem d151 : IsCPDerivation F p151 :=
  .ax (col 0 2 4) d150 (Or.inr ⟨0, 2, 4, by decide, rfl⟩)

def l152 : CPLine V := clauseCP (col 0 3 4)
def p152 := l152 :: p151
set_option maxRecDepth 8192 in
theorem d152 : IsCPDerivation F p152 :=
  .ax (col 0 3 4) d151 (Or.inr ⟨0, 3, 4, by decide, rfl⟩)

def l153 : CPLine V := clauseCP (col 0 4 4)
def p153 := l153 :: p152
set_option maxRecDepth 8192 in
theorem d153 : IsCPDerivation F p153 :=
  .ax (col 0 4 4) d152 (Or.inr ⟨0, 4, 4, by decide, rfl⟩)

def l154 : CPLine V := clauseCP (col 0 5 4)
def p154 := l154 :: p153
set_option maxRecDepth 8192 in
theorem d154 : IsCPDerivation F p154 :=
  .ax (col 0 5 4) d153 (Or.inr ⟨0, 5, 4, by decide, rfl⟩)

def l155 : CPLine V := clauseCP (col 1 2 4)
def p155 := l155 :: p154
set_option maxRecDepth 8192 in
theorem d155 : IsCPDerivation F p155 :=
  .ax (col 1 2 4) d154 (Or.inr ⟨1, 2, 4, by decide, rfl⟩)

def l156 : CPLine V := clauseCP (col 1 3 4)
def p156 := l156 :: p155
set_option maxRecDepth 8192 in
theorem d156 : IsCPDerivation F p156 :=
  .ax (col 1 3 4) d155 (Or.inr ⟨1, 3, 4, by decide, rfl⟩)

def l157 : CPLine V := clauseCP (col 1 4 4)
def p157 := l157 :: p156
set_option maxRecDepth 8192 in
theorem d157 : IsCPDerivation F p157 :=
  .ax (col 1 4 4) d156 (Or.inr ⟨1, 4, 4, by decide, rfl⟩)

def l158 : CPLine V := clauseCP (col 1 5 4)
def p158 := l158 :: p157
set_option maxRecDepth 8192 in
theorem d158 : IsCPDerivation F p158 :=
  .ax (col 1 5 4) d157 (Or.inr ⟨1, 5, 4, by decide, rfl⟩)

def l159 : CPLine V := clauseCP (col 2 3 4)
def p159 := l159 :: p158
set_option maxRecDepth 8192 in
theorem d159 : IsCPDerivation F p159 :=
  .ax (col 2 3 4) d158 (Or.inr ⟨2, 3, 4, by decide, rfl⟩)

def l160 : CPLine V := clauseCP (col 2 4 4)
def p160 := l160 :: p159
set_option maxRecDepth 8192 in
theorem d160 : IsCPDerivation F p160 :=
  .ax (col 2 4 4) d159 (Or.inr ⟨2, 4, 4, by decide, rfl⟩)

def l161 : CPLine V := clauseCP (col 2 5 4)
def p161 := l161 :: p160
set_option maxRecDepth 8192 in
theorem d161 : IsCPDerivation F p161 :=
  .ax (col 2 5 4) d160 (Or.inr ⟨2, 5, 4, by decide, rfl⟩)

def l162 : CPLine V := clauseCP (col 3 4 4)
def p162 := l162 :: p161
set_option maxRecDepth 8192 in
theorem d162 : IsCPDerivation F p162 :=
  .ax (col 3 4 4) d161 (Or.inr ⟨3, 4, 4, by decide, rfl⟩)

def l163 : CPLine V := clauseCP (col 3 5 4)
def p163 := l163 :: p162
set_option maxRecDepth 8192 in
theorem d163 : IsCPDerivation F p163 :=
  .ax (col 3 5 4) d162 (Or.inr ⟨3, 5, 4, by decide, rfl⟩)

def l164 : CPLine V := clauseCP (col 4 5 4)
def p164 := l164 :: p163
set_option maxRecDepth 8192 in
theorem d164 : IsCPDerivation F p164 :=
  .ax (col 4 5 4) d163 (Or.inr ⟨4, 5, 4, by decide, rfl⟩)

def l165 : CPLine V := (l150.1 + l151.1, l150.2 + l151.2)
def p165 := l165 :: p164
set_option maxRecDepth 8192 in
theorem d165 : IsCPDerivation F p165 :=
  .add (e := l150) (e' := l151) d164 (atLine p164 14 (by decide)) (atLine p164 13 (by decide))

def l166 : CPLine V := (l165.1 + l155.1, l165.2 + l155.2)
def p166 := l166 :: p165
set_option maxRecDepth 8192 in
theorem d166 : IsCPDerivation F p166 :=
  .add (e := l165) (e' := l155) d165 (atLine p165 0 (by decide)) (atLine p165 10 (by decide))

def l167 : CPLine V := (fun v => l166.1 v / 2, -((-l166.2) / 2))
def p167 := l167 :: p166
set_option maxRecDepth 8192 in
theorem d167 : IsCPDerivation F p167 :=
  .div (e := l166) 2 d166 (atLine p166 0 (by decide)) (by decide) (by decide +kernel)

def l168 : CPLine V := ((2 : ℤ) • l167.1, (2 : ℤ) * l167.2)
def p168 := l168 :: p167
set_option maxRecDepth 8192 in
theorem d168 : IsCPDerivation F p168 :=
  .mul (e := l167) 2 d167 (atLine p167 0 (by decide))

def l169 : CPLine V := (l168.1 + l152.1, l168.2 + l152.2)
def p169 := l169 :: p168
set_option maxRecDepth 8192 in
theorem d169 : IsCPDerivation F p169 :=
  .add (e := l168) (e' := l152) d168 (atLine p168 0 (by decide)) (atLine p168 16 (by decide))

def l170 : CPLine V := (l169.1 + l156.1, l169.2 + l156.2)
def p170 := l170 :: p169
set_option maxRecDepth 8192 in
theorem d170 : IsCPDerivation F p170 :=
  .add (e := l169) (e' := l156) d169 (atLine p169 0 (by decide)) (atLine p169 13 (by decide))

def l171 : CPLine V := (l170.1 + l159.1, l170.2 + l159.2)
def p171 := l171 :: p170
set_option maxRecDepth 8192 in
theorem d171 : IsCPDerivation F p171 :=
  .add (e := l170) (e' := l159) d170 (atLine p170 0 (by decide)) (atLine p170 11 (by decide))

def l172 : CPLine V := (fun v => l171.1 v / 3, -((-l171.2) / 3))
def p172 := l172 :: p171
set_option maxRecDepth 8192 in
theorem d172 : IsCPDerivation F p172 :=
  .div (e := l171) 3 d171 (atLine p171 0 (by decide)) (by decide) (by decide +kernel)

def l173 : CPLine V := ((3 : ℤ) • l172.1, (3 : ℤ) * l172.2)
def p173 := l173 :: p172
set_option maxRecDepth 8192 in
theorem d173 : IsCPDerivation F p173 :=
  .mul (e := l172) 3 d172 (atLine p172 0 (by decide))

def l174 : CPLine V := (l173.1 + l153.1, l173.2 + l153.2)
def p174 := l174 :: p173
set_option maxRecDepth 8192 in
theorem d174 : IsCPDerivation F p174 :=
  .add (e := l173) (e' := l153) d173 (atLine p173 0 (by decide)) (atLine p173 20 (by decide))

def l175 : CPLine V := (l174.1 + l157.1, l174.2 + l157.2)
def p175 := l175 :: p174
set_option maxRecDepth 8192 in
theorem d175 : IsCPDerivation F p175 :=
  .add (e := l174) (e' := l157) d174 (atLine p174 0 (by decide)) (atLine p174 17 (by decide))

def l176 : CPLine V := (l175.1 + l160.1, l175.2 + l160.2)
def p176 := l176 :: p175
set_option maxRecDepth 8192 in
theorem d176 : IsCPDerivation F p176 :=
  .add (e := l175) (e' := l160) d175 (atLine p175 0 (by decide)) (atLine p175 15 (by decide))

def l177 : CPLine V := (l176.1 + l162.1, l176.2 + l162.2)
def p177 := l177 :: p176
set_option maxRecDepth 8192 in
theorem d177 : IsCPDerivation F p177 :=
  .add (e := l176) (e' := l162) d176 (atLine p176 0 (by decide)) (atLine p176 14 (by decide))

def l178 : CPLine V := (fun v => l177.1 v / 4, -((-l177.2) / 4))
def p178 := l178 :: p177
set_option maxRecDepth 8192 in
theorem d178 : IsCPDerivation F p178 :=
  .div (e := l177) 4 d177 (atLine p177 0 (by decide)) (by decide) (by decide +kernel)

def l179 : CPLine V := ((4 : ℤ) • l178.1, (4 : ℤ) * l178.2)
def p179 := l179 :: p178
set_option maxRecDepth 8192 in
theorem d179 : IsCPDerivation F p179 :=
  .mul (e := l178) 4 d178 (atLine p178 0 (by decide))

def l180 : CPLine V := (l179.1 + l154.1, l179.2 + l154.2)
def p180 := l180 :: p179
set_option maxRecDepth 8192 in
theorem d180 : IsCPDerivation F p180 :=
  .add (e := l179) (e' := l154) d179 (atLine p179 0 (by decide)) (atLine p179 25 (by decide))

def l181 : CPLine V := (l180.1 + l158.1, l180.2 + l158.2)
def p181 := l181 :: p180
set_option maxRecDepth 8192 in
theorem d181 : IsCPDerivation F p181 :=
  .add (e := l180) (e' := l158) d180 (atLine p180 0 (by decide)) (atLine p180 22 (by decide))

def l182 : CPLine V := (l181.1 + l161.1, l181.2 + l161.2)
def p182 := l182 :: p181
set_option maxRecDepth 8192 in
theorem d182 : IsCPDerivation F p182 :=
  .add (e := l181) (e' := l161) d181 (atLine p181 0 (by decide)) (atLine p181 20 (by decide))

def l183 : CPLine V := (l182.1 + l163.1, l182.2 + l163.2)
def p183 := l183 :: p182
set_option maxRecDepth 8192 in
theorem d183 : IsCPDerivation F p183 :=
  .add (e := l182) (e' := l163) d182 (atLine p182 0 (by decide)) (atLine p182 19 (by decide))

def l184 : CPLine V := (l183.1 + l164.1, l183.2 + l164.2)
def p184 := l184 :: p183
set_option maxRecDepth 8192 in
theorem d184 : IsCPDerivation F p184 :=
  .add (e := l183) (e' := l164) d183 (atLine p183 0 (by decide)) (atLine p183 19 (by decide))

def l185 : CPLine V := (fun v => l184.1 v / 5, -((-l184.2) / 5))
def p185 := l185 :: p184
set_option maxRecDepth 8192 in
theorem d185 : IsCPDerivation F p185 :=
  .div (e := l184) 5 d184 (atLine p184 0 (by decide)) (by decide) (by decide +kernel)

def l186 : CPLine V := (l0.1 + l1.1, l0.2 + l1.2)
def p186 := l186 :: p185
set_option maxRecDepth 8192 in
theorem d186 : IsCPDerivation F p186 :=
  .add (e := l0) (e' := l1) d185 (atLine p185 185 (by decide)) (atLine p185 184 (by decide))

def l187 : CPLine V := (l186.1 + l2.1, l186.2 + l2.2)
def p187 := l187 :: p186
set_option maxRecDepth 8192 in
theorem d187 : IsCPDerivation F p187 :=
  .add (e := l186) (e' := l2) d186 (atLine p186 0 (by decide)) (atLine p186 184 (by decide))

def l188 : CPLine V := (l187.1 + l3.1, l187.2 + l3.2)
def p188 := l188 :: p187
set_option maxRecDepth 8192 in
theorem d188 : IsCPDerivation F p188 :=
  .add (e := l187) (e' := l3) d187 (atLine p187 0 (by decide)) (atLine p187 184 (by decide))

def l189 : CPLine V := (l188.1 + l4.1, l188.2 + l4.2)
def p189 := l189 :: p188
set_option maxRecDepth 8192 in
theorem d189 : IsCPDerivation F p189 :=
  .add (e := l188) (e' := l4) d188 (atLine p188 0 (by decide)) (atLine p188 184 (by decide))

def l190 : CPLine V := (l189.1 + l5.1, l189.2 + l5.2)
def p190 := l190 :: p189
set_option maxRecDepth 8192 in
theorem d190 : IsCPDerivation F p190 :=
  .add (e := l189) (e' := l5) d189 (atLine p189 0 (by decide)) (atLine p189 184 (by decide))

def l191 : CPLine V := (l190.1 + l41.1, l190.2 + l41.2)
def p191 := l191 :: p190
set_option maxRecDepth 8192 in
theorem d191 : IsCPDerivation F p191 :=
  .add (e := l190) (e' := l41) d190 (atLine p190 0 (by decide)) (atLine p190 149 (by decide))

def l192 : CPLine V := (l191.1 + l77.1, l191.2 + l77.2)
def p192 := l192 :: p191
set_option maxRecDepth 8192 in
theorem d192 : IsCPDerivation F p192 :=
  .add (e := l191) (e' := l77) d191 (atLine p191 0 (by decide)) (atLine p191 114 (by decide))

def l193 : CPLine V := (l192.1 + l113.1, l192.2 + l113.2)
def p193 := l193 :: p192
set_option maxRecDepth 8192 in
theorem d193 : IsCPDerivation F p193 :=
  .add (e := l192) (e' := l113) d192 (atLine p192 0 (by decide)) (atLine p192 79 (by decide))

def l194 : CPLine V := (l193.1 + l149.1, l193.2 + l149.2)
def p194 := l194 :: p193
set_option maxRecDepth 8192 in
theorem d194 : IsCPDerivation F p194 :=
  .add (e := l193) (e' := l149) d193 (atLine p193 0 (by decide)) (atLine p193 44 (by decide))

def l195 : CPLine V := (l194.1 + l185.1, l194.2 + l185.2)
def p195 := l195 :: p194
set_option maxRecDepth 8192 in
theorem d195 : IsCPDerivation F p195 :=
  .add (e := l194) (e' := l185) d194 (atLine p194 0 (by decide)) (atLine p194 9 (by decide))

set_option maxRecDepth 8192 in
theorem contradiction : l195 = ((0 : V → ℤ), 1) := by
  apply Prod.ext
  · apply funext
    exact of_decide_eq_true (by decide +kernel : decide (∀ v : V, l195.1 v = 0) = true)
  · decide +kernel

set_option maxRecDepth 8192 in
theorem done : ∃ π : List (PEqualNP.Search.CPLine (Fin (5 + 1) × Fin 5)), PEqualNP.Search.IsCPRefutation (PEqualNP.ProofComplexity.PHP (5 + 1) 5) π ∧ π.length ≤ 196 := by
  refine ⟨p195, ⟨d195, ?_⟩, by decide +kernel⟩
  rw [← contradiction]
  exact List.Mem.head _

end PEqualNP.Outside.L_pcx_723

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_pcx_723 :
    (∃ π : List (PEqualNP.Search.CPLine (Fin (5 + 1) × Fin 5)), PEqualNP.Search.IsCPRefutation (PEqualNP.ProofComplexity.PHP (5 + 1) 5) π ∧ π.length ≤ 196) := PEqualNP.Outside.L_pcx_723.done

import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115650

open PEqualNP.UniformTemplate

def rules : List Rule :=
  [.lt 1 2, .lt 2 1, .eq 1 2, .E 1 2, .or 4 3, .not 5, .ex 2 6, .and 1 7, .ex 1 8, .not 9, .ex 1 1, .and 2 11, .ex 2 12, .and 1 13, .ex 1 14, .and 2 15, .ex 2 16, .ex 1 17, .and 10 18, .and 6 2, .not 19, .and 20 21, .ex 1 22, .ex 2 23, .and 19 6, .ex 2 25, .and 3 26, .ex 1 27, .or 26 28, .not 29, .and 6 30, .and 26 28, .and 32 1, .or 31 33, .ex 1 34, .ex 2 35, .and 24 36, .not 15, .or 37 38]

theorem short : rules.length ≤ 39 := by decide

theorem formed : WellFormed 2 true rules = true := by decide +kernel

def noPrev : Rule → Bool
  | .prev _ => false
  | _ => true

theorem eval_static (n r m : Nat) (p q cur : List Nat) (rl : Rule) (h : noPrev rl = true) :
    evalRule n r m p cur rl = evalRule n r m q cur rl := by
  cases rl <;> first | rfl | exact Bool.noConfusion h

theorem fold_static (n r m : Nat) (p q : List Nat) : ∀ (rs : List Rule), rs.all noPrev = true →
    ∀ cur : List Nat, rs.foldl (fun cur rl => cur ++ [evalRule n r m p cur rl]) cur =
      rs.foldl (fun cur rl => cur ++ [evalRule n r m q cur rl]) cur := by
  intro rs
  induction rs with
  | nil => intro _ cur; rfl
  | cons x rest ih =>
    intro h cur
    rw [List.all_cons, Bool.and_eq_true] at h
    rw [List.foldl_cons, List.foldl_cons, eval_static n r m p q cur x h.1]
    exact ih h.2 _

theorem iter_static (n r m : Nat) (rs : List Rule) (h : rs.all noPrev = true) :
    ∀ (k : Nat) (s : List Nat), iter n r m rs (k + 1) s = PEqualNP.UniformTemplate.round n r m rs [] := by
  intro k
  induction k with
  | zero =>
    intro s
    unfold iter iter PEqualNP.UniformTemplate.round
    exact fold_static n r m s [] rs h []
  | succ k ih =>
    intro s
    unfold iter
    exact ih _

theorem answer_static (n r m : Nat) (rs : List Rule) (h : rs.all noPrev = true)
    (hpos : 0 < rs.length * n ^ r) :
    answer n r m rs = (getRel (PEqualNP.UniformTemplate.round n r m rs []) rs.length == 2 ^ (n ^ r) - 1) := by
  obtain ⟨k, hk⟩ : ∃ k, rs.length * n ^ r = k + 1 := ⟨rs.length * n ^ r - 1, by omega⟩
  unfold answer
  rw [hk, iter_static n r m rs h]

theorem quiet : rules.all noPrev = true := by decide

def ok (n m : Nat) : Bool :=
  (getRel (PEqualNP.UniformTemplate.round n 2 m rules []) rules.length == 2 ^ (n ^ 2) - 1) == threeCol n m

theorem ok_answer (n m : Nat) (hn : 0 < n) (h : ok n m = true) : (answer n 2 m rules == threeCol n m) = true := by
  rw [answer_static n 2 m rules quiet (Nat.mul_pos (by decide) (Nat.pow_pos hn))]
  exact h

def okRange (n a b : Nat) : Bool := (List.range' a b).all (ok n)

theorem joinRange {n a b c : Nat} (h1 : okRange n a b = true) (h2 : okRange n (a + b) c = true) :
    okRange n a (b + c) = true := by
  unfold okRange at *
  rw [List.all_eq_true] at *
  intro m hm
  rw [List.mem_range'_1] at hm
  by_cases h : m < a + b
  · exact h1 m (List.mem_range'_1.mpr ⟨hm.1, h⟩)
  · exact h2 m (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

theorem allRange (p : Nat → Bool) (M : Nat) (h : ∀ m, m < M → p m = true) : (List.range M).all p = true := by
  rw [List.all_eq_true]
  intro m hm
  exact h m (List.mem_range.mp hm)

theorem side {n M : Nat} (hn : 0 < n) (h : okRange n 0 M = true) (m : Nat) (hm : m < M) :
    (answer n 2 m rules == threeCol n m) = true := by
  unfold okRange at h
  rw [List.all_eq_true] at h
  exact ok_answer n m hn (h m (List.mem_range'_1.mpr ⟨by omega, by omega⟩))

noncomputable def c0 : { _u : Unit // okRange 1 0 1 = true } := ⟨(), by decide +kernel⟩

noncomputable def c1 : { _u : Unit // okRange 2 0 2 = true } := ⟨c0.1, by decide +kernel⟩

noncomputable def c2 : { _u : Unit // okRange 3 0 8 = true } := ⟨c1.1, by decide +kernel⟩

noncomputable def c3 : { _u : Unit // okRange 4 0 32 = true } := ⟨c2.1, by decide +kernel⟩

noncomputable def c4 : { _u : Unit // okRange 4 0 64 = true } :=
  ⟨(), joinRange (a := 0) (b := 32) (c := 32) c3.2 (by decide +kernel)⟩

noncomputable def c5 : { _u : Unit // okRange 5 0 32 = true } := ⟨c4.1, by decide +kernel⟩

noncomputable def c6 : { _u : Unit // okRange 5 0 64 = true } :=
  ⟨(), joinRange (a := 0) (b := 32) (c := 32) c5.2 (by decide +kernel)⟩

noncomputable def c7 : { _u : Unit // okRange 5 0 96 = true } :=
  ⟨(), joinRange (a := 0) (b := 64) (c := 32) c6.2 (by decide +kernel)⟩

noncomputable def c8 : { _u : Unit // okRange 5 0 128 = true } :=
  ⟨(), joinRange (a := 0) (b := 96) (c := 32) c7.2 (by decide +kernel)⟩

noncomputable def c9 : { _u : Unit // okRange 5 0 160 = true } :=
  ⟨(), joinRange (a := 0) (b := 128) (c := 32) c8.2 (by decide +kernel)⟩

noncomputable def c10 : { _u : Unit // okRange 5 0 192 = true } :=
  ⟨(), joinRange (a := 0) (b := 160) (c := 32) c9.2 (by decide +kernel)⟩

noncomputable def c11 : { _u : Unit // okRange 5 0 224 = true } :=
  ⟨(), joinRange (a := 0) (b := 192) (c := 32) c10.2 (by decide +kernel)⟩

noncomputable def c12 : { _u : Unit // okRange 5 0 256 = true } :=
  ⟨(), joinRange (a := 0) (b := 224) (c := 32) c11.2 (by decide +kernel)⟩

noncomputable def c13 : { _u : Unit // okRange 5 0 288 = true } :=
  ⟨(), joinRange (a := 0) (b := 256) (c := 32) c12.2 (by decide +kernel)⟩

noncomputable def c14 : { _u : Unit // okRange 5 0 320 = true } :=
  ⟨(), joinRange (a := 0) (b := 288) (c := 32) c13.2 (by decide +kernel)⟩

noncomputable def c15 : { _u : Unit // okRange 5 0 352 = true } :=
  ⟨(), joinRange (a := 0) (b := 320) (c := 32) c14.2 (by decide +kernel)⟩

noncomputable def c16 : { _u : Unit // okRange 5 0 384 = true } :=
  ⟨(), joinRange (a := 0) (b := 352) (c := 32) c15.2 (by decide +kernel)⟩

noncomputable def c17 : { _u : Unit // okRange 5 0 416 = true } :=
  ⟨(), joinRange (a := 0) (b := 384) (c := 32) c16.2 (by decide +kernel)⟩

noncomputable def c18 : { _u : Unit // okRange 5 0 448 = true } :=
  ⟨(), joinRange (a := 0) (b := 416) (c := 32) c17.2 (by decide +kernel)⟩

noncomputable def c19 : { _u : Unit // okRange 5 0 480 = true } :=
  ⟨(), joinRange (a := 0) (b := 448) (c := 32) c18.2 (by decide +kernel)⟩

noncomputable def c20 : { _u : Unit // okRange 5 0 512 = true } :=
  ⟨(), joinRange (a := 0) (b := 480) (c := 32) c19.2 (by decide +kernel)⟩

noncomputable def c21 : { _u : Unit // okRange 5 0 544 = true } :=
  ⟨(), joinRange (a := 0) (b := 512) (c := 32) c20.2 (by decide +kernel)⟩

noncomputable def c22 : { _u : Unit // okRange 5 0 576 = true } :=
  ⟨(), joinRange (a := 0) (b := 544) (c := 32) c21.2 (by decide +kernel)⟩

noncomputable def c23 : { _u : Unit // okRange 5 0 608 = true } :=
  ⟨(), joinRange (a := 0) (b := 576) (c := 32) c22.2 (by decide +kernel)⟩

noncomputable def c24 : { _u : Unit // okRange 5 0 640 = true } :=
  ⟨(), joinRange (a := 0) (b := 608) (c := 32) c23.2 (by decide +kernel)⟩

noncomputable def c25 : { _u : Unit // okRange 5 0 672 = true } :=
  ⟨(), joinRange (a := 0) (b := 640) (c := 32) c24.2 (by decide +kernel)⟩

noncomputable def c26 : { _u : Unit // okRange 5 0 704 = true } :=
  ⟨(), joinRange (a := 0) (b := 672) (c := 32) c25.2 (by decide +kernel)⟩

noncomputable def c27 : { _u : Unit // okRange 5 0 736 = true } :=
  ⟨(), joinRange (a := 0) (b := 704) (c := 32) c26.2 (by decide +kernel)⟩

noncomputable def c28 : { _u : Unit // okRange 5 0 768 = true } :=
  ⟨(), joinRange (a := 0) (b := 736) (c := 32) c27.2 (by decide +kernel)⟩

noncomputable def c29 : { _u : Unit // okRange 5 0 800 = true } :=
  ⟨(), joinRange (a := 0) (b := 768) (c := 32) c28.2 (by decide +kernel)⟩

noncomputable def c30 : { _u : Unit // okRange 5 0 832 = true } :=
  ⟨(), joinRange (a := 0) (b := 800) (c := 32) c29.2 (by decide +kernel)⟩

noncomputable def c31 : { _u : Unit // okRange 5 0 864 = true } :=
  ⟨(), joinRange (a := 0) (b := 832) (c := 32) c30.2 (by decide +kernel)⟩

noncomputable def c32 : { _u : Unit // okRange 5 0 896 = true } :=
  ⟨(), joinRange (a := 0) (b := 864) (c := 32) c31.2 (by decide +kernel)⟩

noncomputable def c33 : { _u : Unit // okRange 5 0 928 = true } :=
  ⟨(), joinRange (a := 0) (b := 896) (c := 32) c32.2 (by decide +kernel)⟩

noncomputable def c34 : { _u : Unit // okRange 5 0 960 = true } :=
  ⟨(), joinRange (a := 0) (b := 928) (c := 32) c33.2 (by decide +kernel)⟩

noncomputable def c35 : { _u : Unit // okRange 5 0 992 = true } :=
  ⟨(), joinRange (a := 0) (b := 960) (c := 32) c34.2 (by decide +kernel)⟩

noncomputable def c36 : { _u : Unit // okRange 5 0 1024 = true } :=
  ⟨(), joinRange (a := 0) (b := 992) (c := 32) c35.2 (by decide +kernel)⟩

theorem right : rightTo 5 2 rules = true := by
  unfold rightTo
  apply allRange
  intro k hk
  have hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact allRange _ _ (fun m hm => side (by decide) c0.2 m hm)
  · exact allRange _ _ (fun m hm => side (by decide) c1.2 m hm)
  · exact allRange _ _ (fun m hm => side (by decide) c2.2 m hm)
  · exact allRange _ _ (fun m hm => side (by decide) c4.2 m hm)
  · exact allRange _ _ (fun m hm => side (by decide) c36.2 m hm)

end PEqualNP.Outside.L_meta_115650

theorem PEqualNP.Outside.L_meta_115650 : (∃ rules : List PEqualNP.UniformTemplate.Rule, rules.length ≤ 39 ∧ PEqualNP.UniformTemplate.WellFormed 2 true rules = true ∧ PEqualNP.UniformTemplate.rightTo 5 2 rules = true) :=
  ⟨PEqualNP.Outside.L_meta_115650.rules, PEqualNP.Outside.L_meta_115650.short, PEqualNP.Outside.L_meta_115650.formed, PEqualNP.Outside.L_meta_115650.right⟩

import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2911

theorem tri_aux {L : Finset (Fin 3)} (hL : L.card ≤ 2) {a b c : Fin 3} (ha : a ∈ L) (hb : b ∈ L)
    (hc : c ∈ L) : a = b ∨ a = c ∨ b = c := by
  by_contra h
  push_neg at h
  obtain ⟨h1, h2, h3⟩ := h
  have hs : ({a, b, c} : Finset (Fin 3)) ⊆ L := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have h' := Finset.card_le_card hs
  rw [Finset.card_eq_three.mpr ⟨a, b, c, h1, h2, h3, rfl⟩] at h'
  omega

theorem maj_two {L : Finset (Fin 3)} (hL : L.card ≤ 2) {a b c : Fin 3} (ha : a ∈ L) (hb : b ∈ L)
    (hc : c ∈ L) :
    ((if a = b then a else c) = a ∧ (if a = b then a else c) = b) ∨
    ((if a = b then a else c) = a ∧ (if a = b then a else c) = c) ∨
    ((if a = b then a else c) = b ∧ (if a = b then a else c) = c) := by
  by_cases hab : a = b
  · left
    simp [hab]
  · rw [if_neg hab]
    rcases tri_aux hL ha hb hc with h | h | h
    · exact absurd h hab
    · right; left; exact ⟨h.symm, rfl⟩
    · right; right; exact ⟨h.symm, rfl⟩

theorem pick3 {α β : Type*} (R : α → β → Prop) (a1 a2 a3 A : α) (b1 b2 b3 B : β)
    (hA : (A = a1 ∧ A = a2) ∨ (A = a1 ∧ A = a3) ∨ (A = a2 ∧ A = a3))
    (hB : (B = b1 ∧ B = b2) ∨ (B = b1 ∧ B = b3) ∨ (B = b2 ∧ B = b3))
    (h1 : R a1 b1) (h2 : R a2 b2) (h3 : R a3 b3) : R A B := by
  rcases hA with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  rcases hB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption

def bv (b : Bool) : Fin 3 := if b then 1 else 0

def mj {V : Type*} (f g k : V → Fin 3) : V → Fin 3 := fun z => if f z = g z then f z else k z

def mb {n : ℕ} (f g k : Fin n → Bool) : Fin n → Bool := fun z => if f z = g z then f z else k z

theorem bv_mj (a b c : Bool) :
    (if bv a = bv b then bv a else bv c) = bv (if a = b then a else c) := by
  cases a <;> cases b <;> cases c <;> decide

section P1

variable {n q : ℕ} {V E : Type*} [DecidableEq E]
  (levels : V → Finset (Fin 3)) (inl : Fin n → V) (u v : Fin q → V) (base : Fin q → Finset ℤ)
  (tag : Fin q → Option E)

def Vd (A : Finset E) (x : Fin n → Bool) (h : V → Fin 3) : Prop :=
  (∀ j, h j ∈ levels j) ∧ (∀ i, h (inl i) = bv (x i)) ∧
  ∀ j, ((h (v j)).val : ℤ) - (h (u j)).val ∈ base j ∨
    (h (v j) = h (u j) ∧ ∃ e, tag j = some e ∧ e ∉ A)

theorem vd_mono {A B : Finset E} (hAB : A ⊆ B) {x : Fin n → Bool} {h : V → Fin 3}
    (hv : Vd levels inl u v base tag B x h) : Vd levels inl u v base tag A x h := by
  refine ⟨hv.1, hv.2.1, fun j => ?_⟩
  rcases hv.2.2 j with h1 | ⟨h1, e, he, heB⟩
  · exact Or.inl h1
  · exact Or.inr ⟨h1, e, he, fun heA => heB (hAB heA)⟩

theorem vd_maj (hL : ∀ z, (levels z).card ≤ 2) (A : Finset E) {x1 x2 x3 : Fin n → Bool}
    {f1 f2 f3 : V → Fin 3}
    (h1 : Vd levels inl u v base tag A x1 f1) (h2 : Vd levels inl u v base tag A x2 f2)
    (h3 : Vd levels inl u v base tag A x3 f3) :
    Vd levels inl u v base tag A (mb x1 x2 x3) (mj f1 f2 f3) := by
  refine ⟨fun z => ?_, fun i => ?_, fun j => ?_⟩
  · unfold mj
    split_ifs
    · exact h1.1 z
    · exact h3.1 z
  · simp only [mj, mb, h1.2.1 i, h2.2.1 i, h3.2.1 i]
    exact bv_mj _ _ _
  · exact pick3 (fun a b => ((b.val : ℤ) - a.val ∈ base j ∨ (b = a ∧ ∃ e, tag j = some e ∧ e ∉ A)))
      _ _ _ _ _ _ _ _
      (maj_two (hL _) (h1.1 _) (h2.1 _) (h3.1 _)) (maj_two (hL _) (h1.1 _) (h2.1 _) (h3.1 _))
      (h1.2.2 j) (h2.2.2 j) (h3.2.2 j)

theorem vd_strict (htag : ∀ j e, tag j = some e → ∀ d, d ∈ base j ↔ d.natAbs = 1)
    {e : E} {x : Fin n → Bool} {f : V → Fin 3} (hf : Vd levels inl u v base tag {e} x f)
    {j : Fin q} (hj : tag j = some e) : (((f (v j)).val : ℤ) - (f (u j)).val).natAbs = 1 := by
  rcases hf.2.2 j with hd | ⟨_, e', he', hn⟩
  · exact (htag j e hj _).1 hd
  · rw [hj] at he'
    cases he'
    simp at hn

theorem fin_core : ∀ a1 a2 a3 a4 b1 b2 b3 b4 : Fin 3,
    (a1 = a2 ∨ a1 = a3 ∨ a2 = a3) → (a1 = a2 ∨ a1 = a4 ∨ a2 = a4) →
    (a3 = a2 ∨ a3 = a4 ∨ a2 = a4) →
    (b1 = b2 ∨ b1 = b3 ∨ b2 = b3) → (b1 = b2 ∨ b1 = b4 ∨ b2 = b4) →
    (b3 = b2 ∨ b3 = b4 ∨ b2 = b4) →
    (((b1.val : ℤ) - a1.val).natAbs = 1) → (((b3.val : ℤ) - a3.val).natAbs = 1) →
    (((b4.val : ℤ) - a4.val).natAbs = 1) →
    (if b1 = b2 then b1 else b3) = (if a1 = a2 then a1 else a3) →
    ((((if b1 = b2 then b1 else b4).val : ℤ) - (if a1 = a2 then a1 else a4).val).natAbs = 1) →
    ((((if b3 = b2 then b3 else b4).val : ℤ) - (if a3 = a2 then a3 else a4).val).natAbs = 1) →
    False := by
  intro a1 a2 a3 a4 b1 b2 b3 b4 t1 t2 t3 t4 t5 t6 d1 d3 d4 he d5 d6
  have ha1 := a1.isLt
  have ha2 := a2.isLt
  have ha3 := a3.isLt
  have ha4 := a4.isLt
  have hb1 := b1.isLt
  have hb2 := b2.isLt
  have hb3 := b3.isLt
  have hb4 := b4.isLt
  rw [Int.natAbs_eq_iff] at d1 d3 d4 d5 d6
  split_ifs at he d5 d6 <;> simp only [Fin.ext_iff] at * <;> omega

theorem coreA (hL : ∀ z, (levels z).card ≤ 2)
    (htag : ∀ j e, tag j = some e → ∀ d, d ∈ base j ↔ d.natAbs = 1)
    (e : E) (a b : Fin n)
    (H0 : ∀ x, ∃ h, Vd levels inl u v base tag ∅ x h)
    (H1 : ∀ x, x a = true → x b = true → ∀ h, ¬ Vd levels inl u v base tag {e} x h)
    (p q w : Fin n → Bool)
    (hp : ∀ h, Vd levels inl u v base tag ∅ p h → Vd levels inl u v base tag {e} p h)
    (hq : ∀ h, Vd levels inl u v base tag ∅ q h → Vd levels inl u v base tag {e} q h)
    (hw : ∀ h, Vd levels inl u v base tag ∅ w h → Vd levels inl u v base tag {e} w h)
    (pa : p a = true) (pb : p b = false) (qa : q a = false) (qb : q b = true)
    (wa : w a = false) (wb : w b = false) : False := by
  obtain ⟨x2, hx2⟩ : ∃ x2 : Fin n → Bool, ∀ i,
      x2 i = if i = a ∨ i = b then true else (if p i = w i then q i else p i) := ⟨_, fun _ => rfl⟩
  have bA : ∀ P Q W : Bool, (if P = (if P = W then Q else P) then P else W) = P := by decide
  have bB : ∀ P Q W : Bool, (if Q = (if P = W then Q else P) then Q else W) = Q := by decide
  have x2a : x2 a = true := by rw [hx2]; simp
  have x2b : x2 b = true := by rw [hx2]; simp
  have e1 : mb p x2 w = p := by
    funext i
    simp only [mb]
    by_cases hi : i = a ∨ i = b
    · rcases hi with rfl | rfl
      · rw [x2a, pa]; simp
      · rw [x2b, pb, wb]; simp
    · rw [hx2, if_neg hi]; exact bA _ _ _
  have e2 : mb q x2 w = q := by
    funext i
    simp only [mb]
    by_cases hi : i = a ∨ i = b
    · rcases hi with rfl | rfl
      · rw [x2a, qa, wa]; simp
      · rw [x2b, qb]; simp
    · rw [hx2, if_neg hi]; exact bB _ _ _
  obtain ⟨h1, hh1⟩ := H0 p
  obtain ⟨h3, hh3⟩ := H0 q
  obtain ⟨k, hk⟩ := H0 w
  obtain ⟨h2, hh2⟩ := H0 x2
  have hm := vd_maj levels inl u v base tag hL ∅ hh1 hh2 hh3
  have hXa : mb p x2 q a = true := by simp [mb, x2a, pa]
  have hXb : mb p x2 q b = true := by simp [mb, x2b, pb, qb]
  have hnot := H1 _ hXa hXb (mj h1 h2 h3)
  obtain ⟨j, hj⟩ : ∃ j, ¬ ((((mj h1 h2 h3) (v j)).val : ℤ) - ((mj h1 h2 h3) (u j)).val ∈ base j ∨
      ((mj h1 h2 h3) (v j) = (mj h1 h2 h3) (u j) ∧
        ∃ e', tag j = some e' ∧ e' ∉ ({e} : Finset E))) := by
    by_contra hc
    apply hnot
    refine ⟨hm.1, hm.2.1, fun j => ?_⟩
    by_contra hj
    exact hc ⟨j, hj⟩
  rcases hm.2.2 j with hd | ⟨heq, e', hte', -⟩
  · exact hj (Or.inl hd)
  have hte : tag j = some e := by
    by_cases hne : e' = e
    · rw [← hne]; exact hte'
    · exact absurd (Or.inr ⟨heq, e', hte', by simpa using hne⟩) hj
  have s1 := vd_strict levels inl u v base tag htag (hp h1 hh1) hte
  have s3 := vd_strict levels inl u v base tag htag (hq h3 hh3) hte
  have s4 := vd_strict levels inl u v base tag htag (hw k hk) hte
  have hm' := vd_maj levels inl u v base tag hL ∅ hh1 hh2 hk
  rw [e1] at hm'
  have s5 := vd_strict levels inl u v base tag htag (hp _ hm') hte
  have hm'' := vd_maj levels inl u v base tag hL ∅ hh3 hh2 hk
  rw [e2] at hm''
  have s6 := vd_strict levels inl u v base tag htag (hq _ hm'') hte
  have Lu := hL (u j)
  have Lv := hL (v j)
  exact fin_core (h1 (u j)) (h2 (u j)) (h3 (u j)) (k (u j)) (h1 (v j)) (h2 (v j)) (h3 (v j)) (k (v j))
    (tri_aux Lu (hh1.1 _) (hh2.1 _) (hh3.1 _)) (tri_aux Lu (hh1.1 _) (hh2.1 _) (hk.1 _))
    (tri_aux Lu (hh3.1 _) (hh2.1 _) (hk.1 _))
    (tri_aux Lv (hh1.1 _) (hh2.1 _) (hh3.1 _)) (tri_aux Lv (hh1.1 _) (hh2.1 _) (hk.1 _))
    (tri_aux Lv (hh3.1 _) (hh2.1 _) (hk.1 _))
    s1 s3 s4 heq s5 s6

end P1

def flp {n : ℕ} (a : Fin n) (x : Fin n → Bool) : Fin n → Bool := fun i => if i = a then !x i else x i

theorem flp_flp {n : ℕ} (a : Fin n) (x : Fin n → Bool) : flp a (flp a x) = x := by
  funext i
  unfold flp
  split_ifs <;> simp

theorem card_half {n : ℕ} (P : (Fin n → Bool) → Prop) [DecidablePred P] (a : Fin n)
    (hP : ∀ x, P (flp a x) ↔ ¬ P x) :
    (Finset.univ.filter P).card = 2 ^ (n - 1) := by
  have h1 : (Finset.univ.filter P).card = (Finset.univ.filter (fun x => ¬ P x)).card := by
    apply Finset.card_nbij' (flp a) (flp a)
    · intro x hx
      simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_setOf_eq] at hx ⊢
      exact fun h => (hP x).1 h hx
    · intro x hx
      simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_setOf_eq] at hx ⊢
      exact (hP x).2 hx
    · intro x _
      exact flp_flp a x
    · intro x _
      exact flp_flp a x
  have h2 : (Finset.univ.filter P).card + (Finset.univ.filter (fun x => ¬ P x)).card =
      (Finset.univ : Finset (Fin n → Bool)).card := by
    first
      | exact Finset.filter_card_add_filter_neg_card_eq_card P
      | exact Finset.card_filter_add_card_filter_not P
      | (rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter_neg _ _ P),
          Finset.filter_union_filter_neg_eq])
      | (rw [← Finset.card_union_eq_card_add_card.2 (Finset.disjoint_filter_filter_neg _ _ P),
          Finset.filter_union_filter_neg_eq])
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h2
  have hn := a.pos
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [pow_succ] at h2
  simp only [Nat.add_sub_cancel]
  omega

def off {n : ℕ} (a : Fin n) : Finset (Fin n → Bool) := Finset.univ.filter (fun x => x a = false)

def dif {n : ℕ} (a b : Fin n) : Finset (Fin n → Bool) := Finset.univ.filter (fun x => x a ≠ x b)

def cls {n : ℕ} (a b : Fin n) (S : Finset (Fin n → Bool)) : Prop :=
  S = off a ∨ S = off b ∨ S = dif a b

theorem card_off {n : ℕ} (a : Fin n) : (off a).card = 2 ^ (n - 1) := by
  apply card_half _ a
  intro x
  simp only [flp, if_pos rfl]
  cases x a <;> simp

theorem card_dif {n : ℕ} (a b : Fin n) (hab : a ≠ b) : (dif a b).card = 2 ^ (n - 1) := by
  apply card_half _ b
  intro x
  simp only [flp, if_pos rfl, if_neg hab]
  cases x a <;> cases x b <;> simp

theorem cls_symm {n : ℕ} {a b : Fin n} {S : Finset (Fin n → Bool)} (h : cls a b S) : cls b a S := by
  have hd : dif a b = dif b a := by
    ext x
    simp [dif, ne_comm]
  rcases h with h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr (h.trans hd))

theorem cls_of {n : ℕ} (a b : Fin n) (hab : a ≠ b) (S : Finset (Fin n → Bool))
    (hsub : ∀ x ∈ S, x a = false ∨ x b = false) (hcard : S.card = 2 ^ (n - 1))
    (hmiss : ¬ ((∃ p ∈ S, p a = true ∧ p b = false) ∧ (∃ q ∈ S, q a = false ∧ q b = true) ∧
      (∃ w ∈ S, w a = false ∧ w b = false))) : cls a b S := by
  by_cases h1 : ∃ p ∈ S, p a = true ∧ p b = false
  · by_cases h2 : ∃ q ∈ S, q a = false ∧ q b = true
    · have h3 : ¬ ∃ w ∈ S, w a = false ∧ w b = false := fun h3 => hmiss ⟨h1, h2, h3⟩
      right; right
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        simp only [dif, Finset.mem_filter, Finset.mem_univ, true_and]
        intro he
        rcases hsub x hx with hx' | hx'
        · exact h3 ⟨x, hx, hx', he ▸ hx'⟩
        · exact h3 ⟨x, hx, he.trans hx', hx'⟩
      · rw [card_dif a b hab, hcard]
    · right; left
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        simp only [off, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hsub x hx with hx' | hx'
        · cases hb : x b
          · rfl
          · exact absurd ⟨x, hx, hx', hb⟩ h2
        · exact hx'
      · rw [card_off, hcard]
  · left
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [off, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hsub x hx with hx' | hx'
      · exact hx'
      · cases ha : x a
        · rfl
        · exact absurd ⟨x, hx, ha, hx'⟩ h1
    · rw [card_off, hcard]

theorem two_cls {n : ℕ} {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {S : Finset (Fin n → Bool)} (h1 : cls a b S) (h2 : cls a c S) : S = off a := by
  rcases h1 with h1 | h1 | h1
  · exact h1
  all_goals rcases h2 with h2 | h2 | h2
  all_goals first
    | exact h2
    | (exfalso
       have E := h1.symm.trans h2
       first
        | (have X := congrArg (fun T => (fun _ => false : Fin n → Bool) ∈ T) E
           simp [off, dif] at X
           done)
        | (have X := congrArg (fun T => (fun i => decide (i = b) : Fin n → Bool) ∈ T) E
           simp [off, dif, hab, hac, hbc, hab.symm, hac.symm, hbc.symm] at X
           done)
        | (have X := congrArg (fun T => (fun i => decide (i = c) : Fin n → Bool) ∈ T) E
           simp [off, dif, hab, hac, hbc, hab.symm, hac.symm, hbc.symm] at X
           done))

theorem off_ne {n : ℕ} {a b : Fin n} (hab : a ≠ b) : off a ≠ off b := by
  intro E
  have X := congrArg (fun T => (fun i => decide (i = b) : Fin n → Bool) ∈ T) E
  simp [off, hab, hab.symm] at X

theorem alpha_star {n : ℕ} (A : Finset {ij : Fin n × Fin n // ij.1 < ij.2}) (a : Fin n)
    (e0 : {ij : Fin n × Fin n // ij.1 < ij.2}) (he0 : e0 ∈ A)
    (hA : ∀ e ∈ A, e.val.1 = a ∨ e.val.2 = a)
    {_ : DecidablePred (fun S : Finset (Fin n) => ∀ e ∈ A, e.val.1 ∉ S ∨ e.val.2 ∉ S)} :
    ((Finset.univ : Finset (Finset (Fin n))).filter
      (fun S => ∀ e ∈ A, e.val.1 ∉ S ∨ e.val.2 ∉ S)).sup Finset.card = n - 1 := by
  apply le_antisymm
  · apply Finset.sup_le
    intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    obtain ⟨z, hz⟩ : ∃ z, z ∉ S := by
      rcases hS e0 he0 with h | h
      · exact ⟨_, h⟩
      · exact ⟨_, h⟩
    have hsub : S ⊆ Finset.univ.erase z := by
      intro y hy
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      rintro rfl
      exact hz hy
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at this
    exact this
  · have hmem : Finset.univ.erase a ∈ (Finset.univ : Finset (Finset (Fin n))).filter
        (fun S => ∀ e ∈ A, e.val.1 ∉ S ∨ e.val.2 ∉ S) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro e he
      rcases hA e he with h | h
      · left; simp [h]
      · right; simp [h]
    have := Finset.le_sup (f := Finset.card) hmem
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at this
    exact this

theorem mem_filter' {α : Type*} {p : α → Prop} {inst : DecidablePred p} {s : Finset α} {a : α} :
    a ∈ @Finset.filter α p inst s ↔ a ∈ s ∧ p a := Finset.mem_filter

theorem ite_bv (b : Bool) {inst : Decidable (b = true)} : @ite (Fin 3) (b = true) inst 1 0 = bv b := by
  cases b
  · rw [if_neg (by simp)]; rfl
  · rw [if_pos rfl]; rfl

theorem card_filter_eq_iff {α : Type*} {F : Fintype α} (P Q : α → Prop) {iP : DecidablePred P}
    {iQ : DecidablePred Q} (hPQ : ∀ a, P a → Q a) :
    (Finset.univ.filter P).card = (Finset.univ.filter Q).card ↔ ∀ a, Q a → P a := by
  have hsub : Finset.univ.filter P ⊆ Finset.univ.filter Q := fun z hz =>
    mem_filter'.2 ⟨Finset.mem_univ _, hPQ z (mem_filter'.1 hz).2⟩
  constructor
  · intro hc a hq
    have heq := Finset.eq_of_subset_of_card_le hsub hc.ge
    have hm : a ∈ Finset.univ.filter Q := mem_filter'.2 ⟨Finset.mem_univ _, hq⟩
    rw [← heq] at hm
    exact (mem_filter'.1 hm).2
  · intro h
    apply le_antisymm (Finset.card_le_card hsub)
    apply Finset.card_le_card
    intro z hz
    exact mem_filter'.2 ⟨Finset.mem_univ _, h z (mem_filter'.1 hz).2⟩

theorem card_filter_eq_iff2 {α : Type*} {F : Fintype α} (P Q R S : α → Prop) {iP : DecidablePred P}
    {iQ : DecidablePred Q} (hPR : ∀ a, P a ↔ R a) (hQS : ∀ a, Q a ↔ S a) (hRS : ∀ a, R a → S a) :
    (Finset.univ.filter P).card = (Finset.univ.filter Q).card ↔ ∀ a, S a → R a := by
  rw [card_filter_eq_iff P Q (fun a h => (hQS a).2 (hRS a ((hPR a).1 h)))]
  exact ⟨fun H a hs => (hPR a).1 (H a ((hQS a).2 hs)), fun H a hq => (hPR a).2 (H a ((hQS a).1 hq))⟩

theorem card_congr' {α : Type*} {F : Fintype α} (P Q : α → Prop) {iP : DecidablePred P}
    {iQ : DecidablePred Q} (h : ∀ a, P a ↔ Q a) :
    (Finset.univ.filter P).card = (Finset.univ.filter Q).card := by
  apply le_antisymm <;> apply Finset.card_le_card <;> intro z hz
  · exact mem_filter'.2 ⟨Finset.mem_univ _, (h z).1 (mem_filter'.1 hz).2⟩
  · exact mem_filter'.2 ⟨Finset.mem_univ _, (h z).2 (mem_filter'.1 hz).2⟩

theorem card_congr2 {α : Type*} {F1 F2 : Fintype α} (P Q : α → Prop) {iP : DecidablePred P}
    {iQ : DecidablePred Q} (h : ∀ a, P a ↔ Q a) :
    ((@Finset.univ α F1).filter P).card = ((@Finset.univ α F2).filter Q).card := by
  obtain rfl : F1 = F2 := Subsingleton.elim _ _
  exact card_congr' P Q h

theorem mem_univ' {α : Type*} {F : Fintype α} (a : α) : a ∈ @Finset.univ α F := Finset.mem_univ a

theorem other_mem {α : Type*} [DecidableEq α] {s : Finset α} {e : α} (he : e ∈ s)
    (hs : s.card ≠ 1) : ∃ f ∈ s, f ≠ e := by
  by_contra h
  push_neg at h
  exact hs (Finset.card_eq_one.2 ⟨e, Finset.eq_singleton_iff_unique_mem.2 ⟨he, h⟩⟩)

theorem vd_pair (n q : ℕ) {V E : Type*} [DecidableEq E]
    (levels : V → Finset (Fin 3)) (inl : Fin n → V) (u v : Fin q → V) (base : Fin q → Finset ℤ)
    (tag : Fin q → Option E) (e f : E) (x : Fin n → Bool) (h : V → Fin 3) :
    Vd levels inl u v base tag {e, f} x h ↔
      Vd levels inl u v base tag {e} x h ∧ Vd levels inl u v base tag {f} x h := by
  constructor
  · intro hv
    exact ⟨vd_mono levels inl u v base tag (by simp) hv, vd_mono levels inl u v base tag (by simp) hv⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1.1, h1.2.1, fun j => ?_⟩
    rcases h1.2.2 j with hd | ⟨heq, e1, he1, hn1⟩
    · exact Or.inl hd
    rcases h2.2.2 j with hd | ⟨_, e2, he2, hn2⟩
    · exact Or.inl hd
    rw [he1] at he2
    cases he2
    refine Or.inr ⟨heq, e1, he1, ?_⟩
    simp only [Finset.mem_singleton] at hn1 hn2
    simp [hn1, hn2]


theorem alpha_heads {n : ℕ} (A : Finset {ij : Fin n × Fin n // ij.1 < ij.2})
    (hd tl : {ij : Fin n × Fin n // ij.1 < ij.2} → Fin n)
    (hht : ∀ e ∈ A, (hd e = e.val.1 ∧ tl e = e.val.2) ∨ (hd e = e.val.2 ∧ tl e = e.val.1))
    (htl : ∀ e ∈ A, ∀ f ∈ A, tl e = tl f → e = f)
    (hth : ∀ e ∈ A, ∀ f ∈ A, tl e ≠ hd f)
    {_ : DecidablePred (fun S : Finset (Fin n) => ∀ e ∈ A, e.val.1 ∉ S ∨ e.val.2 ∉ S)} :
    ((Finset.univ : Finset (Finset (Fin n))).filter
      (fun S => ∀ e ∈ A, e.val.1 ∉ S ∨ e.val.2 ∉ S)).sup Finset.card =
      (Finset.univ \ A.image hd).card := by
  classical
  apply le_antisymm
  · apply Finset.sup_le
    intro S hS
    have hS' := (mem_filter'.1 hS).2
    have key : (A.image hd).card ≤ (Finset.univ \ S).card := by
      have hch : ∀ c ∈ A.image hd, ∃ e ∈ A, hd e = c := fun c hc => by
        simpa using hc
      choose ec hec1 hec2 using hch
      apply Finset.card_le_card_of_injOn
        (fun c => if h : c ∈ A.image hd then (if c ∈ S then tl (ec c h) else c) else c)
      · intro c hc
        simp only [Finset.mem_coe] at hc
        simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_univ, true_and, dif_pos hc]
        split_ifs with hcS
        · intro htS
          rcases hht _ (hec1 c hc) with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rcases hS' _ (hec1 c hc) with h | h
            · exact h (h1 ▸ (hec2 c hc).symm ▸ hcS)
            · exact h (h2 ▸ htS)
          · rcases hS' _ (hec1 c hc) with h | h
            · exact h (h2 ▸ htS)
            · exact h (h1 ▸ (hec2 c hc).symm ▸ hcS)
        · exact hcS
      · intro c hc d hd' hcd
        simp only [Finset.mem_coe] at hc hd'
        simp only [dif_pos hc, dif_pos hd'] at hcd
        split_ifs at hcd with h1 h2 h2
        · have := htl _ (hec1 c hc) _ (hec1 d hd') hcd
          rw [← hec2 c hc, ← hec2 d hd', this]
        · exact absurd (hcd.trans (hec2 d hd').symm) (hth _ (hec1 c hc) _ (hec1 d hd'))
        · exact absurd (hcd.symm.trans (hec2 c hc).symm) (hth _ (hec1 d hd') _ (hec1 c hc))
        · exact hcd
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
    have h2 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (A.image hd))
    have h3 := Finset.card_le_univ (A.image hd)
    have h4 := Finset.card_le_univ S
    omega
  · have hmem : Finset.univ \ A.image hd ∈ (Finset.univ : Finset (Finset (Fin n))).filter
        (fun S => ∀ e ∈ A, e.val.1 ∉ S ∨ e.val.2 ∉ S) := by
      refine mem_filter'.2 ⟨Finset.mem_univ _, fun e he => ?_⟩
      have hin : hd e ∈ A.image hd := Finset.mem_image_of_mem hd he
      rcases hht e he with ⟨h1, _⟩ | ⟨h1, _⟩
      · left; rw [← h1]; simp [hin]
      · right; rw [← h1]; simp [hin]
    exact Finset.le_sup (f := Finset.card) hmem

def idl (K : ℕ) (ord : List (Fin K × Fin K)) (w : Fin K → Fin 3) : Prop :=
  (∀ k, (w k).val ≤ 1) ∧ ∀ e ∈ ord, ((w e.2).val : ℤ) - (w e.1).val ∈ ({0, -1} : Finset ℤ)

instance idlDec (K : ℕ) (ord : List (Fin K × Fin K)) : DecidablePred (idl K ord) :=
  fun w => by unfold idl; infer_instance

def lift {K : ℕ} (e : Fin K × Fin K) : Fin (K+1) × Fin (K+1) := (e.1.castSucc, e.2.castSucc)

theorem card_two : Fintype.card {x : Fin 3 // x.val ≤ 1} = 2 := by decide

theorem iso_card (K : ℕ) (ord : List (Fin K × Fin K)) :
    Fintype.card {w : Fin (K+1) → Fin 3 // idl (K+1) (ord.map lift) w} =
      Fintype.card {w : Fin K → Fin 3 // idl K ord w} * 2 := by
  rw [← card_two, ← Fintype.card_prod]
  refine Fintype.card_congr
    { toFun := fun w => (⟨Fin.init w.1, fun k => w.2.1 _, fun e he => by
          have := w.2.2 (lift e) (List.mem_map_of_mem he)
          simpa [lift, Fin.init] using this⟩, ⟨w.1 (Fin.last K), w.2.1 _⟩)
      invFun := fun p => ⟨Fin.snoc p.1.1 p.2.1, fun k => by
          refine Fin.lastCases ?_ (fun j => ?_) k
          · simpa using p.2.2
          · simpa using p.1.2.1 j, fun e he => by
          obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
          simpa [lift] using p.1.2.2 e0 he0⟩
      left_inv := fun w => by
        apply Subtype.ext
        simp
      right_inv := fun p => by
        ext <;> simp }

def topEdges (K : ℕ) : List (Fin (K+1) × Fin (K+1)) :=
  (List.finRange K).map (fun k => (k.castSucc, Fin.last K))

theorem top_card (K : ℕ) (ord : List (Fin K × Fin K)) :
    Fintype.card {w : Fin (K+1) → Fin 3 // idl (K+1) (ord.map lift ++ topEdges K) w} =
      Fintype.card {w : Fin K → Fin 3 // idl K ord w} + 1 := by
  rw [← Fintype.card_option]
  have hone : ∀ w : Fin (K+1) → Fin 3, idl (K+1) (ord.map lift ++ topEdges K) w →
      w (Fin.last K) = 1 → ∀ k, w k = 1 := by
    intro w hw hl k
    refine Fin.lastCases hl (fun j => ?_) k
    have h1 := hw.2 (j.castSucc, Fin.last K) (List.mem_append_right _
      (List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩))
    have h2 := hw.1 j.castSucc
    simp only [hl, Finset.mem_insert, Finset.mem_singleton] at h1
    apply Fin.ext
    simp only [Fin.val_one] at h1 ⊢
    omega
  refine Fintype.card_congr
    { toFun := fun w => if h : w.1 (Fin.last K) = 1 then none else
          some ⟨Fin.init w.1, fun k => w.2.1 _, fun e he => by
            have := w.2.2 (lift e) (List.mem_append_left _ (List.mem_map_of_mem he))
            simpa [lift, Fin.init] using this⟩
      invFun := fun o => match o with
        | none => ⟨fun _ => 1, fun _ => by simp, fun e _ => by simp⟩
        | some w => ⟨Fin.snoc w.1 0, fun k => by
            refine Fin.lastCases ?_ (fun j => ?_) k
            · simp
            · simpa using w.2.1 j, fun e he => by
            rcases List.mem_append.1 he with he | he
            · obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
              simpa [lift] using w.2.2 e0 he0
            · obtain ⟨j, _, rfl⟩ := List.mem_map.1 he
              have := w.2.1 j
              simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_zero, Finset.mem_insert,
                Finset.mem_singleton]
              omega⟩
      left_inv := fun w => by
        by_cases h : w.1 (Fin.last K) = 1
        · simp only [h, dite_true]
          apply Subtype.ext
          funext k
          exact (hone w.1 w.2 h k).symm
        · simp only [h, dite_false]
          apply Subtype.ext
          have h0 : w.1 (Fin.last K) = 0 := by
            have := w.2.1 (Fin.last K)
            apply Fin.ext
            have h' : (w.1 (Fin.last K)).val ≠ 1 := fun e => h (Fin.ext e)
            simp only [Fin.val_zero]
            omega
          simp only
          conv_rhs => rw [← Fin.snoc_init_self w.1]
          rw [h0]
      right_inv := fun o => by
        rcases o with _ | w
        · simp
        · simp }

theorem poset : ∀ m, 1 ≤ m → ∃ K, ∃ ord : List (Fin K × Fin K),
    K ≤ 2 * Nat.log2 m ∧ ord.length ≤ K * K ∧
    Fintype.card {w : Fin K → Fin 3 // idl K ord w} = m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro hm
  rcases Nat.lt_or_ge m 2 with h2 | h2
  · refine ⟨0, [], by omega, by simp, ?_⟩
    have : m = 1 := by omega
    subst this
    rw [Fintype.card_eq_one_iff]
    exact ⟨⟨fun k => k.elim0, fun k => k.elim0, by simp⟩, fun w => Subtype.ext (funext fun k => k.elim0)⟩
  · obtain ⟨K, ord, hK, hl, hc⟩ := ih (m / 2) (by omega) (by omega)
    have hlog : Nat.log2 m = Nat.log2 (m / 2) + 1 := by
      rw [Nat.log2_def]
      simp [h2]
    rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
    · refine ⟨K+1, ord.map lift, by omega, ?_, ?_⟩
      · simp only [List.length_map]
        nlinarith
      · rw [iso_card, hc]
        omega
    · refine ⟨K+1+1, (ord.map lift).map lift ++ topEdges (K+1), by omega, ?_, ?_⟩
      · simp only [List.length_append, List.length_map, topEdges, List.length_finRange]
        nlinarith
      · rw [top_card, iso_card, hc]
        omega


def D (a b : Fin 3) : ℤ := (a.val : ℤ) - b.val

def loc (K : ℕ) (ord : List (Fin K × Fin K)) (A NA B NB : Fin 3) (rz : Bool)
    (x : Fin 3 × (Fin K → Fin 3)) : Prop :=
  D x.1 A ∈ ({0, 1} : Finset ℤ) ∧ D x.1 NB ∈ ({0, 1} : Finset ℤ) ∧ D x.1 1 ∈ ({0, -1} : Finset ℤ) ∧
    (D B x.1 ∈ ({-1, 1} : Finset ℤ) ∨ (B = x.1 ∧ rz = true)) ∧
    (∀ k, D (x.2 k) x.1 ∈ ({0, -1} : Finset ℤ) ∧ D (x.2 k) NA ∈ ({0, -1} : Finset ℤ) ∧
      D (x.2 k) B ∈ ({0, -1} : Finset ℤ)) ∧
    ∀ e ∈ ord, D (x.2 e.2) (x.2 e.1) ∈ ({0, -1} : Finset ℤ)

instance locDec (K : ℕ) (ord : List (Fin K × Fin K)) (A NA B NB : Fin 3) (rz : Bool) :
    DecidablePred (loc K ord A NA B NB rz) := fun x => by unfold loc; infer_instance

theorem loc_zero (K : ℕ) (ord : List (Fin K × Fin K)) (A NA B NB : Fin 3) (rz : Bool)
    (x : Fin 3 × (Fin K → Fin 3)) (hx : loc K ord A NA B NB rz x)
    (h0 : x.1 = 0 ∨ NA = 0 ∨ B = 0) : ∀ k, x.2 k = 0 := by
  intro k
  obtain ⟨_, _, _, _, hk, _⟩ := hx
  obtain ⟨a1, a2, a3⟩ := hk k
  simp only [D, Finset.mem_insert, Finset.mem_singleton] at a1 a2 a3
  apply Fin.ext
  rcases h0 with h0 | h0 | h0 <;> have hv := congrArg Fin.val h0 <;> simp only [Fin.val_zero] at hv ⊢ <;> omega

theorem card_L11 (K : ℕ) (ord : List (Fin K × Fin K)) (rz : Bool) :
    Fintype.card {x // loc K ord 1 0 1 0 rz x} = if rz then 1 else 0 := by
  have hu : ∀ x, loc K ord 1 0 1 0 rz x → x.1 = 1 ∧ rz = true := by
    intro x hx
    obtain ⟨a1, _, a3, a4, _, _⟩ := hx
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at a1 a3 a4
    have b := x.1.isLt
    have h1 : x.1 = 1 := Fin.ext (by simp at a1 a3 ⊢; omega)
    refine ⟨h1, ?_⟩
    rw [h1] at a4
    simp at a4
    exact a4
  cases rz with
  | false =>
    simp only [Bool.false_eq_true, if_false]
    rw [Fintype.card_eq_zero_iff]
    exact ⟨fun x => by simpa using (hu x.1 x.2).2⟩
  | true =>
    simp only [if_true]
    rw [Fintype.card_eq_one_iff]
    refine ⟨⟨(1, fun _ => 0), ?_⟩, fun x => ?_⟩
    · refine ⟨by simp [D], by simp [D], by simp [D], Or.inr ⟨rfl, rfl⟩, fun k => ⟨by simp [D], by simp [D], by simp [D]⟩,
        fun e _ => by simp [D]⟩
    · apply Subtype.ext
      have h1 := (hu x.1 x.2).1
      have h2 := loc_zero K ord 1 0 1 0 true x.1 x.2 (Or.inr (Or.inl rfl))
      ext
      · exact congrArg Fin.val h1
      · simp [h2]

theorem card_B0 (K : ℕ) (ord : List (Fin K × Fin K)) (A NA : Fin 3) (rz : Bool)
    (hA : (A = 1 ∧ NA = 0) ∨ (A = 0 ∧ NA = 1)) :
    Fintype.card {x // loc K ord A NA 0 1 rz x} = 1 := by
  rw [Fintype.card_eq_one_iff]
  have hu : ∀ x, loc K ord A NA 0 1 rz x → x.1 = 1 := by
    intro x hx
    obtain ⟨_, a2, a3, _, _, _⟩ := hx
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at a2 a3
    exact Fin.ext (by simp at a2 a3 ⊢; omega)
  refine ⟨⟨(1, fun _ => 0), ?_⟩, fun x => ?_⟩
  · rcases hA with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨by simp [D], by simp [D], by simp [D], Or.inl (by simp [D]), fun k => ⟨by simp [D], by simp [D], by simp [D]⟩,
        fun e _ => by simp [D]⟩
    · exact ⟨by simp [D], by simp [D], by simp [D], Or.inl (by simp [D]), fun k => ⟨by simp [D], by simp [D], by simp [D]⟩,
        fun e _ => by simp [D]⟩
  · apply Subtype.ext
    have h1 := hu x.1 x.2
    have h2 := loc_zero K ord A NA 0 1 rz x.1 x.2 (Or.inr (Or.inr rfl))
    ext
    · exact congrArg Fin.val h1
    · simp [h2]

theorem card_L01 (K : ℕ) (ord : List (Fin K × Fin K)) (rz : Bool) :
    Fintype.card {x // loc K ord 0 1 1 0 rz x} =
      if rz then Fintype.card {w : Fin K → Fin 3 // idl K ord w} + 1 else 1 := by
  have hle : ∀ x, loc K ord 0 1 1 0 rz x → x.1 = 0 ∨ (x.1 = 1 ∧ rz = true) := by
    intro x hx
    obtain ⟨_, _, a3, a4, _, _⟩ := hx
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at a3 a4
    have b := x.1.isLt
    rcases a4 with a4 | ⟨a4, a5⟩
    · left
      apply Fin.ext
      simp at a3 a4 ⊢
      omega
    · right
      exact ⟨a4.symm, a5⟩
  have w0 : loc K ord 0 1 1 0 rz (0, fun _ => 0) :=
    ⟨by simp [D], by simp [D], by simp [D], Or.inl (by simp [D]),
      fun k => ⟨by simp [D], by simp [D], by simp [D]⟩, fun e _ => by simp [D]⟩
  have z0 : ∀ x, loc K ord 0 1 1 0 rz x → x.1 = 0 → x = (0, fun _ => 0) := by
    intro x hx h0
    have h2 := loc_zero K ord 0 1 1 0 rz x hx (Or.inl h0)
    ext
    · exact congrArg Fin.val h0
    · simp [h2]
  cases rz with
  | false =>
    simp only [Bool.false_eq_true, if_false]
    rw [Fintype.card_eq_one_iff]
    refine ⟨⟨_, w0⟩, fun x => Subtype.ext ?_⟩
    rcases hle x.1 x.2 with h | ⟨_, h⟩
    · exact z0 x.1 x.2 h
    · exact absurd h (by simp)
  | true =>
    simp only [if_true]
    rw [← Fintype.card_option]
    refine Fintype.card_congr
      { toFun := fun x => if h : x.1.1 = 0 then none else
            some ⟨x.1.2, fun k => by
              have h1 : x.1.1 = 1 := by
                rcases hle x.1 x.2 with h' | ⟨h', _⟩
                · exact absurd h' h
                · exact h'
              have := (x.2.2.2.2.2.1 k).1
              rw [h1] at this
              simp only [D, Finset.mem_insert, Finset.mem_singleton] at this
              simp at this
              omega, fun e he => x.2.2.2.2.2.2 e he⟩
        invFun := fun o => match o with
          | none => ⟨_, w0⟩
          | some w => ⟨(1, w.1), by
              refine ⟨by simp [D], by simp [D], by simp [D], Or.inr ⟨rfl, rfl⟩, fun k => ?_,
                fun e he => w.2.2 e he⟩
              have := w.2.1 k
              simp only [D, Finset.mem_insert, Finset.mem_singleton]
              simp
              omega⟩
        left_inv := fun x => by
          by_cases h : x.1.1 = 0
          · simp only [h, dite_true]
            exact Subtype.ext (z0 x.1 x.2 h).symm
          · simp only [h, dite_false]
            apply Subtype.ext
            have h1 : x.1.1 = 1 := by
              rcases hle x.1 x.2 with h' | ⟨h', _⟩
              · exact absurd h' h
              · exact h'
            ext
            · simp [h1]
            · rfl
        right_inv := fun o => by
          rcases o with _ | w
          · simp
          · simp }


abbrev Bk (K : ℕ) := Fin 4 ⊕ Fin K
abbrev LV (K : ℕ) := Fin 2 ⊕ Bk K
abbrev CT (K L : ℕ) := Fin 6 ⊕ (Fin K × Fin 3) ⊕ Fin L

def lu {K : ℕ} (ord : List (Fin K × Fin K)) : CT K ord.length → LV K
  | .inl c => (![.inl 1, .inl 0, .inl 1, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)] : Fin 6 → LV K) c
  | .inr (.inl (_, j)) => (![.inr (.inl 3), .inr (.inl 0), .inl 0] : Fin 3 → LV K) j
  | .inr (.inr l) => .inr (.inr (ord.get l).1)

def lv {K : ℕ} (ord : List (Fin K × Fin K)) : CT K ord.length → LV K
  | .inl c => (![.inr (.inl 0), .inr (.inl 1), .inr (.inl 3), .inr (.inl 3), .inr (.inl 3), .inl 0] :
      Fin 6 → LV K) c
  | .inr (.inl (k, _)) => .inr (.inr k)
  | .inr (.inr l) => .inr (.inr (ord.get l).2)

def lb {K L : ℕ} : CT K L → Finset ℤ
  | .inl c => (![{-1, 1}, {-1, 1}, {0, 1}, {0, 1}, {0, -1}, {-1, 1}] : Fin 6 → Finset ℤ) c
  | .inr _ => {0, -1}

def ltg {K L : ℕ} (c : CT K L) : Bool := decide (c = .inl 5)

def lev {K : ℕ} : Bk K → Finset (Fin 3)
  | .inl c => (![{0, 1}, {0, 1}, {1}, {0, 1}] : Fin 4 → Finset (Fin 3)) c
  | .inr _ => {0, 1}

def lcond {K : ℕ} (ord : List (Fin K × Fin K)) (f : LV K → Fin 3) (inA : Bool)
    (c : CT K ord.length) : Prop :=
  D (f (lv ord c)) (f (lu ord c)) ∈ lb c ∨ (f (lv ord c) = f (lu ord c) ∧ ltg c = true ∧ inA = false)

def lp {K : ℕ} (ord : List (Fin K × Fin K)) (xh xt : Fin 3) (inA : Bool) (w : Bk K → Fin 3) : Prop :=
  (∀ b, w b ∈ lev b) ∧ ∀ c, lcond ord (Sum.elim ![xh, xt] w) inA c

theorem lc_un {K : ℕ} {ord : List (Fin K × Fin K)} {f : LV K → Fin 3} {inA : Bool}
    {c : CT K ord.length} (H : lcond ord f inA c) (hc : c ≠ .inl 5) :
    D (f (lv ord c)) (f (lu ord c)) ∈ lb c := by
  rcases H with H | ⟨_, H, _⟩
  · exact H
  · simp [ltg, hc] at H

theorem neg_forced : ∀ a x t : Fin 3, (x = 0 ∧ t = 1 ∨ x = 1 ∧ t = 0) →
    D a x ∈ ({-1, 1} : Finset ℤ) → a ∈ ({0, 1} : Finset (Fin 3)) → a = t := by
  decide

open Classical in
theorem local_card {K : ℕ} (ord : List (Fin K × Fin K)) (xh nh xt nt : Fin 3) (inA : Bool)
    (hh : xh = 0 ∧ nh = 1 ∨ xh = 1 ∧ nh = 0) (ht : xt = 0 ∧ nt = 1 ∨ xt = 1 ∧ nt = 0) :
    Fintype.card {w // lp ord xh xt inA w} = Fintype.card {y // loc K ord xt nt xh nh (!inA) y} := by
  have fna : ∀ w, lp ord xh xt inA w → w (.inl 0) = nt := by
    intro w hw
    have h0 := lc_un (hw.2 (.inl 0)) (by simp)
    have l0 := hw.1 (.inl 0)
    change D (w (.inl 0)) xt ∈ ({-1, 1} : Finset ℤ) at h0
    change w (.inl 0) ∈ ({0, 1} : Finset (Fin 3)) at l0
    exact neg_forced _ _ _ ht h0 l0
  have fnb : ∀ w, lp ord xh xt inA w → w (.inl 1) = nh := by
    intro w hw
    have h0 := lc_un (hw.2 (.inl 1)) (by simp)
    have l0 := hw.1 (.inl 1)
    change D (w (.inl 1)) xh ∈ ({-1, 1} : Finset ℤ) at h0
    change w (.inl 1) ∈ ({0, 1} : Finset (Fin 3)) at l0
    exact neg_forced _ _ _ hh h0 l0
  have fone : ∀ w, lp ord xh xt inA w → w (.inl 2) = 1 := by
    intro w hw
    have l0 := hw.1 (.inl 2)
    change w (.inl 2) ∈ ({1} : Finset (Fin 3)) at l0
    simpa using l0
  refine Fintype.card_congr
    { toFun := fun w => ⟨(w.1 (.inl 3), fun k => w.1 (.inr k)), by
        have H := w.2.2
        have ea := fna w.1 w.2
        have eb := fnb w.1 w.2
        have e1 := fone w.1 w.2
        refine ⟨?_, ?_, ?_, ?_, fun k => ⟨?_, ?_, ?_⟩, fun e he => ?_⟩
        · exact lc_un (H (.inl 2)) (by simp)
        · have := lc_un (H (.inl 3)) (by simp)
          change D (w.1 (.inl 3)) (w.1 (.inl 1)) ∈ ({0, 1} : Finset ℤ) at this
          rw [eb] at this
          exact this
        · have := lc_un (H (.inl 4)) (by simp)
          change D (w.1 (.inl 3)) (w.1 (.inl 2)) ∈ ({0, -1} : Finset ℤ) at this
          rw [e1] at this
          exact this
        · rcases H (.inl 5) with h5 | ⟨h5, _, h6⟩
          · exact Or.inl h5
          · right
            refine ⟨h5, ?_⟩
            rw [h6]
            rfl
        · exact lc_un (H (.inr (.inl (k, 0)))) (by simp)
        · have := lc_un (H (.inr (.inl (k, 1)))) (by simp)
          change D (w.1 (.inr k)) (w.1 (.inl 0)) ∈ ({0, -1} : Finset ℤ) at this
          rw [ea] at this
          exact this
        · exact lc_un (H (.inr (.inl (k, 2)))) (by simp)
        · obtain ⟨l, rfl⟩ := List.mem_iff_get.1 he
          exact lc_un (H (.inr (.inr l))) (by simp)⟩
      invFun := fun y => ⟨Sum.elim ![nt, nh, 1, y.1.1] y.1.2, by
        obtain ⟨l1, l2, l3, l4, l5, l6⟩ := y.2
        have hy1 : y.1.1.val ≤ 1 := by
          simp only [D, Finset.mem_insert, Finset.mem_singleton] at l3
          simp at l3
          omega
        have hz : ∀ k, (y.1.2 k).val ≤ 1 := by
          intro k
          have := (l5 k).1
          simp only [D, Finset.mem_insert, Finset.mem_singleton] at this
          omega
        refine ⟨fun b => ?_, fun c => ?_⟩
        · rcases b with b | k
          · fin_cases b
            · show nt ∈ ({0, 1} : Finset (Fin 3))
              rcases ht with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
            · show nh ∈ ({0, 1} : Finset (Fin 3))
              rcases hh with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
            · show (1 : Fin 3) ∈ ({1} : Finset (Fin 3))
              decide
            · show y.1.1 ∈ ({0, 1} : Finset (Fin 3))
              have : y.1.1 = 0 ∨ y.1.1 = 1 := by
                rcases Fin.lt_or_le y.1.1 1 with h | h
                · left; exact Fin.ext (by simp [Fin.lt_def] at h; omega)
                · right; exact Fin.ext (by simp [Fin.le_def] at h; omega)
              rcases this with h | h <;> simp [h]
          · show y.1.2 k ∈ ({0, 1} : Finset (Fin 3))
            have := hz k
            have : y.1.2 k = 0 ∨ y.1.2 k = 1 := by
              rcases Nat.lt_or_ge (y.1.2 k).val 1 with h | h
              · left; exact Fin.ext (by simp; omega)
              · right; exact Fin.ext (by simp; omega)
            rcases this with h | h <;> simp [h]
        · rcases c with c | ⟨k, j⟩ | l
          · fin_cases c
            · left
              show D nt xt ∈ ({-1, 1} : Finset ℤ)
              rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
            · left
              show D nh xh ∈ ({-1, 1} : Finset ℤ)
              rcases hh with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
            · exact Or.inl l1
            · exact Or.inl l2
            · exact Or.inl l3
            · rcases l4 with l4 | ⟨l4, l5'⟩
              · exact Or.inl l4
              · right
                refine ⟨l4, rfl, ?_⟩
                simpa using l5'
          · fin_cases j
            · exact Or.inl (l5 k).1
            · exact Or.inl (l5 k).2.1
            · exact Or.inl (l5 k).2.2
          · exact Or.inl (l6 _ (List.get_mem _ _))⟩
      left_inv := fun w => by
        apply Subtype.ext
        funext b
        rcases b with b | k
        · fin_cases b
          · exact (fna w.1 w.2).symm
          · exact (fnb w.1 w.2).symm
          · exact (fone w.1 w.2).symm
          · rfl
        · rfl
      right_inv := fun y => rfl }

theorem prod_count {n s : ℕ} {B : Type} [Fintype B] [DecidableEq B] (y : Fin n → Fin 3)
    (P : Fin s → (B → Fin 3) → Prop) [∀ k, DecidablePred (P k)] :
    Fintype.card {h : Fin n ⊕ (Fin s × B) → Fin 3 //
      (∀ i, h (.inl i) = y i) ∧ ∀ k, P k (fun b => h (.inr (k, b)))} =
      ∏ k, Fintype.card {w // P k w} := by
  rw [← Fintype.card_pi, ← Fintype.card_congr (Equiv.subtypePiEquivPi)]
  refine Fintype.card_congr
    { toFun := fun h => ⟨fun k b => h.1 (.inr (k, b)), h.2.2⟩
      invFun := fun g => ⟨Sum.elim y (fun kb => g.1 kb.1 kb.2), fun i => rfl, g.2⟩
      left_inv := fun h => by
        apply Subtype.ext
        funext v
        rcases v with i | ⟨k, b⟩
        · exact (h.2.1 i).symm
        · rfl
      right_inv := fun g => rfl }

def lval (m : ℕ) (xh xt inA : Bool) : ℕ :=
  if xh then (if xt then (if inA then 0 else 1) else (if inA then 1 else m + 1)) else 1

open Classical in
theorem loc_val {K : ℕ} (ord : List (Fin K × Fin K)) (m : ℕ)
    (hc : Fintype.card {w : Fin K → Fin 3 // idl K ord w} = m) (xh xt inA : Bool) :
    Fintype.card {w // lp ord (bv xh) (bv xt) inA w} = lval m xh xt inA := by
  rw [local_card ord (bv xh) (bv (!xh)) (bv xt) (bv (!xt)) inA
    (by cases xh <;> simp [bv]) (by cases xt <;> simp [bv])]
  cases xh <;> cases xt
  · exact card_B0 K ord _ _ _ (Or.inr ⟨rfl, rfl⟩)
  · exact card_B0 K ord _ _ _ (Or.inl ⟨rfl, rfl⟩)
  · have := card_L01 K ord (!inA)
    rw [hc] at this
    simp only [bv, lval] at this ⊢
    cases inA <;> simpa using this
  · have := card_L11 K ord (!inA)
    simp only [bv, lval] at this ⊢
    cases inA <;> simpa using this

theorem prod_pos_iff' {ι : Type} [Fintype ι] (f : ι → Nat) :
    0 < ∏ e, f e ↔ ∀ e, 0 < f e := by
  constructor
  · intro h e
    by_contra hc
    have h0 : f e = 0 := by omega
    have : ∏ e, f e = 0 := Finset.prod_eq_zero (Finset.mem_univ e) h0
    omega
  · intro h
    exact Finset.prod_pos (fun e _ => h e)

theorem prod_mod_one {ι : Type} [Fintype ι] (m : Nat) (hm : 2 ≤ m) (f : ι → Nat)
    (h : ∀ e, f e % m = 1) : (∏ e, f e) % m = 1 := by
  rw [Finset.prod_nat_mod]
  simp only [h, Finset.prod_const_one]
  exact Nat.mod_eq_of_lt (by omega)

theorem prod_eq_iff {ι : Type} [Fintype ι] [DecidableEq ι] (f g : ι → Nat) (hle : ∀ e, g e ≤ f e)
    (hpos : ∀ e, 0 < f e) : ∏ e, g e = ∏ e, f e ↔ ∀ e, g e = f e := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    obtain ⟨e0, he0⟩ := hc
    have hlt0 : g e0 < f e0 := lt_of_le_of_ne (hle e0) he0
    rw [← Finset.mul_prod_erase _ g (Finset.mem_univ e0),
      ← Finset.mul_prod_erase _ f (Finset.mem_univ e0)] at h
    have a1 : ∏ x ∈ Finset.univ.erase e0, g x ≤ ∏ x ∈ Finset.univ.erase e0, f x :=
      Finset.prod_le_prod (fun e _ => hle e)
    have a2 : 0 < ∏ x ∈ Finset.univ.erase e0, f x := Finset.prod_pos (fun e _ => hpos e)
    have a3 : g e0 * ∏ x ∈ Finset.univ.erase e0, g x ≤ g e0 * ∏ x ∈ Finset.univ.erase e0, f x :=
      Nat.mul_le_mul_left _ a1
    nlinarith
  · intro h
    exact Finset.prod_congr rfl (fun e _ => h e)

theorem card_supported {T : Type} [Fintype T] [DecidableEq T] (I : Finset T) :
    ((Finset.univ : Finset (T → Bool)).filter (fun x => ∀ v, v ∉ I → x v = false)).card =
      2 ^ I.card := by
  have e : {x : T → Bool // ∀ v, v ∉ I → x v = false} ≃ (I → Bool) :=
    { toFun := fun x i => x.1 i.1
      invFun := fun y => ⟨fun v => if h : v ∈ I then y ⟨v, h⟩ else false,
        fun v hv => by simp [hv]⟩
      left_inv := by
        intro x
        apply Subtype.ext
        funext v
        by_cases h : v ∈ I
        · simp [h]
        · simp [h, x.2 v h]
      right_inv := by
        intro y
        funext i
        simp }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_coe]


end PEqualNP.Outside.L_lib_2911

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_lib_2911 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n m : Nat, 2 ≤ m →
  let T := Fin n
  let X := T → Bool
  let Edge := {ij : T × T // ij.1 < ij.2}
  ∀ G : Finset Edge,
    let ind := fun (A : Finset Edge) (x : X) =>
      ∀ e ∈ A, x e.val.1 = false ∨ x e.val.2 = false
    let alpha := fun (A : Finset Edge) =>
      ((Finset.univ : Finset (Finset T)).filter (fun S =>
        ∀ e ∈ A, e.val.1 ∉ S ∨ e.val.2 ∉ S)).sup Finset.card
    let stay := fun (N : Finset Edge → X → Nat) (A : Finset Edge) =>
      ((Finset.univ : Finset X).filter (fun x => N A x = N ∅ x)).card
    let modular := fun (N : Finset Edge → X → Nat) =>
      ∀ A, A ⊆ G → ∀ x, ind A x → N A x % m = 1
    let host := fun (small : Bool) (N : Finset Edge → X → Nat) =>
      (∀ A, A ⊆ G → ∀ x, (0 < N A x ↔ ind A x)) ∧
      ∃ p q : Nat,
        let V := T ⊕ Fin p
        let cap := 64*(G.card+1)*(Nat.log2 m+1)^2
        ∃ (levels : V → Finset (Fin 3)) (u v : Fin q → V)
          (base : Fin q → Finset Int) (tag : Fin q → Option Edge),
          (∀ j, (levels j).card ≤ 2) ∧ (∀ j d, d ∈ base j → d.natAbs ≤ 1) ∧
          (∀ j e, tag j = some e → e ∈ G ∧ ∀ d, d ∈ base j ↔ d.natAbs = 1) ∧
          (small = true → p ≤ cap ∧ q ≤ cap ∧ ∀ e ∈ G, ∃! j, tag j = some e) ∧
          ∀ A, A ⊆ G → ∀ x, N A x =
            (Finset.univ.filter (fun h : V → Fin 3 =>
              (∀ j, h j ∈ levels j) ∧ (∀ i, h (.inl i) = (if x i then 1 else 0)) ∧
              ∀ j, ((h (v j)).val : Int)-(h (u j)).val ∈ base j ∨
                (h (v j) = h (u j) ∧ ∃ e, tag j = some e ∧ e ∉ A))).card
    let leaf := fun (i : T) =>
      (G.filter (fun e => e.val.1 = i ∨ e.val.2 = i)).card = 1
    let stars := ∀ e ∈ G, leaf e.val.1 ∨ leaf e.val.2
    ((∃ N, host false N ∧ ∀ A, A ⊆ G → A.card ≤ 2 → stay N A = 2^(alpha A)) → stars) ∧
    (stars → ∃ N, host true N ∧ modular N ∧ ∀ A, A ⊆ G → stay N A = 2^(alpha A)) := by
  intro n m hm
  dsimp only
  intro G
  refine ⟨fun hyp => ?_, fun hst => ?_⟩
  · obtain ⟨N, ⟨hpos, p, q, levels, u, v, base, tag, hlev, hbase, htag, -, hform⟩, hstay⟩ := hyp
    have PS : ∀ A, A ⊆ G → ∀ x : Fin n → Bool,
        (∃ h, PEqualNP.Outside.L_lib_2911.Vd levels Sum.inl u v base tag A x h) ↔
          (∀ e ∈ A, x e.val.1 = false ∨ x e.val.2 = false) := by
      intro A hA x
      rw [← hpos A hA x, hform A hA x, Finset.card_pos]
      constructor
      · rintro ⟨h, hh⟩
        exact ⟨h, PEqualNP.Outside.L_lib_2911.mem_filter'.2 ⟨PEqualNP.Outside.L_lib_2911.mem_univ' _,
          ⟨hh.1, fun i => (hh.2.1 i).trans (PEqualNP.Outside.L_lib_2911.ite_bv _).symm, hh.2.2⟩⟩⟩
      · rintro ⟨h, hh⟩
        have hh' := (PEqualNP.Outside.L_lib_2911.mem_filter'.1 hh).2
        exact ⟨h, hh'.1, fun i => (hh'.2.1 i).trans (PEqualNP.Outside.L_lib_2911.ite_bv _), hh'.2.2⟩
    have ST : ∀ A, A ⊆ G → ∀ x : Fin n → Bool, N A x = N ∅ x ↔
        (∀ h, PEqualNP.Outside.L_lib_2911.Vd levels Sum.inl u v base tag ∅ x h → PEqualNP.Outside.L_lib_2911.Vd levels Sum.inl u v base tag A x h) := by
      intro A hA x
      rw [hform A hA x, hform ∅ (Finset.empty_subset _) x]
      exact PEqualNP.Outside.L_lib_2911.card_filter_eq_iff2 _ _ _ _
        (fun h => ⟨fun hh => ⟨hh.1, fun i => (hh.2.1 i).trans (PEqualNP.Outside.L_lib_2911.ite_bv _), hh.2.2⟩,
          fun hh => ⟨hh.1, fun i => (hh.2.1 i).trans (PEqualNP.Outside.L_lib_2911.ite_bv _).symm, hh.2.2⟩⟩)
        (fun h => ⟨fun hh => ⟨hh.1, fun i => (hh.2.1 i).trans (PEqualNP.Outside.L_lib_2911.ite_bv _), hh.2.2⟩,
          fun hh => ⟨hh.1, fun i => (hh.2.1 i).trans (PEqualNP.Outside.L_lib_2911.ite_bv _).symm, hh.2.2⟩⟩)
        (fun h hh => PEqualNP.Outside.L_lib_2911.vd_mono levels Sum.inl u v base tag (Finset.empty_subset A) hh)
    have H0 : ∀ x, ∃ h, PEqualNP.Outside.L_lib_2911.Vd levels Sum.inl u v base tag ∅ x h := by
      intro x
      exact (PS ∅ (Finset.empty_subset _) x).2 (fun e he => absurd he (Finset.notMem_empty e))
    classical
    let SS : Finset {ij : Fin n × Fin n // ij.1 < ij.2} → Finset (Fin n → Bool) := fun A =>
      Finset.univ.filter (fun x =>
        ∀ h, PEqualNP.Outside.L_lib_2911.Vd levels Sum.inl u v base tag ∅ x h → PEqualNP.Outside.L_lib_2911.Vd levels Sum.inl u v base tag A x h)
    have memSS : ∀ A x, x ∈ SS A ↔
        ∀ h, PEqualNP.Outside.L_lib_2911.Vd levels Sum.inl u v base tag ∅ x h → PEqualNP.Outside.L_lib_2911.Vd levels Sum.inl u v base tag A x h := by
      intro A x
      simp [SS]
    have cardSS : ∀ A, A ⊆ G → A.card ≤ 2 → ∀ a : Fin n,
        ∀ e0 ∈ A, (∀ e ∈ A, e.val.1 = a ∨ e.val.2 = a) → (SS A).card = 2 ^ (n - 1) := by
      intro A hA hc a e0 he0 hAa
      have h1 := hstay A hA hc
      rw [PEqualNP.Outside.L_lib_2911.alpha_star A a e0 he0 hAa] at h1
      rw [← h1]
      exact PEqualNP.Outside.L_lib_2911.card_congr2 _ _ (fun x => (ST A hA x).symm)
    have hcls : ∀ e ∈ G, PEqualNP.Outside.L_lib_2911.cls e.val.1 e.val.2 (SS {e}) := by
      intro e he
      have heG : ({e} : Finset _) ⊆ G := Finset.singleton_subset_iff.2 he
      apply PEqualNP.Outside.L_lib_2911.cls_of e.val.1 e.val.2 (ne_of_lt e.property)
      · intro x hx
        obtain ⟨h, hh⟩ := H0 x
        exact (PS {e} heG x).1 ⟨h, (memSS _ _).1 hx h hh⟩ e (Finset.mem_singleton_self e)
      · exact cardSS {e} heG (by simp) e.val.1 e (Finset.mem_singleton_self e) (by simp)
      · rintro ⟨⟨p0, hp0, pa, pb⟩, ⟨q0, hq0, qa, qb⟩, ⟨w0, hw0, wa, wb⟩⟩
        refine PEqualNP.Outside.L_lib_2911.coreA levels Sum.inl u v base tag hlev (fun j e hj => (htag j e hj).2) e e.val.1 e.val.2 H0 ?_ p0 q0 w0
          ((memSS _ _).1 hp0) ((memSS _ _).1 hq0) ((memSS _ _).1 hw0) pa pb qa qb wa wb
        intro x hxa hxb h hh
        rcases (PS {e} heG x).1 ⟨h, hh⟩ e (Finset.mem_singleton_self e) with h' | h'
        · rw [hxa] at h'; exact Bool.noConfusion h'
        · rw [hxb] at h'; exact Bool.noConfusion h'
    have hsame : ∀ e ∈ G, ∀ f ∈ G, ∀ z : Fin n, (e.val.1 = z ∨ e.val.2 = z) →
        (f.val.1 = z ∨ f.val.2 = z) → SS {e} = SS {f} := by
      intro e he f hf z hez hfz
      have hpG : ({e, f} : Finset _) ⊆ G := by
        intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl <;> assumption
      have hc2 := cardSS {e, f} hpG (Finset.card_le_two) z e (by simp) (by
        intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl <;> assumption)
      have hce := cardSS {e} (Finset.singleton_subset_iff.2 he) (by simp) z e (by simp)
        (by intro y hy; rw [Finset.mem_singleton.1 hy]; exact hez)
      have hcf := cardSS {f} (Finset.singleton_subset_iff.2 hf) (by simp) z f (by simp)
        (by intro y hy; rw [Finset.mem_singleton.1 hy]; exact hfz)
      have hint : SS {e, f} = SS {e} ∩ SS {f} := by
        ext x
        simp only [Finset.mem_inter, memSS]
        constructor
        · intro H
          exact ⟨fun h hh => ((PEqualNP.Outside.L_lib_2911.vd_pair n q levels Sum.inl u v base tag e f x h).1 (H h hh)).1,
            fun h hh => ((PEqualNP.Outside.L_lib_2911.vd_pair n q levels Sum.inl u v base tag e f x h).1 (H h hh)).2⟩
        · rintro ⟨H1, H2⟩ h hh
          exact (PEqualNP.Outside.L_lib_2911.vd_pair n q levels Sum.inl u v base tag e f x h).2 ⟨H1 h hh, H2 h hh⟩
      rw [hint] at hc2
      have E1 : SS {e} ∩ SS {f} = SS {e} :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hc2, hce])
      have E2 : SS {e} ∩ SS {f} = SS {f} :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hc2, hcf])
      exact E1.symm.trans E2
    have hnb : ∀ e ∈ G, ∀ z : Fin n, (e.val.1 = z ∨ e.val.2 = z) →
        (G.filter (fun e => e.val.1 = z ∨ e.val.2 = z)).card ≠ 1 →
        ∃ f ∈ G, f ≠ e ∧ (f.val.1 = z ∨ f.val.2 = z) := by
      intro e he z hz hc
      obtain ⟨f, hf, hfe⟩ := PEqualNP.Outside.L_lib_2911.other_mem (Finset.mem_filter.2 ⟨he, hz⟩) hc
      rw [Finset.mem_filter] at hf
      exact ⟨f, hf.1, hfe, hf.2⟩
    have hoth : ∀ e ∈ G, ∀ f ∈ G, f ≠ e → ∀ z : Fin n, (e.val.1 = z ∨ e.val.2 = z) →
        (f.val.1 = z ∨ f.val.2 = z) → ∃ c, c ≠ e.val.1 ∧ c ≠ e.val.2 ∧ PEqualNP.Outside.L_lib_2911.cls z c (SS {f}) := by
      intro e he f hf hfe z hez hfz
      have hlt := e.property
      have hflt := f.property
      have hk : ¬ (f.val.1 = e.val.1 ∧ f.val.2 = e.val.2) :=
        fun hk => hfe (Subtype.ext (Prod.ext hk.1 hk.2))
      have hf1 := hcls f hf
      rcases hfz with h1 | h1
      · refine ⟨f.val.2, ?_, ?_, h1 ▸ hf1⟩ <;> intro h2 <;>
          simp only [Fin.ext_iff, Fin.lt_def] at hlt hflt hk h1 h2 hez <;> omega
      · refine ⟨f.val.1, ?_, ?_, PEqualNP.Outside.L_lib_2911.cls_symm (h1 ▸ hf1)⟩ <;> intro h2 <;>
          simp only [Fin.ext_iff, Fin.lt_def] at hlt hflt hk h1 h2 hez <;> omega
    by_contra hns
    push_neg at hns
    obtain ⟨e, he, ha, hb⟩ := hns
    obtain ⟨f, hf, hfe, hfz⟩ := hnb e he _ (Or.inl rfl) (by convert ha)
    obtain ⟨g, hg, hge, hgz⟩ := hnb e he _ (Or.inr rfl) (by convert hb)
    obtain ⟨c, hc1, hc2, hcf⟩ := hoth e he f hf hfe _ (Or.inl rfl) hfz
    obtain ⟨d, hd1, hd2, hdg⟩ := hoth e he g hg hge _ (Or.inr rfl) hgz
    have hab : e.val.1 ≠ e.val.2 := ne_of_lt e.property
    rw [← hsame e he f hf _ (Or.inl rfl) hfz] at hcf
    rw [← hsame e he g hg _ (Or.inr rfl) hgz] at hdg
    have E1 := PEqualNP.Outside.L_lib_2911.two_cls hab (Ne.symm hc1) (Ne.symm hc2) (hcls e he) hcf
    have E2 := PEqualNP.Outside.L_lib_2911.two_cls (Ne.symm hab) (Ne.symm hd2) (Ne.symm hd1) (PEqualNP.Outside.L_lib_2911.cls_symm (hcls e he)) hdg
    exact PEqualNP.Outside.L_lib_2911.off_ne hab (E1.symm.trans E2)
  · classical
    obtain ⟨K, ord, hK, hl, hc⟩ := PEqualNP.Outside.L_lib_2911.poset m (by omega)
    let lf : Fin n → Prop := fun i => (G.filter (fun e => e.val.1 = i ∨ e.val.2 = i)).card = 1
    let hdE : {ij : Fin n × Fin n // ij.1 < ij.2} → Fin n :=
      fun e => if lf e.val.1 then e.val.2 else e.val.1
    let tlE : {ij : Fin n × Fin n // ij.1 < ij.2} → Fin n :=
      fun e => if lf e.val.1 then e.val.1 else e.val.2
    have hht : ∀ e, (hdE e = e.val.1 ∧ tlE e = e.val.2) ∨ (hdE e = e.val.2 ∧ tlE e = e.val.1) := by
      intro e
      simp only [hdE, tlE]
      split_ifs <;> simp
    have hleaf : ∀ e ∈ G, lf (tlE e) := by
      intro e he
      simp only [tlE]
      split_ifs with h
      · exact h
      · rcases hst e he with h1 | h1
        · exact absurd (by convert h1) h
        · convert h1
    have huniq : ∀ t e f, lf t → e ∈ G → f ∈ G → (e.val.1 = t ∨ e.val.2 = t) →
        (f.val.1 = t ∨ f.val.2 = t) → e = f := by
      intro t e f ht he hf het hft
      obtain ⟨a, ha⟩ := Finset.card_eq_one.1 ht
      have he' : e ∈ G.filter (fun e => e.val.1 = t ∨ e.val.2 = t) := Finset.mem_filter.2 ⟨he, het⟩
      have hf' : f ∈ G.filter (fun e => e.val.1 = t ∨ e.val.2 = t) := Finset.mem_filter.2 ⟨hf, hft⟩
      rw [ha, Finset.mem_singleton] at he' hf'
      rw [he', hf']
    have htlend : ∀ e, e.val.1 = tlE e ∨ e.val.2 = tlE e := by
      intro e
      rcases hht e with ⟨_, h⟩ | ⟨_, h⟩
      · exact Or.inr h.symm
      · exact Or.inl h.symm
    have hhdend : ∀ e, e.val.1 = hdE e ∨ e.val.2 = hdE e := by
      intro e
      rcases hht e with ⟨h, _⟩ | ⟨h, _⟩
      · exact Or.inl h.symm
      · exact Or.inr h.symm
    have hne : ∀ e, hdE e ≠ tlE e := by
      intro e
      have := ne_of_lt e.property
      rcases hht e with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; exact this
      · rw [h1, h2]; exact this.symm
    let s := G.card
    let eG : ↥G ≃ Fin s := G.equivFin
    let E : Fin s → {ij : Fin n × Fin n // ij.1 < ij.2} := fun k => (eG.symm k).1
    have hE : ∀ k, E k ∈ G := fun k => (eG.symm k).2
    have hEinj : ∀ k k', E k = E k' → k = k' := fun k k' h => eG.symm.injective (Subtype.ext h)
    have hEsurj : ∀ e (he : e ∈ G), E (eG ⟨e, he⟩) = e := by
      intro e he
      simp [E]
    let W := Fin s × PEqualNP.Outside.L_lib_2911.Bk K
    let Q := Fin s × PEqualNP.Outside.L_lib_2911.CT K ord.length
    let eW := Fintype.equivFin W
    let eQ := Fintype.equivFin Q
    let hd : Fin s → Fin n := fun k => hdE (E k)
    let tl : Fin s → Fin n := fun k => tlE (E k)
    let emb : Fin s → PEqualNP.Outside.L_lib_2911.LV K → Fin n ⊕ Fin (Fintype.card W) := fun k =>
      Sum.elim (fun i => Sum.inl (![hd k, tl k] i)) (fun b => Sum.inr (eW (k, b)))
    let N : Finset {ij : Fin n × Fin n // ij.1 < ij.2} → (Fin n → Bool) → ℕ :=
      fun A x => ∏ k, PEqualNP.Outside.L_lib_2911.lval m (x (hd k)) (x (tl k)) (decide (E k ∈ A))
    let levels : Fin n ⊕ Fin (Fintype.card W) → Finset (Fin 3) :=
      Sum.elim (fun _ => {0, 1}) (fun w => PEqualNP.Outside.L_lib_2911.lev (eW.symm w).2)
    let u : Fin (Fintype.card Q) → Fin n ⊕ Fin (Fintype.card W) :=
      fun j => emb (eQ.symm j).1 (PEqualNP.Outside.L_lib_2911.lu ord (eQ.symm j).2)
    let v : Fin (Fintype.card Q) → Fin n ⊕ Fin (Fintype.card W) :=
      fun j => emb (eQ.symm j).1 (PEqualNP.Outside.L_lib_2911.lv ord (eQ.symm j).2)
    let base : Fin (Fintype.card Q) → Finset ℤ := fun j => PEqualNP.Outside.L_lib_2911.lb (eQ.symm j).2
    let tag : Fin (Fintype.card Q) → Option {ij : Fin n × Fin n // ij.1 < ij.2} :=
      fun j => if PEqualNP.Outside.L_lib_2911.ltg (eQ.symm j).2 = true then some (E (eQ.symm j).1) else none
    have lpos : ∀ a b c, 0 < PEqualNP.Outside.L_lib_2911.lval m a b c ↔ ¬ (a = true ∧ b = true ∧ c = true) := by
      intro a b c
      cases a <;> cases b <;> cases c <;> simp [PEqualNP.Outside.L_lib_2911.lval]
    have hpos : ∀ A, A ⊆ G → ∀ x : Fin n → Bool,
        0 < N A x ↔ ∀ e ∈ A, x e.val.1 = false ∨ x e.val.2 = false := by
      intro A hA x
      simp only [N]
      rw [PEqualNP.Outside.L_lib_2911.prod_pos_iff']
      constructor
      · intro H e he
        have h1 := (lpos _ _ _).1 (H (eG ⟨e, hA he⟩))
        have hk : E (eG ⟨e, hA he⟩) = e := hEsurj e (hA he)
        have h1' : ¬ (x (hdE e) = true ∧ x (tlE e) = true) := fun h => h1
          ⟨by simp only [hd]; rw [hk]; exact h.1, by simp only [tl]; rw [hk]; exact h.2,
            by rw [hk]; simpa using he⟩
        rcases hht e with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2] at h1' <;>
          cases hx1 : x e.val.1 <;> cases hx2 : x e.val.2 <;> simp [hx1, hx2] at h1' ⊢
      · intro H k
        rw [lpos]
        rintro ⟨h1, h2, h3⟩
        have hk : E k ∈ A := by simpa using h3
        rcases H (E k) hk with h4 | h4
        · rcases hht (E k) with ⟨e1, e2⟩ | ⟨e1, e2⟩
          · simp only [hd] at h1
            rw [e1] at h1
            rw [h1] at h4
            exact Bool.noConfusion h4
          · simp only [tl] at h2
            rw [e2] at h2
            rw [h2] at h4
            exact Bool.noConfusion h4
        · rcases hht (E k) with ⟨e1, e2⟩ | ⟨e1, e2⟩
          · simp only [tl] at h2
            rw [e2] at h2
            rw [h2] at h4
            exact Bool.noConfusion h4
          · simp only [hd] at h1
            rw [e1] at h1
            rw [h1] at h4
            exact Bool.noConfusion h4
    have hemb : ∀ (x : Fin n → Bool) (h : Fin n ⊕ Fin (Fintype.card W) → Fin 3),
        (∀ i, h (Sum.inl i) = PEqualNP.Outside.L_lib_2911.bv (x i)) → ∀ k z, h (emb k z) =
          Sum.elim ![PEqualNP.Outside.L_lib_2911.bv (x (hd k)), PEqualNP.Outside.L_lib_2911.bv (x (tl k))] (fun b => h (Sum.inr (eW (k, b)))) z := by
      intro x h hi k z
      rcases z with i | b
      · fin_cases i
        · exact hi _
        · exact hi _
      · rfl
    have htag : ∀ (A : Finset {ij : Fin n × Fin n // ij.1 < ij.2}) k (c : PEqualNP.Outside.L_lib_2911.CT K ord.length),
        (∃ e, (if PEqualNP.Outside.L_lib_2911.ltg c = true then some (E k) else none) = some e ∧ e ∉ A) ↔
          (PEqualNP.Outside.L_lib_2911.ltg c = true ∧ decide (E k ∈ A) = false) := by
      intro A k c
      cases PEqualNP.Outside.L_lib_2911.ltg c <;> simp
    have key : ∀ (A : Finset {ij : Fin n × Fin n // ij.1 < ij.2}) (x : Fin n → Bool) (h : Fin n ⊕ Fin (Fintype.card W) → Fin 3),
        ((∀ j, h j ∈ levels j) ∧ (∀ i, h (Sum.inl i) = PEqualNP.Outside.L_lib_2911.bv (x i)) ∧
          ∀ j, ((h (v j)).val : ℤ) - (h (u j)).val ∈ base j ∨
            (h (v j) = h (u j) ∧ ∃ e, tag j = some e ∧ e ∉ A)) ↔
        ((∀ i, h (Sum.inl i) = PEqualNP.Outside.L_lib_2911.bv (x i)) ∧
          ∀ k, PEqualNP.Outside.L_lib_2911.lp ord (PEqualNP.Outside.L_lib_2911.bv (x (hd k))) (PEqualNP.Outside.L_lib_2911.bv (x (tl k))) (decide (E k ∈ A))
            (fun b => h (Sum.inr (eW (k, b))))) := by
      intro A x h
      constructor
      · rintro ⟨H1, H2, H3⟩
        refine ⟨H2, fun k => ⟨fun b => ?_, fun c => ?_⟩⟩
        · have := H1 (Sum.inr (eW (k, b)))
          simpa [levels] using this
        · have := H3 (eQ (k, c))
          simp only [u, v, base, tag, Equiv.symm_apply_apply] at this
          rw [hemb x h H2, hemb x h H2, htag] at this
          exact this
      · rintro ⟨H2, H⟩
        refine ⟨fun j => ?_, H2, fun j => ?_⟩
        · rcases j with i | w
          · show h (Sum.inl i) ∈ ({0, 1} : Finset (Fin 3))
            rw [H2 i]
            cases x i <;> decide
          · obtain ⟨⟨k, b⟩, rfl⟩ := eW.surjective w
            have := (H k).1 b
            simpa [levels] using this
        · obtain ⟨⟨k, c⟩, rfl⟩ := eQ.surjective j
          have := (H k).2 c
          simp only [u, v, base, tag, Equiv.symm_apply_apply]
          rw [hemb x h H2, hemb x h H2, htag]
          exact this
    have hlval : ∀ a b c, PEqualNP.Outside.L_lib_2911.lval m a b c ≤ PEqualNP.Outside.L_lib_2911.lval m a b false := by
      intro a b c
      cases a <;> cases b <;> cases c <;> simp [PEqualNP.Outside.L_lib_2911.lval]
    have hlpos : ∀ a b, 0 < PEqualNP.Outside.L_lib_2911.lval m a b false := by
      intro a b
      cases a <;> cases b <;> simp [PEqualNP.Outside.L_lib_2911.lval]
    have hleq : ∀ a b c, PEqualNP.Outside.L_lib_2911.lval m a b c = PEqualNP.Outside.L_lib_2911.lval m a b false ↔ (c = true → a = false) := by
      intro a b c
      cases a <;> cases b <;> cases c <;> simp [PEqualNP.Outside.L_lib_2911.lval] <;> omega
    have hmod1 : ∀ a b c, 0 < PEqualNP.Outside.L_lib_2911.lval m a b c → PEqualNP.Outside.L_lib_2911.lval m a b c % m = 1 := by
      intro a b c hp
      have h1 : 1 % m = 1 := Nat.mod_eq_of_lt (by omega)
      cases a <;> cases b <;> cases c <;> simp [PEqualNP.Outside.L_lib_2911.lval] at hp ⊢ <;> first | exact h1 | omega
    refine ⟨N, ⟨hpos, Fintype.card W, Fintype.card Q, levels, u, v, base, tag, ?_, ?_, ?_, ?_, ?_⟩,
      ?_, ?_⟩
    · intro j
      rcases j with i | w
      · show ({0, 1} : Finset (Fin 3)).card ≤ 2
        decide
      · show (PEqualNP.Outside.L_lib_2911.lev (eW.symm w).2).card ≤ 2
        generalize (eW.symm w).2 = b
        rcases b with b | k
        · fin_cases b <;> simp [PEqualNP.Outside.L_lib_2911.lev, Finset.card_le_two]
        · simp [PEqualNP.Outside.L_lib_2911.lev, Finset.card_le_two]
    · intro j d hd
      change d ∈ PEqualNP.Outside.L_lib_2911.lb (eQ.symm j).2 at hd
      generalize (eQ.symm j).2 = c at hd
      rcases c with c | _ | _
      · fin_cases c <;> simp [PEqualNP.Outside.L_lib_2911.lb] at hd <;> omega
      · simp [PEqualNP.Outside.L_lib_2911.lb] at hd; omega
      · simp [PEqualNP.Outside.L_lib_2911.lb] at hd; omega
    · intro j e he
      simp only [tag] at he
      split_ifs at he with h5
      cases he
      refine ⟨hE _, ?_⟩
      have h6 : (eQ.symm j).2 = Sum.inl 5 := by simpa [PEqualNP.Outside.L_lib_2911.ltg] using h5
      intro d
      show d ∈ PEqualNP.Outside.L_lib_2911.lb (eQ.symm j).2 ↔ _
      rw [h6]
      simp [PEqualNP.Outside.L_lib_2911.lb]
      omega
    · intro _
      have hl2 : ord.length ≤ (2 * Nat.log2 m) * (2 * Nat.log2 m) :=
        hl.trans (Nat.mul_le_mul hK hK)
      refine ⟨?_, ?_, ?_⟩
      · simp only [W, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, s]
        nlinarith [Nat.zero_le (G.card * Nat.log2 m), Nat.zero_le (Nat.log2 m * Nat.log2 m),
          Nat.zero_le (G.card * Nat.log2 m * Nat.log2 m)]
      · simp only [Q, PEqualNP.Outside.L_lib_2911.CT, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, s]
        nlinarith [Nat.zero_le (G.card * Nat.log2 m), Nat.zero_le (Nat.log2 m * Nat.log2 m),
          Nat.zero_le (G.card * Nat.log2 m * Nat.log2 m), Nat.zero_le (G.card * ord.length)]
      · intro e he
        refine ⟨eQ (eG ⟨e, he⟩, Sum.inl 5), ?_, ?_⟩
        · simp [tag, PEqualNP.Outside.L_lib_2911.ltg, hEsurj e he]
        · intro j hj
          simp only [tag] at hj
          split_ifs at hj with h5
          have h6 : (eQ.symm j).2 = Sum.inl 5 := by simpa [PEqualNP.Outside.L_lib_2911.ltg] using h5
          have hk : E (eQ.symm j).1 = e := Option.some.inj hj
          apply eQ.symm.injective
          rw [Equiv.symm_apply_apply]
          refine Prod.ext ?_ h6
          apply hEinj
          rw [hk, hEsurj e he]
    · intro A hA x
      rw [← Fintype.card_coe]
      have e1 : N A x = ∏ k, Fintype.card {w // PEqualNP.Outside.L_lib_2911.lp ord (PEqualNP.Outside.L_lib_2911.bv (x (hd k))) (PEqualNP.Outside.L_lib_2911.bv (x (tl k)))
          (decide (E k ∈ A)) w} := by
        simp only [N]
        exact Finset.prod_congr rfl (fun k _ => (PEqualNP.Outside.L_lib_2911.loc_val ord m hc _ _ _).symm)
      rw [e1, ← PEqualNP.Outside.L_lib_2911.prod_count (fun i => PEqualNP.Outside.L_lib_2911.bv (x i))]
      symm
      refine Fintype.card_congr (Equiv.subtypeEquiv
        (Equiv.arrowCongr (Equiv.sumCongr (Equiv.refl _) eW.symm) (Equiv.refl (Fin 3))) (fun h => ?_))
      rw [PEqualNP.Outside.L_lib_2911.mem_filter']
      simp only [Finset.mem_univ, true_and, Equiv.arrowCongr_apply, Equiv.coe_refl,
        Function.comp_apply, id, Equiv.sumCongr_symm, Equiv.symm_symm, Equiv.sumCongr_apply,
        Sum.map_inl, Sum.map_inr, Equiv.refl_symm, Equiv.refl_apply]
      rw [← key A x h]
      exact ⟨fun H => ⟨H.1, fun i => (H.2.1 i).trans (PEqualNP.Outside.L_lib_2911.ite_bv _), H.2.2⟩,
        fun H => ⟨H.1, fun i => (H.2.1 i).trans (PEqualNP.Outside.L_lib_2911.ite_bv _).symm, H.2.2⟩⟩
    · intro A hA x hx
      have hp := (PEqualNP.Outside.L_lib_2911.prod_pos_iff' _).1 ((hpos A hA x).2 hx)
      exact PEqualNP.Outside.L_lib_2911.prod_mod_one m hm _ (fun k => hmod1 _ _ _ (hp k))
    · intro A hA
      have htl : ∀ e ∈ A, ∀ f ∈ A, tlE e = tlE f → e = f := by
        intro e he f hf h
        exact huniq (tlE e) e f (hleaf e (hA he)) (hA he) (hA hf) (htlend e) (h ▸ htlend f)
      have hth : ∀ e ∈ A, ∀ f ∈ A, tlE e ≠ hdE f := by
        intro e he f hf h
        have := huniq (tlE e) e f (hleaf e (hA he)) (hA he) (hA hf) (htlend e) (h ▸ hhdend f)
        rw [← this] at h
        exact hne e h.symm
      rw [PEqualNP.Outside.L_lib_2911.alpha_heads A hdE tlE (fun e _ => hht e) htl hth]
      rw [← PEqualNP.Outside.L_lib_2911.card_supported]
      refine PEqualNP.Outside.L_lib_2911.card_congr2 _ _ (fun x => ?_)
      show (∏ k, PEqualNP.Outside.L_lib_2911.lval m (x (hd k)) (x (tl k)) (decide (E k ∈ A))) =
        (∏ k, PEqualNP.Outside.L_lib_2911.lval m (x (hd k)) (x (tl k)) (decide (E k ∈ (∅ : Finset _)))) ↔ _
      simp only [Finset.notMem_empty, decide_false]
      rw [PEqualNP.Outside.L_lib_2911.prod_eq_iff _ _ (fun k => hlval _ _ _) (fun k => hlpos _ _)]
      simp only [hleq, decide_eq_true_eq, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
      constructor
      · intro H w hw
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hw
        have := H (eG ⟨e, hA he⟩)
        simp only [hd, hEsurj e (hA he)] at this
        exact this he
      · intro H k hk
        exact H _ (Finset.mem_image_of_mem hdE hk)

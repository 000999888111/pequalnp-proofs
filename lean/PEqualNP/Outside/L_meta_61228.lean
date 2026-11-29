import Mathlib
import PEqualNP.Defs


namespace PEqualNP.Outside.L_meta_61228

abbrev TT (n h : Nat) := Option ((Fin n × Bool) ⊕ Fin h)
abbrev mid {n h : Nat} (i : Fin n) : TT n h := some (Sum.inl (i, false))
abbrev tip {n h : Nat} (i : Fin n) : TT n h := some (Sum.inl (i, true))
abbrev aux {n h : Nat} (j : Fin h) : TT n h := some (Sum.inr j)

abbrev Valid {n h : Nat} (G : SimpleGraph (TT n h × Fin 3)) (c : TT n h × Fin 3 → Fin 3) : Prop :=
  (∀ a, c (none, a) = a) ∧ ∀ x y, G.Adj x y → c x ≠ c y

theorem fin3 : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide

theorem rotL : ∀ s p q r : Fin 3, p ≠ q → p ≠ r → q ≠ r → 0 + s ≠ p → 1 + s ≠ q → 2 + s ≠ r →
    q = 1 + p ∧ r = 2 + p ∧ s ≠ p := by decide

theorem midv : ∀ s α : Fin 3, s ≠ 0 → α ≠ s → α ≠ 0 → s = -α := by decide

theorem pick : ∀ (b b' : Bool) (a a' : Fin 3), ∃ α β : Fin 3, α ≠ 0 ∧ β ≠ 0 ∧
    a + (if b then α else -α) = a' + (if b' then β else -β) := by decide

theorem dec1 : ∀ p q : Fin 3, p ≠ 0 → q ≠ 0 → decide (p = 1) = decide (q = 1) → p = q := by decide

theorem k1 : ∀ a a' : Fin 3, a + -2 ≠ a' + 2 → a + -1 ≠ a' + 0 := by decide
theorem k2 : ∀ a a' : Fin 3, a + -1 ≠ a' + 1 → a + -2 ≠ a' + 0 := by decide

def armOf {n h : Nat} : TT n h → Option (Fin n)
  | some (Sum.inl (i, _)) => some i
  | _ => none

theorem armOf_some {n h : Nat} {t : TT n h} {i : Fin n} (ht : armOf t = some i) :
    ∃ b, t = some (Sum.inl (i, b)) := by
  rcases t with _ | ⟨⟨i', b⟩ | j⟩
  · simp [armOf] at ht
  · simp only [armOf, Option.some.injEq] at ht
    exact ⟨b, by rw [ht]⟩
  · simp [armOf] at ht

section Shape

variable {n h : Nat} {G : SimpleGraph (TT n h × Fin 3)}
  (hb1 : ∀ (s : TT n h) (a b : Fin 3), a ≠ b → G.Adj (s, a) (s, b))
  (hb2 : ∀ (i : Fin n) a, G.Adj (none, a) (mid i, a) ∧ G.Adj (mid i, a) (tip i, a))
  (hb3 : ∀ (j : Fin h) a, G.Adj (none, a) (aux j, a))

include hb1 in
theorem rot_of {c : TT n h × Fin 3 → Fin 3} (hv : Valid G c) (t t' : TT n h) (s : Fin 3)
    (href : ∀ a, c (t', a) = a + s) (hadj : ∀ a, G.Adj (t', a) (t, a)) :
    (∀ a, c (t, a) = a + c (t, 0)) ∧ s ≠ c (t, 0) := by
  have e : ∀ a, a + s ≠ c (t, a) := by
    intro a
    have := hv.2 _ _ (hadj a)
    rwa [href] at this
  obtain ⟨h1, h2, h3⟩ := rotL s _ _ _ (hv.2 _ _ (hb1 t 0 1 (by decide)))
    (hv.2 _ _ (hb1 t 0 2 (by decide))) (hv.2 _ _ (hb1 t 1 2 (by decide))) (e 0) (e 1) (e 2)
  refine ⟨fun a => ?_, h3⟩
  rcases fin3 a with rfl | rfl | rfl
  · exact (zero_add _).symm
  · exact h1
  · exact h2

include hb1 hb2 hb3 in
theorem shape {c : TT n h × Fin 3 → Fin 3} (hv : Valid G c) :
    (∀ t a, c (t, a) = a + c (t, 0)) ∧ (∀ i : Fin n, c (mid i, 0) ≠ 0) ∧
    (∀ i : Fin n, c (tip i, 0) ≠ c (mid i, 0)) ∧ (∀ j : Fin h, c (aux j, 0) ≠ 0) := by
  have hroot : ∀ a, c (none, a) = a + 0 := fun a => by rw [hv.1, add_zero]
  have hm := fun i : Fin n => rot_of hb1 hv (mid i) none 0 hroot (fun a => (hb2 i a).1)
  have ha := fun j : Fin h => rot_of hb1 hv (aux j) none 0 hroot (fun a => hb3 j a)
  have ht := fun i : Fin n => rot_of hb1 hv (tip i) (mid i) (c (mid i, 0)) (hm i).1
    (fun a => (hb2 i a).2)
  refine ⟨?_, fun i => (hm i).2.symm, fun i => (ht i).2.symm, fun j => (ha j).2.symm⟩
  intro t a
  rcases t with _ | ⟨⟨i, b⟩ | j⟩
  · rw [hv.1, hv.1, add_zero]
  · cases b
    · exact (hm i).1 a
    · exact (ht i).1 a
  · exact (ha j).1 a

include hb1 hb2 hb3 in
theorem armval {c : TT n h × Fin 3 → Fin 3} (hv : Valid G c) {i : Fin n} {α : Fin 3}
    (hα : c (tip i, 0) = α) (hα0 : α ≠ 0) :
    ∀ b a, c (some (Sum.inl (i, b)), a) = a + (if b then α else -α) := by
  intro b a
  obtain ⟨hs, hm0, htm, _⟩ := shape hb1 hb2 hb3 hv
  rw [hs]
  cases b
  · simp only [Bool.false_eq_true, if_false]
    congr 1
    exact midv _ _ (hm0 i) (by rw [← hα]; exact htm i) hα0
  · simp only [if_true]
    rw [← hα]

include hb1 hb2 hb3 in
theorem agree {c d : TT n h × Fin 3 → Fin 3} (hc : Valid G c) (hd : Valid G d)
    (hpat : ∀ j : Fin h, c (aux j, 0) = d (aux j, 0)) :
    ∀ x : TT n h × Fin 3, armOf x.1 = none → c x = d x := by
  rintro ⟨_ | ⟨⟨i, b⟩ | j⟩, a⟩ hx
  · rw [hc.1, hd.1]
  · simp [armOf] at hx
  · rw [(shape hb1 hb2 hb3 hc).1, (shape hb1 hb2 hb3 hd).1]
    exact congrArg (a + ·) (hpat j)

theorem patch {c d : TT n h × Fin 3 → Fin 3} (hc : Valid G c) (hd : Valid G d)
    (R : TT n h → Prop) [DecidablePred R] (hR0 : ¬ R none)
    (hR : ∀ x y, G.Adj x y → R x.1 → ¬ R y.1 → d x ≠ c y) :
    Valid G (fun x => if R x.1 then d x else c x) := by
  refine ⟨fun a => ?_, fun x y hxy => ?_⟩
  · show (if R none then d (none, a) else c (none, a)) = a
    rw [if_neg hR0]; exact hc.1 a
  · show (if R x.1 then d x else c x) ≠ (if R y.1 then d y else c y)
    by_cases hx : R x.1 <;> by_cases hy : R y.1
    · rw [if_pos hx, if_pos hy]; exact hd.2 x y hxy
    · rw [if_pos hx, if_neg hy]; exact hR x y hxy hx hy
    · rw [if_neg hx, if_pos hy]; exact (hR y x hxy.symm hy hx).symm
    · rw [if_neg hx, if_neg hy]; exact hc.2 x y hxy

def pat {n h : Nat} (c : TT n h × Fin 3 → Fin 3) : Fin h → Bool :=
  fun j => decide (c (aux j, 0) = 1)

include hb1 hb2 hb3 in
theorem patEq {c d : TT n h × Fin 3 → Fin 3} (hc : Valid G c) (hd : Valid G d)
    (e : pat c = pat d) : ∀ j : Fin h, c (aux j, 0) = d (aux j, 0) := by
  intro j
  have := congrFun e j
  exact dec1 _ _ ((shape hb1 hb2 hb3 hc).2.2.2 j) ((shape hb1 hb2 hb3 hd).2.2.2 j) this

end Shape


section Hard

variable {n h : Nat} {G : SimpleGraph (TT n h × Fin 3)}
  (hb1 : ∀ (s : TT n h) (a b : Fin 3), a ≠ b → G.Adj (s, a) (s, b))
  (hb2 : ∀ (i : Fin n) a, G.Adj (none, a) (mid i, a) ∧ G.Adj (mid i, a) (tip i, a))
  (hb3 : ∀ (j : Fin h) a, G.Adj (none, a) (aux j, a))
  (cz : (Fin n → Fin 3) → TT n h × Fin 3 → Fin 3)
  (hcz : ∀ z, Valid G (cz z) ∧ ∀ i, cz z (tip i, 0) = z i)
  (hU : ∀ z c, Valid G c → (∀ i, c (tip i, 0) = z i) → c = cz z)

include hb1 hb2 hb3 hcz in
theorem noCross {i j : Fin n} (hij : i ≠ j) (b b' : Bool) (a a' : Fin 3) :
    ¬ G.Adj (some (Sum.inl (i, b)), a) (some (Sum.inl (j, b')), a') := by
  intro hadj
  obtain ⟨α, β, hα, hβ, he⟩ := pick b b' a a'
  obtain ⟨z, hzi, hzj⟩ : ∃ z : Fin n → Fin 3, z i = α ∧ z j = β :=
    ⟨fun k => if k = i then α else β, if_pos rfl, if_neg (Ne.symm hij)⟩
  have hv := (hcz z).1
  have e := hv.2 _ _ hadj
  rw [armval hb1 hb2 hb3 hv (((hcz z).2 i).trans hzi) hα,
    armval hb1 hb2 hb3 hv (((hcz z).2 j).trans hzj) hβ] at e
  exact e he

include hb1 hb2 hb3 hcz hU in
theorem upd (z1 z2 : Fin n → Fin 3) (i : Fin n) (hpz : pat (cz z1) = pat (cz z2)) :
    pat (cz (Function.update z1 i (z2 i))) = pat (cz z1) := by
  have hc := (hcz z1).1
  have hd := (hcz z2).1
  have hpat := patEq hb1 hb2 hb3 hc hd hpz
  have hv := patch hc hd (fun t => armOf t = some i) (by simp [armOf]) (by
    intro x y hxy hx hy
    cases hyo : armOf y.1 with
    | none =>
      rw [agree hb1 hb2 hb3 hc hd hpat y hyo]
      exact hd.2 x y hxy
    | some j =>
      obtain ⟨b, hxb⟩ := armOf_some hx
      obtain ⟨b', hyb⟩ := armOf_some hyo
      have hji : i ≠ j := fun e => hy (hyo.trans (congrArg some e.symm))
      obtain ⟨x1, x2⟩ := x
      obtain ⟨y1, y2⟩ := y
      simp only at hxb hyb
      subst hxb hyb
      exact absurd hxy (noCross hb1 hb2 hb3 cz hcz hji b b' x2 y2))
  have htip : ∀ k, (fun x => if armOf x.1 = some i then cz z2 x else cz z1 x) (tip k, 0) =
      Function.update z1 i (z2 i) k := by
    intro k
    by_cases hk : k = i
    · subst hk
      simp [armOf, (hcz z2).2]
    · have hne : armOf (tip k : TT n h) ≠ some i := by simp [armOf, hk]
      show (if armOf (tip k : TT n h) = some i then cz z2 (tip k, 0) else cz z1 (tip k, 0)) = _
      rw [if_neg hne, Function.update_of_ne hk, (hcz z1).2]
  have heq := hU _ _ hv htip
  funext j
  rw [← heq]
  show decide ((if armOf (aux j : TT n h) = some i then cz z2 (aux j, 0) else cz z1 (aux j, 0)) = 1)
    = decide (cz z1 (aux j, 0) = 1)
  rw [if_neg (by simp [armOf])]

include hb1 hb2 hb3 hcz hU in
theorem swapMid {c d : TT n h × Fin 3 → Fin 3} (hc : Valid G c) (hd : Valid G d)
    (hpat : ∀ j : Fin h, c (aux j, 0) = d (aux j, 0)) (i : Fin n)
    (hk : ∀ a a', G.Adj (mid i, a) (tip i, a') → d (mid i, a) ≠ c (tip i, a'))
    (hne : c (mid i, 0) ≠ d (mid i, 0)) : False := by
  have hv := patch hc hd (fun t => t = mid i) (by simp) (by
    rintro ⟨x1, x2⟩ ⟨y1, y2⟩ hxy hx hy
    simp only at hx hy
    subst hx
    rcases y1 with _ | ⟨⟨j, b⟩ | j⟩
    · rw [hc.1]
      have := hd.2 _ _ hxy
      rwa [hd.1] at this
    · by_cases hji : j = i
      · subst hji
        cases b
        · exact absurd rfl hy
        · exact hk x2 y2 hxy
      · exact absurd hxy (noCross hb1 hb2 hb3 cz hcz (Ne.symm hji) false b x2 y2)
    · rw [agree hb1 hb2 hb3 hc hd hpat (some (Sum.inr j), y2) rfl]
      exact hd.2 _ _ hxy)
  have h1 := hU (fun k => c (tip k, 0)) _ hv (fun k => by
    show (if (tip k : TT n h) = mid i then d (tip k, 0) else c (tip k, 0)) = c (tip k, 0)
    rw [if_neg (by simp)])
  have h2 := hU (fun k => c (tip k, 0)) c hc (fun k => rfl)
  have := congrFun (h1.trans h2.symm) (mid i, 0)
  simp only [if_true] at this
  exact hne this.symm

include hb1 hb2 hb3 hcz hU in
theorem sides (z0 z1 z2 : Fin n → Fin 3) (i : Fin n) (h01 : pat (cz z0) = pat (cz z1))
    (h02 : pat (cz z0) = pat (cz z2)) (e0 : z0 i = 0) (e1 : z1 i = 1) (e2 : z2 i = 2) : False := by
  have hc := (hcz z0).1
  have hd1 := (hcz z1).1
  have hd2 := (hcz z2).1
  have t0 : ∀ a, cz z0 (tip i, a) = a + 0 := by
    intro a; rw [(shape hb1 hb2 hb3 hc).1, (hcz z0).2 i, e0]
  have m1 := armval hb1 hb2 hb3 hd1 (((hcz z1).2 i).trans e1) (by decide)
  have m2 := armval hb1 hb2 hb3 hd2 (((hcz z2).2 i).trans e2) (by decide)
  have s0 := (shape hb1 hb2 hb3 hc).2.1 i
  rcases fin3 (cz z0 (mid i, 0)) with hs | hs | hs
  · exact s0 hs
  · refine swapMid hb1 hb2 hb3 cz hcz hU hc hd1 (patEq hb1 hb2 hb3 hc hd1 h01) i ?_ ?_
    · intro a a' hadj
      have w := hd2.2 _ _ hadj
      rw [m2 false a, m2 true a'] at w
      rw [m1 false a, t0 a']
      exact k1 a a' w
    · rw [hs, m1 false 0]; decide
  · refine swapMid hb1 hb2 hb3 cz hcz hU hc hd2 (patEq hb1 hb2 hb3 hc hd2 h02) i ?_ ?_
    · intro a a' hadj
      have w := hd1.2 _ _ hadj
      rw [m1 false a, m1 true a'] at w
      rw [m2 false a, t0 a']
      exact k2 a a' w
    · rw [hs, m2 false 0]; decide

include hb1 hb2 hb3 hcz hU in
theorem boxmem (w : Fin h → Bool) (z0 z : Fin n → Fin 3) (h0 : pat (cz z0) = w)
    (hall : ∀ i, ∃ z', pat (cz z') = w ∧ z' i = z i) : pat (cz z) = w := by
  have key : ∀ s : Finset (Fin n), pat (cz (fun i => if i ∈ s then z i else z0 i)) = w := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using h0
    | insert a s ha ih =>
      obtain ⟨z', hz', hz'a⟩ := hall a
      have := upd hb1 hb2 hb3 cz hcz hU (fun i => if i ∈ s then z i else z0 i) z' a
        (ih.trans hz'.symm)
      rw [ih] at this
      have e : Function.update (fun i => if i ∈ s then z i else z0 i) a (z' a) =
          (fun i => if i ∈ insert a s then z i else z0 i) := by
        funext k
        by_cases hk : k = a
        · subst hk; simp [hz'a]
        · simp [Function.update_of_ne hk, Finset.mem_insert, hk]
      rw [e] at this
      exact this
  have := key Finset.univ
  simpa using this

end Hard

theorem par3 {ι : Type} (L : Finset ι) (f0 f1 f2 : ι → Bool) :
    ((L.filter (fun k => f0 k = true)).card + (L.filter (fun k => f1 k = true)).card +
      (L.filter (fun k => f2 k = true)).card) % 2 =
    (L.filter (fun k => xor (xor (f0 k) (f1 k)) (f2 k) = true)).card % 2 := by
  simp only [Finset.card_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_nat_mod]
  conv_rhs => rw [Finset.sum_nat_mod]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  cases f0 k <;> cases f1 k <;> cases f2 k <;> rfl

theorem boxes : ∀ (n : Nat) {ι : Type} (I : Finset ι) (B : ι → Fin n → Fin 3 → Bool),
    (∀ k ∈ I, ∀ i, ¬ (B k i 0 = true ∧ B k i 1 = true ∧ B k i 2 = true)) →
    (∀ z : Fin n → Fin 3, (I.filter (fun k => ∀ i, B k i (z i) = true)).card % 2 = 1) →
    2 ^ n ≤ I.card := by
  intro n
  induction n with
  | zero =>
    intro ι I B _ h2
    have := h2 Fin.elim0
    rw [Finset.filter_true_of_mem (fun k _ i => i.elim0)] at this
    simp only [pow_zero]
    omega
  | succ n ih =>
    intro ι I B h1 h2
    have hsub : ∀ (p : ι → Prop) [DecidablePred p], ∀ k ∈ I.filter p, ∀ i : Fin n,
        ¬ ((fun k i => B k i.succ) k i 0 = true ∧ (fun k i => B k i.succ) k i 1 = true ∧
          (fun k i => B k i.succ) k i 2 = true) :=
      fun p _ k hk i => h1 k (Finset.mem_filter.1 hk).1 i.succ
    have hJ : ∀ v : Fin 3, ∀ z' : Fin n → Fin 3,
        ((I.filter (fun k => B k 0 v = true)).filter
          (fun k => ∀ i, (fun k i => B k i.succ) k i (z' i) = true)).card % 2 = 1 := by
      intro v z'
      rw [Finset.filter_filter]
      have e : I.filter (fun k => B k 0 v = true ∧ ∀ i : Fin n, B k i.succ (z' i) = true) =
          I.filter (fun k => ∀ i, B k i ((Fin.cons v z' : Fin (n+1) → Fin 3) i) = true) :=
        Finset.filter_congr (fun k _ => by rw [Fin.forall_fin_succ]; simp)
      rw [e]
      exact h2 _
    have hO : ∀ z' : Fin n → Fin 3,
        ((I.filter (fun k => xor (xor (B k 0 0) (B k 0 1)) (B k 0 2) = true)).filter
          (fun k => ∀ i, (fun k i => B k i.succ) k i (z' i) = true)).card % 2 = 1 := by
      intro z'
      have p := par3 (I.filter (fun k => ∀ i : Fin n, B k i.succ (z' i) = true))
        (fun k => B k 0 0) (fun k => B k 0 1) (fun k => B k 0 2)
      rw [Finset.filter_comm]
      rw [← p]
      have a0 := hJ 0 z'
      have a1 := hJ 1 z'
      have a2 := hJ 2 z'
      rw [Finset.filter_comm] at a0 a1 a2
      beta_reduce at a0 a1 a2
      omega
    have c0 := ih _ _ (hsub _) (hJ 0)
    have c1 := ih _ _ (hsub _) (hJ 1)
    have c2 := ih _ _ (hsub _) (hJ 2)
    have co := ih _ _ (hsub _) hO
    have hsum : (I.filter (fun k => B k 0 0 = true)).card +
        (I.filter (fun k => B k 0 1 = true)).card + (I.filter (fun k => B k 0 2 = true)).card +
        (I.filter (fun k => xor (xor (B k 0 0) (B k 0 1)) (B k 0 2) = true)).card ≤
        2 * I.card := by
      simp only [Finset.card_filter]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine (Finset.sum_le_sum (g := fun _ => 2) ?_).trans ?_
      · intro k hk
        have := h1 k hk 0
        revert this
        cases B k 0 0 <;> cases B k 0 1 <;> cases B k 0 2 <;> decide
      · simp [mul_comm]
    rw [pow_succ]
    omega

theorem hard {n h : Nat} {G : SimpleGraph (TT n h × Fin 3)}
    (hb1 : ∀ (s : TT n h) (a b : Fin 3), a ≠ b → G.Adj (s, a) (s, b))
    (hb2 : ∀ (i : Fin n) a, G.Adj (none, a) (mid i, a) ∧ G.Adj (mid i, a) (tip i, a))
    (hb3 : ∀ (j : Fin h) a, G.Adj (none, a) (aux j, a))
    (hE : ∀ z : Fin n → Fin 3, ∃ c, Valid G c ∧ ∀ i, c (tip i, 0) = z i)
    (hU2 : ∀ (z : Fin n → Fin 3) c d, Valid G c → (∀ i, c (tip i, 0) = z i) →
      Valid G d → (∀ i, d (tip i, 0) = z i) → c = d) : n ≤ h := by
  classical
  choose cz hcz using hE
  have hU : ∀ z c, Valid G c → (∀ i, c (tip i, 0) = z i) → c = cz z :=
    fun z c hc hct => hU2 z c (cz z) hc hct (hcz z).1 (hcz z).2
  obtain ⟨I, hI⟩ : ∃ I : Finset (Fin h → Bool), ∀ w, w ∈ I ↔ ∃ z, pat (cz z) = w :=
    ⟨Finset.univ.filter (fun w => ∃ z, pat (cz z) = w), fun w => by simp⟩
  obtain ⟨B, hB⟩ : ∃ B : (Fin h → Bool) → Fin n → Fin 3 → Bool,
      ∀ w i v, B w i v = true ↔ ∃ z, pat (cz z) = w ∧ z i = v :=
    ⟨fun w i v => decide (∃ z, pat (cz z) = w ∧ z i = v), fun w i v => decide_eq_true_iff⟩
  have h1 : ∀ k ∈ I, ∀ i, ¬ (B k i 0 = true ∧ B k i 1 = true ∧ B k i 2 = true) := by
    rintro k _ i ⟨b0, b1, b2⟩
    obtain ⟨z0, p0, e0⟩ := (hB _ _ _).1 b0
    obtain ⟨z1, p1, e1⟩ := (hB _ _ _).1 b1
    obtain ⟨z2, p2, e2⟩ := (hB _ _ _).1 b2
    exact sides hb1 hb2 hb3 cz hcz hU z0 z1 z2 i (p0.trans p1.symm) (p0.trans p2.symm) e0 e1 e2
  have h2 : ∀ z : Fin n → Fin 3, (I.filter (fun k => ∀ i, B k i (z i) = true)).card % 2 = 1 := by
    intro z
    have : I.filter (fun k => ∀ i, B k i (z i) = true) = {pat (cz z)} := by
      ext w
      rw [Finset.mem_filter, Finset.mem_singleton, hI]
      constructor
      · rintro ⟨⟨z0, hz0⟩, hall⟩
        exact (boxmem hb1 hb2 hb3 cz hcz hU w z0 z hz0 (fun i => (hB _ _ _).1 (hall i))).symm
      · rintro rfl
        exact ⟨⟨z, rfl⟩, fun i => (hB _ _ _).2 ⟨z, rfl, rfl⟩⟩
    rw [this, Finset.card_singleton]
  have hb := boxes n I B h1 h2
  have hcard : I.card ≤ 2 ^ h := by
    have := Finset.card_le_univ I
    simpa using this
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp (hb.trans hcard)

def sig (u : Fin 3) : Fin 3 := if u = 1 then 2 else 1

def sh {n h : Nat} (z : Fin n → Fin 3) : TT n h → Fin 3
  | none => 0
  | some (Sum.inl (i, false)) => sig (z i)
  | some (Sum.inl (i, true)) => z i
  | some (Sum.inr j) => if hj : j.val < n then -sig (z ⟨j.val, hj⟩) else 2

def col {n h : Nat} (z : Fin n → Fin 3) (x : TT n h × Fin 3) : Fin 3 := x.2 + sh z x.1

theorem sh_aux_lt {n h : Nat} (z : Fin n → Fin 3) {i : Fin n} {j : Fin h} (hji : j.val = i.val) :
    sh z (aux j : TT n h) = -sig (z i) := by
  show (if hj : j.val < n then -sig (z ⟨j.val, hj⟩) else 2) = _
  rw [dif_pos (hji ▸ i.isLt)]
  exact congrArg (fun k => -sig (z k)) (Fin.ext hji)

theorem sh_aux_ge {n h : Nat} (z : Fin n → Fin 3) {j : Fin h} (hj : n ≤ j.val) :
    sh z (aux j : TT n h) = 2 := by
  show (if hj : j.val < n then -sig (z ⟨j.val, hj⟩) else 2) = _
  rw [dif_neg (by omega)]

def Rel (n h : Nat) (x y : TT n h × Fin 3) : Prop :=
  (x.1 = y.1 ∧ x.2 ≠ y.2) ∨
  (x.1 = none ∧ x.2 = y.2 ∧ ∃ i : Fin n, y.1 = mid i) ∨
  (x.2 = y.2 ∧ ∃ i : Fin n, x.1 = mid i ∧ y.1 = tip i) ∨
  (x.1 = none ∧ x.2 = y.2 ∧ ∃ j : Fin h, y.1 = aux j) ∨
  (x.2 = y.2 ∧ ∃ (i : Fin n) (j : Fin h), j.val = i.val ∧ x.1 = aux j ∧ y.1 = mid i) ∨
  (∃ (i : Fin n) (j : Fin h), j.val = i.val ∧ x = (aux j, 0) ∧ y = (tip i, 1)) ∨
  (∃ j : Fin h, n ≤ j.val ∧ x = (aux j, 0) ∧ y = (none, 1))

def GG (n h : Nat) : SimpleGraph (TT n h × Fin 3) := SimpleGraph.fromRel (Rel n h)

theorem L2 : ∀ a u : Fin 3, a + 0 ≠ a + sig u := by decide
theorem L3 : ∀ a u : Fin 3, a + sig u ≠ a + u := by decide
theorem L4 : ∀ a u : Fin 3, a + 0 ≠ a + -sig u := by decide
theorem L4b : ∀ a : Fin 3, a + 0 ≠ a + 2 := by decide
theorem L5 : ∀ a u : Fin 3, a + -sig u ≠ a + sig u := by decide
theorem L6 : ∀ u : Fin 3, (0 : Fin 3) + -sig u ≠ 1 + u := by decide
theorem solve : ∀ u s w : Fin 3, s ≠ 0 → u ≠ s → w ≠ 0 → w ≠ s → w ≠ 1 + u →
    s = sig u ∧ w = -sig u := by decide
theorem spare : ∀ w : Fin 3, w ≠ 0 → (1 : Fin 3) ≠ w → w = 2 := by decide

theorem colOK {n h : Nat} (z : Fin n → Fin 3) (x y : TT n h × Fin 3) (hr : Rel n h x y) :
    col z x ≠ col z y := by
  obtain ⟨x1, x2⟩ := x
  obtain ⟨y1, y2⟩ := y
  rcases hr with ⟨e1, e2⟩ | ⟨e1, e2, i, e3⟩ | ⟨e2, i, e1, e3⟩ | ⟨e1, e2, j, e3⟩ |
    ⟨e2, i, j, hji, e1, e3⟩ | ⟨i, j, hji, ex, ey⟩ | ⟨j, hj, ex, ey⟩
  · simp only at e1 e2
    subst e1
    exact fun e => e2 (add_right_cancel e)
  · simp only at e1 e2 e3
    subst e1 e2 e3
    exact L2 _ _
  · simp only at e1 e2 e3
    subst e1 e2 e3
    exact L3 _ _
  · simp only at e1 e2 e3
    subst e1 e2 e3
    show x2 + 0 ≠ x2 + sh z (aux j : TT n h)
    by_cases hj : j.val < n
    · rw [sh_aux_lt z (i := ⟨j.val, hj⟩) (j := j) rfl]; exact L4 _ _
    · rw [sh_aux_ge z (by omega)]; exact L4b _
  · simp only at e1 e2 e3
    subst e1 e2 e3
    show x2 + sh z (aux j : TT n h) ≠ x2 + sig (z i)
    rw [sh_aux_lt z hji]; exact L5 _ _
  · simp only [Prod.mk.injEq] at ex ey
    obtain ⟨rfl, rfl⟩ := ex
    obtain ⟨rfl, rfl⟩ := ey
    show 0 + sh z (aux j : TT n h) ≠ 1 + z i
    rw [sh_aux_lt z hji]; exact L6 _
  · simp only [Prod.mk.injEq] at ex ey
    obtain ⟨rfl, rfl⟩ := ex
    obtain ⟨rfl, rfl⟩ := ey
    show 0 + sh z (aux j : TT n h) ≠ 1 + 0
    rw [sh_aux_ge z hj]; decide

theorem easy {n h : Nat} (hnh : n ≤ h) :
    ((∀ (s : TT n h) (a b : Fin 3), a ≠ b → (GG n h).Adj (s, a) (s, b)) ∧
     (∀ (i : Fin n) a, (GG n h).Adj (none, a) (mid i, a) ∧ (GG n h).Adj (mid i, a) (tip i, a)) ∧
     (∀ (j : Fin h) a, (GG n h).Adj (none, a) (aux j, a))) ∧
    (∀ z : Fin n → Fin 3, Valid (GG n h) (col z) ∧ ∀ i, col z ((tip i : TT n h), 0) = z i) ∧
    (∀ (z : Fin n → Fin 3) c, Valid (GG n h) c → (∀ i, c (tip i, 0) = z i) → c = col z) := by
  have adj : ∀ x y, (GG n h).Adj x y ↔ x ≠ y ∧ (Rel n h x y ∨ Rel n h y x) :=
    fun x y => SimpleGraph.fromRel_adj _ _ _
  have eb1 : ∀ (s : TT n h) (a b : Fin 3), a ≠ b → (GG n h).Adj (s, a) (s, b) :=
    fun s a b hab => (adj _ _).2 ⟨fun e => hab (congrArg Prod.snd e), Or.inl (Or.inl ⟨rfl, hab⟩)⟩
  have eb2 : ∀ (i : Fin n) a, (GG n h).Adj (none, a) (mid i, a) ∧ (GG n h).Adj (mid i, a) (tip i, a) :=
    fun i a => ⟨(adj _ _).2 ⟨by simp, Or.inl (Or.inr (Or.inl ⟨rfl, rfl, i, rfl⟩))⟩,
      (adj _ _).2 ⟨by simp, Or.inl (Or.inr (Or.inr (Or.inl ⟨rfl, i, rfl, rfl⟩)))⟩⟩
  have eb3 : ∀ (j : Fin h) a, (GG n h).Adj (none, a) (aux j, a) :=
    fun j a => (adj _ _).2 ⟨by simp,
      Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, j, rfl⟩))))⟩
  have e5 : ∀ (i : Fin n) (j : Fin h), j.val = i.val → ∀ a,
      (GG n h).Adj (aux j, a) (mid i, a) :=
    fun i j hji a => (adj _ _).2 ⟨by simp,
      Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, i, j, hji, rfl, rfl⟩)))))⟩
  have e6 : ∀ (i : Fin n) (j : Fin h), j.val = i.val → (GG n h).Adj (aux j, 0) (tip i, 1) :=
    fun i j hji => (adj _ _).2 ⟨by simp,
      Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, hji, rfl, rfl⟩))))))⟩
  have e7 : ∀ (j : Fin h), n ≤ j.val → (GG n h).Adj (aux j, 0) (none, 1) :=
    fun j hj => (adj _ _).2 ⟨by simp,
      Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨j, hj, rfl, rfl⟩))))))⟩
  refine ⟨⟨eb1, eb2, eb3⟩, fun z => ⟨⟨fun a => add_zero a, fun x y hxy => ?_⟩,
    fun i => zero_add (z i)⟩, ?_⟩
  · rcases ((adj _ _).1 hxy).2 with r | r
    · exact colOK z x y r
    · exact (colOK z y x r).symm
  · intro z c hc hct
    obtain ⟨hs, hm0, htm, ha0⟩ := shape eb1 eb2 eb3 hc
    funext ⟨t, a⟩
    rw [hs]
    show a + c (t, 0) = a + sh z t
    congr 1
    rcases t with _ | ⟨⟨i, b⟩ | j⟩
    · exact hc.1 0
    · cases b
      · have w1 := hc.2 _ _ (e5 i ⟨i.val, by omega⟩ rfl 0)
        have w2 := hc.2 _ _ (e6 i ⟨i.val, by omega⟩ rfl)
        rw [hs (tip i) 1, hct i] at w2
        exact (solve _ _ _ (hm0 i) (by rw [← hct i]; exact htm i) (ha0 _) w1 w2).1
      · exact hct i
    · by_cases hj : j.val < n
      · have w1 := hc.2 _ _ (e5 ⟨j.val, hj⟩ j rfl 0)
        have w2 := hc.2 _ _ (e6 ⟨j.val, hj⟩ j rfl)
        rw [hs (tip _) 1, hct _] at w2
        rw [sh_aux_lt z (i := ⟨j.val, hj⟩) (j := j) rfl]
        exact (solve _ _ _ (hm0 _) (by rw [← hct _]; exact htm _) (ha0 _) w1 w2).2
      · rw [sh_aux_ge z (by omega)]
        have w := hc.2 _ _ (e7 j (by omega))
        rw [hc.1] at w
        exact spare _ (ha0 j) (Ne.symm w)

theorem mem_filter_univ_g {α : Type} {f : Fintype α} {p : α → Prop} {d : DecidablePred p}
    (x : α) : x ∈ @Finset.filter α p d (@Finset.univ α f) ↔ p x := by simp

end PEqualNP.Outside.L_meta_61228

theorem PEqualNP.Outside.L_meta_61228 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n h : Nat),
  let T := Option ((Fin n × Bool) ⊕ Fin h)
  let V := T × Fin 3
  let mid := fun (i : Fin n) => (some (Sum.inl (i,false)) : T)
  let tip := fun (i : Fin n) => (some (Sum.inl (i,true)) : T)
  let aux := fun (j : Fin h) => (some (Sum.inr j) : T)
  let base := fun (G : SimpleGraph V) =>
    (∀ (s : T) (a b : Fin 3), a ≠ b → G.Adj (s,a) (s,b)) ∧
    (∀ i a, G.Adj (none,a) (mid i,a) ∧ G.Adj (mid i,a) (tip i,a)) ∧
    (∀ j a, G.Adj (none,a) (aux j,a))
  let proper := fun (K : SimpleGraph (Fin n)) (z : Fin n → Fin 3) =>
    ∀ i j, K.Adj i j → z i ≠ z j
  let fiber := fun (G : SimpleGraph V) (K : SimpleGraph (Fin n)) (z : Fin n → Fin 3) =>
    (Finset.univ : Finset (V → Fin 3)).filter (fun c =>
      (∀ a, c (none,a) = a) ∧ (∀ x y, G.Adj x y → c x ≠ c y) ∧
      (∀ i j, K.Adj i j → c (tip i,0) ≠ c (tip j,0)) ∧
      (∀ i, c (tip i,0) = z i))
  n ≤ h ↔ ∃ G : SimpleGraph V, base G ∧
    ∀ K z, (fiber G K z).card = if proper K z then 1 else 0) := by
  intro n h
  dsimp only
  constructor
  · intro hnh
    obtain ⟨⟨hb1, hb2, hb3⟩, hval, huniq⟩ := PEqualNP.Outside.L_meta_61228.easy hnh
    refine ⟨_, ⟨hb1, hb2, hb3⟩, fun K z => ?_⟩
    by_cases hp : ∀ i j, K.Adj i j → z i ≠ z j
    · rw [if_pos hp]
      apply Finset.card_eq_one.mpr
      refine ⟨PEqualNP.Outside.L_meta_61228.col z, ?_⟩
      ext c
      rw [PEqualNP.Outside.L_meta_61228.mem_filter_univ_g, Finset.mem_singleton]
      constructor
      · rintro ⟨h0, h1, _, h3⟩
        exact huniq z c ⟨h0, h1⟩ h3
      · rintro rfl
        refine ⟨(hval z).1.1, (hval z).1.2, fun i j hij => ?_, (hval z).2⟩
        rw [(hval z).2, (hval z).2]
        exact hp i j hij
    · rw [if_neg hp]
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_of_forall_notMem
      intro c hc
      rw [PEqualNP.Outside.L_meta_61228.mem_filter_univ_g] at hc
      obtain ⟨_, _, h2, h3⟩ := hc
      exact hp (fun i j hij => by rw [← h3 i, ← h3 j]; exact h2 i j hij)
  · rintro ⟨G, ⟨hb1, hb2, hb3⟩, hcard⟩
    have h1 := fun z => (hcard ⊥ z).trans (if_pos (fun i j hij => absurd hij (by simp)))
    refine PEqualNP.Outside.L_meta_61228.hard hb1 hb2 hb3 (fun z => ?_) ?_
    · obtain ⟨c, hc⟩ := Finset.card_eq_one.mp (h1 z)
      have hm : c ∈ ({c} : Finset _) := Finset.mem_singleton_self c
      rw [← hc, PEqualNP.Outside.L_meta_61228.mem_filter_univ_g] at hm
      exact ⟨c, ⟨hm.1, hm.2.1⟩, hm.2.2.2⟩
    · intro z c d hc hct hd hdt
      apply Finset.card_le_one.mp (le_of_eq (h1 z))
      · rw [PEqualNP.Outside.L_meta_61228.mem_filter_univ_g]
        exact ⟨hc.1, hc.2, fun i j hij => absurd hij (by simp), hct⟩
      · rw [PEqualNP.Outside.L_meta_61228.mem_filter_univ_g]
        exact ⟨hd.1, hd.2, fun i j hij => absurd hij (by simp), hdt⟩

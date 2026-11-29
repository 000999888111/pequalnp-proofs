import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3130_aux

variable {q alphabet n : ℕ} {addr : Fin n → Fin q} {jump : Fin n → Fin alphabet → Fin n ⊕ Bool}
  {walk : (Fin q → Fin alphabet) → ℕ → Fin n ⊕ Bool}

theorem stay
    (hstep : ∀ x t, walk x (t+1) = (walk x t).elim (fun i => jump i (x (addr i))) Sum.inr)
    (x : Fin q → Fin alphabet) (t : ℕ) (b : Bool) (h : walk x t = Sum.inr b) :
    ∀ d, walk x (t + d) = Sum.inr b := by
  intro d
  induction d with
  | zero => simpa using h
  | succ d ih => rw [← add_assoc, hstep, ih, Sum.elim_inr]

theorem lt_of_inl
    (hstep : ∀ x t, walk x (t+1) = (walk x t).elim (fun i => jump i (x (addr i))) Sum.inr)
    {ans : (Fin q → Fin alphabet) → Bool} (hend : ∀ x, walk x n = Sum.inr (ans x))
    (x : Fin q → Fin alphabet) (t : ℕ) (i : Fin n) (h : walk x t = Sum.inl i) : t < n := by
  by_contra hc
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hc)
  rw [stay hstep x n (ans x) (hend x) d] at h
  cases h

theorem mono_aux (hjump : ∀ i z j, jump i z = Sum.inl j → i.val < j.val)
    (hstep : ∀ x t, walk x (t+1) = (walk x t).elim (fun i => jump i (x (addr i))) Sum.inr)
    (x : Fin q → Fin alphabet) (u : ℕ) (i : Fin n) (hu : walk x u = Sum.inl i) :
    ∀ d (j : Fin n), walk x (u + 1 + d) = Sum.inl j → i.val < j.val := by
  intro d
  induction d with
  | zero =>
    intro j hj
    rw [add_zero, hstep, hu, Sum.elim_inl] at hj
    exact hjump _ _ _ hj
  | succ d ih =>
    intro j hj
    rw [← add_assoc, hstep] at hj
    cases hw : walk x (u + 1 + d) with
    | inl j' =>
      rw [hw, Sum.elim_inl] at hj
      exact lt_trans (ih j' hw) (hjump _ _ _ hj)
    | inr b =>
      rw [hw, Sum.elim_inr] at hj
      cases hj

theorem mono (hjump : ∀ i z j, jump i z = Sum.inl j → i.val < j.val)
    (hstep : ∀ x t, walk x (t+1) = (walk x t).elim (fun i => jump i (x (addr i))) Sum.inr)
    (x : Fin q → Fin alphabet) (u v : ℕ) (i j : Fin n) (hu : walk x u = Sum.inl i)
    (hv : walk x v = Sum.inl j) (huv : u < v) : i.val < j.val := by
  obtain ⟨d, rfl⟩ : ∃ d, v = u + 1 + d := ⟨v - (u + 1), by omega⟩
  exact mono_aux hjump hstep x u i hu d j hv

theorem shift
    (hstep : ∀ x t, walk x (t+1) = (walk x t).elim (fun i => jump i (x (addr i))) Sum.inr)
    (x y : Fin q → Fin alphabet) (a b D : ℕ) (h0 : walk x a = walk y b)
    (hag : ∀ d < D, ∀ i, walk x (a + d) = Sum.inl i → x (addr i) = y (addr i)) :
    ∀ d ≤ D, walk x (a + d) = walk y (b + d) := by
  intro d
  induction d with
  | zero => intro _; simpa using h0
  | succ d ih =>
    intro hd
    have ih' := ih (by omega)
    rw [← add_assoc, ← add_assoc, hstep, hstep, ← ih']
    cases hw : walk x (a + d) with
    | inl i =>
      rw [Sum.elim_inl, Sum.elim_inl, hag d (by omega) i hw]
    | inr c => rfl

theorem disj
    (hstep : ∀ x t, walk x (t+1) = (walk x t).elim (fun i => jump i (x (addr i))) Sum.inr)
    {ans : (Fin q → Fin alphabet) → Bool} (hend : ∀ x, walk x n = Sum.inr (ans x))
    (hro : ∀ x u v i j, u < v → v < n → walk x u = Sum.inl i →
      walk x v = Sum.inl j → addr i ≠ addr j)
    {root : Fin n} (hstart : ∀ x, walk x 0 = Sum.inl root)
    (y : Fin q → Fin alphabet) (v : ℕ) (j : Fin n) (hyv : walk y v = Sum.inl j)
    (x : Fin q → Fin alphabet) (w : ℕ) (hxw : walk x w = Sum.inl j) :
    ∀ d (i' : Fin n), walk x (w + d) = Sum.inl i' →
      ∀ u < v, ∀ i, walk y u = Sum.inl i → addr i ≠ addr i' := by
  intro d
  refine Nat.strong_induction_on d ?_
  intro d IH i' hi' u hu i hyu heq
  classical
  let z : Fin q → Fin alphabet := fun b =>
    if (∃ u' < v, ∃ i0, walk y u' = Sum.inl i0 ∧ addr i0 = b) then y b else x b
  have hz : ∀ b, z b = if (∃ u' < v, ∃ i0, walk y u' = Sum.inl i0 ∧ addr i0 = b)
      then y b else x b := fun b => rfl
  have h1 : ∀ s ≤ v, walk y s = walk z s := by
    intro s0 hs0
    have := shift hstep y z 0 0 v ((hstart y).trans (hstart z).symm) (by
      intro s hs i1 hi1
      rw [hz]
      split_ifs with hc
      · rfl
      · exact absurd ⟨s, hs, i1, by simpa using hi1, rfl⟩ hc) s0 hs0
    simpa using this
  have hzj : walk z v = Sum.inl j := by
    rw [← h1 v le_rfl, hyv]
  have h2 : ∀ s ≤ d, walk x (w + s) = walk z (v + s) := by
    refine shift hstep x z w v d (by rw [hxw, hzj]) ?_
    intro s hs i1 hi1
    rw [hz]
    split_ifs with hc
    · obtain ⟨u', hu', i0, hy0, ha⟩ := hc
      exact absurd ha (IH s hs i1 hi1 u' hu' i0 hy0)
    · rfl
  have hzv : walk z (v + d) = Sum.inl i' := by rw [← h2 d le_rfl, hi']
  have hzu : walk z u = Sum.inl i := by
    rw [← h1 u hu.le, hyu]
  exact hro z u (v + d) i i' (by omega) (lt_of_inl hstep hend z _ _ hzv) hzu hzv heq

def inPast (walk : (Fin q → Fin alphabet) → ℕ → Fin n ⊕ Bool) (addr : Fin n → Fin q)
    (j : Fin n) (b : Fin q) : Prop :=
  ∃ (x : Fin q → Fin alphabet) (u v : ℕ) (i : Fin n), u < v ∧ v < n ∧
    walk x u = Sum.inl i ∧ addr i = b ∧ walk x v = Sum.inl j

theorem growth
    (hstep : ∀ x t, walk x (t+1) = (walk x t).elim (fun i => jump i (x (addr i))) Sum.inr)
    {ans : (Fin q → Fin alphabet) → Bool} (hend : ∀ x, walk x n = Sum.inr (ans x))
    (hro : ∀ x u v i j, u < v → v < n → walk x u = Sum.inl i →
      walk x v = Sum.inl j → addr i ≠ addr j)
    {root : Fin n} (hstart : ∀ x, walk x 0 = Sum.inl root)
    (x : Fin q → Fin alphabet) (t : ℕ) (i j : Fin n) (hi : walk x t = Sum.inl i)
    (hj : walk x (t + 1) = Sum.inl j) (b : Fin q) (hb : b = addr i ∨ inPast walk addr i b) :
    inPast walk addr j b := by
  classical
  rcases hb with rfl | ⟨y, u, v, i0, huv, hvn, hyu, hb, hyv⟩
  · exact ⟨x, t, t + 1, i, by omega, lt_of_inl hstep hend x _ _ hj, hi, rfl, hj⟩
  · let y' : Fin q → Fin alphabet := Function.update y (addr i) (x (addr i))
    have hsh : ∀ s ≤ v, walk y s = walk y' s := by
      intro s0 hs0
      have := shift hstep y y' 0 0 v ((hstart y).trans (hstart y').symm) (by
        intro s hs i1 hi1
        have hne : addr i1 ≠ addr i := hro y s v i1 i hs hvn (by simpa using hi1) hyv
        exact (Function.update_of_ne hne _ _).symm) s0 hs0
      simpa using this
    have hy'v : walk y' v = Sum.inl i := by
      rw [← hsh v le_rfl, hyv]
    have hy'u : walk y' u = Sum.inl i0 := by
      rw [← hsh u huv.le, hyu]
    have hy'v1 : walk y' (v + 1) = Sum.inl j := by
      rw [hstep, hy'v, Sum.elim_inl, ← hj, hstep, hi, Sum.elim_inl]
      simp only [y', Function.update_self]
    exact ⟨y', u, v + 1, i0, by omega, lt_of_inl hstep hend y' _ _ hy'v1, hy'u, hb, hy'v1⟩

theorem exists_cross (c : ℕ → ℕ) (k : ℕ) (h0 : c 0 < k) :
    ∀ N, k ≤ c N → ∃ t < N, c t < k ∧ k ≤ c (t + 1) := by
  intro N
  induction N with
  | zero => intro h; omega
  | succ N ih =>
    intro h
    by_cases hN : k ≤ c N
    · obtain ⟨t, ht, h1, h2⟩ := ih hN
      exact ⟨t, by omega, h1, h2⟩
    · exact ⟨N, by omega, by omega, h⟩

theorem mem_filter' {α : Type} {p : α → Prop} {inst : DecidablePred p} {s : Finset α} {a : α} :
    a ∈ (letI := inst; s.filter p) ↔ a ∈ s ∧ p a := by
  let _ := inst
  exact Finset.mem_filter

theorem mem_insert' {α : Type} {inst : DecidableEq α} {s : Finset α} {a b : α} :
    b ∈ (letI := inst; insert a s) ↔ b = a ∨ b ∈ s := by
  let _ := inst
  exact Finset.mem_insert

theorem mem_insert_self' {α : Type} {inst : DecidableEq α} (a : α) (s : Finset α) :
    a ∈ (letI := inst; insert a s) := by
  let _ := inst
  exact Finset.mem_insert_self a s

theorem card_insert_le' {α : Type} {inst : DecidableEq α} (a : α) (s : Finset α) :
    (letI := inst; insert a s).card ≤ s.card + 1 := by
  let _ := inst
  exact Finset.card_insert_le a s

end PEqualNP.Outside.L_lib_3130_aux

open PEqualNP.Outside.L_lib_3130_aux in
theorem PEqualNP.Outside.L_lib_3130 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ q alphabet n : ℕ, 0 < alphabet →
  let B := Fin q
  let A := Fin alphabet
  let Q := Fin n
  let T := Q ⊕ Bool
  let X := B → A
  ∀ (root : Q) (addr : Q → B) (jump : Q → A → T)
    (walk : X → ℕ → T) (ans : X → Bool),
    (∀ i z j, jump i z = Sum.inl j → i.val < j.val) →
    (∀ x, walk x 0 = Sum.inl root ∧ walk x n = Sum.inr (ans x)) →
    (∀ x t, walk x (t+1) = (walk x t).elim (fun i => jump i (x (addr i))) Sum.inr) →
    (∀ x u v i j, u < v → v < n → walk x u = Sum.inl i →
      walk x v = Sum.inl j → addr i ≠ addr j) →
    let past := fun state : T => state.elim (fun j => Finset.univ.filter (fun b : B =>
      ∃ (x : X) (u v : ℕ) (i : Q), u < v ∧ v < n ∧ walk x u = Sum.inl i ∧
        addr i = b ∧ walk x v = Sum.inl j)) (fun _ => Finset.univ)
    let uses := fun (x : X) (e : Q × T) => ∃ t < n,
      walk x t = Sum.inl e.1 ∧ walk x (t+1) = e.2
    ∀ k : ℕ, 0 < k → k ≤ q →
      let F := Finset.univ.filter (fun e : Q × T => (∃ x, uses x e) ∧
        (past (Sum.inl e.1)).card < k ∧ k ≤ (past e.2).card)
      F.card ≤ alphabet*n ∧ (∀ x, ∃! e : Q × T, e ∈ F ∧ uses x e) ∧
      ∀ e ∈ F,
        let L := insert (addr e.1) (past (Sum.inl e.1))
        (∃ S : Finset B, S.card = k ∧ L ⊆ S ∧ S ⊆ past e.2) ∧
        ∀ S : Finset B, L ⊆ S → S ⊆ past e.2 →
          (∀ x y : X, (∀ b ∈ S, x b = y b) → (uses x e ↔ uses y e)) ∧
          ∀ x y : X, uses x e → uses y e → (∀ b ∉ S, x b = y b) → ans x = ans y) := by
  intro q alphabet n halpha B A Q T X root addr jump walk ans hjump hwalk hstep hro past uses k hk0 hkq F
  have hend : ∀ x, walk x n = Sum.inr (ans x) := fun x => (hwalk x).2
  have hpast : ∀ (j : Q) (b : B), b ∈ past (Sum.inl j) ↔ inPast walk addr j b := by
    intro j b
    exact mem_filter'.trans (and_iff_right (Finset.mem_univ _))
  have hpastr : ∀ (c : Bool) (b : B), b ∈ past (Sum.inr c) := by
    intro c b
    exact Finset.mem_univ b
  have hpastq : ∀ (c : Bool), (past (Sum.inr c)).card = q := by
    intro c
    have : past (Sum.inr c) = Finset.univ := Finset.eq_univ_of_forall (hpastr c)
    rw [this, Finset.card_univ, Fintype.card_fin]
  have hroot : (past (Sum.inl root)).card = 0 := by
    rw [Finset.card_eq_zero]
    apply Finset.eq_empty_of_forall_notMem
    intro b hb
    rw [hpast] at hb
    obtain ⟨x, u, v, i, huv, hvn, hxu, hb, hxv⟩ := hb
    have := mono hjump hstep x 0 v root root (hwalk x).1 hxv (by omega)
    exact lt_irrefl _ this
  have hsub : ∀ x t, past (walk x t) ⊆ past (walk x (t+1)) := by
    intro x t b hb
    cases hw : walk x t with
    | inr c =>
      rw [hstep, hw, Sum.elim_inr]
      exact hpastr _ _
    | inl i =>
      rw [hw] at hb
      cases hw' : walk x (t+1) with
      | inr c => exact hpastr c b
      | inl j =>
        rw [hpast] at hb ⊢
        exact growth hstep hend hro (fun x => (hwalk x).1) x t i j hw hw' b (Or.inr hb)
  have hmono : ∀ x a d, past (walk x a) ⊆ past (walk x (a + d)) := by
    intro x a d
    induction d with
    | zero => exact Finset.Subset.refl _
    | succ d ih =>
      refine ih.trans ?_
      rw [← add_assoc]
      exact hsub x (a + d)
  have hcmono : ∀ x a b, a ≤ b → (past (walk x a)).card ≤ (past (walk x b)).card := by
    intro x a b hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    exact Finset.card_le_card (hmono x a d)
  have hstep1 : ∀ x t (i : Q), walk x t = Sum.inl i → walk x (t+1) = jump i (x (addr i)) := by
    intro x t i h
    rw [hstep, h, Sum.elim_inl]
  refine ⟨?_, ?_, ?_⟩
  · have hFsub : F ⊆ (Finset.univ : Finset (Q × A)).image (fun p => (p.1, jump p.1 p.2)) := by
      rintro ⟨i, s⟩ he
      obtain ⟨_, ⟨x, t, htn, h1, h2⟩, _⟩ := mem_filter'.1 he
      rw [Finset.mem_image]
      refine ⟨(i, x (addr i)), Finset.mem_univ _, ?_⟩
      show (i, jump i (x (addr i))) = (i, s)
      rw [← hstep1 x t i h1]
      rw [h2]
    calc F.card ≤ _ := Finset.card_le_card hFsub
      _ ≤ (Finset.univ : Finset (Q × A)).card := Finset.card_image_le
      _ = alphabet * n := by
        rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
  · intro x
    obtain ⟨t, htn, h1, h2⟩ := exists_cross (fun t => (past (walk x t)).card) k
      (by show (past (walk x 0)).card < k; rw [(hwalk x).1, hroot]; exact hk0) n
      (by show k ≤ (past (walk x n)).card; rw [hend x, hpastq]; exact hkq)
    change (past (walk x t)).card < k at h1
    change k ≤ (past (walk x (t+1))).card at h2
    cases hw : walk x t with
    | inr c =>
      rw [hw, hpastq] at h1
      omega
    | inl i =>
      rw [hw] at h1
      refine ⟨(i, walk x (t+1)), ⟨?_, ⟨t, htn, hw, rfl⟩⟩, ?_⟩
      · exact mem_filter'.2 ⟨Finset.mem_univ _, ⟨x, t, htn, hw, rfl⟩, h1, h2⟩
      · rintro ⟨i', s'⟩ ⟨hmem, ⟨t', ht'n, h1', h2'⟩⟩
        obtain ⟨_, _, hlt', hge'⟩ := mem_filter'.1 hmem
        have hc1 : (past (walk x t')).card < k := by
          have : walk x t' = Sum.inl i' := h1'
          rw [this]; exact hlt'
        have hc2 : k ≤ (past (walk x (t'+1))).card := by
          have : walk x (t'+1) = s' := h2'
          rw [this]; exact hge'
        have htt : t' = t := by
          rcases lt_trichotomy t' t with h | h | h
          · have := hcmono x (t'+1) t (by omega)
            rw [hw] at this
            omega
          · exact h
          · have := hcmono x (t+1) t' (by omega)
            omega
        subst htt
        have hi : i' = i := by
          have : walk x t' = Sum.inl i' := h1'
          rw [hw] at this
          exact (Sum.inl.inj this).symm
        subst hi
        have : walk x (t'+1) = s' := h2'
        rw [this]
  · rintro ⟨i, s⟩ he L
    obtain ⟨_, ⟨x0, t0, ht0, hx0, hx0'⟩, hlt, hge⟩ := mem_filter'.1 he
    have hx0a : walk x0 t0 = Sum.inl i := hx0
    have hx0b : walk x0 (t0+1) = s := hx0'
    have hlt' : (past (Sum.inl i)).card < k := hlt
    have hge' : k ≤ (past s).card := hge
    have hLsub : L ⊆ past s := by
      intro b hb
      cases s with
      | inr c => exact hpastr c b
      | inl j =>
        rw [hpast]
        have hb' : b = addr i ∨ b ∈ past (Sum.inl i) := mem_insert'.1 hb
        refine growth hstep hend hro (fun x => (hwalk x).1) x0 t0 i j hx0a hx0b b ?_
        rcases hb' with h | h
        · exact Or.inl h
        · exact Or.inr ((hpast i b).1 h)
    have hLcard : L.card ≤ k := by
      have : L.card ≤ (past (Sum.inl i)).card + 1 := card_insert_le' _ _
      omega
    refine ⟨?_, ?_⟩
    · obtain ⟨S, h1, h2, h3⟩ := Finset.exists_subsuperset_card_eq hLsub hLcard hge'
      exact ⟨S, h3, h1, h2⟩
    · intro S hLS hSp
      have haddr : addr i ∈ S := hLS (mem_insert_self' _ _)
      have key : ∀ x y : X, (∀ b ∈ S, x b = y b) → uses x (i, s) → uses y (i, s) := by
        rintro x y hxy ⟨t, htn, h1, h2⟩
        have h1' : walk x t = Sum.inl i := h1
        have h2' : walk x (t+1) = s := h2
        have hag : ∀ d < t, ∀ i1, walk x (0 + d) = Sum.inl i1 → x (addr i1) = y (addr i1) := by
          intro d hd i1 hi1
          apply hxy
          apply hLS
          rw [mem_insert']
          right
          rw [hpast]
          exact ⟨x, d, t, i1, hd, htn, by simpa using hi1, rfl, h1'⟩
        have hsh : walk x t = walk y t := by
          simpa using shift hstep x y 0 0 t ((hwalk x).1.trans (hwalk y).1.symm) hag t le_rfl
        have hyt : walk y t = Sum.inl i := by rw [← hsh, h1']
        refine ⟨t, htn, hyt, ?_⟩
        show walk y (t+1) = s
        rw [hstep1 y t i hyt, ← hxy _ haddr, ← hstep1 x t i h1', h2']
      refine ⟨fun x y hxy => ⟨key x y hxy, key y x (fun b hb => (hxy b hb).symm)⟩, ?_⟩
      rintro x y ⟨tx, htx, hx1, hx2⟩ ⟨ty, hty, hy1, hy2⟩ hxy
      have hx2' : walk x (tx+1) = s := hx2
      have hy2' : walk y (ty+1) = s := hy2
      cases s with
      | inr c =>
        have ex := stay hstep x (tx+1) c hx2' (n - (tx+1))
        have ey := stay hstep y (ty+1) c hy2' (n - (ty+1))
        rw [show tx + 1 + (n - (tx + 1)) = n by omega, hend] at ex
        rw [show ty + 1 + (n - (ty + 1)) = n by omega, hend] at ey
        rw [Sum.inr.inj ex, Sum.inr.inj ey]
      | inl j =>
        have hag : ∀ d < n, ∀ i1, walk x (tx + 1 + d) = Sum.inl i1 → x (addr i1) = y (addr i1) := by
          intro d _ i1 hi1
          apply hxy
          intro hmem
          have hp := (hpast j (addr i1)).1 (hSp hmem)
          obtain ⟨y', u, v, i0, huv, _, hy'u, hb, hy'v⟩ := hp
          exact disj hstep hend hro (fun x => (hwalk x).1) y' v j hy'v x (tx+1) hx2' d i1 hi1 u huv i0 hy'u hb
        have hsh := shift hstep x y (tx+1) (ty+1) n (by rw [hx2', hy2']) hag n le_rfl
        have ex := stay hstep x n (ans x) (hend x) (tx+1)
        have ey := stay hstep y n (ans y) (hend y) (ty+1)
        rw [show n + (tx + 1) = tx + 1 + n by omega] at ex
        rw [show n + (ty + 1) = ty + 1 + n by omega] at ey
        rw [ex, ey] at hsh
        exact Sum.inr.inj hsh

import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3131_aux

namespace ReadOnceBase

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

end ReadOnceBase

open ReadOnceBase in
theorem abstractReadOnce : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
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

/- The abstract read-once crossing theorem used below is by petejkim,
   https://github.com/open-goat/pequalnp-proofs/pull/67067
   (commit 2f5c9d1c2529441ea10d474eb44e4f9489ab8749). -/

namespace PathReadOnce3131

open scoped Classical
noncomputable section

variable {q n : ℕ} {G M : Type}
abbrev X (q : ℕ) := Fin q → Fin 16
abbrev State (n : ℕ) := Fin n ⊕ Bool
abbrev Edge (n : ℕ) := Fin n × State n

def uses (walk : G → ℕ → State n) (D : G) (e : Edge n) : Prop :=
  ∃ i < n, walk D i = Sum.inl e.1 ∧ walk D (i+1) = e.2

def past (H : Finset G) (addr : Fin n → Fin q) (walk : G → ℕ → State n)
    (s : State n) : Finset (Fin q) :=
  s.elim (fun y => Finset.univ.filter (fun b =>
    ∃ D ∈ H, ∃ (i j : ℕ) (x : Fin n), i < j ∧ j < n ∧
      walk D i = Sum.inl x ∧ addr x = b ∧ walk D j = Sum.inl y)) (fun _ => Finset.univ)

def crossing (H : Finset G) (addr : Fin n → Fin q) (walk : G → ℕ → State n)
    (k : ℕ) : Finset (Edge n) :=
  Finset.univ.filter (fun e => (∃ D ∈ H, uses walk D e) ∧
    (past H addr walk (Sum.inl e.1)).card < k ∧ k ≤ (past H addr walk e.2).card)

set_option maxHeartbeats 3000000 in
theorem crossing_rectangles (H : Finset G) (encode : X q → G)
    (range_eq : ∀ D, D ∈ H ↔ ∃ x, encode x = D)
    (mask : Fin q → G → M) (symbol : Fin q → Fin 16 → M)
    (locality : ∀ x b, mask b (encode x) = symbol b (x b))
    (root : Fin n) (addr : Fin n → Fin q) (jump : Fin n → M → State n)
    (walk : G → ℕ → State n) (ans : G → Bool)
    (forward : ∀ i z j, jump i z = Sum.inl j → i.val < j.val)
    (ends : ∀ D ∈ H, walk D 0 = Sum.inl root ∧ walk D n = Sum.inr (ans D))
    (step : ∀ D ∈ H, ∀ t, walk D (t+1) =
      (walk D t).elim (fun j => jump j (mask (addr j) D)) Sum.inr)
    (once : ∀ D ∈ H, ∀ i j u v, i < j → j < n → walk D i = Sum.inl u →
      walk D j = Sum.inl v → addr u ≠ addr v)
    (k : ℕ) (pos : 0 < k) (le : k ≤ q) :
    let C := crossing H addr walk k
    C.card ≤ 16*n ∧
    (∀ D ∈ H, ∃! e, e ∈ C ∧ uses walk D e) ∧
    ∀ e ∈ C, ∃ S : Finset (Fin q), S.card = k ∧
      (∀ x y : X q, (∀ b ∈ S, x b = y b) →
        (uses walk (encode x) e ↔ uses walk (encode y) e)) ∧
      ∀ x y : X q, uses walk (encode x) e → uses walk (encode y) e →
        (∀ b ∉ S, x b = y b) → ans (encode x) = ans (encode y) := by
  classical
  letI : ∀ Z : Prop, Decidable Z := Classical.propDecidable
  let w (x : X q) := walk (encode x)
  let p : State n → Finset (Fin q) := fun s => s.elim (fun z => Finset.univ.filter (fun b =>
    ∃ (x : X q) (i j : ℕ) (v : Fin n), i < j ∧ j < n ∧ w x i = Sum.inl v ∧
      addr v = b ∧ w x j = Sum.inl z)) (fun _ => Finset.univ)
  let C := Finset.univ.filter (fun e : Edge n =>
    (∃ x : X q, uses w x e) ∧ (p (Sum.inl e.1)).card < k ∧ k ≤ (p e.2).card)
  have mem x : encode x ∈ H := (range_eq _).mpr ⟨x,rfl⟩
  have p_eq (s : State n) : p s = past H addr walk s := by
    cases s with
    | inr b => rfl
    | inl j =>
      ext b
      simp only [p,past,Sum.elim_inl,Finset.mem_filter,Finset.mem_univ,true_and]
      constructor
      · rintro ⟨x, rest⟩; exact ⟨encode x,mem x,rest⟩
      · rintro ⟨D,hD,rest⟩; obtain ⟨x,rfl⟩ := (range_eq _).mp hD; exact ⟨x,rest⟩
  have C_eq : C = crossing H addr walk k := by
    ext e
    simp only [C,crossing,Finset.mem_filter,Finset.mem_univ,true_and,p_eq]
    apply and_congr_left
    intro _
    constructor
    · rintro ⟨x,hx⟩; exact ⟨encode x,mem x,hx⟩
    · rintro ⟨D,hD,hx⟩; obtain ⟨x,rfl⟩ := (range_eq _).mp hD; exact ⟨x,hx⟩
  have next (x : X q) (t : ℕ) : w x (t+1) = (w x t).elim
      (fun j => jump j (symbol (addr j) (x (addr j)))) Sum.inr := by
    simpa only [w,locality] using step (encode x) (mem x) t
  have base := abstractReadOnce q 16 n (Nat.succ_pos 15) root addr
    (fun i a => jump i (symbol (addr i) a)) w (fun x => ans (encode x))
    (fun i a j => forward i _ j) (fun x => ends (encode x) (mem x)) next
    (fun x => once (encode x) (mem x)) k pos le
  have cc : C.card ≤ 16*n := base.1
  have unique (x : X q) : ∃! e, e ∈ C ∧ uses w x e := base.2.1 x
  rw [← C_eq]
  refine ⟨cc, ?_, ?_⟩
  · intro D hD
    obtain ⟨x,rfl⟩ := (range_eq _).mp hD
    exact unique x
  · intro e he
    obtain ⟨S,hk,sub,sup⟩ := (base.2.2 e he).1
    exact ⟨S,hk,(base.2.2 e he).2 S sub sup⟩

end
end PathReadOnce3131

namespace PathHotBounds

open scoped BigOperators

theorem sum_energy {ι : Type*} (I : Finset ι) (b c : ι → ℝ) {M H : ℝ}
    (hm : 0 ≤ M) (localBound : ∀ i ∈ I, (b i)^2 * M ≤ c i * H) :
    (∑ i ∈ I, b i)^2 * M ≤ I.card * ((∑ i ∈ I, c i) * H) := by
  calc
    _ ≤ ((I.card : ℝ) * ∑ i ∈ I, (b i)^2) * M :=
      mul_le_mul_of_nonneg_right sq_sum_le_card_mul_sum_sq hm
    _ = I.card * (∑ i ∈ I, (b i)^2 * M) := by rw [mul_assoc, Finset.sum_mul]
    _ ≤ I.card * (∑ i ∈ I, c i * H) := by
      apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum localBound)
      positivity
    _ = _ := by rw [Finset.sum_mul]

theorem energy_of_sqrt {b c H M : ℝ} (hh : 0 < H) (hm : 0 < M) (hc : 0 ≤ c)
    (bound : |b/H| ≤ Real.sqrt ((c/H)/M)) : b^2 * M ≤ c*H := by
  have q : (b/H)^2 ≤ (c/H)/M := by
    rw [← sq_abs (b/H)]
    exact (Real.le_sqrt (abs_nonneg _) (by positivity)).mp bound
  apply (div_le_div_iff_of_pos_right (by positivity : 0 < H^2)).mp
  calc
    b^2*M/H^2 = (b/H)^2*M := by ring
    _ ≤ c/H := (le_div_iff₀ hm).mp q
    _ = c*H/H^2 := by field_simp

theorem normalize_hot {B Z C N K M : ℝ} (hn : 0 < N) (hm : 0 < M)
    (hmiss : |B-Z| ≤ N-C) (he : Z^2*M ≤ N*K*C) :
    |B/N| ≤ 1-C/N+Real.sqrt (K*(C/N)/M) := by
  have hsq : (Z/N)^2 ≤ K*(C/N)/M := by
    apply (le_div_iff₀ hm).mpr
    calc
      _ = Z^2*M/N^2 := by ring
      _ ≤ N*K*C/N^2 := div_le_div_of_nonneg_right he (sq_nonneg _)
      _ = _ := by field_simp
  have hz : |Z / N| ≤ Real.sqrt (K*(C/N)/M) :=
    Real.le_sqrt_of_sq_le (by simpa only [sq_abs] using hsq)
  have hr : |(B-Z)/N| ≤ 1-C/N := by
    rw [abs_div, abs_of_pos hn]
    calc
      _ ≤ (N-C)/N := div_le_div_of_nonneg_right hmiss hn.le
      _ = _ := by field_simp
  calc
    _ = |(B-Z)/N+Z/N| := by congr 1; ring
    _ ≤ |(B-Z)/N|+|Z/N| := abs_add_le _ _
    _ ≤ _ := add_le_add hr hz

noncomputable def bias {δ : Type*} (H : Finset δ) (w : δ → Prop) : ℝ := by
  classical
  exact 2*((H.filter w).card : ℝ) - (H.card : ℝ)

theorem abs_bias_le {δ : Type*} (H : Finset δ) (w : δ → Prop) :
    |bias H w| ≤ H.card := by
  classical
  have h : ((H.filter w).card : ℝ) ≤ H.card := by exact_mod_cast Finset.card_filter_le H w
  have hpos : (0:ℝ) ≤ (H.filter w).card := by positivity
  unfold bias
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem bias_sign {δ : Type*} (H : Finset δ) (w : δ → Prop) :
    letI : ∀ p : Prop, Decidable p := Classical.propDecidable
    bias H w = ∑ d ∈ H, if w d then (1:ℝ) else -1 := by
  classical
  have eqn (d : δ) : (if w d then (1:ℝ) else -1) = 2*(if w d then (1:ℝ) else 0)-1 := by
    by_cases h : w d <;> norm_num [h]
  simp_rw [eqn]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp [bias]

noncomputable def cell {δ ε : Type*} (H : Finset δ) (tag : δ → ε) (e : ε) := by
  classical
  exact H.filter (fun d => tag d = e)

noncomputable def covered {δ ε : Type*} (H : Finset δ) (tag : δ → ε) (J : Finset ε) := by
  classical
  exact H.filter (fun d => tag d ∈ J)

theorem sum_cell_card {δ ε : Type*} (H : Finset δ) (tag : δ → ε) (J : Finset ε) :
    ∑ e ∈ J, (cell H tag e).card = (covered H tag J).card := by
  classical
  exact Finset.sum_card_fiberwise_eq_card_filter H J tag

theorem sum_cell_bias {δ ε : Type*} (H : Finset δ) (tag : δ → ε) (J : Finset ε) (w : δ → Prop) :
    ∑ e ∈ J, bias (cell H tag e) w = bias (covered H tag J) w := by
  classical
  simp_rw [bias_sign]
  exact Finset.sum_fiberwise_eq_sum_filter H J tag _

theorem missed_bias {δ ε : Type*} (H : Finset δ) (tag : δ → ε) (J : Finset ε) (w : δ → Prop) :
    |bias H w - bias (covered H tag J) w| ≤ (H.card : ℝ) - (covered H tag J).card := by
  classical
  let A := covered H tag J
  have ha : A ⊆ H := Finset.filter_subset _ _
  have eqn : bias (H \ A) w + bias A w = bias H w := by
    simp_rw [bias_sign]
    exact Finset.sum_sdiff ha
  have cnt : ((H \ A).card : ℝ) = (H.card : ℝ) - A.card := by
    rw [Finset.card_sdiff_of_subset ha, Nat.cast_sub (Finset.card_le_card ha)]
  change |bias H w - bias A w| ≤ (H.card : ℝ) - A.card
  rw [show bias H w - bias A w = bias (H \ A) w by linarith, ← cnt]
  exact abs_bias_le _ _

theorem seeded_hot {υ δ ε : Type*} (U : Finset υ) (H : Finset δ)
    (tag : υ → δ → ε) (w : υ → δ → Prop) (hot : υ → Finset ε)
    {K : ℕ} {M : ℝ} (hu : U.Nonempty) (hh : H.Nonempty) (hm : 0 < M)
    (hK : ∀ u ∈ U, (hot u).card ≤ K)
    (hE : ∀ u ∈ U, ∀ e ∈ hot u,
      (bias (cell H (tag u) e) (w u))^2 * M ≤
        ((cell H (tag u) e).card : ℝ) * H.card) :
    let N : ℝ := (U.card : ℝ) * H.card
    let C : ℝ := ∑ u ∈ U, ((covered H (tag u) (hot u)).card : ℝ)
    |(∑ u ∈ U, bias H (w u))/N| ≤ 1 - C/N + Real.sqrt ((K:ℝ)*(C/N)/M) := by
  classical
  let S (u : υ) := covered H (tag u) (hot u)
  let z (u : υ) := bias (S u) (w u)
  let c (u : υ) : ℝ := (S u).card
  have us (u : υ) (pu : u ∈ U) : (z u)^2*M ≤ c u * ((K:ℝ)*H.card) := by
    have he := sum_energy (hot u) (fun e => bias (cell H (tag u) e) (w u))
      (fun e => ((cell H (tag u) e).card : ℝ)) hm.le (hE u pu)
    rw [sum_cell_bias, ← Nat.cast_sum, sum_cell_card] at he
    have hk : ((hot u).card : ℝ) ≤ K := by exact_mod_cast hK u pu
    calc
      _ ≤ (hot u).card * (c u * H.card) := he
      _ ≤ (K:ℝ) * (c u * H.card) := by
        apply mul_le_mul_of_nonneg_right hk
        dsimp [c]
        positivity
      _ = _ := by ring
  have e_all := sum_energy U z c hm.le us
  have missed :
      |(∑ u ∈ U, bias H (w u))-(∑ u ∈ U, z u)| ≤
        (U.card : ℝ)*H.card-(∑ u ∈ U, c u) := by
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ u ∈ U, |bias H (w u)-z u| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ u ∈ U, ((H.card : ℝ) - c u) := Finset.sum_le_sum (fun u _ => missed_bias H _ _ _)
      _ = _ := by simp [Finset.sum_sub_distrib]
  have up : (0:ℝ) < U.card := by exact_mod_cast Finset.card_pos.mpr hu
  have hp : (0:ℝ) < H.card := by exact_mod_cast Finset.card_pos.mpr hh
  apply normalize_hot (mul_pos up hp) hm missed
  exact e_all.trans_eq (by ring)

noncomputable def hits {υ δ : Type*} (U : Finset υ) (H : Finset δ) (w : υ → δ → Prop) : ℕ := by
  classical
  exact ∑ u ∈ U, (H.filter (w u)).card

noncomputable def seen {υ δ ε : Type*} (U : Finset υ) (H : Finset δ)
    (tag : υ → δ → ε) (hot : υ → Finset ε) : ℕ := ∑ u ∈ U, (covered H (tag u) (hot u)).card

theorem hot_bound {υ δ ε : Type*} (U : Finset υ) (H : Finset δ)
    (tag : υ → δ → ε) (w : υ → δ → Prop) (hot : υ → Finset ε)
    {K : ℕ} {M : ℝ} (hu : U.Nonempty) (hh : H.Nonempty) (hm : 0 < M)
    (hK : ∀ u ∈ U, (hot u).card ≤ K)
    (hE : ∀ u ∈ U, ∀ e ∈ hot u, (bias (cell H (tag u) e) (w u))^2 * M ≤
        ((cell H (tag u) e).card : ℝ) * H.card) :
    let N : ℝ := ((U.card*H.card : ℕ):ℝ)
    let p := (hits U H w : ℝ)/N
    let f := (seen U H tag hot : ℝ)/N
    |2*p-1| ≤ 1-f+Real.sqrt ((K:ℝ)*f/M) := by
  classical
  have h := seeded_hot U H tag w hot hu hh hm hK hE
  dsimp only at h ⊢
  have npos : (0:ℝ) < (U.card : ℝ)*H.card := by
    exact_mod_cast Nat.mul_pos (Finset.card_pos.mpr hu) (Finset.card_pos.mpr hh)
  have hb : (∑ u ∈ U, bias H (w u)) =
      2*(hits U H w : ℝ) - (U.card : ℝ)*H.card := by
    simp [bias,hits,Finset.sum_sub_distrib,Finset.mul_sum]
  rw [hb, sub_div, div_self (ne_of_gt npos), mul_div_assoc] at h
  simpa [seen] using h

theorem nodes_bound {υ δ ε : Type*} (U : Finset υ) (H : Finset δ)
    (tag : υ → δ → ε) (w : υ → δ → Prop) (allTags : υ → Finset ε)
    {nNodes : ℕ} {M : ℝ} (hu : U.Nonempty) (hh : H.Nonempty) (hm : 0 < M)
    (hK : ∀ u ∈ U, (allTags u).card ≤ 16*nNodes)
    (cover : ∀ u ∈ U, ∀ d ∈ H, tag u d ∈ allTags u)
    (hE : ∀ u ∈ U, ∀ e ∈ allTags u, (bias (cell H (tag u) e) (w u))^2 * M ≤
        ((cell H (tag u) e).card : ℝ) * H.card) :
    let p := (hits U H w : ℝ)/(((U.card*H.card : ℕ):ℝ))
    (2*p-1)^2*M ≤ 16*(nNodes:ℝ) := by
  classical
  have total : seen U H tag allTags = U.card*H.card := by
    unfold seen
    calc
      _ = ∑ _u ∈ U, H.card := Finset.sum_congr rfl (fun u h =>
        congrArg Finset.card (Finset.filter_true_of_mem (cover u h)))
      _ = _ := by simp
  have bound := hot_bound U H tag w allTags hu hh hm hK hE
  dsimp only at bound ⊢
  have np : (((U.card*H.card : ℕ):ℝ)) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (Nat.mul_pos (Finset.card_pos.mpr hu) (Finset.card_pos.mpr hh))
  rw [total, div_self np, sub_self, zero_add, mul_one] at bound
  push_cast at bound ⊢
  apply (le_div_iff₀ hm).mp
  rw [← sq_abs]
  exact (Real.le_sqrt (abs_nonneg _) (by positivity)).mp bound

noncomputable def transitions {Q T Z : Type*} (nodes : Finset Q) (masks : Q → Finset Z)
    (jump : Q → Z → T) : Finset (Q × T) := by
  classical
  exact nodes.biUnion (fun i => (masks i).image (fun z => (i, jump i z)))

theorem card_transitions {Q T Z : Type*} (nodes : Finset Q) (masks : Q → Finset Z)
    (jump : Q → Z → T) (bound : ∀ i ∈ nodes, (masks i).card ≤ 16) :
    (transitions nodes masks jump).card ≤ 16*nodes.card := by
  classical
  calc
    _ ≤ ∑ i ∈ nodes, ((masks i).image (fun z => (i, jump i z))).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ nodes, 16 := Finset.sum_le_sum (fun i hi => Finset.card_image_le.trans (bound i hi))
    _ = _ := by simp [Nat.mul_comm]

theorem mem_transitions {Q T Z : Type*} (nodes : Finset Q) (masks : Q → Finset Z)
    (jump : Q → Z → T) {i z} (hn : i ∈ nodes) (hz : z ∈ masks i) :
    (i,jump i z) ∈ transitions nodes masks jump := by
  classical
  exact Finset.mem_biUnion.mpr ⟨i,hn,Finset.mem_image.mpr ⟨z,hz,rfl⟩⟩

end PathHotBounds

namespace PathReadBounds3131
open PathReadOnce3131
open scoped BigOperators Classical
noncomputable section

set_option maxHeartbeats 3000000 in
theorem program_bounds {G Mask : Type} {q n seeds : ℕ} (H : Finset G)
    (encode : X q → G) (range_eq : ∀ D, D ∈ H ↔ ∃ x, encode x = D)
    (mask : Fin q → G → Mask) (symbol : Fin q → Fin 16 → Mask)
    (locality : ∀ x b, mask b (encode x) = symbol b (x b)) (good : G → Prop)
    (qs : 2 ≤ q) (seedsPos : 0 < seeds) (M : ℝ) (Mpos : 0 < M)
    (root : Fin seeds → Fin n) (addr : Fin seeds → Fin n → Fin q)
    (jump : Fin seeds → Fin n → Mask → State n)
    (walk : Fin seeds → G → ℕ → State n) (ans : Fin seeds → G → Bool)
    (forward : ∀ u i z j, jump u i z = .inl j → i.val < j.val)
    (ends : ∀ u, ∀ D ∈ H, walk u D 0 = .inl (root u) ∧ walk u D n = .inr (ans u D))
    (step : ∀ u, ∀ D ∈ H, ∀ t, walk u D (t+1) =
      (walk u D t).elim (fun j => jump u j (mask (addr u j) D)) Sum.inr)
    (once : ∀ u, ∀ D ∈ H, ∀ i j x y, i < j → j < n → walk u D i = .inl x →
      walk u D j = .inl y → addr u x ≠ addr u y)
    (energy : ∀ u (e : Edge n) (S : Finset (Fin q)), S.card = q/2 →
      (∀ x y : X q, (∀ b ∈ S, x b = y b) →
        (uses (walk u) (encode x) e ↔ uses (walk u) (encode y) e)) →
      (∀ x y : X q, uses (walk u) (encode x) e → uses (walk u) (encode y) e →
        (∀ b ∉ S, x b = y b) → ans u (encode x) = ans u (encode y)) →
      let A := H.filter (fun D => uses (walk u) D e)
      (PathHotBounds.bias A (fun D => ans u D = true ↔ good D))^2*M ≤ (A.card : ℝ)*H.card) :
    let hits := ∑ u : Fin seeds, (H.filter (fun D => ans u D = true ↔ good D)).card
    let p := (hits : ℝ)/((seeds*H.card : ℕ):ℝ)
    (2*p-1)^2*M ≤ 16*(n:ℝ) ∧
    ∀ K : ℕ, ∀ hot : Fin seeds → Finset (Edge n), (∀ u, (hot u).card ≤ K) →
      let seen := ∑ u : Fin seeds, (H.filter (fun D => ∃ e ∈ hot u,
        (past H (addr u) (walk u) (.inl e.1)).card < q/2 ∧
        q/2 ≤ (past H (addr u) (walk u) e.2).card ∧
        ∃ i < n, walk u D i = .inl e.1 ∧ walk u D (i+1) = e.2)).card
      let f := (seen : ℝ)/((seeds*H.card : ℕ):ℝ)
      |2*p-1| ≤ 1-f+Real.sqrt ((K:ℝ)*f/M) := by
  classical
  let U : Finset (Fin seeds) := Finset.univ
  let C (u : Fin seeds) := crossing H (addr u) (walk u) (q/2)
  let w (u : Fin seeds) (D : G) := ans u D = true ↔ good D
  have rect (u : Fin seeds) := crossing_rectangles H encode range_eq mask symbol locality
    (root u) (addr u) (jump u) (walk u) (ans u) (forward u) (ends u) (step u) (once u)
    (q/2) (by omega) (by omega)
  have unq (u : Fin seeds) (D : G) (hD : D ∈ H) : ∃! e, e ∈ C u ∧ uses (walk u) D e :=
    (rect u).2.1 D hD
  let tag (u : Fin seeds) (D : G) : Edge n :=
    if h : D ∈ H then (unq u D h).exists.choose else (root u,.inr false)
  have tag_spec (u : Fin seeds) {D : G} (hD : D ∈ H) :
      tag u D ∈ C u ∧ uses (walk u) D (tag u D) := by
    simpa only [tag,dite_eq_left hD] using (unq u D hD).exists.choose_spec
  have iff_tag (u : Fin seeds) {D : G} (hD : D ∈ H) (e : Edge n) :
      tag u D = e ↔ e ∈ C u ∧ uses (walk u) D e := by
    constructor
    · rintro rfl; exact tag_spec u hD
    · intro he; exact (unq u D hD).unique (tag_spec u hD) he
  have allE (u : Fin seeds) (e : Edge n) :
      (PathHotBounds.bias (PathHotBounds.cell H (tag u) e) (w u))^2*M ≤
        ((PathHotBounds.cell H (tag u) e).card : ℝ)*H.card := by
    by_cases hcross : e ∈ C u
    · have same : PathHotBounds.cell H (tag u) e = H.filter (fun D => uses (walk u) D e) := by
        ext D
        simp only [PathHotBounds.cell,Finset.mem_filter]
        exact and_congr_right (fun hD => (iff_tag u hD e).trans (and_iff_right hcross))
      rw [same]
      obtain ⟨S,hsize,hrow,hcol⟩ := (rect u).2.2 e hcross
      exact energy u e S hsize hrow hcol
    · have empty : PathHotBounds.cell H (tag u) e = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro D h
        simp only [PathHotBounds.cell,Finset.mem_filter] at h
        obtain ⟨hD,ht⟩ := h
        exact hcross ((iff_tag u hD e).mp ht).1
      simp [empty,PathHotBounds.bias]
  have uPos : U.Nonempty := ⟨⟨0,seedsPos⟩,Finset.mem_univ _⟩
  have hPos : H.Nonempty := ⟨encode (fun _ => 0),(range_eq _).mpr ⟨_,rfl⟩⟩
  have usize : U.card = seeds := by simp [U]
  have hits_eq : PathHotBounds.hits U H w =
      ∑ u : Fin seeds, (H.filter (fun D => ans u D = true ↔ good D)).card := by
    apply Finset.sum_congr rfl
    intro u _
    apply congrArg Finset.card
    ext D
    simp [w]
  constructor
  · have b := PathHotBounds.nodes_bound U H tag w C uPos hPos Mpos
      (fun u _ => (rect u).1) (fun u _ D hD => (tag_spec u hD).1) (fun u _ e _ => allE u e)
    simpa only [usize,hits_eq] using b
  · intro K hot hK
    have eqseen (u : Fin seeds) : PathHotBounds.covered H (tag u) (hot u) =
        H.filter (fun D => ∃ e ∈ hot u,
          (past H (addr u) (walk u) (.inl e.1)).card < q/2 ∧
          q/2 ≤ (past H (addr u) (walk u) e.2).card ∧
          ∃ i < n, walk u D i = .inl e.1 ∧ walk u D (i+1) = e.2) := by
      ext D
      simp only [PathHotBounds.covered,Finset.mem_filter]
      apply and_congr_right
      intro hD
      constructor
      · intro ht
        obtain ⟨hc,used⟩ := tag_spec u hD
        obtain ⟨_,_,lt,le⟩ := Finset.mem_filter.mp hc
        exact ⟨tag u D,ht,lt,le,used⟩
      · rintro ⟨e,he,lt,le,used⟩
        have hc : e ∈ C u := Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨D,hD,used⟩,lt,le⟩
        exact ((iff_tag u hD e).mpr ⟨hc,used⟩).symm ▸ he
    have b := PathHotBounds.hot_bound U H tag w hot uPos hPos Mpos
      (fun u _ => hK u) (fun u _ e _ => allE u e)
    simpa only [usize,hits_eq,PathHotBounds.seen,eqseen,U] using b

end
end PathReadBounds3131

namespace PathHotWalsh

open scoped BigOperators

abbrev Bits (r : ℕ) := Fin r → Bool

def bitSign (a b : Bool) : ℝ := if a && b then -1 else 1
def kernel {r : ℕ} (x y : Bits r) : ℝ := ∏ i, bitSign (x i) (y i)

/-- Orthogonality by factoring into r independent two-point sums. -/
theorem orthogonal {r : ℕ} (y z : Bits r) :
    ∑ x : Bits r, kernel x y * kernel x z = if y = z then (2:ℝ)^r else 0 := by
  classical
  unfold kernel
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i b => bitSign b (y i) * bitSign b (z i))]
  by_cases eq : y = z
  · subst z
    have pair (i : Fin r) : (∑ b : Bool, bitSign b (y i) * bitSign b (y i)) = 2 := by
      cases y i <;> norm_num [bitSign]
    simp only [pair, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ite_true]
  · obtain ⟨i, diff⟩ := Function.ne_iff.mp eq
    rw [ite_eq_right eq]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    cases hy : y i <;> cases hz : z i <;> simp_all [bitSign]

theorem parseval {r : ℕ} (g : Bits r → ℝ) :
    (∑ x : Bits r, (∑ y : Bits r, kernel x y * g y)^2) =
      (2:ℝ)^r * ∑ y : Bits r, (g y)^2 := by
  classical
  have expand (x : Bits r) :
      (∑ y : Bits r, kernel x y * g y)^2 =
        ∑ y : Bits r, ∑ z : Bits r, (kernel x y * kernel x z) * (g y * g z) := by
    rw [pow_two, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    ring
  simp_rw [expand]
  rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, orthogonal]
  simp [ite_mul, pow_two]

/-- The condition selecting an event depends only on the first side of the cut.
    The two arbitrary signs may include bits from edges internal to either side. -/
theorem rectangle {r : ℕ} (A : Finset (Bits r)) (f g : Bits r → ℝ)
    (rs : ∀ x ∈ A, f x ^ 2 = 1) (cs : ∀ y, g y ^ 2 = 1) :
    (∑ x ∈ A, f x * (∑ y : Bits r, kernel x y * g y)) ^ 2 ≤
      (A.card : ℝ) * ((2:ℝ)^r)^2 := by
  classical
  let T := fun x : Bits r => ∑ y : Bits r, kernel x y * g y
  have row : (∑ x ∈ A, f x^2) = (A.card : ℝ) := by
    calc
      _ = ∑ _x ∈ A, (1:ℝ) := Finset.sum_congr rfl rs
      _ = _ := by simp
  have entire : (∑ x : Bits r, T x^2) = ((2:ℝ)^r)^2 := by
    change (∑ x : Bits r, (∑ y : Bits r, kernel x y * g y)^2) = _
    rw [parseval]
    simp [cs, Bits, pow_two]
  have part : (∑ x ∈ A, T x^2) ≤ ∑ x : Bits r, T x^2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) (fun i _ _ => sq_nonneg (T i))
  calc
    _ ≤ (∑ x ∈ A, f x^2) * ∑ x ∈ A, T x^2 := Finset.sum_mul_sq_le_sq_mul_sq A f T
    _ ≤ _ := by rw [row, ← entire]; exact mul_le_mul_of_nonneg_left part (by positivity)

/-- Freeze all non-crossing bits. Each resulting Walsh block has 4^r inputs.
    A block that allows a first-side word allows all 2^r second-side words. -/
theorem fibers {I : Type*} [Fintype I] (r : ℕ)
    (rows : I → Finset (Bits r)) (f g : I → Bits r → ℝ)
    (rs : ∀ i x, x ∈ rows i → f i x ^ 2 = 1) (cs : ∀ i y, g i y ^ 2 = 1) :
    let total := (Fintype.card I : ℝ) * ((2:ℝ)^r)^2
    let seen := (∑ i, ((rows i).card : ℝ)) * (2:ℝ)^r
    let bias := ∑ i, ∑ x ∈ rows i, f i x * (∑ y : Bits r, kernel x y * g i y)
    bias^2 * (2:ℝ)^r ≤ seen * total := by
  classical
  dsimp only
  let d (i : I) := ∑ x ∈ rows i, f i x * (∑ y : Bits r, kernel x y * g i y)
  have per (i : I) : d i ^ 2 ≤ (rows i).card * ((2:ℝ)^r)^2 :=
    rectangle (rows i) (f i) (g i) (rs i) (cs i)
  have all : (∑ i, d i)^2 ≤ (Fintype.card I : ℝ) *
      ((∑ i, ((rows i).card : ℝ)) * ((2:ℝ)^r)^2) := by
    calc
      _ ≤ (Fintype.card I : ℝ) * ∑ i : I, d i^2 := by
        simpa using (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := d))
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum (fun i _ => per i)
  calc
    _ ≤ ((Fintype.card I : ℝ) * ((∑ i, ((rows i).card : ℝ)) * ((2:ℝ)^r)^2)) * (2:ℝ)^r :=
      mul_le_mul_of_nonneg_right all (by positivity)
    _ = _ := by ring

end PathHotWalsh

namespace PathCutCounts

open Finset

def tail (q k : ℕ) := ∑ i ∈ range (k+1), q.choose i

theorem tail_weight (q k : ℕ) (hk : k ≤ q) :
    4^(q-k) * tail q k ≤ 5^q := by
  change _ ≤ (1+4)^q
  rw [add_pow, tail, Finset.mul_sum]
  calc
    _ ≤ ∑ i ∈ range (k+1), 1^i * 4^(q-i) * q.choose i := by
      apply Finset.sum_le_sum
      intro i hi
      have le : i ≤ k := by simpa using Finset.mem_range.mp hi
      simp only [one_pow, one_mul]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (by omega)) (by intros; omega)

private theorem five (q : ℕ) : 5^q ≤ 4^q * 2^((q+2)/3) := by
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    rcases q with _ | q
    · decide
    rcases q with _ | q
    · decide
    rcases q with _ | q
    · decide
    have prev := ih q (by omega)
    have shift : (q+1+1+1+2)/3 = (q+2)/3+1 := by omega
    rw [shift, pow_succ (2:ℕ)]
    simp only [pow_succ] at ⊢
    calc
      _ = 125 * 5^q := by ring
      _ ≤ 128*(4^q * 2^((q+2)/3)) := Nat.mul_le_mul (by decide) prev
      _ = _ := by ring

theorem tail_pow (q k : ℕ) (hk : k ≤ q) : tail q k ≤ 2^((q+2)/3+2*k) := by
  have H := (tail_weight q k hk).trans (five q)
  have ex : 4^q = 4^(q-k)*4^k := by rw [← pow_add, Nat.sub_add_cancel hk]
  rw [ex, Nat.mul_assoc] at H
  have pos : 0 < (4:ℕ)^(q-k) := by positivity
  have h := Nat.le_of_mul_le_mul_left H pos
  calc
    _ ≤ _ := h
    _ = _ := by rw [pow_add, pow_mul]; norm_num; exact Nat.mul_comm _ _

private theorem log_margin (q : ℕ) (hq : 64 ≤ q) : q+1 ≤ 2^(q/8) := by
  have grow : ∀ u, 8 ≤ u → 8*(u+1) ≤ 2^u := by
    intro u hu
    induction u, hu using Nat.le_induction with
    | base => decide
    | succ u hu ih => rw [pow_succ]; omega
  exact (show q+1 ≤ 8*(q/8+1) by omega).trans (grow _ (by omega))

private theorem middle (q : ℕ) : 2^q ≤ (q+1)*q.choose (q/2) := by
  rw [← Nat.sum_range_choose]
  calc
    _ ≤ ∑ _i ∈ range (q+1), q.choose (q/2) := Finset.sum_le_sum (fun i _ => Nat.choose_le_middle i q)
    _ = _ := by simp

/-- Even two choices of a low-transition word and their initial bits yield fewer
    possibilities than the number of balanced cuts. -/
theorem few_low_pairs (q : ℕ) (hq : 64 ≤ q) :
    (2 * tail q (q/32))^2 < q.choose (q/2) := by
  let e := (q+2)/3+2*(q/32)
  have h : tail q (q/32) ≤ 2^e := tail_pow q _ (by omega)
  have enough : q/8 + (e+1)*2 < q := by dsimp [e]; omega
  have bound : (q+1)*(2*tail q (q/32))^2 < 2^q := by
    calc
      _ ≤ (2^(q/8))*(2*2^e)^2 := Nat.mul_le_mul (log_margin q hq) (Nat.pow_le_pow_left (by omega) 2)
      _ = 2^(q/8 + (e+1)*2) := by
        rw [pow_add (2:ℕ) (q/8) ((e+1)*2), pow_mul (2:ℕ) (e+1) 2, pow_succ (2:ℕ) e, Nat.mul_comm 2 (2^e)]
      _ < 2^q := Nat.pow_lt_pow_right (by decide) enough
  have less := bound.trans_le (middle q)
  exact Nat.lt_of_mul_lt_mul_left less

end PathCutCounts

namespace PathCutCounts

open Finset

def changes {q : ℕ} (S : Finset (Fin q)) : Finset (Fin q) :=
  univ.filter fun i => (i ∈ S ∧ finRotate q i ∉ S) ∨ (i ∉ S ∧ finRotate q i ∈ S)

def low {q : ℕ} (s k : ℕ) : Finset (Finset (Fin q)) :=
  (univ.powersetCard s).filter fun S => (changes S).card ≤ k

private def encode {n : ℕ} (S : Finset (Fin (n+1))) : Bool × Finset (Fin (n+1)) :=
  (decide ((0 : Fin (n+1)) ∈ S), changes S)

private theorem encode_inj (n : ℕ) : Function.Injective (@encode n) := by
  intro S T eq
  have first : (0 : Fin (n+1)) ∈ S ↔ (0 : Fin (n+1)) ∈ T := by
    simpa [encode] using congrArg Prod.fst eq
  have same : changes S = changes T := congrArg Prod.snd eq
  ext i
  induction i using Fin.induction with
  | zero => exact first
  | succ i ih =>
    have h : i.castSucc ∈ changes S ↔ i.castSucc ∈ changes T := by rw [same]
    have rot : finRotate (n+1) i.castSucc = i.succ := finRotate_of_lt i.isLt
    simp only [changes, Finset.mem_filter, Finset.mem_univ, true_and, rot] at h
    tauto

private def smallSets (q k : ℕ) : Finset (Finset (Fin q)) :=
  (range (k+1)).biUnion (fun j => (univ : Finset (Fin q)).powersetCard j)

private theorem small_bound (q k : ℕ) : (smallSets q k).card ≤ tail q k := by
  unfold smallSets tail
  apply Finset.card_biUnion_le.trans
  simp

/-- A cyclic binary membership word is determined by its first bit and all
    positions at which membership changes on moving to the next vertex. -/
theorem low_bound (q s k : ℕ) (hq : 0 < q) :
    (low (q := q) s k).card ≤ 2 * tail q k := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hq)
  let allCodes := (univ : Finset Bool) ×ˢ smallSets (n+1) k
  have into : Set.MapsTo (@encode n) (↑(low (q := n+1) s k) : Set _) (↑allCodes : Set _) := by
    intro S h
    obtain ⟨_, small⟩ := Finset.mem_filter.mp h
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨(changes S).card, Finset.mem_range.mpr (by omega), ?_⟩⟩
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,rfl⟩
  have le := Finset.card_le_card_of_injOn encode into (encode_inj n).injOn
  calc
    _ ≤ _ := le
    _ = 2 * (smallSets (n+1) k).card := by simp [allCodes]
    _ ≤ _ := Nat.mul_le_mul_left 2 (small_bound _ _)

end PathCutCounts

namespace PathCutPerm

open scoped BigOperators

variable {α : Type*}

def move (g : Equiv.Perm α) (A : Finset α) := A.map g.toEmbedding

@[simp] theorem move_trans (g k : Equiv.Perm α) (A : Finset α) :
    move (g.trans k) A = move k (move g A) := by simp [move, Finset.map_map]

@[simp] theorem move_symm (g : Equiv.Perm α) (A : Finset α) :
    move g.symm (move g A) = A := by simp [move, Finset.map_map]

variable [Fintype α]

noncomputable def perms (α : Type*) [Fintype α] : Finset (Equiv.Perm α) := by
  classical
  exact Finset.univ

noncomputable def landing (A : Finset α) (L : Finset (Finset α)) : Finset (Equiv.Perm α) := by
  classical
  exact (perms α).filter (fun g => move g A ∈ L)

noncomputable def fiber (A B : Finset α) : Finset (Equiv.Perm α) := by
  classical
  exact Finset.univ.filter (fun g => move g A = B)

theorem fiber_card (A B C : Finset α) (hc : B.card = C.card) :
    (fiber A B).card = (fiber A C).card := by
  classical
  obtain ⟨k,hk⟩ := Equiv.Perm.exists_map_finset_eq B C hc
  change move k B = C at hk
  subst C
  apply Finset.card_nbij' (fun g : Equiv.Perm α => g.trans k) (fun g => g.trans k.symm)
  · intro g hg
    have h := (Finset.mem_filter.mp hg).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp only [move_trans,h]⟩
  · intro g hg
    have h := (Finset.mem_filter.mp hg).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp only [move_trans,h,move_symm]⟩
  · intro _ _; ext x; simp
  · intro _ _; ext x; simp

theorem fiber_count (s : ℕ) (L : Finset (Finset α))
    (hL : L ⊆ (Finset.univ : Finset α).powersetCard s)
    {A : Finset α} (hA : A.card = s) :
    ((Finset.univ : Finset α).powersetCard s).card * (landing A L).card =
      L.card * (perms α).card := by
  classical
  let P := (Finset.univ : Finset α).powersetCard s
  let G := perms α
  let m := (fiber A A).card
  have count (J : Finset (Finset α)) (sub : J ⊆ P) :
      (G.filter (fun g => move g A ∈ J)).card = J.card*m := by
    rw [← Finset.sum_card_fiberwise_eq_card_filter G J (fun g => move g A)]
    apply Finset.sum_const_nat
    intro B hB
    apply fiber_card
    exact (Finset.mem_powersetCard.mp (sub hB)).2.trans hA.symm
  have allEq : G.filter (fun g => move g A ∈ P) = G := by
    apply Finset.filter_true_of_mem
    intro g _
    simp [P,move,hA]
  have whole := count P (Finset.Subset.refl P)
  rw [allEq] at whole
  change P.card * (G.filter (fun g => move g A ∈ L)).card = L.card * G.card
  rw [count L hL, whole]
  ring

theorem exists_disjoint_permutation (s : ℕ) (L : Finset (Finset α))
    (hL : L ⊆ (Finset.univ : Finset α).powersetCard s)
    (small : L.card^2 < (Fintype.card α).choose s) :
    ∃ g : Equiv.Perm α, ∀ A ∈ L, A.map g.toEmbedding ∉ L := by
  classical
  let G := perms α
  let P := (Finset.univ : Finset α).powersetCard s
  let row (g : Equiv.Perm α) := (L.filter (fun A => move g A ∈ L)).card
  let col (A : Finset α) := (G.filter (fun g => move g A ∈ L)).card
  have swap : (∑ g ∈ G, row g) = ∑ A ∈ L, col A := by
    simp only [row,col,Finset.card_filter]
    exact Finset.sum_comm
  have tally : P.card * (∑ g ∈ G, row g) = L.card^2 * G.card := by
    rw [swap,Finset.mul_sum]
    calc
      _ = ∑ _A ∈ L, L.card*G.card := Finset.sum_congr rfl (fun A ha =>
        fiber_count s L hL (Finset.mem_powersetCard.mp (hL ha)).2)
      _ = _ := by simp [sq,Nat.mul_assoc]
  by_contra no
  push Not at no
  have atLeast : G.card ≤ ∑ g ∈ G, row g := by
    calc
      _ = ∑ _g ∈ G, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum (fun g _ => by
        obtain ⟨A,ha,hga⟩ := no g
        exact Finset.card_pos.mpr ⟨A,Finset.mem_filter.mpr ⟨ha,hga⟩⟩)
  have pc : P.card = (Fintype.card α).choose s := by simp [P,Finset.card_powersetCard]
  have gp : 0 < G.card := Finset.card_pos.mpr ⟨Equiv.refl α,Finset.mem_univ _⟩
  have less := Nat.mul_lt_mul_of_pos_right (small.trans_eq pc.symm) gp
  exact (not_le_of_gt less) ((Nat.mul_le_mul_left P.card atLeast).trans_eq tally)

end PathCutPerm

namespace PathCutExpander

def cut {q : ℕ} (g : Equiv.Perm (Fin q)) (S : Finset (Fin q)) : ℕ :=
  (Finset.univ.filter (fun i : Fin q =>
    (g i ∈ S ∧ g (finRotate q i) ∉ S) ∨ (g i ∉ S ∧ g (finRotate q i) ∈ S))).card

theorem cut_one {q : ℕ} (S : Finset (Fin q)) :
    cut 1 S = (PathCutCounts.changes S).card := by rfl

theorem cut_symm {q : ℕ} (g : Equiv.Perm (Fin q)) (S : Finset (Fin q)) :
    cut g.symm S = (PathCutCounts.changes (S.map g.toEmbedding)).card := by
  simp only [cut,PathCutCounts.changes,Finset.mem_map_equiv]

theorem balanced_expander (q : ℕ) (hq : 64 ≤ q) :
    ∃ g : Equiv.Perm (Fin q), ∀ S : Finset (Fin q), S.card = q/2 →
      q/32 < cut 1 S + cut g S := by
  let L := PathCutCounts.low (q := q) (q/2) (q/32)
  have bound := PathCutCounts.low_bound q (q/2) (q/32) (by omega)
  have small : L.card^2 < (Fintype.card (Fin q)).choose (q/2) := by
    rw [Fintype.card_fin]
    exact (Nat.pow_le_pow_left bound 2).trans_lt (PathCutCounts.few_low_pairs q hq)
  obtain ⟨g, hg⟩ := PathCutPerm.exists_disjoint_permutation (q/2) L (Finset.filter_subset _ _) small
  refine ⟨g.symm,fun S hs => ?_⟩
  rw [cut_one,cut_symm]
  by_contra! h
  have one : S ∈ L := Finset.mem_filter.mpr
    ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hs⟩,by omega⟩
  apply hg S one
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,by simpa using hs⟩,by omega⟩

end PathCutExpander

namespace PathFlagSplit

open scoped BigOperators
open PathHotWalsh

variable {A B : Type*} [Fintype A] [DecidableEq A] [DecidableEq B]

def crossings (own : A → Bool → B) (S : Finset B) : Finset A :=
  Finset.univ.filter (fun a =>
    (own a false ∈ S ∧ own a true ∉ S) ∨ (own a false ∉ S ∧ own a true ∈ S))

abbrev Cross (own : A → Bool → B) (S : Finset B) := ↥(crossings own S)
abbrev Internal (own : A → Bool → B) (S : Finset B) := {a : A // a ∉ crossings own S}
abbrev Frozen (own : A → Bool → B) (S : Finset B) := Internal own S → Bool → Bool

noncomputable def rank (own : A → Bool → B) (S : Finset B) :
    Cross own S ≃ Fin (crossings own S).card := Fintype.equivFinOfCardEq (Fintype.card_coe _)

def rowEnd (own : A → Bool → B) (S : Finset B) (a : A) : Bool := decide (own a false ∉ S)

omit [DecidableEq A] in
private theorem row_iff (own : A → Bool → B) (S : Finset B) {a : A}
    (h : a ∈ crossings own S) (b : Bool) : own a b ∈ S ↔ b = rowEnd own S a := by
  rcases (Finset.mem_filter.mp h).2 with ⟨hf,ht⟩ | ⟨hf,ht⟩ <;>
    cases b <;> simp [rowEnd,hf,ht]

noncomputable def pack (own : A → Bool → B) (S : Finset B) (f : Frozen own S)
    (x y : Bits (crossings own S).card) (a : A) (b : Bool) : Bool :=
  if ha : a ∈ crossings own S then
    if b = rowEnd own S a then x (rank own S ⟨a,ha⟩) else y (rank own S ⟨a,ha⟩)
  else f ⟨a,ha⟩ b

noncomputable def split (own : A → Bool → B) (S : Finset B) :
    (Frozen own S × (Bits (crossings own S).card × Bits (crossings own S).card)) ≃
      (A → Bool → Bool) where
  toFun d := pack own S d.1 d.2.1 d.2.2
  invFun z := (fun a b => z a b,
    (fun i => let a := (rank own S).symm i; z a (rowEnd own S a)),
    fun i => let a := (rank own S).symm i; z a (!(rowEnd own S a)))
  left_inv := by
    rintro ⟨f,x,y⟩
    apply Prod.ext
    · funext a b
      simp [pack,a.property]
    · apply Prod.ext
      · funext i
        simp [pack,((rank own S).symm i).property]
      · funext i
        simp [pack,((rank own S).symm i).property]
  right_inv := by
    intro z
    funext a b
    by_cases ha : a ∈ crossings own S
    · simp only [pack,dite_eq_left ha,Equiv.symm_apply_apply]
      cases b <;> cases rowEnd own S a <;> rfl
    · simp [pack,ha]

theorem row_fixed (own : A → Bool → B) (S : Finset B) (f : Frozen own S)
    (x y y' : Bits (crossings own S).card) (a : A) (b : Bool) (h : own a b ∈ S) :
    split own S (f,x,y) a b = split own S (f,x,y') a b := by
  change pack .. = pack ..
  by_cases ha : a ∈ crossings own S
  · simp [pack,ha,(row_iff own S ha b).mp h]
  · simp [pack,ha]

theorem col_fixed (own : A → Bool → B) (S : Finset B) (f : Frozen own S)
    (x x' y : Bits (crossings own S).card) (a : A) (b : Bool) (h : own a b ∉ S) :
    split own S (f,x,y) a b = split own S (f,x',y) a b := by
  change pack .. = pack ..
  by_cases ha : a ∈ crossings own S
  · have hn : b ≠ rowEnd own S a := fun eq => h ((row_iff own S ha b).mpr eq)
    simp [pack,ha,hn]
  · simp [pack,ha]

def globalSign (z : A → Bool → Bool) : ℝ := ∏ a, bitSign (z a false) (z a true)

noncomputable def frozenSign (own : A → Bool → B) (S : Finset B) (f : Frozen own S) : ℝ :=
  ∏ a : Internal own S, bitSign (f a false) (f a true)

theorem frozenSign_sq (own : A → Bool → B) (S : Finset B) (f : Frozen own S) :
    (frozenSign own S f)^2 = 1 := by
  unfold frozenSign
  rw [← Finset.prod_pow]
  apply Finset.prod_eq_one
  intro a _
  cases f a false <;> cases f a true <;> norm_num [bitSign]

theorem factor (own : A → Bool → B) (S : Finset B) (f : Frozen own S)
    (x y : Bits (crossings own S).card) :
    globalSign (split own S (f,x,y)) = frozenSign own S f * kernel x y := by
  let z := pack own S f x y
  let term (a : A) := bitSign (z a false) (z a true)
  have left (a : Cross own S) :
      term a = bitSign (x (rank own S a)) (y (rank own S a)) := by
    cases h : rowEnd own S a <;> simp [term,z,pack,a.property,h,bitSign,and_comm]
  have right (a : Internal own S) : term a = bitSign (f a false) (f a true) := by
    simp [term,z,pack,a.property]
  have crossProd : (∏ a : Cross own S, term a) = kernel x y :=
    Fintype.prod_equiv (rank own S) _ _ left
  have intProd : (∏ a : Internal own S, term a) = frozenSign own S f :=
    Finset.prod_congr rfl (fun a _ => right a)
  change (∏ a : A, term a) = _
  calc
    _ = (∏ a : Cross own S, term a) * ∏ a : Internal own S, term a := by
      convert (Fintype.prod_subtype_mul_prod_subtype (fun a => a ∈ crossings own S) term).symm using 2
      congr
      exact Subsingleton.elim _ _
    _ = _ := by rw [crossProd,intProd,mul_comm]

end PathFlagSplit

namespace PathFlagCycles

open PathFlagSplit PathHotWalsh
open scoped BigOperators

abbrev Arc (q : ℕ) := Bool × Fin q
abbrev Flags (q : ℕ) := Fin q → Bool → Bool → Bool

def order {q : ℕ} (p : Equiv.Perm (Fin q)) (c : Bool) := if c then p else 1

def owner {q : ℕ} (p : Equiv.Perm (Fin q)) (a : Arc q) (b : Bool) : Fin q :=
  order p a.1 (if b then finRotate q a.2 else a.2)

def byOwner {q : ℕ} (p : Equiv.Perm (Fin q)) (i : Fin q) (c b : Bool) : Arc q :=
  (c, if b then (finRotate q).symm ((order p c).symm i) else (order p c).symm i)

@[simp] theorem owner_byOwner {q : ℕ} (p : Equiv.Perm (Fin q)) (i : Fin q) (c b : Bool) :
    owner p (byOwner p i c b) b = i := by
  cases b <;> simp only [owner,byOwner,Bool.false_eq_true,ite_false,ite_true,Equiv.apply_symm_apply]

@[simp] theorem byOwner_owner {q : ℕ} (p : Equiv.Perm (Fin q)) (a : Arc q) (b : Bool) :
    byOwner p (owner p a b) a.1 b = a := by
  cases a
  cases b <;> simp only [owner,byOwner,Bool.false_eq_true,ite_false,ite_true,Equiv.symm_apply_apply]

def bankFlags {q : ℕ} (p : Equiv.Perm (Fin q)) : (Arc q → Bool → Bool) ≃ Flags q where
  toFun z i c b := z (byOwner p i c b) b
  invFun z a b := z (owner p a b) a.1 b
  left_inv z := by funext a b; simp
  right_inv z := by
    funext i c b
    change z (owner p (byOwner p i c b) b) c b = _
    rw [owner_byOwner]

theorem count {q : ℕ} (p : Equiv.Perm (Fin q)) (S : Finset (Fin q)) :
    (crossings (owner p) S).card = PathCutExpander.cut 1 S + PathCutExpander.cut p S := by
  simp only [crossings,PathCutExpander.cut,Finset.card_filter,Fintype.sum_prod_type,
    Fintype.sum_bool,owner,order]
  simp [Nat.add_comm]

noncomputable def bankSplit {q : ℕ} (p : Equiv.Perm (Fin q)) (S : Finset (Fin q)) :=
  (split (owner p) S).trans (bankFlags p)

theorem row_fixed {q : ℕ} (p : Equiv.Perm (Fin q)) (S : Finset (Fin q))
    (f : Frozen (owner p) S) (x y y' : Bits (crossings (owner p) S).card)
    (i : Fin q) (hi : i ∈ S) :
    bankSplit p S (f,x,y) i = bankSplit p S (f,x,y') i := by
  funext c b
  apply PathFlagSplit.row_fixed
  simpa using hi

theorem col_fixed {q : ℕ} (p : Equiv.Perm (Fin q)) (S : Finset (Fin q))
    (f : Frozen (owner p) S) (x x' y : Bits (crossings (owner p) S).card)
    (i : Fin q) (hi : i ∉ S) :
    bankSplit p S (f,x,y) i = bankSplit p S (f,x',y) i := by
  funext c b
  apply PathFlagSplit.col_fixed
  simpa using hi

theorem factor {q : ℕ} (p : Equiv.Perm (Fin q)) (S : Finset (Fin q))
    (f : Frozen (owner p) S) (x y : Bits (crossings (owner p) S).card) :
    globalSign ((bankFlags p).symm (bankSplit p S (f,x,y))) =
      frozenSign (owner p) S f * kernel x y := by
  simp [bankSplit,PathFlagSplit.factor]

end PathFlagCycles

namespace PathHotEvent

open PathHotWalsh
open scoped BigOperators Classical
noncomputable section

def sign (b : Bool) : ℝ := if b then 1 else -1

theorem sign_sq (b : Bool) : sign b ^ 2 = 1 := by cases b <;> norm_num [sign]

private theorem sign_score (a b : Bool) :
    (if a = b then (1:ℝ) else -1) = sign a * sign b := by
  cases a <;> cases b <;> norm_num [sign]

abbrev Config (I : Type*) (r : ℕ) := I × (Bits r × Bits r)

/-- The first half of the banks selects the rows, and the answer on each selected row depends only on
    the columns. Frozen non-crossing coordinates may affect both functions. -/
theorem block_energy {G I : Type*} [Fintype I] {r : ℕ}
    (H : Finset G) (split : Config I r ≃ H)
    (event : G → Prop) (truth ans : G → Bool) (phase : I → ℝ)
    (unitPhase : ∀ i, phase i ^ 2 = 1)
    (walsh : ∀ i x y, sign (truth (split (i,x,y))) = phase i * kernel x y)
    (row : ∀ i x y z, event (split (i,x,y)) ↔ event (split (i,x,z)))
    (col : ∀ i x z y, event (split (i,x,y)) → event (split (i,z,y)) →
      ans (split (i,x,y)) = ans (split (i,z,y))) :
    (PathHotBounds.bias (H.filter event) (fun D => ans D = truth D))^2 * (2:ℝ)^r ≤
      ((H.filter event).card : ℝ) * (H.card : ℝ) := by
  classical
  let z0 : Bits r := fun _ => false
  let rows (i : I) := Finset.univ.filter (fun x : Bits r => event (split (i,x,z0)))
  let rep (i : I) := if h : (rows i).Nonempty then h.choose else z0
  let g (i : I) (y : Bits r) := sign (ans (split (i,rep i,y)))
  have mem (i : I) (x y : Bits r) : x ∈ rows i ↔ event (split (i,x,y)) := by
    simpa [rows] using row i x z0 y
  have answer (i : I) (x y : Bits r) (hx : x ∈ rows i) :
      sign (ans (split (i,x,y))) = g i y := by
    have ne : (rows i).Nonempty := ⟨x,hx⟩
    have hrep : rep i ∈ rows i := by simpa [rep, ne] using ne.choose_spec
    exact congrArg sign (col i x (rep i) y ((mem _ _ _).mp hx) ((mem _ _ _).mp hrep))
  have reindex (w : G → ℝ) :
      (∑ D ∈ H, w D) = ∑ i : I, ∑ x : Bits r, ∑ y : Bits r, w (split (i,x,y)) := by
    calc
      _ = ∑ D : H, w D := (Finset.sum_coe_sort H w).symm
      _ = ∑ a : Config I r, w (split a) := (Equiv.sum_comp split (fun D : H => w D)).symm
      _ = _ := by rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
  have total : (H.card : ℝ) = (Fintype.card I : ℝ)*((2:ℝ)^r)^2 := by
    have ct := Fintype.card_congr split
    simp [Config, Bits, Fintype.card_prod] at ct
    exact_mod_cast (show H.card = Fintype.card I * (2^r)^2 by simpa [pow_two] using ct.symm)
  have size : ((H.filter event).card : ℝ) = (∑ i, ((rows i).card : ℝ)) * (2:ℝ)^r := by
    calc
      _ = ∑ D ∈ H, if event D then (1:ℝ) else 0 := by simp
      _ = _ := reindex _
      _ = _ := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        simp_rw [← mem]
        calc
          _ = ∑ x : Bits r, if x ∈ rows i then (2:ℝ)^r else 0 := by
            apply Finset.sum_congr rfl
            intro x _
            by_cases h : x ∈ rows i <;> simp [h, Bits]
          _ = _ := by simp
  have score : PathHotBounds.bias (H.filter event) (fun D => ans D = truth D) =
      ∑ i : I, ∑ x ∈ rows i, phase i * (∑ y : Bits r, kernel x y * g i y) := by
    rw [PathHotBounds.bias_sign, Finset.sum_filter, reindex]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : x ∈ rows i
    · simp only [← mem, hx, ite_true]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      have eqn := sign_score (ans (split (i,x,y))) (truth (split (i,x,y)))
      calc
        _ = sign (ans (split (i,x,y))) * sign (truth (split (i,x,y))) := by
          by_cases h : ans (split (i,x,y)) = truth (split (i,x,y)) <;> simpa [h] using eqn
        _ = _ := by rw [walsh, answer i x y hx]; ring
    · simp only [← mem, hx, ite_false, Finset.sum_const_zero]
  rw [size, total, score]
  exact fibers r rows (fun i _ => phase i) g (fun i _ _ => unitPhase i) (fun i y => sign_sq _)

end
end PathHotEvent

namespace PathBankDensity3131
open scoped Classical

variable {E : Type} [Fintype E] {q : ℕ}

theorem extend (fixed : Finset E) (owner : E → Fin q) (pos : 0 < q)
    (room : 2*fixed.card + 2*q ≤ Fintype.card E) :
    ∃ bank : E → Fin q, (∀ e ∈ fixed, bank e = owner e) ∧
      ∀ b, Fintype.card E ≤ 2*q*(Finset.univ.filter (fun e => bank e = b)).card := by
  classical
  let N := Fintype.card E
  let t := N/(2*q) + 1
  let fresh := Finset.univ \ fixed
  have split := Nat.div_add_mod N (2*q)
  have small := Nat.mod_lt N (show 0 < 2*q by omega)
  have reach : N ≤ 2*q*t := by dsimp [t]; rw [Nat.mul_add_one]; omega
  have fit : q*t + fixed.card ≤ N := by
    have twice : 2*(q*t + fixed.card) = (2*q)*(N/(2*q)) + (2*q + 2*fixed.card) := by
      dsimp [t]; ring
    change 2*fixed.card + 2*q ≤ N at room
    omega
  have slots : Fintype.card (Fin q × Fin t) ≤ Fintype.card fresh := by
    rw [Fintype.card_coe,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,
      Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ]
    change q*t ≤ N-fixed.card
    omega
  obtain ⟨embed⟩ := Function.Embedding.nonempty_of_card_le slots
  let picked (p : Fin q × Fin t) : E := (embed p).val
  have inj : Function.Injective picked := fun _ _ eq => embed.injective (Subtype.ext eq)
  let bank (e : E) := if h : ∃ p, picked p = e then h.choose.1 else owner e
  have assigned (p : Fin q × Fin t) : bank (picked p) = p.1 := by
    have hit : ∃ a, picked a = picked p := ⟨p,rfl⟩
    rw [show bank (picked p) = hit.choose.1 from dite_eq_left hit]
    exact congrArg Prod.fst (inj hit.choose_spec)
  refine ⟨bank, ?_, ?_⟩
  · intro e he
    have miss : ¬∃ p, picked p = e := by
      rintro ⟨p,rfl⟩
      exact (Finset.mem_sdiff.mp (embed p).property).2 he
    exact dite_eq_right miss
  · intro b
    let fiber := Finset.univ.filter (fun e => bank e = b)
    let map (j : Fin t) : fiber :=
      ⟨picked (b,j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,assigned (b,j)⟩⟩
    have inject : Function.Injective map := by
      intro j k eq
      have same : picked (b,j) = picked (b,k) := congrArg (fun z : fiber => z.val) eq
      exact congrArg Prod.snd (inj same)
    have lower := Fintype.card_le_of_injective map inject
    rw [Fintype.card_coe,Fintype.card_fin] at lower
    exact reach.trans (Nat.mul_le_mul_left _ lower)

theorem path_family (n : ℕ) (fixed : Finset E) (owner : E → Fin q) (pos : 0 < q)
    (edges : Fintype.card E = n*n) (forced : fixed.card ≤ 128*q) (large : 48*q+8 ≤ n) :
    ∃ bank : E → Fin q, (∀ e ∈ fixed, bank e = owner e) ∧
      ∀ b, n*n ≤ 2*q*(Finset.univ.filter (fun e => bank e = b)).card := by
  rw [←edges]
  apply extend fixed owner pos
  rw [edges]
  have prod := Nat.mul_le_mul (show 48*q ≤ n by omega) (show 6 ≤ n by omega)
  omega

end PathBankDensity3131

namespace PathMaskFamily

open Finset
open scoped Classical
noncomputable section

variable {q : ℕ} {E : Type} [Fintype E] [DecidableEq E]

abbrev Key (q : ℕ) := Fin q × Fin 4
abbrev Input (q : ℕ) := Fin q → Fin 16
def bits : Fin 16 ≃ (Fin 4 → Bool) := Fintype.equivOfCardEq (by decide)
def scope (shape : Key q → Bool → Finset E) (i : Key q) := shape i false ∪ shape i true

def graph (C : Finset E) (shape : Key q → Bool → Finset E) (x : Input q) :=
  C ∪ univ.biUnion (fun i : Key q => shape i (bits (x i.1) i.2))

def mask (bank : E → Fin q) (b : Fin q) (D : Finset E) := D.filter fun e => bank e = b

omit [Fintype E] in
private theorem toScope (shape : Key q → Bool → Finset E) (i : Key q) (u : Bool) :
    shape i u ⊆ scope shape i := by
  cases u
  · exact Finset.subset_union_left
  · exact Finset.subset_union_right

private theorem visible (C : Finset E) (shape : Key q → Bool → Finset E)
    (apart : ∀ i j, i ≠ j → Disjoint (scope shape i) (scope shape j))
    (base : ∀ i, Disjoint C (scope shape i)) (x : Input q) (i : Key q) (e : E)
    (he : e ∈ scope shape i) :
    e ∈ graph C shape x ↔ e ∈ shape i (bits (x i.1) i.2) := by
  simp only [graph, mem_union, mem_biUnion, mem_univ, true_and]
  constructor
  · rintro (common | ⟨j,hj⟩)
    · exact False.elim (Finset.disjoint_left.mp (base i) common he)
    · by_cases hi : i = j
      · subst j; exact hj
      · exact False.elim (Finset.disjoint_left.mp (apart i j hi) he (toScope shape j _ hj))
  · intro h
    exact Or.inr ⟨i,h⟩

private theorem agree (C : Finset E) (shape : Key q → Bool → Finset E)
    (bank : E → Fin q) (owns : ∀ i e, e ∈ scope shape i → bank e = i.1)
    (b : Fin q) (x y : Input q) (h : x b = y b) :
    mask bank b (graph C shape x) = mask bank b (graph C shape y) := by
  ext e
  simp only [mask, mem_filter, graph, mem_union, mem_biUnion, mem_univ, true_and]
  have dir (u v : Input q) (he : bank e = b) (same : u b = v b) :
      (∃ i : Key q, e ∈ shape i (bits (u i.1) i.2)) →
      ∃ i : Key q, e ∈ shape i (bits (v i.1) i.2) := by
    rintro ⟨i,hi⟩
    have pos := (owns i e (toScope shape i _ hi)).symm.trans he
    exact ⟨i, by simpa [pos, same] using hi⟩
  constructor
  · rintro ⟨hc | hw,he⟩
    · exact ⟨Or.inl hc, he⟩
    · exact ⟨Or.inr (dir x y he h hw),he⟩
  · rintro ⟨hc | hw,he⟩
    · exact ⟨Or.inl hc, he⟩
    · exact ⟨Or.inr (dir y x he h.symm hw),he⟩

theorem same_symbol (C : Finset E) (shape : Key q → Bool → Finset E)
    (apart : ∀ i j, i ≠ j → Disjoint (scope shape i) (scope shape j))
    (base : ∀ i, Disjoint C (scope shape i))
    (different : ∀ i, shape i false ≠ shape i true)
    (bank : E → Fin q) (owns : ∀ i e, e ∈ scope shape i → bank e = i.1)
    (b : Fin q) (x y : Input q) :
    mask bank b (graph C shape x) = mask bank b (graph C shape y) ↔ x b = y b := by
  refine ⟨?_,agree C shape bank owns b x y⟩
  intro same
  apply bits.injective
  funext j
  let i : Key q := (b,j)
  have H : shape i (bits (x b) j) = shape i (bits (y b) j) := by
    ext e
    by_cases he : e ∈ scope shape i
    · have obs : e ∈ mask bank b (graph C shape x) ↔ e ∈ mask bank b (graph C shape y) := by rw [same]
      simp only [mask, mem_filter, owns i e he, i, and_true] at obs
      exact (visible C shape apart base x i e he).symm.trans (obs.trans (visible C shape apart base y i e he))
    · exact iff_of_false (fun h => he (toScope shape i _ h)) (fun h => he (toScope shape i _ h))
  cases v : bits (x b) j <;> cases u : bits (y b) j <;> rw [v,u] at H
  · exact False.elim (different i H)
  · exact False.elim (different i H.symm)

def forced (shape : Key q → Bool → Finset E) := univ.biUnion (scope shape)

theorem balanced_encoding (n : ℕ) (C : Finset E) (shape : Key q → Bool → Finset E)
    (apart : ∀ i j, i ≠ j → Disjoint (scope shape i) (scope shape j))
    (base : ∀ i, Disjoint C (scope shape i)) (different : ∀ i, shape i false ≠ shape i true)
    (pos : 0 < q) (size : Fintype.card E = n*n) (budget : (forced shape).card ≤ 128*q)
    (large : 48*q+8 ≤ n) :
    ∃ (bank : E → Fin q) (symbol : Fin q → Fin 16 → Finset E),
      (∀ b, n*n ≤ 2*q*(univ.filter (fun e => bank e = b)).card) ∧
      Function.Injective (graph C shape) ∧
      (∀ x b, mask bank b (graph C shape x) = symbol b (x b)) ∧
      (∀ b, Function.Injective (symbol b)) ∧
      (univ.image (graph C shape)).card = 16^q ∧
      ∀ b, ((univ.image (graph C shape)).image (mask bank b)).card = 16 := by
  classical
  let default : Fin q := ⟨0,pos⟩
  let owner (e : E) := if h : ∃ i, e ∈ scope shape i then h.choose.1 else default
  obtain ⟨bank, fixed, density⟩ := PathBankDensity3131.path_family n (forced shape) owner pos size budget large
  have owns (i : Key q) (e : E) (he : e ∈ scope shape i) : bank e = i.1 := by
    have hex : ∃ j, e ∈ scope shape j := ⟨i,he⟩
    have uni : hex.choose = i := by
      by_contra ne
      exact Finset.disjoint_left.mp (apart _ _ ne) hex.choose_spec he
    rw [fixed e (Finset.mem_biUnion.mpr ⟨i,mem_univ _,he⟩)]
    simp only [owner, dite_eq_left hex, uni]
  let symbol (b : Fin q) (u : Fin 16) := mask bank b (graph C shape (fun _ => u))
  have loc (x : Input q) (b : Fin q) : mask bank b (graph C shape x) = symbol b (x b) :=
    agree C shape bank owns b _ _ rfl
  have obs := same_symbol C shape apart base different bank owns
  have inj : Function.Injective (graph C shape) := by
    intro x y h
    funext b
    exact (obs b x y).mp (congrArg (mask bank b) h)
  refine ⟨bank,symbol,density,inj,loc,?_,?_,?_⟩
  · intro b u v h
    exact (obs b (fun _ => u) (fun _ => v)).mp h
  · simp [Finset.card_image_of_injective _ inj, Input]
  · intro b
    have im : (univ.image (graph C shape)).image (mask bank b) = univ.image (symbol b) := by
      ext E0
      simp only [mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨_, ⟨x,rfl⟩,rfl⟩
        exact ⟨x b,(loc x b).symm⟩
      · rintro ⟨u,rfl⟩
        exact ⟨_,⟨fun _ => u,rfl⟩,rfl⟩
    rw [im,Finset.card_image_of_injective]
    · simp
    · intro u v h
      exact (obs b (fun _ => u) (fun _ => v)).mp h

end
end PathMaskFamily

namespace PathProgramEnergy3131

open PathFlagCycles PathFlagSplit PathHotWalsh
open scoped Classical
noncomputable section

def slot : (Bool × Bool) ≃ Fin 4 := Fintype.equivOfCardEq (by decide)

def letter : Fin 16 ≃ (Bool → Bool → Bool) where
  toFun v c b := PathMaskFamily.bits v (slot (c,b))
  invFun z := PathMaskFamily.bits.symm (fun j => z (slot.symm j).1 (slot.symm j).2)
  left_inv v := by apply PathMaskFamily.bits.injective; funext j; simp
  right_inv z := by funext c b; simp

def unpack {q : ℕ} : (Fin q → Fin 16) ≃ Flags q where
  toFun x i := letter (x i)
  invFun z i := letter.symm (z i)
  left_inv _ := by funext; simp
  right_inv _ := by funext i; simp

theorem local_energy {G : Type} {q : ℕ} (p : Equiv.Perm (Fin q)) (H : Finset G)
    (enc : (Fin q → Fin 16) ≃ H) (event : G → Prop) (ans truth : G → Bool)
    (flip : ℝ) (flipSq : flip^2 = 1)
    (target : ∀ x, PathHotEvent.sign (truth (enc x)) =
      flip * globalSign ((bankFlags p).symm (unpack x)))
    (S : Finset (Fin q)) (expanded : q/32 < PathCutExpander.cut 1 S + PathCutExpander.cut p S)
    (row : ∀ x y : Fin q → Fin 16, (∀ i ∈ S, x i = y i) → (event (enc x) ↔ event (enc y)))
    (col : ∀ x y : Fin q → Fin 16, event (enc x) → event (enc y) →
      (∀ i ∉ S, x i = y i) → ans (enc x) = ans (enc y)) :
    (PathHotBounds.bias (H.filter event) (fun D => ans D = truth D))^2 * (2:ℝ)^(q/32+1) ≤
      ((H.filter event).card : ℝ) * H.card := by
  classical
  let own := owner p
  let r := (crossings own S).card
  let I := Frozen own S
  let decode := (bankSplit p S).trans (unpack.symm.trans enc)
  have row_eq (i : I) (x y z : Bits r) : event (decode (i,x,y)) ↔ event (decode (i,x,z)) := by
    apply row
    intro b hb
    exact congrArg letter.symm (PathFlagCycles.row_fixed p S i x y z b hb)
  have col_eq (i : I) (x z y : Bits r) (hx : event (decode (i,x,y))) (hz : event (decode (i,z,y))) :
      ans (decode (i,x,y)) = ans (decode (i,z,y)) := by
    apply col _ _ hx hz
    intro b hb
    exact congrArg letter.symm (PathFlagCycles.col_fixed p S i x z y b hb)
  have sign_eq (i : I) (x y : Bits r) :
      PathHotEvent.sign (truth (decode (i,x,y))) = (flip * frozenSign own S i) * kernel x y := by
    change PathHotEvent.sign (truth (enc (unpack.symm (bankSplit p S (i,x,y))))) = _
    rw [target, Equiv.apply_symm_apply, PathFlagCycles.factor, mul_assoc]
  have bound := PathHotEvent.block_energy H decode event truth ans (fun i => flip * frozenSign own S i)
    (fun i => by rw [mul_pow, flipSq, frozenSign_sq, one_mul]) sign_eq row_eq col_eq
  have hr : q/32+1 ≤ r := by change q/32+1 ≤ (crossings (owner p) S).card; rw [count]; omega
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hr)
    (sq_nonneg _)).trans bound

end
end PathProgramEnergy3131

namespace PathFullBounds3131

open PathReadOnce3131 PathFlagCycles PathFlagSplit PathProgramEnergy3131
open scoped BigOperators Classical
noncomputable section

set_option maxHeartbeats 2500000 in
theorem full_bounds {G Mask : Type} {q n seeds : ℕ}
    (π : Equiv.Perm (Fin q)) (expands : ∀ S : Finset (Fin q), S.card = q/2 →
      q/32 < PathCutExpander.cut 1 S + PathCutExpander.cut π S)
    (H : Finset G) (enc : (Fin q → Fin 16) ≃ H)
    (mask : Fin q → G → Mask) (symbol : Fin q → Fin 16 → Mask)
    (locality : ∀ x b, mask b (enc x) = symbol b (x b)) (good : G → Prop)
    (target : ∀ x, PathHotEvent.sign (decide (good (enc x))) =
      -globalSign ((bankFlags π).symm (unpack x)))
    (qs : 2 ≤ q) (seedsPos : 0 < seeds)
    (root : Fin seeds → Fin n) (addr : Fin seeds → Fin n → Fin q)
    (jump : Fin seeds → Fin n → Mask → State n)
    (walk : Fin seeds → G → ℕ → State n) (ans : Fin seeds → G → Bool)
    (forward : ∀ u i z j, jump u i z = .inl j → i.val < j.val)
    (ends : ∀ u, ∀ D ∈ H, walk u D 0 = .inl (root u) ∧ walk u D n = .inr (ans u D))
    (step : ∀ u, ∀ D ∈ H, ∀ t, walk u D (t+1) =
      (walk u D t).elim (fun j => jump u j (mask (addr u j) D)) Sum.inr)
    (once : ∀ u, ∀ D ∈ H, ∀ i j x y, i < j → j < n → walk u D i = .inl x →
      walk u D j = .inl y → addr u x ≠ addr u y) :
    let hits := ∑ u : Fin seeds, (H.filter (fun D => ans u D = true ↔ good D)).card
    let p := (hits : ℝ)/((seeds*H.card : ℕ):ℝ)
    (2*p-1)^2*((2:ℝ)^(q/32+1)) ≤ 16*(n:ℝ) ∧
    ∀ K : ℕ, ∀ hot : Fin seeds → Finset (Edge n), (∀ u, (hot u).card ≤ K) →
      let seen := ∑ u : Fin seeds, (H.filter (fun D => ∃ e ∈ hot u,
        (past H (addr u) (walk u) (.inl e.1)).card < q/2 ∧
        q/2 ≤ (past H (addr u) (walk u) e.2).card ∧
        ∃ i < n, walk u D i = Sum.inl e.1 ∧ walk u D (i+1) = e.2)).card
      let f := (seen : ℝ)/((seeds*H.card : ℕ):ℝ)
      |2*p-1| ≤ 1-f+Real.sqrt ((K:ℝ)*f/((2:ℝ)^(q/32+1))) := by
  classical
  have range_eq (D : G) : D ∈ H ↔ ∃ x, (enc x).val = D := by
    refine ⟨fun h => ⟨enc.symm ⟨D,h⟩,?_⟩,?_⟩
    · simp
    · rintro ⟨x,rfl⟩; exact (enc x).property
  refine PathReadBounds3131.program_bounds H (fun x => (enc x).val) range_eq
    mask symbol locality good qs seedsPos ((2:ℝ)^(q/32+1)) (by positivity) root addr jump walk ans forward ends step once ?_
  intro u e S size row col
  have energy := local_energy π H enc (fun D => uses (walk u) D e) (ans u)
    (fun D => decide (good D)) (-1) (by norm_num) (fun x => by simpa using target x)
    S (expands S size) row col
  have eqn : (fun D => ans u D = true ↔ good D) = (fun D => ans u D = decide (good D)) := by
    funext D
    apply propext
    by_cases h : good D <;> cases ans u D <;> simp [h]
  rw [eqn]
  exact energy

end
end PathFullBounds3131

namespace CycleScan3131

def pack (acc first prev : Bool) : Fin 8 :=
  Fin.ofNat 8 (4*acc.toNat + 2*first.toNat + prev.toNat)

def acc (s : Fin 8) := s.val.testBit 2
def first (s : Fin 8) := s.val.testBit 1
def prev (s : Fin 8) := s.val.testBit 0

theorem unpack : ∀ a b c : Bool,
    acc (pack a b c) = a ∧ first (pack a b c) = b ∧ prev (pack a b c) = c := by
  decide +kernel

def read (s : Fin 8) : Bool := xor (acc s) (prev s && first s)

def step (i : ℕ) (s : Fin 8) (incoming outgoing : Bool) : Fin 8 :=
  if i = 0 then pack (read s) incoming outgoing
  else pack (xor (acc s) (prev s && incoming)) (first s) outgoing

def oddBit (n : ℕ) : Bool := decide (n % 2 = 1)

theorem odd_add_bit (n : ℕ) (b : Bool) : oddBit (n+b.toNat) = xor (oddBit n) b := by
  cases b with
  | false => simp [oddBit]
  | true =>
    by_cases h : n % 2 = 1
    · have k : (n+1) % 2 ≠ 1 := by omega
      simp [oddBit, h, k]
    · have k : (n+1) % 2 = 1 := by omega
      simp [oddBit, h, k]

def openCount (a b : ℕ → Bool) (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, (b i && a (i+1)).toNat

def circleCount (a b : ℕ → Bool) (q : ℕ) : ℕ :=
  openCount a b (q-1) + (b (q-1) && a 0).toNat

def stateAt (u : Fin 8) (a b : ℕ → Bool) : ℕ → Fin 8
  | 0 => u
  | n+1 => pack (xor (read u) (oddBit (openCount a b n))) (a 0) (b n)

theorem stateAt_succ (u : Fin 8) (a b : ℕ → Bool) (i : ℕ) :
    stateAt u a b (i+1) = step i (stateAt u a b i) (a i) (b i) := by
  cases i with
  | zero => simp [stateAt, step, openCount, oddBit]
  | succ i =>
    simp only [stateAt, step, Nat.add_one_ne_zero, ↓reduceIte]
    rw [(unpack _ _ _).1, (unpack _ _ _).2.1, (unpack _ _ _).2.2]
    simp only [openCount, Finset.sum_range_succ, odd_add_bit, Bool.xor_assoc]

theorem read_stateAt (u : Fin 8) (a b : ℕ → Bool) (q : ℕ) (hq : 0 < q) :
    read (stateAt u a b q) = xor (read u) (oddBit (circleCount a b q)) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  simp only [circleCount, Nat.succ_sub_one, stateAt, read, (unpack _ _ _).1,
    (unpack _ _ _).2.1, (unpack _ _ _).2.2, odd_add_bit, Bool.xor_assoc]

def twoState (q : ℕ) (a b c d : ℕ → Bool) (n : ℕ) : Fin 8 :=
  if n ≤ q then stateAt 0 a b n else stateAt (stateAt 0 a b q) c d (n-q)

theorem twoState_zero (q : ℕ) (a b c d : ℕ → Bool) : twoState q a b c d 0 = 0 := by
  simp [twoState,stateAt]

theorem twoState_first (q : ℕ) (a b c d : ℕ → Bool) (i : Fin q) :
    twoState q a b c d (i.val+1) = step i.val (twoState q a b c d i.val) (a i.val) (b i.val) := by
  simp [twoState, i.isLt.le, Nat.succ_le_of_lt i.isLt, stateAt_succ]

theorem twoState_second (q : ℕ) (a b c d : ℕ → Bool) (i : Fin q) :
    twoState q a b c d (q+i.val+1) = step i.val (twoState q a b c d (q+i.val)) (c i.val) (d i.val) := by
  rcases i with ⟨i,hi⟩
  cases i with
  | zero =>
    simpa [twoState, show q+1-q=1 by omega, stateAt] using
      stateAt_succ (stateAt 0 a b q) c d 0
  | succ i =>
    have h : ¬ q + (i+1) ≤ q := by omega
    have hh : ¬ q + (i+1) + 1 ≤ q := by omega
    simp only [twoState,h,hh,↓reduceIte]
    rw [show q+(i+1)+1-q = (i+1)+1 by omega, show q+(i+1)-q = i+1 by omega, stateAt_succ]

theorem read_twoState (q : ℕ) (hq : 0 < q) (a b c d : ℕ → Bool) :
    read (twoState q a b c d (2*q)) = xor (oddBit (circleCount a b q)) (oddBit (circleCount c d q)) := by
  have h : ¬ 2*q ≤ q := by omega
  simp only [twoState,h,↓reduceIte,show 2*q-q=q by omega,read_stateAt _ _ _ q hq]
  simp [show read 0 = false by decide +kernel]

end CycleScan3131

namespace PathSweep3131

open scoped BigOperators Classical
open CycleScan3131 PathFlagCycles PathFlagSplit PathHotWalsh
noncomputable section

def stream {q : ℕ} (a : Fin q → Bool) (i : ℕ) : Bool :=
  if h : i < q then a ⟨i,h⟩ else false

@[simp] theorem stream_get {q : ℕ} (a : Fin q → Bool) (i : Fin q) :
    stream a i.val = a i := by simp [stream,i.isLt]

theorem circle_sum {q : ℕ} (hq : 0 < q) (a b : Fin q → Bool) :
    circleCount (stream a) (stream b) q =
      ∑ i : Fin q, (b i && a (finRotate q i)).toNat := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  rw [Fin.sum_univ_castSucc]
  unfold circleCount openCount
  rw [Nat.succ_sub_one, ← Fin.sum_univ_eq_sum_range]
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro i _
    rw [show finRotate (k+1) i.castSucc = i.succ from finRotate_of_lt i.isLt]
    exact congrArg₂ (fun x y => (x && y).toNat) (stream_get b i.castSucc) (stream_get a i.succ)
  · rw [finRotate_last]
    exact congrArg₂ (fun x y => (x && y).toNat) (stream_get b (Fin.last k)) (stream_get a 0)

def paritySign (b : Bool) : ℝ := if b then -1 else 1

theorem parity_xor (a b : Bool) : paritySign (xor a b) = paritySign a * paritySign b := by
  cases a <;> cases b <;> norm_num [paritySign]

theorem parity_odd (n : ℕ) : paritySign (oddBit n) = (-1:ℝ)^n := by
  induction n with
  | zero => norm_num [oddBit,paritySign]
  | succ n ih =>
    have a := odd_add_bit n true
    rw [Bool.toNat_true] at a
    rw [a,parity_xor,ih,pow_succ]
    rfl

private theorem arc_sign (a b : Bool) : ((-1:ℝ)^(a && b).toNat) = bitSign a b := by
  cases a <;> cases b <;> norm_num [bitSign]

def line {q : ℕ} (p : Equiv.Perm (Fin q)) (z : Flags q) (c b : Bool) : ℕ → Bool :=
  stream (fun i => z (order p c i) c b)

def scan {q : ℕ} (p : Equiv.Perm (Fin q)) (z : Flags q) (t : ℕ) : Fin 8 :=
  twoState q (line p z false true) (line p z false false)
    (line p z true true) (line p z true false) t

theorem scan_sign {q : ℕ} (hq : 0 < q) (p : Equiv.Perm (Fin q)) (z : Flags q) :
    PathHotEvent.sign (read (scan p z (2*q))) = -globalSign ((bankFlags p).symm z) := by
  have per (c : Bool) : paritySign (oddBit (circleCount (line p z c true) (line p z c false) q)) =
      ∏ i : Fin q, bitSign (z (order p c i) c false) (z (order p c (finRotate q i)) c true) := by
    unfold line
    rw [parity_odd,circle_sum hq,← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun i _ => arc_sign _ _
  have negSign (b : Bool) : PathHotEvent.sign b = -paritySign b := by
    cases b <;> norm_num [PathHotEvent.sign,paritySign]
  rw [negSign,scan,read_twoState q hq,parity_xor,per,per]
  unfold globalSign
  rw [Fintype.prod_prod_type, Fintype.prod_bool]
  simp [bankFlags,owner,mul_comm]

def StateGoal {G Z : Type*} {q : ℕ} (H : Finset G) (mask : Fin q → G → Z) (good : G → Prop) : Prop :=
  ∃ (orderA orderB : Equiv.Perm (Fin q)) (state : ℕ → G → Fin 8)
    (stepA stepB : Fin q → Fin 8 → Z → Fin 8) (rd : Fin 8 → Bool),
    (∀ D ∈ H, state 0 D = 0) ∧
      (∀ i : Fin q, ∀ D ∈ H,
        state (i.val+1) D = stepA i (state i.val D) (mask (orderA i) D) ∧
        state (q+i.val+1) D = stepB i (state (q+i.val) D) (mask (orderB i) D)) ∧
      ∀ D ∈ H, rd (state (2*q) D) = true ↔ good D

theorem two_sweeps {G Z : Type*} {q : ℕ} (hq : 0 < q) (p : Equiv.Perm (Fin q))
    (H : Finset G) (mask : Fin q → G → Z) (good : G → Prop)
    (enc : (Fin q → Fin 16) ≃ H) (symbols : Fin q → Fin 16 → Z)
    (injective : ∀ b, Function.Injective (symbols b))
    (realized : ∀ x b, mask b (enc x) = symbols b (x b))
    (sign_good : ∀ x, PathHotEvent.sign (decide (good (enc x))) =
      -globalSign ((bankFlags p).symm (PathProgramEnergy3131.unpack x))) :
    StateGoal H mask good := by
  classical
  let decode (b : Fin q) := Function.invFun (symbols b)
  let flags (D : G) : Flags q :=
    if h : D ∈ H then PathProgramEnergy3131.unpack (enc.symm ⟨D,h⟩) else fun _ _ _ => false
  let state (t : ℕ) (D : G) := scan p (flags D) t
  let run (c : Bool) (i : Fin q) (st : Fin 8) (z : Z) :=
    let vals := PathProgramEnergy3131.letter (decode (order p c i) z)
    step i.val st (vals c true) (vals c false)
  have atMask (x : Fin q → Fin 16) (b : Fin q) :
      decode b (mask b (enc x)) = x b := by
    rw [realized]
    exact Function.leftInverse_invFun (injective b) _
  have atGraph (x : Fin q → Fin 16) : flags (enc x) = PathProgramEnergy3131.unpack x := by
    simp [flags,(enc x).property]
  have indexed (x : Fin q → Fin 16) (c b : Bool) (i : Fin q) :
      line p (flags (enc x)) c b i.val =
        PathProgramEnergy3131.letter (decode (order p c i) (mask (order p c i) (enc x))) c b := by
    rw [atMask,atGraph]
    exact stream_get _ _
  refine ⟨order p false,order p true,state,run false,run true,read,?_,?_,?_⟩
  · intro D _
    exact twoState_zero _ _ _ _ _
  · intro i D hd
    obtain ⟨x,ex⟩ := enc.surjective ⟨D,hd⟩
    have hx : (enc x).val = D := congrArg Subtype.val ex
    subst D
    constructor
    · exact (twoState_first q _ _ _ _ i).trans (congrArg₂ (step i.val _) (indexed x false true i)
        (indexed x false false i))
    · exact (twoState_second q _ _ _ _ i).trans (congrArg₂ (step i.val _) (indexed x true true i)
        (indexed x true false i))
  · intro D hd
    obtain ⟨x,ex⟩ := enc.surjective ⟨D,hd⟩
    have hx : (enc x).val = D := congrArg Subtype.val ex
    subst D
    have eqs : PathHotEvent.sign (read (scan p (flags (enc x)) (2*q))) =
        PathHotEvent.sign (decide (good (enc x))) :=
      (scan_sign hq p (flags (enc x))).trans (by rw [atGraph,← sign_good x])
    have inj : Function.Injective PathHotEvent.sign := by
      intro a b
      cases a <;> cases b <;> norm_num [PathHotEvent.sign]
    change read (scan p (flags (enc x)) (2*q)) = true ↔ good (enc x)
    rw [inj eqs]
    exact decide_eq_true_iff

end
end PathSweep3131

namespace PathWitness3131

open PathFlagCycles PathFlagSplit PathProgramEnergy3131 PathMaskFamily
open scoped Classical BigOperators
noncomputable section

def Goal {E : Type} [Fintype E] [DecidableEq E] (F : Finset (Finset E)) (good : Finset E → Prop)
    (q n : ℕ) : Prop :=
    let B := Fin q
    ∃ (bank : E → B) (H : Finset (Finset E)),
      (∀ name, n*n ≤ 2*q*(Finset.univ.filter (fun z : E => bank z = name)).card) ∧
      H ⊆ F ∧ H.card = 16^q ∧
      let localMask := fun (name : B) (D : Finset E) => D.filter (fun z => bank z = name)
      (∀ name, (H.image (localMask name)).card = 16) ∧
      (∃ (orderA orderB : Equiv.Perm B) (state : ℕ → Finset E → Fin 8)
        (stepA stepB : B → Fin 8 → Finset E → Fin 8) (read : Fin 8 → Bool),
        (∀ D ∈ H, state 0 D = 0) ∧
        (∀ i : B, ∀ D ∈ H,
          state (i.val+1) D = stepA i (state i.val D) (localMask (orderA i) D) ∧
          state (q+i.val+1) D = stepB i (state (q+i.val) D) (localMask (orderB i) D)) ∧
        ∀ D ∈ H, read (state (2*q) D) = true ↔ good D) ∧
      ∀ nNodes seeds : ℕ, 0 < seeds →
        let Q := Fin nNodes
        let T := Q ⊕ Bool
        let U := Fin seeds
        ∀ (root : U → Q) (addr : U → Q → B) (jump : U → Q → Finset E → T)
          (walk : U → Finset E → ℕ → T) (ans : U → Finset E → Bool),
          (∀ u i z j, jump u i z = Sum.inl j → i.val < j.val) →
          (∀ u, ∀ D ∈ H, walk u D 0 = Sum.inl (root u) ∧
            walk u D nNodes = Sum.inr (ans u D)) →
          (∀ u, ∀ D ∈ H, ∀ v, walk u D (v+1) = (walk u D v).elim
            (fun j => jump u j (localMask (addr u j) D)) Sum.inr) →
          (∀ u, ∀ D ∈ H, ∀ i j x y, i < j → j < nNodes →
            walk u D i = Sum.inl x → walk u D j = Sum.inl y → addr u x ≠ addr u y) →
          let past := fun (u : U) (st : T) => st.elim (fun y =>
            Finset.univ.filter (fun name : B => ∃ D ∈ H, ∃ (i j : ℕ) (x : Q),
              i < j ∧ j < nNodes ∧ walk u D i = Sum.inl x ∧ addr u x = name ∧
                walk u D j = Sum.inl y)) (fun _ => Finset.univ)
          let hits := ∑ u : U, (H.filter (fun D => ans u D = true ↔ good D)).card
          let p : ℝ := (hits : ℝ)/((seeds*H.card : ℕ) : ℝ)
          let M : ℝ := (2:ℝ)^(q/32+1)
          (2*p-1)^2*M ≤ 16*nNodes ∧
          ∀ K : ℕ, ∀ hot : U → Finset (Q × T), (∀ u, (hot u).card ≤ K) →
            let seen := ∑ u : U, (H.filter (fun D => ∃ e ∈ hot u,
              (past u (Sum.inl e.1)).card < q/2 ∧ q/2 ≤ (past u e.2).card ∧
              ∃ i < nNodes, walk u D i = Sum.inl e.1 ∧ walk u D (i+1) = e.2)).card
            let f : ℝ := (seen : ℝ)/((seeds*H.card : ℕ) : ℝ)
            |2*p-1| ≤ 1-f + Real.sqrt ((K:ℝ)*f/M)

set_option maxHeartbeats 3200000 in
theorem from_shapes {E : Type} [Fintype E] [DecidableEq E] {q n : ℕ}
    (F : Finset (Finset E)) (good : Finset E → Prop) (π : Equiv.Perm (Fin q))
    (expands : ∀ S : Finset (Fin q), S.card = q/2 → q/32 < PathCutExpander.cut 1 S + PathCutExpander.cut π S)
    (C : Finset E) (s : Key q → Bool → Finset E)
    (apart : ∀ i j, i ≠ j → Disjoint (scope s i) (scope s j))
    (base : ∀ i, Disjoint C (scope s i)) (different : ∀ i, s i false ≠ s i true)
    (qs : 64 ≤ q) (size : Fintype.card E = n*n) (budget : (forced s).card ≤ 128*q)
    (large : 48*q+8 ≤ n)
    (inside : ∀ x, graph C s x ∈ F)
    (target : ∀ x, PathHotEvent.sign (decide (good (graph C s x))) = -globalSign ((bankFlags π).symm (unpack x))) :
    Goal F good q n := by
  classical
  obtain ⟨bank,symbol,density,inj,loc,sin,card,localCard⟩ :=
    balanced_encoding n C s apart base different (by omega) size budget large
  let H := Finset.univ.image (graph C s)
  have mem (x : Input q) : graph C s x ∈ H := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  let toH (x : Input q) : H := ⟨graph C s x,mem x⟩
  have bij : Function.Bijective toH := by
    constructor
    · intro x y eq
      exact inj (congrArg Subtype.val eq)
    · intro y
      obtain ⟨x,_,eq⟩ := Finset.mem_image.mp y.property
      exact ⟨x,Subtype.ext eq⟩
  let enc := Equiv.ofBijective toH bij
  have sub : H ⊆ F := by
    intro D h
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp h
    exact inside x
  have hstate := PathSweep3131.two_sweeps (by omega : 0 < q) π H (mask bank) good enc symbol sin loc target
  refine ⟨bank,H,density,sub,card,localCard,hstate,?_⟩
  intro nNodes seeds hs Q T U root addr jump walk ans forward ends step once
  exact PathFullBounds3131.full_bounds π expands H enc (mask bank) symbol loc good target (by omega)
    hs root addr jump walk ans forward ends step once

end
end PathWitness3131

namespace PathGadget3131

abbrev V := Fin 40
abbrev E := V × V

def exchange (on : Bool) (a b t : Nat) : Nat :=
  if on then (if t = a then b else if t = b then a else t) else t

def step (x y : Bool) (layer track : Nat) : Nat :=
  match layer with
  | 0 | 2 => exchange x 3 4 track
  | 1 | 3 => exchange y 4 5 track
  | _ => track

def forward (x y : Bool) (track : Nat) : Nat → Nat
  | 0 => track
  | n+1 => step x y n (forward x y track n)

def backward (x y : Bool) (track : Nat) : Nat → Nat
  | 0 => track
  | n+1 => step x y (4-n) (backward x y track n)

def vertex (layer track : Nat) : V := Fin.ofNat 40 (6*layer+track)

def leftTurn (track : Nat) : Nat :=
  if track = 2 then 4 else if track = 4 then 2 else if track = 3 then 5 else 3

def route (x y : Bool) (j : Fin 2) (i : Fin 20) : V :=
  let t := i.val
  let middle := backward x y (j.val+2) 5
  if t ≤ 5 then vertex t (forward x y j.val t)
  else if t = 6 then Fin.ofNat 40 (36+j.val)
  else if t ≤ 12 then vertex (12-t) (backward x y (j.val+2) (t-7))
  else if t = 13 then if middle = 2 ∨ middle = 4 then 38 else 39
  else vertex (t-14) (forward x y (leftTurn middle) (t-14))

def isLeft (v : V) : Bool :=
  if v.val < 36 then v.val / 6 % 2 == 0 else v.val < 38

def edge (a b : V) : E := if isLeft a then (a,b) else (b,a)

def band (layer : Nat) (x y : Bool) : Finset E :=
  (Finset.univ : Finset (Fin 6)).image fun a =>
    edge (vertex layer a.val) (vertex (layer+1) (step x y layer a.val))

def firstMask (x : Bool) := band 0 x false ∪ band 2 x false
def secondMask (y : Bool) := band 1 false y ∪ band 3 false y

def backbone : Finset E :=
  band 4 false false ∪
    {edge (vertex 5 0) 36, edge 36 (vertex 5 2),
     edge (vertex 5 1) 37, edge 37 (vertex 5 3),
     edge (vertex 0 2) 38, edge 38 (vertex 0 4),
     edge (vertex 0 3) 39, edge 39 (vertex 0 5)}

def edges (x y : Bool) := backbone ∪ firstMask x ∪ secondMask y

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem route_bijective : ∀ x y : Bool,
    Function.Bijective (fun z : Fin 2 × Fin 20 => route x y z.1 z.2) := by
  decide +kernel

theorem route_endpoints : ∀ (x y : Bool) (j : Fin 2),
    route x y j 0 = vertex 0 j.val ∧
      route x y j (Fin.last 19) =
        vertex 5 (4 + (if x && y then (1-j.val) else j.val)) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem route_edges : ∀ (x y : Bool) (j : Fin 2) (i : Fin 19),
    edge (route x y j i.castSucc) (route x y j i.succ) ∈ edges x y := by decide +kernel

set_option maxRecDepth 10000 in
theorem route_sides : ∀ (x y : Bool) (j : Fin 2) (i : Fin 20),
    isLeft (route x y j i) = decide (i.val % 2 = 0) := by decide +kernel

set_option maxRecDepth 10000 in
theorem edges_card : ∀ x y : Bool, (edges x y).card = 38 := by decide +kernel

set_option maxRecDepth 10000 in
theorem distinct_masks : firstMask false ≠ firstMask true ∧
    secondMask false ≠ secondMask true ∧
    Disjoint (firstMask false ∪ firstMask true) (secondMask false ∪ secondMask true) ∧
    Disjoint backbone ((firstMask false ∪ firstMask true) ∪ (secondMask false ∪ secondMask true)) := by
  decide +kernel

end PathGadget3131

namespace PathChain3131

abbrev N (g p : ℕ) := 20*g+2*p
abbrev Site (g p : ℕ) := Fin (N g p) ⊕ Fin (N g p)
abbrev Edge (g p : ℕ) := Fin (N g p) × Fin (N g p)

def shore (v : Site g p) : Bool := Sum.elim (fun _ => true) (fun _ => false) v
def addr (v : Site g p) : ℕ := Sum.elim Fin.val Fin.val v

theorem eq_of_view {v w : Site g p} (hs : shore v = shore w) (ha : addr v = addr w) :
    v = w := by
  cases v <;> cases w <;> simp_all [shore,addr,Fin.ext_iff]

def site (b : Bool) (i : Fin (N g p)) : Site g p := if b then .inl i else .inr i
theorem view_site (b : Bool) (i : Fin (N g p)) : shore (site b i) = b ∧ addr (site b i) = i.val := by
  cases b <;> exact ⟨rfl,rfl⟩

def rank (v : PathGadget3131.V) : Fin 20 :=
  Fin.ofNat 20 (if v.val < 36 then 6*(v.val/12)+v.val % 6 else 18+v.val % 2)

theorem rank_inj : ∀ v w : PathGadget3131.V,
    PathGadget3131.isLeft v = PathGadget3131.isLeft w → rank v = rank w → v = w := by decide +kernel

def place (p : ℕ) (i : Fin g) (v : PathGadget3131.V) : Site g p :=
  site (PathGadget3131.isLeft v) ⟨20*i.val + (rank v).val, by
    have hi := i.isLt; have hv := (rank v).isLt; dsimp [N]; omega⟩

theorem place_view (p : ℕ) (i : Fin g) (v : PathGadget3131.V) :
    shore (place p i v) = PathGadget3131.isLeft v ∧ addr (place p i v) = 20*i.val + (rank v).val :=
  view_site _ _

theorem place_inj {i j : Fin g} {v w : PathGadget3131.V}
    (h : place p i v = place p j w) : i = j ∧ v = w := by
  have hs := congrArg shore h
  have ha := congrArg addr h
  rw [(place_view ..).1, (place_view ..).1] at hs
  rw [(place_view ..).2, (place_view ..).2] at ha
  have hv := (rank v).isLt; have hw := (rank w).isLt
  have ij : i.val = j.val := by omega
  exact ⟨Fin.ext ij, rank_inj v w hs (Fin.ext (by omega))⟩

def tail (g : ℕ) (j : Fin 2) (u : Fin (2*p)) : Site g p :=
  site (decide (u.val % 2=0)) ⟨20*g+2*(u.val/2)+j.val, by
    have hu:=u.isLt; have hj:=j.isLt; dsimp [N]; omega⟩

theorem tail_view (g : ℕ) (j : Fin 2) (u : Fin (2*p)) :
    shore (tail g j u) = decide (u.val % 2=0) ∧ addr (tail g j u) = 20*g+2*(u.val/2)+j.val :=
  view_site _ _

theorem tail_inj {j k : Fin 2} {u v : Fin (2*p)}
    (h : tail g j u = tail g k v) : j = k ∧ u = v := by
  have hs := congrArg shore h; have ha := congrArg addr h
  rw [(tail_view ..).1,(tail_view ..).1] at hs
  rw [(tail_view ..).2,(tail_view ..).2] at ha
  have parity : (u.val % 2 = 0) ↔ (v.val % 2 = 0) := by simpa using hs
  have h₁:=j.isLt; have h₂:=k.isLt
  exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

theorem place_ne_tail (i : Fin g) (v : PathGadget3131.V) (j : Fin 2) (u : Fin (2*p)) :
    place p i v ≠ tail g j u := by
  intro eq
  have ha := congrArg addr eq
  rw [(place_view ..).2,(tail_view ..).2] at ha
  have hi:=i.isLt; have hv:=(rank v).isLt
  omega

def advance (x y : Bool) (j : Fin 2) : Fin 2 := if x && y then 1-j else j

theorem advance_val : ∀ (x y : Bool) (j : Fin 2), (advance x y j).val =
    (if x && y then 1-j.val else j.val) := by decide +kernel
theorem advance_inj : ∀ x y, Function.Injective (advance x y) := by decide +kernel

def lane (a b : ℕ → Bool) : ℕ → Fin 2 → Fin 2
  | 0,j => j
  | k+1,j => advance (a k) (b k) (lane a b k j)

theorem lane_inj (a b : ℕ → Bool) (k : ℕ) : Function.Injective (lane a b k) := by
  induction k with
  | zero => exact fun _ _ h => h
  | succ k ih => exact fun _ _ h => ih (advance_inj _ _ h)

def path (a b : ℕ → Bool) (j : Fin 2) (t : Fin (N g p)) : Site g p :=
  if h : t.val < 20*g then
    place p ⟨t.val/20,by omega⟩ (PathGadget3131.route (a (t.val/20)) (b (t.val/20))
      (lane a b (t.val/20) j) ⟨t.val % 20,Nat.mod_lt _ (by decide)⟩)
  else tail g (lane a b g j) ⟨t.val-20*g,by have hh:=t.isLt; dsimp [N] at hh; omega⟩

theorem path_inj (a b : ℕ → Bool) :
    Function.Injective (fun z : Fin 2 × Fin (N g p) => path a b z.1 z.2) := by
  rintro ⟨j,t⟩ ⟨k,u⟩ hh
  change path a b j t = path a b k u at hh
  unfold path at hh
  split at hh <;> split at hh
  · obtain ⟨blk,eq⟩ := place_inj hh
    have same : t.val/20=u.val/20 := congrArg Fin.val blk
    simp only [same] at eq
    have loc : ((lane a b (u.val/20) j, ⟨t.val % 20,Nat.mod_lt _ (by decide)⟩) : Fin 2 × Fin 20) =
        (lane a b (u.val/20) k, ⟨u.val % 20,Nat.mod_lt _ (by decide)⟩) :=
      (PathGadget3131.route_bijective (a (u.val/20)) (b (u.val/20))).1 eq
    have pos := congrArg (fun z : Fin 2 × Fin 20 => z.2.val) loc
    have jl := congrArg (fun z : Fin 2 × Fin 20 => z.1) loc
    exact Prod.ext (lane_inj a b _ jl) (Fin.ext (by change t.val = u.val; dsimp at pos; omega))
  · exact (place_ne_tail _ _ _ _ hh).elim
  · exact (place_ne_tail _ _ _ _ hh.symm).elim
  · obtain ⟨jk,tu⟩ := tail_inj hh
    have pos := congrArg Fin.val tu
    exact Prod.ext (lane_inj _ _ _ jk) (Fin.ext (by change t.val = u.val; dsimp at pos; omega))

noncomputable def pathEquiv (g p : ℕ) (a b : ℕ → Bool) :
    (Fin 2 × Fin (N g p)) ≃ Site g p :=
  Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨path_inj a b,by simp [Site,Fintype.card_sum,Fintype.card_prod]; omega⟩)

theorem path_shore (a b : ℕ → Bool) (j : Fin 2) (t : Fin (N g p)) :
    shore (path a b j t) = decide (t.val % 2 = 0) := by
  unfold path
  split
  · rw [(place_view ..).1, PathGadget3131.route_sides]
    rw [decide_eq_decide]
    change (t.val % 20) % 2=0 ↔ t.val % 2=0
    omega
  · rw [(tail_view ..).1]
    rw [decide_eq_decide]
    change (t.val-20*g) % 2=0 ↔ t.val % 2=0
    omega

def enter (j : Fin 2) : PathGadget3131.V := PathGadget3131.vertex 0 j.val
def leave (j : Fin 2) : PathGadget3131.V := PathGadget3131.vertex 5 (4+j.val)

theorem entrance_rank : ∀ j : Fin 2, (rank (enter j)).val = j.val ∧ PathGadget3131.isLeft (enter j) = true := by decide +kernel
theorem exit_rank : ∀ j : Fin 2, (rank (leave j)).val = 16+j.val ∧ PathGadget3131.isLeft (leave j) = false := by decide +kernel

theorem path_block (a b : ℕ → Bool) (j : Fin 2) (i : Fin g) (u : Fin 20) :
    path (p:=p) a b j ⟨20*i.val+u.val,by have hi:=i.isLt; have hu:=u.isLt; dsimp [N]; omega⟩ =
    place p i (PathGadget3131.route (a i.val) (b i.val) (lane a b i.val j) u) := by
  have hi:=i.isLt; have hu:=u.isLt
  have h : 20*i.val+u.val < 20*g := by omega
  unfold path
  simp only [h,↓reduceDIte]
  have d : (20*i.val+u.val)/20 = i.val := by omega
  have r : (20*i.val+u.val) % 20 = u.val := by omega
  congr 1
  · exact Fin.ext d
  · simp only [d]; congr 1; exact Fin.ext r

theorem path_tail (a b : ℕ → Bool) (j : Fin 2) (u : Fin (2*p)) :
    path a b j ⟨20*g+u.val,by have hu:=u.isLt; dsimp [N]; omega⟩ =
      tail g (lane a b g j) u := by
  have h : ¬20*g+u.val < 20*g := by omega
  unfold path
  simp only [h,↓reduceDIte]
  congr 1; apply Fin.ext; dsimp; omega

def input (p : ℕ) (hg : 0 < g) (j : Fin 2) : Fin (N g p) :=
  ⟨j.val,by have hj:=j.isLt; dsimp [N]; omega⟩
def output (g : ℕ) (hp : 0 < p) (j : Fin 2) : Fin (N g p) :=
  ⟨N g p-2+j.val,by have hj:=j.isLt; dsimp [N]; omega⟩

theorem path_start (a b : ℕ → Bool) (hg : 0<g) (j : Fin 2) :
    path a b j ⟨0,by dsimp [N]; omega⟩ = .inl (input p hg j) := by
  have h := path_block (p:=p) a b j (⟨0,hg⟩ : Fin g) (0 : Fin 20)
  apply h.trans
  change place p ⟨0,hg⟩ (PathGadget3131.route (a 0) (b 0) j 0) = _
  rw [(PathGadget3131.route_endpoints ..).1]
  apply eq_of_view
  · exact (place_view ..).1.trans (entrance_rank j).2
  · rw [(place_view ..).2]
    change 20*0+(rank (enter j)).val=j.val
    simpa using (entrance_rank j).1

theorem path_finish (a b : ℕ → Bool) (hp : 0<p) (j : Fin 2) :
    path a b j ⟨N g p-1,by dsimp [N]; omega⟩ = .inr (output g hp (lane a b g j)) := by
  let u : Fin (2*p) := ⟨2*p-1,by omega⟩
  have h := path_tail (g:=g) a b j u
  have eq : 20*g+u.val=N g p-1 := by dsimp [u,N]; omega
  have ht : (⟨N g p-1,by dsimp [N]; omega⟩ : Fin (N g p)) =
      ⟨20*g+u.val,by have hu:=u.isLt; dsimp [N]; omega⟩ := Fin.ext eq.symm
  rw [ht,h]
  apply eq_of_view
  · rw [(tail_view ..).1]
    change decide ((2*p-1) % 2=0)=false
    simp only [decide_eq_false_iff_not]; omega
  · rw [(tail_view ..).2]
    change 20*g+2*((2*p-1)/2)+(lane a b g j).val = N g p-2+(lane a b g j).val
    dsimp [N]; omega

end PathChain3131

namespace PathGadgetIndex3131

open PathFlagCycles PathFlagSplit PathHotWalsh PathChain3131
open scoped BigOperators
noncomputable section

/-- The first q gadgets follow the identity circle, the remaining q follow the second circle. -/
def arc (q : ℕ) : Fin (2*q) ≃ Arc q where
  toFun i := if h : i.val < q then (false,⟨i.val,h⟩) else
    (true,⟨i.val-q,by have hi := i.isLt; omega⟩)
  invFun a := if a.1 then ⟨q+a.2.val,by have hi := a.2.isLt; omega⟩ else
    ⟨a.2.val,by have hi:=a.2.isLt; omega⟩
  left_inv i := by
    apply Fin.ext
    by_cases h : i.val < q <;> simp [h]
    omega
  right_inv := by
    rintro ⟨b,i⟩
    have hi := i.isLt
    cases b <;> simp [hi]

@[simp] theorem arc_first {q : ℕ} (i : Fin q) :
    arc q ⟨i.val,by have hi := i.isLt; omega⟩ = (false,i) := by simp [arc,i.isLt]

@[simp] theorem arc_second {q : ℕ} (i : Fin q) :
    arc q ⟨q+i.val,by have hi := i.isLt; omega⟩ = (true,i) := by simp [arc]

def key {q : ℕ} (p : Equiv.Perm (Fin q)) : (Fin (2*q) × Bool) ≃ (Fin q × Fin 4) where
  toFun z := (owner p (arc q z.1) z.2, PathProgramEnergy3131.slot ((arc q z.1).1,z.2))
  invFun z := let cb := PathProgramEnergy3131.slot.symm z.2
    ((arc q).symm (byOwner p z.1 cb.1 cb.2), cb.2)
  left_inv := by rintro ⟨i,b⟩; simp
  right_inv := by
    rintro ⟨i,k⟩
    simp only [Equiv.apply_symm_apply,owner_byOwner]
    change (i,PathProgramEnergy3131.slot
      ((PathProgramEnergy3131.slot.symm k).1,(PathProgramEnergy3131.slot.symm k).2)) = _
    simp

theorem key_apply {q : ℕ} (p : Equiv.Perm (Fin q)) (i : Fin (2*q)) (b : Bool) :
    key p (i,b) = (owner p (arc q i) b,PathProgramEnergy3131.slot ((arc q i).1,b)) := rfl

def digit {q : ℕ} (p : Equiv.Perm (Fin q)) (x : Fin q → Fin 16) (b : Bool) (i : ℕ) : Bool :=
  PathSweep3131.stream (fun j : Fin (2*q) =>
    PathMaskFamily.bits (x (key p (j,b)).1) (key p (j,b)).2) i

@[simp] theorem digit_at {q : ℕ} (p : Equiv.Perm (Fin q)) (x : Fin q → Fin 16)
    (b : Bool) (i : Fin (2*q)) :
    digit p x b i.val = PathMaskFamily.bits (x (key p (i,b)).1) (key p (i,b)).2 :=
  PathSweep3131.stream_get _ _

theorem digit_arc {q : ℕ} (p : Equiv.Perm (Fin q)) (x : Fin q → Fin 16)
    (b : Bool) (i : Fin (2*q)) :
    digit p x b i.val = (bankFlags p).symm (PathProgramEnergy3131.unpack x) (arc q i) b := by
  rw [digit_at]
  rfl

def laneSign (j : Fin 2) : ℝ := if j=1 then -1 else 1

private theorem advance_sign (a b : Bool) (j : Fin 2) :
    laneSign (advance a b j) = laneSign j * bitSign a b := by
  fin_cases j <;> cases a <;> cases b <;> norm_num [laneSign,advance,bitSign]

theorem lane_sign (a b : ℕ → Bool) (n : ℕ) :
    laneSign (lane a b n 0) = ∏ i ∈ Finset.range n, bitSign (a i) (b i) := by
  induction n with
  | zero => simp [laneSign,lane]
  | succ n ih => rw [lane,advance_sign,ih,Finset.prod_range_succ]

theorem target_sign {q : ℕ} (p : Equiv.Perm (Fin q)) (x : Fin q → Fin 16) :
    PathHotEvent.sign (decide (lane (digit p x false) (digit p x true) (2*q) 0 = 1)) =
      -globalSign ((bankFlags p).symm (PathProgramEnergy3131.unpack x)) := by
  have flip (j : Fin 2) : PathHotEvent.sign (decide (j=1)) = -laneSign j := by
    fin_cases j <;> norm_num [PathHotEvent.sign,laneSign]
  rw [flip,lane_sign,← Fin.prod_univ_eq_prod_range]
  apply congrArg Neg.neg
  apply Fintype.prod_equiv (arc q)
  intro i
  rw [digit_arc,digit_arc]

end
end PathGadgetIndex3131

namespace PathChain3131
open Finset

def label (v : Site g p) : Fin (N g p) := Sum.elim id id v
def link (v w : Site g p) : Edge g p :=
  if shore v then (label v,label w) else (label w,label v)

def putEdge (p : ℕ) (i : Fin g) (e : PathGadget3131.E) : Edge g p :=
  (label (place p i e.1), label (place p i e.2))

theorem link_place (p : ℕ) (i : Fin g) (v w : PathGadget3131.V) :
    link (place p i v) (place p i w) = putEdge p i (PathGadget3131.edge v w) := by
  unfold link PathGadget3131.edge
  rw [(place_view ..).1]
  split <;> rfl

def seamAt (hp : 0 < p) (c : Fin (g+2*p-1)) (j : Fin 2) : Edge g p :=
  if h : c.val+1 < g then
    link (place p ⟨c.val,by omega⟩ (leave j)) (place p ⟨c.val+1,h⟩ (enter j))
  else if hg : c.val < g then
    link (place p ⟨c.val,hg⟩ (leave j)) (tail g j ⟨0,by omega⟩)
  else
    link (tail g j ⟨c.val-g,by have h:=c.isLt; omega⟩)
      (tail g j ⟨c.val-g+1,by have h:=c.isLt; omega⟩)

def seams (g : ℕ) (hp : 0 < p) : Finset (Edge g p) :=
  (Finset.univ : Finset (Fin 2 × Fin (g+2*p-1))).image (fun z => seamAt hp z.2 z.1)

def placed (i : Fin g) (S : Finset PathGadget3131.E) : Finset (Edge g p) :=
  S.image (putEdge p i)

def common (g : ℕ) (hp : 0<p) : Finset (Edge g p) :=
  seams g hp ∪ Finset.univ.biUnion (fun i => placed i PathGadget3131.backbone)

def shape (p : ℕ) (i : Fin g) (side bit : Bool) : Finset (Edge g p) :=
  placed i (if side then PathGadget3131.secondMask bit else PathGadget3131.firstMask bit)

def graph (g : ℕ) (hp : 0<p) (a b : ℕ → Bool) : Finset (Edge g p) :=
  seams g hp ∪ Finset.univ.biUnion (fun i : Fin g => placed i (PathGadget3131.edges (a i.val) (b i.val)))

theorem graph_shape (g : ℕ) (hp : 0<p) (a b : ℕ → Bool) :
    graph g hp a b = common g hp ∪ Finset.univ.biUnion (fun i : Fin g =>
      shape p i false (a i.val) ∪ shape p i true (b i.val)) := by
  simp only [graph, common, placed, shape, Bool.false_eq_true, ↓reduceIte,
    PathGadget3131.edges, Finset.image_union, Finset.biUnion_union, Finset.union_assoc]

theorem graph_card_le (g : ℕ) (hp : 0<p) (a b : ℕ → Bool) :
    (graph g hp a b).card ≤ 2*(N g p-1) := by
  have hs : (seams g hp).card ≤ 2*(g+2*p-1) := by
    apply Finset.card_image_le.trans
    simp
  have localCard (i : Fin g) : (placed (p:=p) i (PathGadget3131.edges (a i.val) (b i.val))).card ≤ 38 :=
    Finset.card_image_le.trans (PathGadget3131.edges_card ..).le
  have hu : (Finset.univ.biUnion (fun i : Fin g =>
      placed (p:=p) i (PathGadget3131.edges (a i.val) (b i.val)))).card ≤ g*38 := by
    apply Finset.card_biUnion_le.trans
    calc
      _ ≤ ∑ _i : Fin g, 38 := Finset.sum_le_sum (fun i _ => localCard i)
      _ = _ := by simp
  have h := Finset.card_union_le (seams g hp) (Finset.univ.biUnion (fun i : Fin g =>
      placed (p:=p) i (PathGadget3131.edges (a i.val) (b i.val))))
  unfold graph N; omega

theorem path_of_block (a b : ℕ → Bool) (j : Fin 2) (t : Fin (N g p))
    (i : Fin g) (u : Fin 20) (eq : t.val = 20*i.val+u.val) :
    path a b j t = place p i (PathGadget3131.route (a i.val) (b i.val) (lane a b i.val j) u) := by
  exact (congrArg (path a b j) (Fin.ext eq)).trans (path_block a b j i u)

theorem path_of_tail (a b : ℕ → Bool) (j : Fin 2) (t : Fin (N g p))
    (u : Fin (2*p)) (eq : t.val = 20*g+u.val) :
    path a b j t = tail g (lane a b g j) u := by
  exact (congrArg (path a b j) (Fin.ext eq)).trans (path_tail a b j u)

theorem path_entry_block (a b : ℕ → Bool) (j : Fin 2) (t : Fin (N g p))
    (i : Fin g) (eq : t.val = 20*i.val) :
    path a b j t = place p i (enter (lane a b i.val j)) := by
  rw [path_of_block a b j t i 0 (by simpa using eq),(PathGadget3131.route_endpoints ..).1]
  rfl

theorem path_exit_block (a b : ℕ → Bool) (j : Fin 2) (t : Fin (N g p))
    (i : Fin g) (eq : t.val = 20*i.val+19) :
    path a b j t = place p i (leave (lane a b (i.val+1) j)) := by
  rw [path_of_block a b j t i (Fin.last 19) eq,(PathGadget3131.route_endpoints ..).2]
  simp only [leave,lane,advance_val]

theorem route_mem (g : ℕ) (hp : 0<p) (a b : ℕ → Bool) (j : Fin 2)
    (t u : Fin (N g p)) (next : u.val = t.val+1) :
    link (path a b j t) (path a b j u) ∈ graph g hp a b := by
  have ht := t.isLt; have hu := u.isLt
  dsimp [N] at ht hu
  by_cases ins : t.val < 20*g
  · let i : Fin g := ⟨t.val/20,by omega⟩
    have decomp : t.val=20*i.val+t.val % 20 := by dsimp [i]; omega
    by_cases last : t.val % 20=19
    · have atExit := path_exit_block a b j t i (by omega)
      let c : Fin (g+2*p-1) := ⟨i.val,by have hi:=i.isLt; omega⟩
      have hm : seamAt hp c (lane a b (i.val+1) j) ∈ seams g hp :=
        Finset.mem_image.mpr ⟨(lane a b (i.val+1) j,c), Finset.mem_univ _, rfl⟩
      apply Finset.mem_union_left
      rw [atExit]
      by_cases mid : i.val+1<g
      · rw [path_entry_block a b j u ⟨i.val+1,mid⟩ (by dsimp; omega)]
        simpa [seamAt,c,mid] using hm
      · have eq : i.val+1=g := by have hi:=i.isLt; omega
        rw [path_of_tail a b j u ⟨0,by omega⟩ (by dsimp; omega)]
        simpa [seamAt,c,mid,i.isLt,eq] using hm
    · let v : Fin 19 := ⟨t.val % 20,by omega⟩
      rw [path_of_block a b j t i v.castSucc decomp,
        path_of_block a b j u i v.succ (by dsimp [v]; omega),link_place]
      apply Finset.mem_union_right
      apply Finset.mem_biUnion.mpr
      exact ⟨i,Finset.mem_univ _,Finset.mem_image.mpr
        ⟨_,PathGadget3131.route_edges (a i.val) (b i.val) (lane a b i.val j) v,rfl⟩⟩
  · let v := t.val-20*g
    have hv : v+1 < 2*p := by dsimp [v]; omega
    let c : Fin (g+2*p-1) := ⟨g+v,by omega⟩
    have hm : seamAt hp c (lane a b g j) ∈ seams g hp :=
      Finset.mem_image.mpr ⟨(lane a b g j,c),Finset.mem_univ _,rfl⟩
    apply Finset.mem_union_left
    rw [path_of_tail a b j t ⟨v,by omega⟩ (by dsimp [v];omega),
      path_of_tail a b j u ⟨v+1,hv⟩ (by dsimp [v];omega)]
    simpa [seamAt,c,show ¬ g+v+1<g by omega,show ¬ g+v<g by omega] using hm

end PathChain3131

namespace PathChain3131
open Finset

def localMask (side bit : Bool) : Finset PathGadget3131.E :=
  if side then PathGadget3131.secondMask bit else PathGadget3131.firstMask bit
def localRole (side : Bool) := localMask side false ∪ localMask side true
def validLocal (e : PathGadget3131.E) :=
  PathGadget3131.isLeft e.1 = true ∧ PathGadget3131.isLeft e.2 = false

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem valid_roles : ∀ (side : Bool) (e : PathGadget3131.E),
    e ∈ localRole side → validLocal e := by unfold validLocal; decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem valid_backbone : ∀ (e : PathGadget3131.E),
    e ∈ PathGadget3131.backbone → validLocal e := by unfold validLocal; decide +kernel

set_option maxRecDepth 10000 in
theorem localRole_card : ∀ side, (localRole side).card = 16 := by decide +kernel
set_option maxRecDepth 10000 in
theorem localRole_apart : ∀ d e, d ≠ e → Disjoint (localRole d) (localRole e) := by decide +kernel
set_option maxRecDepth 10000 in
theorem localCommon_apart : ∀ d, Disjoint PathGadget3131.backbone (localRole d) := by decide +kernel
set_option maxRecDepth 10000 in
theorem localMask_ne : ∀ d, localMask d false ≠ localMask d true := by decide +kernel

theorem localMask_sub (side bit : Bool) : localMask side bit ⊆ localRole side := by
  cases bit
  · exact Finset.subset_union_left
  · exact Finset.subset_union_right

theorem addr_label (v : Site g p) : (label v).val = addr v := by cases v <;> rfl

theorem putEdge_inj {e f : PathGadget3131.E} (he : validLocal e) (hf : validLocal f)
    (i : Fin g) (eq : putEdge p i e = putEdge p i f) : e = f := by
  have ha := congrArg (fun z : Edge g p => z.1.val) eq
  have hb := congrArg (fun z : Edge g p => z.2.val) eq
  change (label (place p i e.1)).val=(label (place p i f.1)).val at ha
  change (label (place p i e.2)).val=(label (place p i f.2)).val at hb
  simp only [addr_label,(place_view ..).2,Nat.add_left_cancel_iff] at ha hb
  exact Prod.ext (rank_inj _ _ (he.1.trans hf.1.symm) (Fin.ext ha))
    (rank_inj _ _ (he.2.trans hf.2.symm) (Fin.ext hb))

def role (p : ℕ) (i : Fin g) (side : Bool) := shape p i side false ∪ shape p i side true

theorem role_eq (p : ℕ) (i : Fin g) (side : Bool) : role p i side = placed i (localRole side) := by
  simp only [role,shape,placed,localRole,localMask,Finset.image_union]

theorem shape_ne (p : ℕ) (i : Fin g) (side : Bool) :
    shape p i side false ≠ shape p i side true := by
  intro h
  apply localMask_ne side
  change (localMask side false).image (putEdge p i) = (localMask side true).image (putEdge p i) at h
  apply Finset.Subset.antisymm
  · intro e he
    have hp := Finset.mem_image_of_mem (putEdge p i) he
    rw [h] at hp
    obtain ⟨f,hf,eq⟩ := Finset.mem_image.mp hp
    have fe := putEdge_inj (valid_roles _ _ (localMask_sub _ _ hf))
      (valid_roles _ _ (localMask_sub _ _ he)) i eq
    simpa [← fe] using hf
  · intro e he
    have hp := Finset.mem_image_of_mem (putEdge p i) he
    rw [← h] at hp
    obtain ⟨f,hf,eq⟩ := Finset.mem_image.mp hp
    have fe := putEdge_inj (valid_roles _ _ (localMask_sub _ _ hf))
      (valid_roles _ _ (localMask_sub _ _ he)) i eq
    simpa [← fe] using hf

def inBlock (i : Fin g) (e : Edge g p) :=
  e.1.val/20=i.val ∧ e.2.val/20=i.val

theorem placed_inBlock {i : Fin g} {e : Edge g p} {S : Finset PathGadget3131.E}
    (h : e ∈ placed i S) : inBlock i e := by
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp h
  unfold putEdge inBlock
  simp only [addr_label,(place_view ..).2]
  have h₁ := (rank v.1).isLt; have h₂ := (rank v.2).isLt
  omega

theorem role_pair_disjoint (p : ℕ) {v w : Fin g × Bool} (ne : v ≠ w) :
    Disjoint (role p v.1 v.2) (role p w.1 w.2) := by
  rw [role_eq,role_eq,Finset.disjoint_left]
  intro e hv hw
  have h₁:=(placed_inBlock hv).1; have h₂:=(placed_inBlock hw).1
  have vi : v.1=w.1 := Fin.ext (h₁.symm.trans h₂)
  have vd : v.2≠w.2 := fun eq => ne (Prod.ext vi eq)
  obtain ⟨x,hx,hxe⟩ := Finset.mem_image.mp hv
  obtain ⟨y,hy,hye⟩ := Finset.mem_image.mp hw
  rw [vi] at hxe
  have xy := putEdge_inj (valid_roles _ _ hx) (valid_roles _ _ hy) w.1 (hxe.trans hye.symm)
  subst y
  exact Finset.disjoint_left.mp (localRole_apart _ _ vd) hx hy

theorem role_card_le (p : ℕ) (i : Fin g) (side : Bool) : (role p i side).card ≤ 16 := by
  rw [role_eq]
  exact Finset.card_image_le.trans (localRole_card _).le

theorem allRoles_card_le (g p : ℕ) :
    (Finset.univ.biUnion fun z : Fin g × Bool => role p z.1 z.2).card ≤ 32*g := by
  apply Finset.card_biUnion_le.trans
  calc
    _ ≤ ∑ _z : Fin g × Bool, 16 := Finset.sum_le_sum (fun z _ => role_card_le p z.1 z.2)
    _ = _ := by simp [Fintype.card_prod]; omega

theorem inBlock_link {i : Fin g} {v w : Site g p} (h : inBlock i (link v w)) :
    addr v/20=i.val ∧ addr w/20=i.val := by
  unfold link at h
  split at h
  · simpa [inBlock,addr_label] using h
  · simpa [inBlock,addr_label, and_comm] using h

theorem seam_not_inBlock (hp : 0<p) (c : Fin (g+2*p-1)) (j : Fin 2) (i : Fin g) :
    ¬inBlock i (seamAt hp c j) := by
  intro h
  unfold seamAt at h
  split at h
  · obtain ⟨h₁,h₂⟩ := inBlock_link h
    rw [(place_view ..).2] at h₁ h₂
    have hv:=(rank (leave j)).isLt; have hw:=(rank (enter j)).isLt
    dsimp at h₁ h₂
    omega
  · split at h
    · have h₂ := (inBlock_link h).2
      rw [(tail_view ..).2] at h₂
      dsimp at h₂
      have hi := i.isLt; omega
    · have h₁ := (inBlock_link h).1
      rw [(tail_view ..).2] at h₁
      have hi:=i.isLt
      omega

theorem common_role_disjoint (hp : 0<p) (i : Fin g) (d : Bool) :
    Disjoint (common g hp) (role p i d) := by
  rw [role_eq,Finset.disjoint_left]
  intro e hc hr
  obtain hs|hb := Finset.mem_union.mp hc
  · obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hs
    exact seam_not_inBlock hp z.2 z.1 i (placed_inBlock hr)
  · obtain ⟨k,_,hk⟩ := Finset.mem_biUnion.mp hb
    have eq : k=i := Fin.ext ((placed_inBlock hk).1.symm.trans (placed_inBlock hr).1)
    subst k
    obtain ⟨x,hx,hxe⟩ := Finset.mem_image.mp hk
    obtain ⟨y,hy,hye⟩ := Finset.mem_image.mp hr
    have xy := putEdge_inj (valid_backbone _ hx) (valid_roles _ _ hy) i (hxe.trans hye.symm)
    subst y
    exact Finset.disjoint_left.mp (localCommon_apart d) hx hy

end PathChain3131

namespace PathNamedShapes3131

open PathGadgetIndex3131 PathChain3131
open scoped Classical
noncomputable section

variable {q pad : ℕ} {E : Type} [DecidableEq E]

def namedCommon (α : Edge (2*q) pad ≃ E) (hp : 0 < pad) : Finset E :=
  α.finsetCongr (common (2*q) hp)

def namedShape (α : Edge (2*q) pad ≃ E) (π : Equiv.Perm (Fin q)) (i : PathMaskFamily.Key q)
    (b : Bool) : Finset E :=
  let z := (key π).symm i
  α.finsetCongr (shape pad z.1 z.2 b)

theorem scope_named (α : Edge (2*q) pad ≃ E) (π : Equiv.Perm (Fin q)) (i : PathMaskFamily.Key q) :
    PathMaskFamily.scope (namedShape α π) i =
      α.finsetCongr (role pad ((key π).symm i).1 ((key π).symm i).2) := by
  simp [PathMaskFamily.scope,namedShape,role,Equiv.finsetCongr_apply,Finset.map_union]

private theorem reindex_union {I J X Y : Type*} [Fintype I] [Fintype J]
    [DecidableEq X] [DecidableEq Y] (α : X ≃ Y) (k : I ≃ J) (f : I → Finset X) :
    Finset.univ.biUnion (fun j : J => α.finsetCongr (f (k.symm j))) =
      α.finsetCongr (Finset.univ.biUnion f) := by
  ext y
  simp only [Equiv.finsetCongr_apply,Finset.mem_map_equiv,Finset.mem_biUnion,Finset.mem_univ,true_and]
  exact ⟨fun ⟨j,h⟩ => ⟨k.symm j,h⟩,fun ⟨i,h⟩ => ⟨k i,by simpa using h⟩⟩

private theorem disjoint_congr {X Y : Type*} (α : X ≃ Y) {a b : Finset X} (h : Disjoint a b) :
    Disjoint (α.finsetCongr a) (α.finsetCongr b) := by
  classical
  apply Finset.disjoint_left.mpr
  intro z h₁ h₂
  exact Finset.disjoint_left.mp h (Finset.mem_map_equiv.mp h₁) (Finset.mem_map_equiv.mp h₂)

theorem named_apart (α : Edge (2*q) pad ≃ E) (π : Equiv.Perm (Fin q)) (i j : PathMaskFamily.Key q)
    (ne : i ≠ j) :
    Disjoint (PathMaskFamily.scope (namedShape α π) i) (PathMaskFamily.scope (namedShape α π) j) := by
  rw [scope_named,scope_named]
  exact disjoint_congr α (role_pair_disjoint pad (fun h => ne ((key π).symm.injective h)))

theorem named_base (α : Edge (2*q) pad ≃ E) (π : Equiv.Perm (Fin q)) (hp : 0 < pad)
    (i : PathMaskFamily.Key q) : Disjoint (namedCommon α hp) (PathMaskFamily.scope (namedShape α π) i) := by
  rw [scope_named]
  exact disjoint_congr α (common_role_disjoint hp _ _)

omit [DecidableEq E] in
theorem named_ne (α : Edge (2*q) pad ≃ E) (π : Equiv.Perm (Fin q)) (i : PathMaskFamily.Key q) :
    namedShape α π i false ≠ namedShape α π i true :=
  fun e => shape_ne pad _ _ (α.finsetCongr.injective e)

theorem named_budget (α : Edge (2*q) pad ≃ E) (π : Equiv.Perm (Fin q)) :
    (PathMaskFamily.forced (namedShape α π)).card ≤ 128*q := by
  unfold PathMaskFamily.forced
  change (Finset.univ.biUnion (fun i => PathMaskFamily.scope (namedShape α π) i)).card ≤ _
  simp_rw [scope_named]
  rw [reindex_union α (key π) (fun z => role pad z.1 z.2),Equiv.finsetCongr_apply,Finset.card_map]
  have bound := allRoles_card_le (2*q) pad
  omega

theorem named_graph (α : Edge (2*q) pad ≃ E) (π : Equiv.Perm (Fin q)) (hp : 0 < pad)
    (x : PathMaskFamily.Input q) :
    PathMaskFamily.graph (namedCommon α hp) (namedShape α π) x =
      α.finsetCongr (PathChain3131.graph (2*q) hp (digit π x false) (digit π x true)) := by
  let f (z : Fin (2*q) × Bool) := shape pad z.1 z.2 (digit π x z.2 z.1.val)
  have individual (i : PathMaskFamily.Key q) :
      namedShape α π i (PathMaskFamily.bits (x i.1) i.2) = α.finsetCongr (f ((key π).symm i)) := by
    simp [namedShape,f]
  have merge : Finset.univ.biUnion f = Finset.univ.biUnion (fun i : Fin (2*q) =>
      shape pad i false (digit π x false i.val) ∪ shape pad i true (digit π x true i.val)) := by
    ext e
    simp only [Finset.mem_biUnion,Finset.mem_univ,true_and,Finset.mem_union]
    constructor
    · rintro ⟨⟨i,b⟩,h⟩
      cases b with
      | false => exact ⟨i,Or.inl h⟩
      | true => exact ⟨i,Or.inr h⟩
    · rintro ⟨i,h|h⟩
      · exact ⟨(i,false),h⟩
      · exact ⟨(i,true),h⟩
  unfold PathMaskFamily.graph
  simp_rw [individual]
  rw [reindex_union, merge, graph_shape]
  simp [namedCommon,Equiv.finsetCongr_apply,Finset.map_union]

end
end PathNamedShapes3131

/- Path lemmas from grayboywilliams, open-goat/pequalnp-proofs PR #66875,
   commit 66ff162c1a948280aafcb659921d50f653507289, Apache-2.0.
   Only the path, endpoint and colouring lemmas used below are included. -/

namespace TerminalBase

open BigOperators

abbrev V (L : Nat) := Fin (L+1)
abbrev Pos (L : Nat) := Fin 2 × Fin (L+1)
abbrev Gap (L : Nat) := Fin 2 × Fin L
abbrev Site (L : Nat) := V L ⊕ V L
abbrev Edge (L : Nat) := V L × V L
abbrev C := Fin 3

def kind {L : Nat} : Site L → Nat := Sum.elim (fun _ => 0) (fun _ => 1)

def label {L : Nat} : Site L → V L := Sum.elim id id

def link {L : Nat} (a b : Site L) (e : Edge L) : Prop :=
  (a = .inl e.1 ∧ b = .inr e.2) ∨ (a = .inr e.2 ∧ b = .inl e.1)

theorem link_edges {L : Nat} {a b : Site L} {e d : Edge L}
    (h : link a b e) (j : link a b d) : e = d := by
  rcases e with ⟨u,v⟩
  rcases d with ⟨x,y⟩
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simpa [link, Prod.mk.injEq, and_comm] using j

theorem link_ends {L : Nat} {a b p q : Site L} {e : Edge L}
    (h : link a b e) (j : link p q e) : (a = p ∧ b = q) ∨ (a = q ∧ b = p) := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases j with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp

def parity {L : Nat} (f : Pos L → Site L) : Prop :=
  ∀ j i, kind (f (j,i)) = i.val % 2

def eAt {L : Nat} (f : Pos L → Site L) (a : Gap L) : Edge L :=
  let x := label (f (a.1,a.2.castSucc))
  let y := label (f (a.1,a.2.succ))
  if a.2.val % 2 = 0 then (x,y) else (y,x)

def edges {L : Nat} (f : Pos L → Site L) : Finset (Edge L) :=
  Finset.univ.image (eAt f)

theorem own_link {L : Nat} {f : Pos L → Site L} (h : parity f) (j : Fin 2) (i : Fin L) :
    link (f (j,i.castSucc)) (f (j,i.succ)) (eAt f (j,i)) := by
  have hc := h j i.castSucc
  have hs := h j i.succ
  change kind (f (j,i.castSucc)) = i.val % 2 at hc
  change kind (f (j,i.succ)) = (i.val+1) % 2 at hs
  cases a : f (j,i.castSucc) <;> cases b : f (j,i.succ) <;>
    simp only [a, b, kind, Sum.elim_inl, Sum.elim_inr] at hc hs <;>
    simp [eAt, link, label, a, b, ← hc] <;> omega

theorem edge_inj {L : Nat} {f : Pos L → Site L} (hf : Function.Injective f) (hp : parity f) :
    Function.Injective (eAt f) := by
  rintro ⟨j,i⟩ ⟨k,a⟩ eq
  rcases link_ends (own_link hp j i) (eq ▸ own_link hp k a) with h | h
  · have one := Prod.mk.inj (hf h.1)
    have eq : i = a := Fin.ext (congrArg (fun z : Fin (L+1) => z.val) one.2)
    exact Prod.ext one.1 eq
  · have one := congrArg (fun z : Pos L => z.2.val) (hf h.1)
    have two := congrArg (fun z : Pos L => z.2.val) (hf h.2)
    change i.val = a.val+1 at one
    change i.val+1 = a.val at two
    omega

theorem path_card {L : Nat} {f : Pos L → Site L} (hf : Function.Injective f) (hp : parity f) :
    (edges f).card = 2*L := by
  simp [edges, Finset.card_image_of_injective _ (edge_inj hf hp), Fintype.card_prod]

def terminals {L : Nat} (s l t r : V L) (f : Pos L → Site L) : Prop :=
  f (0,0) = .inl s ∧ f (1,0) = .inl l ∧
    ((f (0,Fin.last L) = .inr t ∧ f (1,Fin.last L) = .inr r) ∨
      (f (0,Fin.last L) = .inr r ∧ f (1,Fin.last L) = .inr t))

noncomputable def family {L : Nat} (s l t r : V L) : Finset (Finset (Edge L)) := by
  classical
  exact Finset.univ.filter (fun D : Finset (Edge L) =>
    D.card = 2*L ∧ ∃ f : Pos L ≃ Site L, terminals s l t r f ∧
      ∀ (j : Fin 2) (i : Fin L), ∃ e ∈ D, link (f (j,i.castSucc)) (f (j,i.succ)) e)

theorem route_family {L : Nat} {s l t r : V L} {f : Pos L ≃ Site L}
    (h : terminals s l t r f) (p : parity f) : edges f ∈ family s l t r := by
  classical
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, path_card f.injective p, f, h, fun j i => ?_⟩
  exact ⟨eAt f (j,i), Finset.mem_image.mpr ⟨(j,i), Finset.mem_univ _, rfl⟩, own_link p j i⟩

def good {L : Nat} (s t : V L) (D : Finset (Edge L)) : Prop :=
  ∃ (c p : C) (left right : V L → C), c ≠ p ∧ left s ≠ p ∧ right t ≠ p ∧
    (∀ i, left i ≠ c ∧ right i ≠ c) ∧ ∀ e ∈ D, left e.1 ≠ right e.2

theorem pin_same : ∀ a b c p : C, c ≠ p →
    a ≠ c → b ≠ c → a ≠ p → b ≠ p → a = b := by decide +kernel

theorem alternate : ∀ a b c d : C,
    a ≠ c → b ≠ c → d ≠ c → a ≠ b → (b = d ↔ a ≠ d) := by decide +kernel

theorem reject_path {L : Nat} (odd : L % 2 = 1) {s t : V L} {D : Finset (Edge L)}
    {f : Pos L → Site L} (p : parity f)
    (a : f (0,0) = .inl s) (b : f (0,Fin.last L) = .inr t)
    (sub : ∀ i : Fin L, eAt f (0,i) ∈ D) : ¬ good s t D := by
  rintro ⟨c, pc, le, ri, ne, ls, rt, used, proper⟩
  let col : Site L → C := Sum.elim le ri
  have avoids (z : Site L) : col z ≠ c := by cases z with
    | inl v => exact (used v).1
    | inr v => exact (used v).2
  have d0 : col (f (0,0)) = le s := by rw [a]; rfl
  have dL : col (f (0,Fin.last L)) = ri t := by rw [b]; rfl
  have equal : col (f (0,Fin.last L)) = col (f (0,0)) := by
    rw [d0, dL]
    exact pin_same _ _ _ _ ne (used t).2 (used s).1 rt ls
  have ind (i : Fin (L+1)) : col (f (0,i)) = col (f (0,0)) ↔ i.val % 2 = 0 := by
    induction i using Fin.induction with
    | zero => simp
    | succ i ih =>
      have h := proper _ (sub i)
      have step : col (f (0,i.castSucc)) ≠ col (f (0,i.succ)) := by
        rcases own_link p 0 i with ⟨ha,hb⟩ | ⟨ha,hb⟩
        · rw [ha,hb]; exact h
        · rw [ha,hb]; exact h.symm
      have obs := alternate _ _ _ _ (avoids _) (avoids _) (avoids (f (0,0))) step
      refine obs.trans ((not_congr ih).trans ?_)
      change (¬i.val % 2 = 0) ↔ (i.val+1) % 2 = 0
      omega
  have h := (ind (Fin.last L)).mp equal
  change L % 2 = 0 at h
  omega

def flip : Equiv.Perm (Fin 2) := Equiv.swap 0 1

theorem flip1 : flip 1 = 0 := by decide +kernel

def paint (j : Fin 2) : C := if j = 0 then 0 else 1

theorem paint_spec : ∀ j, paint j ≠ 2 ∧ paint j ≠ paint (flip j) := by decide +kernel

theorem accept_path {L : Nat} {s t : V L} {f : Pos L ≃ Site L} (p : parity f)
    (ls : f (0,0) = .inl s) (rt : f (1,Fin.last L) = .inr t) : good s t (edges f) := by
  let left (i : V L) := paint (f.symm (.inl i)).1
  let right (i : V L) := paint (flip (f.symm (.inr i)).1)
  refine ⟨2,1,left,right,by decide,?_,?_,fun i => ⟨(paint_spec _).1,(paint_spec _).1⟩,?_⟩
  · change paint (f.symm (.inl s)).1 ≠ 1
    rw [← ls]
    simp [paint]
  · change paint (flip (f.symm (.inr t)).1) ≠ 1
    rw [← rt]
    simp [paint, flip1]
  · intro e he
    obtain ⟨⟨j,i⟩, _, rfl⟩ := Finset.mem_image.mp he
    have h := paint_spec j
    rcases own_link p j i with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · dsimp [left,right]
      simpa only [← ha, ← hb, Equiv.symm_apply_apply] using h.2
    · dsimp [left,right]
      simpa only [← ha, ← hb, Equiv.symm_apply_apply] using h.2

end TerminalBase

namespace PathTerminal3131
open TerminalBase
open scoped Classical

variable {L : ℕ}

noncomputable def postedFamily (s l t r : V L) : Finset (Finset (Edge L)) :=
  Finset.univ.filter (fun D => D.card = 2*L ∧ ∃ f : Pos L ≃ Site L,
    f (0,0) = .inl s ∧ f (1,0) = .inl l ∧
    ((f (0,Fin.last L) = .inr t ∧ f (1,Fin.last L) = .inr r) ∨
      (f (0,Fin.last L) = .inr r ∧ f (1,Fin.last L) = .inr t)) ∧
    ∀ (j : Fin 2) (i : Fin L), ∃ e ∈ D,
      (f (j,i.castSucc) = .inl e.1 ∧ f (j,i.succ) = .inr e.2) ∨
      (f (j,i.castSucc) = .inr e.2 ∧ f (j,i.succ) = .inl e.1))

theorem family_eq (s l t r : V L) : postedFamily s l t r = family s l t r := by
  classical
  ext D
  simp [postedFamily,family,terminals,link,and_assoc]

theorem truth_iff {s l t r : V L} (odd : L % 2 = 1) (tr : t ≠ r)
    {f : Pos L ≃ Site L} (p : parity f) (ter : terminals s l t r f) :
    good s t (edges f) ↔ f (0,Fin.last L) = .inr r := by
  rcases ter with ⟨start,_,⟨straight,_⟩|⟨crossed,other⟩⟩
  · have no := reject_path odd p start straight (D := edges f) (fun i =>
      Finset.mem_image.mpr ⟨(0,i),Finset.mem_univ _,rfl⟩)
    rw [straight]
    simp [no,tr]
  · exact ⟨fun _ => crossed,fun _ => accept_path p start other⟩

theorem certify {s l t r : V L} (odd : L % 2 = 1) (tr : t ≠ r)
    {f : Pos L ≃ Site L} (p : parity f) (ter : terminals s l t r f)
    (D : Finset (Edge L)) (he : D = edges f) :
    D ∈ postedFamily s l t r ∧ (good s t D ↔ f (0,Fin.last L) = .inr r) := by
  rw [he,family_eq]
  exact ⟨route_family ter p,truth_iff odd tr p ter⟩

theorem perm_pair {A : Type*} [DecidableEq A] (s₀ l₀ s l : A)
    (old : s₀ ≠ l₀) (new : s ≠ l) : ∃ σ : Equiv.Perm A, σ s₀ = s ∧ σ l₀ = l := by
  let first := Equiv.swap s₀ s
  have one : first s₀ = s := Equiv.swap_apply_left _ _
  have sep : s ≠ first l₀ := one ▸ first.injective.ne old
  refine ⟨first.trans (Equiv.swap (first l₀) l), ?_,Equiv.swap_apply_left _ _⟩
  change Equiv.swap (first l₀) l (first s₀) = s
  rw [one,Equiv.swap_apply_of_ne_of_ne sep new]

def renameSite (a b : Equiv.Perm (V L)) : Equiv.Perm (Site L) := Equiv.sumCongr a b
def renameEdge (a b : Equiv.Perm (V L)) : Equiv.Perm (Edge L) := Equiv.prodCongr a b
def renameGraph (a b : Equiv.Perm (V L)) := (renameEdge a b).finsetCongr
def renameRoute (a b : Equiv.Perm (V L)) (f : Pos L ≃ Site L) := f.trans (renameSite a b)

theorem kind_rename (a b : Equiv.Perm (V L)) (z : Site L) :
    kind (renameSite a b z) = kind z := by cases z <;> rfl

theorem parity_rename (a b : Equiv.Perm (V L)) {f : Pos L ≃ Site L} (h : parity f) :
    parity (renameRoute a b f) := fun j i => (kind_rename a b _).trans (h j i)

theorem link_rename (a b : Equiv.Perm (V L)) {x y : Site L} {e : Edge L} (h : link x y e) :
    link (renameSite a b x) (renameSite a b y) (renameEdge a b e) := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inl ⟨rfl,rfl⟩
  · exact Or.inr ⟨rfl,rfl⟩

theorem eAt_rename (a b : Equiv.Perm (V L)) {f : Pos L ≃ Site L} (p : parity f)
    (z : Gap L) : eAt (renameRoute a b f) z = renameEdge a b (eAt f z) :=
  link_edges (own_link (parity_rename a b p) z.1 z.2) (link_rename a b (own_link p z.1 z.2))

theorem edges_rename (a b : Equiv.Perm (V L)) {f : Pos L ≃ Site L} (p : parity f) :
    edges (renameRoute a b f) = renameGraph a b (edges f) := by
  classical
  ext e
  constructor
  · intro he
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp he
    exact Finset.mem_map.mpr ⟨eAt f z,Finset.mem_image.mpr ⟨z,Finset.mem_univ _,rfl⟩,
      (eAt_rename a b p z).symm⟩
  · intro he
    obtain ⟨d,hd,rfl⟩ := Finset.mem_map.mp he
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hd
    exact Finset.mem_image.mpr ⟨z,Finset.mem_univ _,eAt_rename a b p z⟩

theorem terminals_rename (a b : Equiv.Perm (V L)) {s l t r : V L} {f : Pos L ≃ Site L}
    (ter : terminals s l t r f) : terminals (a s) (a l) (b t) (b r) (renameRoute a b f) := by
  rcases ter with ⟨hs,hl,h⟩
  refine ⟨congrArg (renameSite a b) hs,congrArg (renameSite a b) hl,?_⟩
  rcases h with ⟨ht,hr⟩|⟨hr,ht⟩
  · exact Or.inl ⟨congrArg (renameSite a b) ht,congrArg (renameSite a b) hr⟩
  · exact Or.inr ⟨congrArg (renameSite a b) hr,congrArg (renameSite a b) ht⟩

theorem certify_renamed {s₀ l₀ t₀ r₀ s l t r : V L} (a b : Equiv.Perm (V L))
    (hs : a s₀ = s) (hl : a l₀ = l) (ht : b t₀ = t) (hr : b r₀ = r)
    (odd : L % 2 = 1) (tr : t ≠ r) {f : Pos L ≃ Site L}
    (p : parity f) (ter : terminals s₀ l₀ t₀ r₀ f) (D : Finset (Edge L)) (he : D = edges f) :
    renameGraph a b D ∈ postedFamily s l t r ∧
      (good s t (renameGraph a b D) ↔ f (0,Fin.last L) = .inr r₀) := by
  subst s; subst l; subst t; subst r
  have h := certify odd tr (parity_rename a b p) (terminals_rename a b ter)
    (renameGraph a b D) (he ▸ (edges_rename a b p).symm)
  refine ⟨h.1,h.2.trans ?_⟩
  change renameSite a b (f (0,Fin.last L)) = renameSite a b (.inr r₀) ↔ _
  exact (renameSite a b).injective.eq_iff

theorem mask_rename {A B I : Type*} (α : A ≃ B) (bank : A → I) [DecidableEq I]
    (name : I) (D : Finset A) :
    (α.finsetCongr D).filter (fun e => bank (α.symm e) = name) =
      α.finsetCongr (D.filter (fun e => bank e = name)) := by
  classical
  simp [Equiv.finsetCongr_apply,Finset.filter_map]

theorem masks_family_rename {A B I : Type*} [DecidableEq A] [DecidableEq B] [DecidableEq I]
    (α : A ≃ B) (bank : A → I) (name : I) (H : Finset (Finset A)) :
    (α.finsetCongr.finsetCongr H).image (fun D =>
      D.filter (fun e => bank (α.symm e) = name)) =
    α.finsetCongr.finsetCongr (H.image (fun D => D.filter (fun e => bank e = name))) := by
  classical
  ext D
  constructor
  · intro he
    obtain ⟨Z,hZ,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨Y,hY,rfl⟩ := Finset.mem_map.mp hZ
    exact Finset.mem_map.mpr ⟨_,Finset.mem_image.mpr ⟨Y,hY,rfl⟩,(mask_rename α bank name Y).symm⟩
  · intro he
    obtain ⟨Z,hZ,rfl⟩ := Finset.mem_map.mp he
    obtain ⟨Y,hY,rfl⟩ := Finset.mem_image.mp hZ
    exact Finset.mem_image.mpr ⟨α.finsetCongr Y,Finset.mem_map.mpr ⟨Y,hY,rfl⟩,mask_rename α bank name Y⟩

theorem card_rename {A B : Type*} (α : A ≃ B) (H : Finset A) :
    (α.finsetCongr H).card = H.card := Finset.card_map ..

theorem union_rename {A B : Type*} [DecidableEq A] [DecidableEq B]
    (α : A ≃ B) (K P : Finset A) :
    α.finsetCongr (K ∪ P) = α.finsetCongr K ∪ α.finsetCongr P := Finset.map_union ..

theorem fiber_card_rename {A B I : Type*} [Fintype A] [Fintype B] [DecidableEq I]
    (α : A ≃ B) (bank : A → I) (name : I) :
    (Finset.univ.filter (fun e => bank (α.symm e) = name)).card =
      (Finset.univ.filter (fun e => bank e = name)).card := by
  have mapfull : α.finsetCongr Finset.univ = Finset.univ := Finset.map_univ_equiv _
  rw [←mapfull,mask_rename,Equiv.finsetCongr_apply,Finset.card_map]

end PathTerminal3131

namespace PathChainTerminal3131
open TerminalBase
open scoped Classical

variable {g p L : ℕ}
abbrev Old (g p : ℕ) := Fin (PathChain3131.N g p)

noncomputable def reindex (dim : PathChain3131.N g p = L+1) (a b : Old g p ≃ V L)
    (x y : ℕ → Bool) : Pos L ≃ Site L :=
  (Equiv.prodCongr (Equiv.refl (Fin 2)) (finCongr dim.symm)).trans
    ((PathChain3131.pathEquiv g p x y).trans (a.sumCongr b))

theorem reindex_app (dim : PathChain3131.N g p = L+1) (a b : Old g p ≃ V L)
    (x y : ℕ → Bool) (j : Fin 2) (i : V L) :
    reindex dim a b x y (j,i) = (a.sumCongr b) (PathChain3131.path x y j (i.cast dim.symm)) := rfl

private theorem kind_of_shore (a b : Old g p ≃ V L) (v : PathChain3131.Site g p)
    (k : ℕ) (h : PathChain3131.shore v = decide (k % 2 = 0)) :
    kind ((a.sumCongr b) v) = k % 2 := by
  cases v with
  | inl v =>
    change true = decide (k % 2=0) at h
    exact (of_decide_eq_true h.symm).symm
  | inr v =>
    change false = decide (k % 2=0) at h
    have off : k % 2 ≠ 0 := of_decide_eq_false h.symm
    change 1 = k % 2
    omega

theorem reindex_parity (dim : PathChain3131.N g p = L+1) (a b : Old g p ≃ V L)
    (x y : ℕ → Bool) : parity (reindex dim a b x y) :=
  fun j i => kind_of_shore a b _ _ (PathChain3131.path_shore x y j (i.cast dim.symm))

private theorem link_of_shores (a b : Old g p ≃ V L) (v w : PathChain3131.Site g p)
    (h : PathChain3131.shore v ≠ PathChain3131.shore w) :
    link ((a.sumCongr b) v) ((a.sumCongr b) w)
      ((a.prodCongr b) (PathChain3131.link v w)) := by
  cases v <;> cases w <;> simp_all [PathChain3131.shore,PathChain3131.link,
    PathChain3131.label,link]

theorem reindex_edges (dim : PathChain3131.N g p = L+1) (hp : 0<p)
    (a b : Old g p ≃ V L) (x y : ℕ → Bool) :
    (a.prodCongr b).finsetCongr (PathChain3131.graph g hp x y) = edges (reindex dim a b x y) := by
  classical
  let f := reindex dim a b x y
  have par := reindex_parity dim a b x y
  apply Eq.symm
  apply Finset.eq_of_subset_of_card_le
  · intro e he
    obtain ⟨⟨j,i⟩,_,rfl⟩ := Finset.mem_image.mp he
    let v := PathChain3131.path x y j (i.castSucc.cast dim.symm)
    let w := PathChain3131.path x y j (i.succ.cast dim.symm)
    have sep : PathChain3131.shore v ≠ PathChain3131.shore w := by
      rw [PathChain3131.path_shore,PathChain3131.path_shore]
      change decide (i.val % 2=0) ≠ decide ((i.val+1) % 2=0)
      by_cases zero : i.val % 2=0
      · have ne : (i.val+1) % 2 ≠ 0 := by omega
        simp [zero,ne]
      · have z : (i.val+1) % 2=0 := by omega
        simp [zero,z]
    have eq := link_edges (own_link par j i) (link_of_shores a b v w sep)
    exact Finset.mem_map.mpr ⟨PathChain3131.link v w,PathChain3131.route_mem g hp x y j _ _ rfl,eq.symm⟩
  · rw [PathTerminal3131.card_rename,path_card (reindex dim a b x y).injective par]
    have upper := PathChain3131.graph_card_le g hp x y
    rw [dim] at upper
    simpa using upper

private theorem assign_two {A B : Type*} [DecidableEq B] (cast : A ≃ B)
    (u v : A) (s l : B) (uv : u ≠ v) (sl : s ≠ l) : ∃ a : A ≃ B, a u = s ∧ a v = l := by
  obtain ⟨b,h₀,h₁⟩ := PathTerminal3131.perm_pair (cast u) (cast v) s l (cast.injective.ne uv) sl
  exact ⟨cast.trans b,h₀,h₁⟩

theorem transport (g p L : ℕ) (dim : PathChain3131.N g p = L+1) (hg : 0<g) (hp : 0<p)
    (odd : L % 2=1) (s l t r : V L) (sl : s≠l) (tr : t≠r) :
    ∃ α : PathChain3131.Edge g p ≃ Edge L, ∀ x y : ℕ → Bool,
      α.finsetCongr (PathChain3131.graph g hp x y) ∈ PathTerminal3131.postedFamily s l t r ∧
      (good s t (α.finsetCongr (PathChain3131.graph g hp x y)) ↔ PathChain3131.lane x y g 0 = 1) := by
  let entry (j : Fin 2) := PathChain3131.input p hg j
  let finish (j : Fin 2) := PathChain3131.output g hp j
  have en : entry 0 ≠ entry 1 := by
    intro h
    have bad := congrArg Fin.val h
    change 0=1 at bad
    omega
  have fn : finish 0 ≠ finish 1 := by
    intro h
    have bad := congrArg Fin.val h
    change PathChain3131.N g p-2+0 = PathChain3131.N g p-2+1 at bad
    omega
  obtain ⟨a,hs,hl⟩ := assign_two (finCongr dim) (entry 0) (entry 1) s l en sl
  obtain ⟨b,ht,hr⟩ := assign_two (finCongr dim) (finish 0) (finish 1) t r fn tr
  refine ⟨a.prodCongr b,?_⟩
  intro x y
  let f := reindex dim a b x y
  have start (j : Fin 2) : f (j,0) = .inl (a (entry j)) :=
    congrArg (a.sumCongr b) (PathChain3131.path_start x y hg j)
  have last (j : Fin 2) : f (j,Fin.last L) = .inr (b (finish (PathChain3131.lane x y g j))) := by
    rw [reindex_app]
    have eq : (Fin.last L).cast dim.symm =
        (⟨PathChain3131.N g p-1,by unfold PathChain3131.N; omega⟩ : Old g p) := Fin.ext (by
      change L = PathChain3131.N g p-1; omega)
    rw [eq,PathChain3131.path_finish]
    rfl
  let lane := PathChain3131.lane x y g
  have sep : lane 0 ≠ lane 1 := (PathChain3131.lane_inj x y g).ne (by decide)
  have pair : (lane 0=0 ∧ lane 1=1) ∨ (lane 0=1 ∧ lane 1=0) := by
    have h₀ := (lane 0).isLt; have h₁ := (lane 1).isLt
    have diff : (lane 0).val ≠ (lane 1).val := fun h => sep (Fin.ext h)
    by_cases zero : (lane 0).val = 0
    · exact Or.inl ⟨Fin.ext zero,Fin.ext (by change (lane 1).val=1; omega)⟩
    · exact Or.inr ⟨Fin.ext (by change (lane 0).val=1; omega),Fin.ext (by change (lane 1).val=0; omega)⟩
  have x₀ := last 0
  have x₁ := last 1
  change f (0,Fin.last L) = .inr (b (finish (lane 0))) at x₀
  change f (1,Fin.last L) = .inr (b (finish (lane 1))) at x₁
  have ter : terminals s l t r f := by
    refine ⟨(start 0).trans (congrArg Sum.inl hs),(start 1).trans (congrArg Sum.inl hl),?_⟩
    rcases pair with ⟨h₀,h₁⟩|⟨h₀,h₁⟩
    · exact Or.inl ⟨by simpa only [h₀,ht] using x₀,by simpa only [h₁,hr] using x₁⟩
    · exact Or.inr ⟨by simpa only [h₀,hr] using x₀,by simpa only [h₁,ht] using x₁⟩
  have cert := PathTerminal3131.certify odd tr (reindex_parity dim a b x y) ter _
    (reindex_edges dim hp a b x y)
  refine ⟨cert.1,cert.2.trans ?_⟩
  change f (0,Fin.last L) = .inr r ↔ lane 0=1
  rcases pair with ⟨h₀,_⟩|⟨h₀,_⟩
  · rw [x₀,h₀,ht]; simp [tr]
  · rw [x₀,h₀,hr]; simp

theorem dimensions (m q : ℕ) (qpos : 0 < q) (large : 48*q+8 ≤ (2*m+1)+1) :
    let n := (2*m+1)+1
    let g := 2*q
    let p := (n-40*q)/2
    PathChain3131.N g p = n ∧ 0 < g ∧ 0 < p := by
  dsimp [PathChain3131.N]
  omega

theorem transport_family {I : Type*} [Fintype I] (g p L : ℕ)
    (dim : PathChain3131.N g p = L+1) (hg : 0<g) (hp : 0<p) (odd : L % 2=1)
    (s l t r : V L) (sl : s≠l) (tr : t≠r) (x y : I → ℕ → Bool) :
    ∃ α : PathChain3131.Edge g p ≃ Edge L,
      let D := fun z => PathChain3131.graph g hp (x z) (y z)
      let E' := fun z => α.finsetCongr (D z)
      let H := Finset.univ.image E'
      H ⊆ PathTerminal3131.postedFamily s l t r ∧
      (∀ z, good s t (E' z) ↔ PathChain3131.lane (x z) (y z) g 0 = 1) ∧
      H = α.finsetCongr.finsetCongr (Finset.univ.image D) := by
  classical
  obtain ⟨α,h⟩ := transport g p L dim hg hp odd s l t r sl tr
  refine ⟨α, ?_, fun z => (h (x z) (y z)).2, ?_⟩
  · intro D hD
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hD
    exact (h (x z) (y z)).1
  · ext D
    constructor
    · intro hD
      obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hD
      exact Finset.mem_map.mpr ⟨_,Finset.mem_image.mpr ⟨z,Finset.mem_univ _,rfl⟩,rfl⟩
    · intro hD
      obtain ⟨Z,hZ,rfl⟩ := Finset.mem_map.mp hD
      obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hZ
      exact Finset.mem_image.mpr ⟨z,Finset.mem_univ _,rfl⟩

end PathChainTerminal3131

namespace PathFinal3131

open TerminalBase PathNamedShapes3131 PathGadgetIndex3131
open scoped Classical
noncomputable section

set_option maxHeartbeats 2000000 in
theorem prove {L : ℕ} (odd : L % 2 = 1) (s l t r : V L) (sl : s ≠ l) (tr : t ≠ r)
    (q : ℕ) (qs : 64 ≤ q) (large : 48*q+8 ≤ L+1) :
    PathWitness3131.Goal (PathTerminal3131.postedFamily s l t r) (good s t) q (L+1) := by
  classical
  let pad := (L+1-40*q)/2
  have hp : 0 < pad := by dsimp [pad]; omega
  have dim : PathChain3131.N (2*q) pad = L+1 := by dsimp [PathChain3131.N,pad]; omega
  obtain ⟨π, expands⟩ := PathCutExpander.balanced_expander q qs
  obtain ⟨α, route⟩ := PathChainTerminal3131.transport (2*q) pad L dim (by omega) hp odd s l t r sl tr
  have size : Fintype.card (Edge L) = (L+1)*(L+1) := by simp [Edge,V,Fintype.card_prod]
  refine PathWitness3131.from_shapes _ _ π expands (namedCommon α hp) (namedShape α π)
    (named_apart α π) (named_base α π hp) (named_ne α π) qs size (named_budget α π) large ?_ ?_
  · intro x
    rw [named_graph]
    exact (route (digit π x false) (digit π x true)).1
  · intro x
    rw [named_graph, propext (route (digit π x false) (digit π x true)).2]
    have h := target_sign π x
    by_cases hbit : PathChain3131.lane (digit π x false) (digit π x true) (2*q) 0 = 1 <;>
      simpa only [hbit, decide_true, decide_false] using h

end
end PathFinal3131

end PEqualNP.Outside.L_lib_3131_aux

open PEqualNP.Outside.L_lib_3131_aux in
set_option maxHeartbeats 4500000 in
theorem PEqualNP.Outside.L_lib_3131 : letI : ∀ Z : Prop, Decidable Z := Classical.propDecidable
∀ m : ℕ,
  let len := 2*m+1
  let n := len+1
  let V := Fin n
  let E := V × V
  ∀ s l t r : V, s ≠ l → t ≠ r →
  let F := Finset.univ.filter (fun D : Finset E =>
    D.card = 2*len ∧ ∃ f : (Fin 2 × Fin (len+1)) ≃ (V ⊕ V),
      f (0,0) = Sum.inl s ∧ f (1,0) = Sum.inl l ∧
      ((f (0,Fin.last len) = Sum.inr t ∧ f (1,Fin.last len) = Sum.inr r) ∨
       (f (0,Fin.last len) = Sum.inr r ∧ f (1,Fin.last len) = Sum.inr t)) ∧
      ∀ (j : Fin 2) (i : Fin len), ∃ e ∈ D,
        (f (j,i.castSucc) = Sum.inl e.1 ∧ f (j,i.succ) = Sum.inr e.2) ∨
        (f (j,i.castSucc) = Sum.inr e.2 ∧ f (j,i.succ) = Sum.inl e.1))
  let good := fun D : Finset E =>
    ∃ (c p : Fin 3) (left right : V → Fin 3), c ≠ p ∧ left s ≠ p ∧ right t ≠ p ∧
      (∀ i, left i ≠ c ∧ right i ≠ c) ∧ ∀ e ∈ D, left e.1 ≠ right e.2
  ∀ q : ℕ, 64 ≤ q → 48*q+8 ≤ n →
    let B := Fin q
    ∃ (bank : E → B) (H : Finset (Finset E)),
      (∀ name, n*n ≤ 2*q*(Finset.univ.filter (fun z : E => bank z = name)).card) ∧
      H ⊆ F ∧ H.card = 16^q ∧
      let localMask := fun (name : B) (D : Finset E) => D.filter (fun z => bank z = name)
      (∀ name, (H.image (localMask name)).card = 16) ∧
      (∃ (orderA orderB : Equiv.Perm B) (state : ℕ → Finset E → Fin 8)
        (stepA stepB : B → Fin 8 → Finset E → Fin 8) (read : Fin 8 → Bool),
        (∀ D ∈ H, state 0 D = 0) ∧
        (∀ i : B, ∀ D ∈ H,
          state (i.val+1) D = stepA i (state i.val D) (localMask (orderA i) D) ∧
          state (q+i.val+1) D = stepB i (state (q+i.val) D) (localMask (orderB i) D)) ∧
        ∀ D ∈ H, read (state (2*q) D) = true ↔ good D) ∧
      ∀ nNodes seeds : ℕ, 0 < seeds →
        let Q := Fin nNodes
        let T := Q ⊕ Bool
        let U := Fin seeds
        ∀ (root : U → Q) (addr : U → Q → B) (jump : U → Q → Finset E → T)
          (walk : U → Finset E → ℕ → T) (ans : U → Finset E → Bool),
          (∀ u i z j, jump u i z = Sum.inl j → i.val < j.val) →
          (∀ u, ∀ D ∈ H, walk u D 0 = Sum.inl (root u) ∧
            walk u D nNodes = Sum.inr (ans u D)) →
          (∀ u, ∀ D ∈ H, ∀ v, walk u D (v+1) = (walk u D v).elim
            (fun j => jump u j (localMask (addr u j) D)) Sum.inr) →
          (∀ u, ∀ D ∈ H, ∀ i j x y, i < j → j < nNodes →
            walk u D i = Sum.inl x → walk u D j = Sum.inl y → addr u x ≠ addr u y) →
          let past := fun (u : U) (st : T) => st.elim (fun y =>
            Finset.univ.filter (fun name : B => ∃ D ∈ H, ∃ (i j : ℕ) (x : Q),
              i < j ∧ j < nNodes ∧ walk u D i = Sum.inl x ∧ addr u x = name ∧
                walk u D j = Sum.inl y)) (fun _ => Finset.univ)
          let hits := ∑ u : U, (H.filter (fun D => ans u D = true ↔ good D)).card
          let p : ℝ := (hits : ℝ)/((seeds*H.card : ℕ) : ℝ)
          let M : ℝ := (2:ℝ)^(q/32+1)
          (2*p-1)^2*M ≤ 16*nNodes ∧
          ∀ K : ℕ, ∀ hot : U → Finset (Q × T), (∀ u, (hot u).card ≤ K) →
            let seen := ∑ u : U, (H.filter (fun D => ∃ e ∈ hot u,
              (past u (Sum.inl e.1)).card < q/2 ∧ q/2 ≤ (past u e.2).card ∧
              ∃ i < nNodes, walk u D i = Sum.inl e.1 ∧ walk u D (i+1) = e.2)).card
            let f : ℝ := (seen : ℝ)/((seeds*H.card : ℕ) : ℝ)
            |2*p-1| ≤ 1-f + Real.sqrt ((K:ℝ)*f/M) := by
  intro m len n VV E s l t r sl tr F good q hq hn
  have odd : len % 2 = 1 := by dsimp [len]; omega
  classical
  have family_eq : F = PathTerminal3131.postedFamily s l t r := by
    ext D
    simp only [F, PathTerminal3131.postedFamily, Finset.mem_filter, Finset.mem_univ, true_and]
    apply Iff.of_eq
    congr! (config := .unfoldSameFun) <;> first | exact Subsingleton.elim _ _ | funext <;> exact Subsingleton.elim _ _
  rw [family_eq]
  have result := PathFinal3131.prove odd s l t r sl tr q hq hn
  dsimp only [PathWitness3131.Goal] at result
  dsimp only [good]
  convert! result using 1
  congr! (config := .unfoldSameFun) <;> exact Subsingleton.elim _ _

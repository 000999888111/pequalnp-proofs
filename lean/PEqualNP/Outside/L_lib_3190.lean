import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3190_aux

open Classical

abbrev V (n : ℕ) : Type := Fin n

def isReply {n h : ℕ} (J : SimpleGraph (V n ⊕ Fin h)) (x : V n → Bool) : Prop :=
  ∃ f : (V n ⊕ Fin h) → Bool, (∀ v, f (Sum.inl v) = x v) ∧
    ∀ u v, J.Adj u v → f u ≠ f v

def isCompares {n h : ℕ} (J : SimpleGraph (V n ⊕ Fin h)) (u v : V n) : Prop :=
  ∃ b : Bool, ∀ x : V n → Bool, isReply J x ↔ ((x u = x v) ↔ b = true)

def isRobust {n h m : ℕ} (bank : Fin m → SimpleGraph (V n ⊕ Fin h)) : Prop :=
  ∀ x y : V n → Bool, (∃ u v, ¬ ((x u = x v) ↔ (y u = y v))) →
    2 ≤ (Finset.univ.filter (fun i =>
      decide (isReply (bank i) x) ≠ decide (isReply (bank i) y))).card

lemma isCompares_symm {n h : ℕ} {J : SimpleGraph (V n ⊕ Fin h)} {u v : V n}
    (hc : isCompares J u v) : isCompares J v u := by
  rcases hc with ⟨b, hb⟩
  exact ⟨b, fun x => (hb x).trans ⟨fun h => ⟨fun e => (h.1 e.symm), fun eb => (h.2 eb).symm⟩,
    fun h => ⟨fun e => (h.1 e.symm), fun eb => (h.2 eb).symm⟩⟩⟩

lemma rtg_symm {α : Type*} {r : α → α → Prop} (hs : ∀ a b, r a b → r b a)
    {x y : α} (h : Relation.ReflTransGen r x y) : Relation.ReflTransGen r y x := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact (Relation.ReflTransGen.head (hs _ _ hbc) .refl).trans ih

def connV {n h : ℕ} (J : SimpleGraph (V n ⊕ Fin h)) (u v : V n) : Prop :=
  Relation.ReflTransGen J.Adj (Sum.inl u) (Sum.inl v)

lemma connV_refl {n h : ℕ} (J : SimpleGraph (V n ⊕ Fin h)) (u : V n) : connV J u u :=
  .refl

lemma connV_symm {n h : ℕ} (J : SimpleGraph (V n ⊕ Fin h)) {u v : V n}
    (huv : connV J u v) : connV J v u :=
  rtg_symm (fun _ _ hadj => J.symm.symm _ _ hadj) huv

lemma connV_trans {n h : ℕ} (J : SimpleGraph (V n ⊕ Fin h)) {u v w : V n}
    (h1 : connV J u v) (h2 : connV J v w) : connV J u w :=
  h1.trans h2

lemma bool_xor_eq_of_ne_ne {a₁ a₂ b₁ b₂ : Bool} (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂) :
    Bool.xor a₁ b₁ = Bool.xor a₂ b₂ := by
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> simp_all

lemma bool_xor_cancel_left (a b : Bool) : Bool.xor a (Bool.xor a b) = b := by
  cases a <;> cases b <;> rfl

lemma bool_xor_ne_of_ne_eq {a₁ a₂ b₁ b₂ : Bool} (ha : a₁ ≠ a₂) (hb : b₁ = b₂) :
    Bool.xor a₁ b₁ ≠ Bool.xor a₂ b₂ := by
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> simp_all

lemma bool_xor_eq_iff (a b c d : Bool) :
    (Bool.xor a c = Bool.xor b d) ↔ ((c = d) ↔ (a = b)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

lemma isReply_iff_of_base {n h : ℕ} {J : SimpleGraph (V n ⊕ Fin h)} {x₀ : V n → Bool}
    (hx₀ : isReply J x₀) (x : V n → Bool) :
    isReply J x ↔ ∀ u v : V n, connV J u v → Bool.xor (x₀ u) (x u) = Bool.xor (x₀ v) (x v) := by
  rcases hx₀ with ⟨f₀, hf₀_in, hf₀_adj⟩
  constructor
  · rintro ⟨f, hf_in, hf_adj⟩ u v huv
    have hconst : ∀ a b : V n ⊕ Fin h, Relation.ReflTransGen J.Adj a b →
        Bool.xor (f₀ a) (f a) = Bool.xor (f₀ b) (f b) := by
      intro a b hab
      induction hab with
      | refl => rfl
      | tail _ hbc ih => exact ih.trans (bool_xor_eq_of_ne_ne (hf₀_adj _ _ hbc) (hf_adj _ _ hbc))
    have h1 := hconst (Sum.inl u) (Sum.inl v) huv
    rw [hf₀_in u, hf_in u, hf₀_in v, hf_in v] at h1
    exact h1
  · intro hcon
    let d : V n → Bool := fun v => Bool.xor (x₀ v) (x v)
    let g : (V n ⊕ Fin h) → Bool := fun w =>
      if hw : ∃ v : V n, Relation.ReflTransGen J.Adj w (Sum.inl v) then
        d (Classical.choose hw)
      else false
    have hg_inl : ∀ v : V n, g (Sum.inl v) = d v := by
      intro v
      have hw : ∃ v' : V n, Relation.ReflTransGen J.Adj (Sum.inl v) (Sum.inl v') := ⟨v, .refl⟩
      dsimp only [g]
      simp only [hw, ↓reduceDIte]
      exact (hcon v (Classical.choose hw) (Classical.choose_spec hw)).symm
    have hg_adj : ∀ a b : V n ⊕ Fin h, J.Adj a b → g a = g b := by
      intro a b hab
      by_cases ha : ∃ v : V n, Relation.ReflTransGen J.Adj a (Sum.inl v)
      · have hb : ∃ v : V n, Relation.ReflTransGen J.Adj b (Sum.inl v) := by
          rcases ha with ⟨v, hv⟩
          exact ⟨v, Relation.ReflTransGen.head (J.symm.symm _ _ hab) hv⟩
        dsimp only [g]
        simp only [ha, hb, ↓reduceDIte]
        have h1 := rtg_symm (fun _ _ h' => J.symm.symm _ _ h') (Classical.choose_spec ha)
        have h2 := Relation.ReflTransGen.head hab (Classical.choose_spec hb)
        exact hcon _ _ (h1.trans h2)
      · have hb : ¬ ∃ v : V n, Relation.ReflTransGen J.Adj b (Sum.inl v) := by
          rintro ⟨v, hv⟩
          exact ha ⟨v, Relation.ReflTransGen.head hab hv⟩
        dsimp only [g]
        simp only [ha, hb, ↓reduceDIte]
    refine ⟨fun w => Bool.xor (f₀ w) (g w), ?_, ?_⟩
    · intro v
      dsimp only
      rw [hf₀_in v, hg_inl v]
      exact bool_xor_cancel_left (x₀ v) (x v)
    · intro a b hab
      exact bool_xor_ne_of_ne_eq (hf₀_adj a b hab) (hg_adj a b hab)

-- Half-space of inputs with x 0 = false

def toHalf {n : ℕ} (hn : 3 ≤ n) (g : Fin (n - 1) → Bool) : V n → Bool :=
  fun v => if hv : v.val = 0 then false else g ⟨v.val - 1, by have := v.isLt; omega⟩

def fromHalf {n : ℕ} (hn : 3 ≤ n) (x : V n → Bool) : Fin (n - 1) → Bool :=
  fun k => x ⟨k.val + 1, by have := k.isLt; omega⟩

lemma toHalf_zero {n : ℕ} (hn : 3 ≤ n) (g : Fin (n - 1) → Bool) :
    toHalf hn g ⟨0, by omega⟩ = false := by
  simp [toHalf]

lemma fromHalf_toHalf {n : ℕ} (hn : 3 ≤ n) (g : Fin (n - 1) → Bool) :
    fromHalf hn (toHalf hn g) = g := by
  funext k
  unfold fromHalf toHalf
  have hne : k.val + 1 ≠ 0 := by omega
  simp only [hne, ↓reduceDIte]
  congr 1

lemma toHalf_fromHalf {n : ℕ} (hn : 3 ≤ n) {x : V n → Bool}
    (hx : x ⟨0, by omega⟩ = false) : toHalf hn (fromHalf hn x) = x := by
  funext v
  unfold toHalf fromHalf
  by_cases hv : v.val = 0
  · simp only [hv, ↓reduceDIte]
    have hveq : v = ⟨0, by omega⟩ := Fin.ext hv
    rw [hveq, hx]
  · simp only [hv, ↓reduceDIte]
    congr 1
    ext
    dsimp only
    omega

lemma toHalf_injective {n : ℕ} (hn : 3 ≤ n) : Function.Injective (toHalf hn) := by
  intro g₁ g₂ h
  have := congrArg (fromHalf hn) h
  rwa [fromHalf_toHalf, fromHalf_toHalf] at this

-- Equivalence class representatives of connV

noncomputable def Reps {n h : ℕ} (J : SimpleGraph (V n ⊕ Fin h)) : Finset (V n) :=
  Finset.univ.filter (fun r => ∀ u : V n, connV J r u → r ≤ u)

noncomputable def rep {n h : ℕ} (J : SimpleGraph (V n ⊕ Fin h)) (v : V n) : V n :=
  (Finset.univ.filter (connV J v)).min'
    ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ _, connV_refl J v⟩⟩

lemma connV_rep {n h : ℕ} (J : SimpleGraph (V n ⊕ Fin h)) (v : V n) :
    connV J v (rep J v) :=
  (Finset.mem_filter.1 (Finset.min'_mem _ _)).2

lemma rep_le {n h : ℕ} (J : SimpleGraph (V n ⊕ Fin h)) (v : V n) :
    rep J v ≤ v :=
  Finset.min'_le _ v (Finset.mem_filter.2 ⟨Finset.mem_univ _, connV_refl J v⟩)

lemma rep_mem_Reps {n h : ℕ} (J : SimpleGraph (V n ⊕ Fin h)) (v : V n) :
    rep J v ∈ Reps J := by
  rw [Reps, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, fun u hu => ?_⟩
  exact Finset.min'_le _ u (Finset.mem_filter.2 ⟨Finset.mem_univ _, connV_trans J (connV_rep J v) hu⟩)

lemma mem_Reps_iff {n h : ℕ} (J : SimpleGraph (V n ⊕ Fin h)) (v : V n) :
    v ∈ Reps J ↔ rep J v = v := by
  constructor
  · intro hv
    have hle1 : v ≤ rep J v := (Finset.mem_filter.1 hv).2 (rep J v) (connV_rep J v)
    exact le_antisymm (rep_le J v) hle1
  · intro heq
    rw [← heq]
    exact rep_mem_Reps J v

lemma connV_iff_rep_eq {n h : ℕ} (J : SimpleGraph (V n ⊕ Fin h)) (u v : V n) :
    connV J u v ↔ rep J u = rep J v := by
  constructor
  · intro huv
    have hset : Finset.univ.filter (connV J u) = Finset.univ.filter (connV J v) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => connV_trans J (connV_symm J huv) h, fun h => connV_trans J huv h⟩
    unfold rep
    congr 1
  · intro heq
    exact connV_trans J (connV_rep J u) (heq ▸ connV_symm J (connV_rep J v))

lemma zero_mem_Reps {n h : ℕ} (hn : 3 ≤ n) (J : SimpleGraph (V n ⊕ Fin h)) :
    (⟨0, by omega⟩ : V n) ∈ Reps J := by
  rw [Reps, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, fun u _ => ?_⟩
  exact Nat.zero_le u.val

lemma card_half_reply_eq {n h : ℕ} (hn : 3 ≤ n) (J : SimpleGraph (V n ⊕ Fin h))
    {x₀ : V n → Bool} (hx₀ : isReply J x₀) :
    (Finset.univ.filter (fun g : Fin (n - 1) → Bool => isReply J (toHalf hn g))).card =
      2 ^ ((Reps J).erase ⟨0, by omega⟩).card := by
  let z₀ : V n := ⟨0, by omega⟩
  let R' : Finset (V n) := (Reps J).erase z₀
  let S : Finset (Fin (n - 1) → Bool) :=
    Finset.univ.filter (fun g => isReply J (toHalf hn g))
  let toPhi : {g : Fin (n - 1) → Bool // g ∈ S} → (R' → Bool) :=
    fun g r => toHalf hn g.val r.val
  let buildX : (R' → Bool) → (V n → Bool) := fun φ v =>
    Bool.xor (x₀ v) (Bool.xor (x₀ (rep J v))
      (if hr : rep J v ∈ R' then φ ⟨rep J v, hr⟩ else false))
  have hbuild_zero : ∀ φ, buildX φ z₀ = false := by
    intro φ
    have hrz : rep J z₀ = z₀ := (mem_Reps_iff J z₀).1 (zero_mem_Reps hn J)
    have hnz : z₀ ∉ R' := fun h => (Finset.mem_erase.1 h).1 rfl
    dsimp only [buildX]
    rw [hrz]
    simp only [hnz, ↓reduceDIte]
    cases x₀ z₀ <;> rfl
  have hbuild_reply : ∀ φ, isReply J (buildX φ) := by
    intro φ
    rw [isReply_iff_of_base hx₀]
    intro u v huv
    have hrep : rep J u = rep J v := (connV_iff_rep_eq J u v).1 huv
    dsimp only [buildX]
    rw [bool_xor_cancel_left, bool_xor_cancel_left]
    exact congrArg (fun w : V n => Bool.xor (x₀ w) (if hr : w ∈ R' then φ ⟨w, hr⟩ else false)) hrep
  let fromPhi : (R' → Bool) → {g : Fin (n - 1) → Bool // g ∈ S} := fun φ =>
    ⟨fromHalf hn (buildX φ), by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [toHalf_fromHalf hn (hbuild_zero φ)]
      exact hbuild_reply φ⟩
  have hleft : Function.LeftInverse fromPhi toPhi := by
    intro ⟨g, hg⟩
    apply Subtype.ext
    dsimp only [fromPhi, toPhi]
    have hreply : isReply J (toHalf hn g) := (Finset.mem_filter.1 hg).2
    have hcon := (isReply_iff_of_base hx₀ (toHalf hn g)).1 hreply
    suffices hxeq : buildX (fun r => toHalf hn g r.val) = toHalf hn g by
      rw [hxeq, fromHalf_toHalf]
    funext v
    have hv := hcon v (rep J v) (connV_rep J v)
    dsimp only [buildX]
    by_cases hr : rep J v ∈ R'
    · simp only [hr, ↓reduceDIte]
      have h1 : Bool.xor (x₀ (rep J v)) (toHalf hn g (rep J v)) =
          Bool.xor (x₀ v) (toHalf hn g v) := hv.symm
      rw [h1, bool_xor_cancel_left]
    · simp only [hr, ↓reduceDIte]
      have hmem : rep J v ∈ Reps J := rep_mem_Reps J v
      have heqz : rep J v = z₀ := by
        by_contra hne
        exact hr (Finset.mem_erase.2 ⟨hne, hmem⟩)
      rw [heqz, toHalf_zero hn g] at hv
      have h1 : Bool.xor (x₀ z₀) false = Bool.xor (x₀ v) (toHalf hn g v) := hv.symm
      rw [heqz, h1, bool_xor_cancel_left]
  have hright : Function.RightInverse fromPhi toPhi := by
    intro φ
    funext ⟨r, hr⟩
    dsimp only [toPhi, fromPhi]
    rw [toHalf_fromHalf hn (hbuild_zero φ)]
    dsimp only [buildX]
    have hrr : rep J r = r := (mem_Reps_iff J r).1 (Finset.mem_of_mem_erase hr)
    have hfn := congrArg (fun w : V n => if hw : w ∈ R' then φ ⟨w, hw⟩ else false) hrr
    change Bool.xor (x₀ r) (Bool.xor (x₀ (rep J r))
      (if hw : rep J r ∈ R' then φ ⟨rep J r, hw⟩ else false)) = φ ⟨r, hr⟩
    rw [hfn, hrr]
    simp only [hr, ↓reduceDIte, bool_xor_cancel_left]
  let e : {g : Fin (n - 1) → Bool // g ∈ S} ≃ (R' → Bool) :=
    ⟨toPhi, fromPhi, hleft, hright⟩
  have hcard : Fintype.card {g : Fin (n - 1) → Bool // g ∈ S} = Fintype.card (R' → Bool) :=
    Fintype.card_congr e
  rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe] at hcard
  exact hcard

lemma compares_of_reps_card_pred {n h : ℕ} (hn : 3 ≤ n) (J : SimpleGraph (V n ⊕ Fin h))
    {x₀ : V n → Bool} (hx₀ : isReply J x₀)
    (hcard : (Reps J).card = n - 1) :
    ∃ u v : V n, u ≠ v ∧ isCompares J u v := by
  have hsdiff_card : (Finset.univ \ Reps J).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hcard]
    omega
  rcases Finset.card_eq_one.1 hsdiff_card with ⟨vStar, hvStar⟩
  have hv_mem : vStar ∈ Finset.univ \ Reps J := by rw [hvStar]; exact Finset.mem_singleton_self _
  have hv_not : vStar ∉ Reps J := (Finset.mem_sdiff.1 hv_mem).2
  let uStar : V n := rep J vStar
  have huv_ne : uStar ≠ vStar := fun heq => hv_not ((mem_Reps_iff J vStar).2 heq)
  have hrep_other : ∀ w : V n, w ≠ vStar → rep J w = w := by
    intro w hw
    apply (mem_Reps_iff J w).1
    by_contra hnot
    have hmem : w ∈ Finset.univ \ Reps J := Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hnot⟩
    rw [hvStar, Finset.mem_singleton] at hmem
    exact hw hmem
  refine ⟨uStar, vStar, huv_ne, decide (x₀ uStar = x₀ vStar), ?_⟩
  intro x
  rw [isReply_iff_of_base hx₀ x]
  constructor
  · intro hcon
    have h1 := hcon uStar vStar (connV_symm J (connV_rep J vStar))
    rw [bool_xor_eq_iff] at h1
    simp [h1]
  · intro hiff
    have hd_eq : Bool.xor (x₀ uStar) (x uStar) = Bool.xor (x₀ vStar) (x vStar) := by
      rw [bool_xor_eq_iff]
      simpa using hiff
    have hd_rep : ∀ w : V n, Bool.xor (x₀ w) (x w) = Bool.xor (x₀ (rep J w)) (x (rep J w)) := by
      intro w
      by_cases hw : w = vStar
      · subst hw; exact hd_eq.symm
      · rw [hrep_other w hw]
    intro w₁ w₂ hconn
    have hrep := (connV_iff_rep_eq J w₁ w₂).1 hconn
    rw [hd_rep w₁, hd_rep w₂, hrep]

lemma bad_rare_branch {n h : ℕ} (hn : 3 ≤ n) (J : SimpleGraph (V n ⊕ Fin h))
    (hbad : ¬ ∃ u v : V n, u ≠ v ∧ isCompares J u v) :
    ∃ r : Bool, (Finset.univ.filter (fun g : Fin (n - 1) → Bool =>
      decide (isReply J (toHalf hn g)) = r)).card ≤ 2 ^ (n - 3) := by
  by_cases hex : ∃ x₀ : V n → Bool, isReply J x₀
  · rcases hex with ⟨x₀, hx₀⟩
    have hcard := card_half_reply_eq hn J hx₀
    let z₀ : V n := ⟨0, by omega⟩
    have hz₀ : z₀ ∈ Reps J := zero_mem_Reps hn J
    have herase : ((Reps J).erase z₀).card = (Reps J).card - 1 := Finset.card_erase_of_mem hz₀
    have hle_n : (Reps J).card ≤ n := by
      have := Finset.card_le_univ (Reps J)
      rwa [Fintype.card_fin] at this
    have hpos : 1 ≤ (Reps J).card := Finset.card_pos.2 ⟨z₀, hz₀⟩
    have hne_pred : (Reps J).card ≠ n - 1 := fun heq =>
      hbad (compares_of_reps_card_pred hn J hx₀ heq)
    by_cases hfull : (Reps J).card = n
    · refine ⟨false, ?_⟩
      have hall_card : (Finset.univ.filter (fun g : Fin (n - 1) → Bool =>
          isReply J (toHalf hn g))).card = 2 ^ (n - 1) := by
        rw [hcard, herase, hfull]
      have hdisj : Disjoint
          (Finset.univ.filter (fun g : Fin (n - 1) → Bool => decide (isReply J (toHalf hn g)) = false))
          (Finset.univ.filter (fun g : Fin (n - 1) → Bool => isReply J (toHalf hn g))) := by
        rw [Finset.disjoint_left]
        intro g h1 h2
        have b1 := (Finset.mem_filter.1 h1).2
        have b2 := (Finset.mem_filter.1 h2).2
        simp [b2] at b1
      have h1 := Finset.card_le_univ
        ((Finset.univ.filter (fun g : Fin (n - 1) → Bool => decide (isReply J (toHalf hn g)) = false)) ∪
         (Finset.univ.filter (fun g : Fin (n - 1) → Bool => isReply J (toHalf hn g))))
      rw [Finset.card_union_of_disjoint hdisj, hall_card] at h1
      have hc : Fintype.card (Fin (n - 1) → Bool) = 2 ^ (n - 1) := by simp
      rw [hc] at h1
      have hc0 : (Finset.univ.filter (fun g : Fin (n - 1) → Bool =>
          decide (isReply J (toHalf hn g)) = false)).card = 0 := by omega
      rw [hc0]
      exact Nat.zero_le _
    · refine ⟨true, ?_⟩
      have hle2 : (Reps J).card ≤ n - 2 := by omega
      have herase_le : ((Reps J).erase z₀).card ≤ n - 3 := by omega
      have heq_filt : (Finset.univ.filter (fun g : Fin (n - 1) → Bool =>
          decide (isReply J (toHalf hn g)) = true)) =
          Finset.univ.filter (fun g : Fin (n - 1) → Bool => isReply J (toHalf hn g)) := by
        ext g; simp
      rw [heq_filt, hcard]
      exact Nat.pow_le_pow_right (by omega) herase_le
  · refine ⟨true, ?_⟩
    push_neg at hex
    have hemp : Finset.univ.filter (fun g : Fin (n - 1) → Bool =>
        decide (isReply J (toHalf hn g)) = true) = ∅ := by
      ext g
      simp [hex (toHalf hn g)]
    rw [hemp, Finset.card_empty]
    exact Nat.zero_le _

-- Dyadic AM-GM on (Fin k → Bool) → ℕ

def consEquiv (k : ℕ) : Bool × (Fin k → Bool) ≃ (Fin (k + 1) → Bool) where
  toFun p := Fin.cons p.1 p.2
  invFun f := (f 0, Fin.tail f)
  left_inv p := by
    rcases p with ⟨b, g⟩
    ext
    · simp
    · simp
  right_inv f := Fin.cons_self_tail f

lemma four_mul_le_sq_add (A B : ℕ) : 4 * A * B ≤ (A + B) ^ 2 := by
  zify
  nlinarith [sq_nonneg ((A : ℤ) - (B : ℤ))]

lemma dyadic_am_gm (k : ℕ) (f : (Fin k → Bool) → ℕ) :
    (2 ^ k) ^ (2 ^ k) * (∏ c : (Fin k → Bool), f c) ≤
      (∑ c : (Fin k → Bool), f c) ^ (2 ^ k) := by
  induction k with
  | zero =>
    have huniq : ∀ c : (Fin 0 → Bool), c = Fin.elim0 := fun c => funext (fun i => Fin.elim0 i)
    have huniv : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext c
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact huniq c
    change (2 ^ 0) ^ (2 ^ 0) * Finset.univ.prod f ≤ (Finset.univ.sum f) ^ (2 ^ 0)
    rw [huniv]
    simp
  | succ k ih =>
    have hsum : (∑ c : (Fin (k + 1) → Bool), f c) =
        (∑ g : (Fin k → Bool), f (Fin.cons true g)) +
        (∑ g : (Fin k → Bool), f (Fin.cons false g)) := by
      rw [← Fintype.sum_equiv (consEquiv k) (fun p => f (consEquiv k p)) f (fun _ => rfl),
        Fintype.sum_prod_type, Fintype.sum_bool]
      rfl
    have hprod : (∏ c : (Fin (k + 1) → Bool), f c) =
        (∏ g : (Fin k → Bool), f (Fin.cons true g)) *
        (∏ g : (Fin k → Bool), f (Fin.cons false g)) := by
      rw [← Fintype.prod_equiv (consEquiv k) (fun p => f (consEquiv k p)) f (fun _ => rfl),
        Fintype.prod_prod_type, Fintype.prod_bool]
      rfl
    set N := 2 ^ k
    set A := ∑ g : (Fin k → Bool), f (Fin.cons true g)
    set B := ∑ g : (Fin k → Bool), f (Fin.cons false g)
    set P := ∏ g : (Fin k → Bool), f (Fin.cons true g)
    set Q := ∏ g : (Fin k → Bool), f (Fin.cons false g)
    have ih1 : N ^ N * P ≤ A ^ N := ih (fun g => f (Fin.cons true g))
    have ih2 : N ^ N * Q ≤ B ^ N := ih (fun g => f (Fin.cons false g))
    have hN2 : 2 ^ (k + 1) = 2 * N := by dsimp [N]; ring
    rw [hsum, hprod, hN2]
    have hstep1 : (2 * N) ^ (2 * N) * (P * Q) =
        4 ^ N * (N ^ N * P) * (N ^ N * Q) := by
      have hp1 : (2 * N) ^ (2 * N) = 2 ^ (2 * N) * N ^ (2 * N) := mul_pow 2 N (2 * N)
      have hp2 : 2 ^ (2 * N) = 4 ^ N := by rw [pow_mul]; norm_num
      have hp3 : N ^ (2 * N) = N ^ N * N ^ N := by rw [two_mul, pow_add]
      rw [hp1, hp2, hp3]
      ring
    have hstep2 : 4 ^ N * (N ^ N * P) * (N ^ N * Q) ≤ 4 ^ N * A ^ N * B ^ N := by
      have h1 := Nat.mul_le_mul ih1 ih2
      have h2 := Nat.mul_le_mul_left (4 ^ N) h1
      calc 4 ^ N * (N ^ N * P) * (N ^ N * Q)
          = 4 ^ N * ((N ^ N * P) * (N ^ N * Q)) := by ring
        _ ≤ 4 ^ N * (A ^ N * B ^ N) := h2
        _ = 4 ^ N * A ^ N * B ^ N := by ring
    have hstep3 : 4 ^ N * A ^ N * B ^ N ≤ (A + B) ^ (2 * N) := by
      calc 4 ^ N * A ^ N * B ^ N
          = (4 * A * B) ^ N := by rw [mul_pow, mul_pow]
        _ ≤ ((A + B) ^ 2) ^ N := Nat.pow_le_pow_left (four_mul_le_sq_add A B) N
        _ = (A + B) ^ (2 * N) := by rw [← pow_mul]
    exact le_trans (hstep1 ▸ hstep2) hstep3

lemma le_of_pow_le_pow_pos {x y m : ℕ} (hm : 0 < m) (h : x ^ m ≤ y ^ m) : x ≤ y := by
  by_contra hlt
  push_neg at hlt
  exact absurd h (not_le_of_gt (Nat.pow_lt_pow_left hlt (by omega)))

-- Part 1: 27^b ≤ 16^(m - n + b)

lemma part1 {n : ℕ} (hn : 3 ≤ n) (h m : ℕ) (bank : Fin m → SimpleGraph (V n ⊕ Fin h))
    (hrob : isRobust bank) (j : Fin m) :
    let b := (Finset.univ.filter (fun i : Fin m =>
      i ≠ j ∧ ¬ ∃ u v : V n, u ≠ v ∧ isCompares (bank i) u v)).card
    27 ^ b ≤ 16 ^ (m - n + b) := by
  intro b
  have hm_pos : 1 ≤ m := by have := j.isLt; omega
  let Idx := {i : Fin m // i ≠ j}
  have hcard_Idx : Fintype.card Idx = m - 1 := by
    have h1 : Fintype.card Idx = ((Finset.univ : Finset (Fin m)).erase j).card := by
      rw [← Finset.filter_ne', Fintype.card_subtype]
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
  let isBad : Idx → Prop := fun i => ¬ ∃ u v : V n, u ≠ v ∧ isCompares (bank i.val) u v
  let BadSet : Finset Idx := Finset.univ.filter isBad
  let GoodSet : Finset Idx := Finset.univ.filter (fun i => ¬ isBad i)
  have hBad_card : BadSet.card = b := by
    dsimp only [BadSet, b]
    apply Finset.card_bij (fun i _ => i.val)
    · intro i hi
      rw [Finset.mem_filter] at hi ⊢
      exact ⟨Finset.mem_univ _, i.property, hi.2⟩
    · intro i₁ _ i₂ _ heq
      exact Subtype.ext heq
    · intro k hk
      rw [Finset.mem_filter] at hk
      exact ⟨⟨k, hk.2.1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hk.2.2⟩, rfl⟩
  have hb_le : b ≤ m - 1 := by
    rw [← hBad_card, ← hcard_Idx]
    exact Finset.card_le_univ BadSet
  have hGood_card : GoodSet.card = m - 1 - b := by
    have hunion : BadSet ∪ GoodSet = Finset.univ := by
      ext i; simp [BadSet, GoodSet]; tauto
    have hdisj : Disjoint BadSet GoodSet := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      exact (Finset.mem_filter.1 h2).2 (Finset.mem_filter.1 h1).2
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, hcard_Idx, hBad_card] at hsum
    omega
  let w : Idx → Bool → ℕ := fun i bit =>
    if hi : isBad i then
      if bit = Classical.choose (bad_rare_branch hn (bank i.val) hi) then 1 else 3
    else 2
  have hw_sum : ∀ i : Idx, w i true + w i false = 4 := by
    intro i
    dsimp only [w]
    by_cases hi : isBad i
    · simp only [hi, ↓reduceDIte]
      cases Classical.choose (bad_rare_branch hn (bank i.val) hi) <;> rfl
    · simp only [hi, ↓reduceDIte]
  let t : (Fin (n - 1) → Bool) → (Idx → Bool) :=
    fun g i => decide (isReply (bank i.val) (toHalf hn g))
  have ht_inj : Function.Injective t := by
    intro g₁ g₂ heq
    by_contra hne
    have hxh_ne : toHalf hn g₁ ≠ toHalf hn g₂ := fun h' => hne (toHalf_injective hn h')
    have hex_diff : ∃ v : V n, toHalf hn g₁ v ≠ toHalf hn g₂ v := by
      by_contra hall; push_neg at hall; exact hxh_ne (funext hall)
    rcases hex_diff with ⟨v, hv⟩
    let z₀ : V n := ⟨0, by omega⟩
    have hpair : ∃ u w : V n, ¬ ((toHalf hn g₁ u = toHalf hn g₁ w) ↔
        (toHalf hn g₂ u = toHalf hn g₂ w)) := by
      refine ⟨z₀, v, ?_⟩
      rw [toHalf_zero hn g₁, toHalf_zero hn g₂]
      cases h1 : toHalf hn g₁ v <;> cases h2 : toHalf hn g₂ v <;> simp_all
    have hcard2 := hrob (toHalf hn g₁) (toHalf hn g₂) hpair
    have hsub_j : Finset.univ.filter (fun i : Fin m =>
        decide (isReply (bank i) (toHalf hn g₁)) ≠
        decide (isReply (bank i) (toHalf hn g₂))) ⊆ {j} := by
      intro i hi
      rw [Finset.mem_filter] at hi
      rw [Finset.mem_singleton]
      by_contra hij
      have hti := congrFun heq ⟨i, hij⟩
      exact hi.2 hti
    have hle1 : (Finset.univ.filter (fun i : Fin m =>
        decide (isReply (bank i) (toHalf hn g₁)) ≠
        decide (isReply (bank i) (toHalf hn g₂)))).card ≤ 1 :=
      le_trans (Finset.card_le_card hsub_j) (by simp)
    omega
  have hn_le_m : n ≤ m := by
    have hcle := Fintype.card_le_of_injective t ht_inj
    have hc1 : Fintype.card (Fin (n - 1) → Bool) = 2 ^ (n - 1) := by simp
    have hc2 : Fintype.card (Idx → Bool) = 2 ^ (m - 1) := by simp [hcard_Idx]
    rw [hc1, hc2] at hcle
    by_contra hgt
    push_neg at hgt
    have hlt : 2 ^ (m - 1) < 2 ^ (n - 1) := Nat.pow_lt_pow_right (by omega) (by omega)
    omega
  have hsum_le : (∑ g : (Fin (n - 1) → Bool), ∏ i : Idx, w i (t g i)) ≤ 4 ^ (m - 1) := by
    let F : (Idx → Bool) → ℕ := fun y => ∏ i : Idx, w i (y i)
    have h1 : (∑ g : (Fin (n - 1) → Bool), F (t g)) =
        ∑ y ∈ Finset.univ.image t, F y :=
      (Finset.sum_image (fun _ _ _ _ h' => ht_inj h')).symm
    have h2 : ∑ y ∈ Finset.univ.image t, F y ≤ ∑ y : (Idx → Bool), F y :=
      Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    have h3 : (∑ y : (Idx → Bool), F y) = 4 ^ (m - 1) := by
      dsimp only [F]
      rw [← Fintype.prod_sum]
      have : (∏ i : Idx, ∑ bit : Bool, w i bit) = ∏ _i : Idx, 4 := by
        apply Finset.prod_congr rfl
        intro i _
        rw [Fintype.sum_bool, hw_sum i]
      rw [this, Finset.prod_const, Finset.card_univ, hcard_Idx]
    exact h3 ▸ h1.trans_le h2
  set M := 2 ^ (n - 3)
  set N := 2 ^ (n - 1)
  have hM_pos : 0 < M := by positivity
  have hN_eq : N = 4 * M := by
    dsimp only [N, M]
    have : n - 1 = (n - 3) + 2 := by omega
    rw [this, pow_add]
    ring
  have hcol_good : ∀ i ∈ GoodSet, 16 ^ M ≤ ∏ g : (Fin (n - 1) → Bool), w i (t g i) := by
    intro i hi
    have hni : ¬ isBad i := (Finset.mem_filter.1 hi).2
    have hweq : ∀ g : (Fin (n - 1) → Bool), w i (t g i) = 2 := by
      intro g; dsimp only [w]; simp only [hni, ↓reduceDIte]
    have hp : (∏ g : (Fin (n - 1) → Bool), w i (t g i)) = 2 ^ N := by
      simp [hweq, N]
    rw [hp, hN_eq]
    have : 2 ^ (4 * M) = 16 ^ M := by
      rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul]
    rw [this]
  have hcol_bad : ∀ i ∈ BadSet, 27 ^ M ≤ ∏ g : (Fin (n - 1) → Bool), w i (t g i) := by
    intro i hi
    have hbi : isBad i := (Finset.mem_filter.1 hi).2
    let r_i := Classical.choose (bad_rare_branch hn (bank i.val) hbi)
    let S_i := Finset.univ.filter (fun g : Fin (n - 1) → Bool => t g i = r_i)
    let T_i := Finset.univ.filter (fun g : Fin (n - 1) → Bool => ¬ (t g i = r_i))
    have hr_spec : S_i.card ≤ M :=
      Classical.choose_spec (bad_rare_branch hn (bank i.val) hbi)
    have hunion : S_i ∪ T_i = Finset.univ := by
      ext g; simp [S_i, T_i]; tauto
    have hdisj : Disjoint S_i T_i := by
      rw [Finset.disjoint_left]
      intro g h1 h2
      exact (Finset.mem_filter.1 h2).2 (Finset.mem_filter.1 h1).2
    have hcards : S_i.card + T_i.card = N := by
      have := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ] at this
      simpa [N] using this.symm
    have hT_ge : 3 * M ≤ T_i.card := by omega
    have hprod_split : (∏ g : (Fin (n - 1) → Bool), w i (t g i)) =
        (∏ g ∈ S_i, w i (t g i)) * (∏ g ∈ T_i, w i (t g i)) := by
      rw [← hunion, Finset.prod_union hdisj]
    have hS_eq : (∏ g ∈ S_i, w i (t g i)) = 1 := by
      apply Finset.prod_eq_one
      intro g hg
      have htg : t g i = r_i := (Finset.mem_filter.1 hg).2
      dsimp only [w]
      simp only [hbi, ↓reduceDIte]
      change (if t g i = r_i then 1 else 3) = 1
      simp only [htg, ↓reduceIte]
    have hT_eq : (∏ g ∈ T_i, w i (t g i)) = 3 ^ T_i.card := by
      have : ∀ g ∈ T_i, w i (t g i) = 3 := by
        intro g hg
        have htg : t g i ≠ r_i := (Finset.mem_filter.1 hg).2
        dsimp only [w]
        simp only [hbi, ↓reduceDIte]
        change (if t g i = r_i then 1 else 3) = 3
        simp only [htg, ↓reduceIte]
      rw [Finset.prod_congr rfl this, Finset.prod_const]
    rw [hprod_split, hS_eq, one_mul, hT_eq]
    calc 27 ^ M = (3 ^ 3) ^ M := by norm_num
      _ = 3 ^ (3 * M) := by rw [← pow_mul]
      _ ≤ 3 ^ T_i.card := Nat.pow_le_pow_right (by omega) hT_ge
  have hprod_ge : (27 ^ b * 16 ^ (m - 1 - b)) ^ M ≤
      ∏ g : (Fin (n - 1) → Bool), ∏ i : Idx, w i (t g i) := by
    rw [Finset.prod_comm]
    have hunion : BadSet ∪ GoodSet = Finset.univ := by
      ext i; simp [BadSet, GoodSet]; tauto
    have hdisj : Disjoint BadSet GoodSet := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      exact (Finset.mem_filter.1 h2).2 (Finset.mem_filter.1 h1).2
    have hsplit : (∏ i : Idx, ∏ g : (Fin (n - 1) → Bool), w i (t g i)) =
        (∏ i ∈ BadSet, ∏ g : (Fin (n - 1) → Bool), w i (t g i)) *
        (∏ i ∈ GoodSet, ∏ g : (Fin (n - 1) → Bool), w i (t g i)) := by
      conv_lhs => rw [← hunion]
      exact Finset.prod_union hdisj
    rw [hsplit]
    have hb_prod : (27 ^ M) ^ b ≤ ∏ i ∈ BadSet, ∏ g : (Fin (n - 1) → Bool), w i (t g i) := by
      rw [← hBad_card, ← Finset.prod_const]
      exact Finset.prod_le_prod hcol_bad
    have hg_prod : (16 ^ M) ^ (m - 1 - b) ≤
        ∏ i ∈ GoodSet, ∏ g : (Fin (n - 1) → Bool), w i (t g i) := by
      rw [← hGood_card, ← Finset.prod_const]
      exact Finset.prod_le_prod hcol_good
    have hp1 : (27 ^ b) ^ M = (27 ^ M) ^ b := by rw [← pow_mul, ← pow_mul, mul_comm]
    have hp2 : (16 ^ (m - 1 - b)) ^ M = (16 ^ M) ^ (m - 1 - b) := by
      rw [← pow_mul, ← pow_mul, mul_comm]
    rw [mul_pow, hp1, hp2]
    exact Nat.mul_le_mul hb_prod hg_prod
  have hamgm : N ^ N * (27 ^ b * 16 ^ (m - 1 - b)) ^ M ≤ (4 ^ (m - 1)) ^ N := by
    calc N ^ N * (27 ^ b * 16 ^ (m - 1 - b)) ^ M
        ≤ N ^ N * (∏ g : (Fin (n - 1) → Bool), ∏ i : Idx, w i (t g i)) :=
          Nat.mul_le_mul_left _ hprod_ge
      _ ≤ (∑ g : (Fin (n - 1) → Bool), ∏ i : Idx, w i (t g i)) ^ N :=
          dyadic_am_gm (n - 1) (fun g => ∏ i : Idx, w i (t g i))
      _ ≤ (4 ^ (m - 1)) ^ N := Nat.pow_le_pow_left hsum_le N
  have hNN : N ^ N = (16 ^ (n - 1)) ^ M := by
    have h1 : N ^ N = (2 ^ (n - 1)) ^ (4 * M) :=
      congrArg (fun k => (2 ^ (n - 1)) ^ k) hN_eq
    rw [h1]
    calc (2 ^ (n - 1)) ^ (4 * M)
        = 2 ^ ((n - 1) * (4 * M)) := by rw [← pow_mul]
      _ = 2 ^ ((4 * (n - 1)) * M) := by ring_nf
      _ = ((2 ^ 4) ^ (n - 1)) ^ M := by rw [pow_mul, pow_mul]
      _ = (16 ^ (n - 1)) ^ M := by norm_num
  have h4N : (4 ^ (m - 1)) ^ N = (16 ^ (2 * (m - 1))) ^ M := by
    rw [hN_eq]
    calc (4 ^ (m - 1)) ^ (4 * M)
        = 4 ^ ((m - 1) * (4 * M)) := by rw [← pow_mul]
      _ = 4 ^ ((2 * (2 * (m - 1))) * M) := by ring_nf
      _ = ((4 ^ 2) ^ (2 * (m - 1))) ^ M := by rw [pow_mul, pow_mul]
      _ = (16 ^ (2 * (m - 1))) ^ M := by norm_num
  have hpowM : (16 ^ (n - 1) * (27 ^ b * 16 ^ (m - 1 - b))) ^ M ≤
      (16 ^ (2 * (m - 1))) ^ M := by
    rw [mul_pow, ← hNN, ← h4N]
    exact hamgm
  have hbase := le_of_pow_le_pow_pos hM_pos hpowM
  have hexp : 2 * (m - 1) = (n - 1) + (m - 1 - b) + (m - n + b) := by omega
  have hrhs : 16 ^ (2 * (m - 1)) =
      (16 ^ (n - 1) * 16 ^ (m - 1 - b)) * 16 ^ (m - n + b) := by
    rw [hexp, pow_add, pow_add]
  have hlhs : 16 ^ (n - 1) * (27 ^ b * 16 ^ (m - 1 - b)) =
      (16 ^ (n - 1) * 16 ^ (m - 1 - b)) * 27 ^ b := by ring
  rw [hlhs, hrhs] at hbase
  exact Nat.le_of_mul_le_mul_left hbase (by positivity)

-- Part 2 (←): Cycle of pair comparisons implies robust

lemma exists_step_flip {n : ℕ} (next : Equiv.Perm (V n)) (d : V n → Bool)
    (w : V n) : ∀ k : ℕ, d w ≠ d ((next ^ k) w) →
      ∃ a : V n, d a = d w ∧ d (next a) ≠ d a := by
  intro k
  induction k with
  | zero =>
    intro hne
    simp at hne
  | succ k ih =>
    intro hne
    by_cases hk : d w ≠ d ((next ^ k) w)
    · exact ih hk
    · push_neg at hk
      refine ⟨(next ^ k) w, hk.symm, ?_⟩
      have hsucc : (next ^ (k + 1)) w = next ((next ^ k) w) := by
        rw [Equiv.Perm.coe_pow, Function.iterate_succ_apply', ← Equiv.Perm.coe_pow]
      rw [← hsucc, ← hk]
      exact hne.symm

lemma robust_of_cycle {n h : ℕ} (bank : Fin n → SimpleGraph (V n ⊕ Fin h))
    (index next : Equiv.Perm (V n))
    (htrans : ∀ u v : V n, ∃ k : ℕ, (next ^ k) u = v)
    (hcmp : ∀ i : Fin n, isCompares (bank i) (index i) (next (index i))) :
    isRobust bank := by
  intro x y hdiff
  rcases hdiff with ⟨u₀, v₀, huv₀⟩
  let d : V n → Bool := fun v => Bool.xor (x v) (y v)
  have hd_ne : d u₀ ≠ d v₀ := by
    intro hd_eq
    dsimp only [d] at hd_eq
    rw [bool_xor_eq_iff] at hd_eq
    exact huv₀ hd_eq.symm
  rcases htrans u₀ v₀ with ⟨k₁, hk₁⟩
  rcases htrans v₀ u₀ with ⟨k₂, hk₂⟩
  rcases exists_step_flip next d u₀ k₁ (by rw [hk₁]; exact hd_ne) with ⟨a, ha1, ha2⟩
  rcases exists_step_flip next d v₀ k₂ (by rw [hk₂]; exact hd_ne.symm) with ⟨b, hb1, hb2⟩
  have hab_ne : a ≠ b := by
    intro heq
    rw [heq, hb1] at ha1
    exact hd_ne ha1.symm
  let i_a : Fin n := index.symm a
  let i_b : Fin n := index.symm b
  have hia_ne_ib : i_a ≠ i_b := fun h' => hab_ne (by
    have := congrArg index h'
    simpa [i_a, i_b] using this)
  have hmem : ∀ v : V n, d (next v) ≠ d v →
      index.symm v ∈ Finset.univ.filter (fun i : Fin n =>
        decide (isReply (bank i) x) ≠ decide (isReply (bank i) y)) := by
    intro v hdv
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases hcmp (index.symm v) with ⟨bv, hbv⟩
    have hv_eq : index (index.symm v) = v := Equiv.apply_symm_apply index v
    have hrx := hbv x
    have hry := hbv y
    rw [hv_eq] at hrx hry
    intro hdec
    have hiff : isReply (bank (index.symm v)) x ↔ isReply (bank (index.symm v)) y :=
      decide_eq_decide.1 hdec
    have heq_iff : (x v = x (next v)) ↔ (y v = y (next v)) := by
      have h1 := hrx.symm.trans (hiff.trans hry)
      cases bv <;> simp_all <;> tauto
    apply hdv
    dsimp only [d]
    rw [bool_xor_eq_iff]
    exact ⟨fun h => (heq_iff.2 h.symm).symm, fun h => (heq_iff.1 h.symm).symm⟩
  have hsub : ({i_a, i_b} : Finset (Fin n)) ⊆ Finset.univ.filter (fun i : Fin n =>
      decide (isReply (bank i) x) ≠ decide (isReply (bank i) y)) := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact hmem a ha2
    · exact hmem b hb2
  have hc2 : ({i_a, i_b} : Finset (Fin n)).card = 2 := Finset.card_pair hia_ne_ib
  exact hc2 ▸ Finset.card_le_card hsub

-- Part 2 (→): robust on Fin n implies spanning cycle of pair comparisons

def adjDel {n : ℕ} (e₁ e₂ : Fin n → V n) (j : Fin n) (u v : V n) : Prop :=
  ∃ i : Fin n, i ≠ j ∧ ((e₁ i = u ∧ e₂ i = v) ∨ (e₁ i = v ∧ e₂ i = u))

noncomputable def inc {n : ℕ} (e₁ e₂ : Fin n → V n) (v : V n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => e₁ i = v ∨ e₂ i = v)

lemma del_conn {n h : ℕ} {bank : Fin n → SimpleGraph (V n ⊕ Fin h)}
    (hrob : isRobust bank) {e₁ e₂ : Fin n → V n}
    (hcmp : ∀ i : Fin n, isCompares (bank i) (e₁ i) (e₂ i))
    (j : Fin n) (u₀ v₀ : V n) :
    Relation.ReflTransGen (adjDel e₁ e₂ j) u₀ v₀ := by
  by_contra hnot
  let x : V n → Bool := fun _ => false
  let y : V n → Bool := fun w => decide (Relation.ReflTransGen (adjDel e₁ e₂ j) u₀ w)
  have hy_u : y u₀ = true := decide_eq_true .refl
  have hy_v : y v₀ = false := decide_eq_false hnot
  have hdiff : ∃ u v : V n, ¬ ((x u = x v) ↔ (y u = y v)) := by
    refine ⟨u₀, v₀, ?_⟩
    simp [x, hy_u, hy_v]
  have hcard2 := hrob x y hdiff
  have hsub : Finset.univ.filter (fun i : Fin n =>
      decide (isReply (bank i) x) ≠ decide (isReply (bank i) y)) ⊆ {j} := by
    intro i hi
    rw [Finset.mem_filter] at hi
    rw [Finset.mem_singleton]
    by_contra hij
    have hadj1 : adjDel e₁ e₂ j (e₁ i) (e₂ i) := ⟨i, hij, Or.inl ⟨rfl, rfl⟩⟩
    have hadj2 : adjDel e₁ e₂ j (e₂ i) (e₁ i) := ⟨i, hij, Or.inr ⟨rfl, rfl⟩⟩
    have hy_eq : y (e₁ i) = y (e₂ i) := by
      dsimp only [y]
      rw [decide_eq_decide]
      exact ⟨fun h1 => h1.tail hadj1, fun h2 => h2.tail hadj2⟩
    have hx_eq : x (e₁ i) = x (e₂ i) := rfl
    rcases hcmp i with ⟨bi, hbi⟩
    have hiff : isReply (bank i) x ↔ isReply (bank i) y := by
      rw [hbi x, hbi y, hx_eq, hy_eq]
      simp
    exact hi.2 (decide_eq_decide.2 hiff)
  have hle1 : (Finset.univ.filter (fun i : Fin n =>
      decide (isReply (bank i) x) ≠ decide (isReply (bank i) y))).card ≤ 1 :=
    le_trans (Finset.card_le_card hsub) (by simp)
  omega

lemma rtg_first_step {α : Type*} {r : α → α → Prop} {u v : α} (hne : u ≠ v)
    (h : Relation.ReflTransGen r u v) : ∃ z, r u z := by
  induction h with
  | refl => exact absurd rfl hne
  | @tail b c _ hbc ih =>
    by_cases hub : u = b
    · subst hub; exact ⟨c, hbc⟩
    · exact ih hub

lemma inc_card_eq_two {n h : ℕ} (hn : 3 ≤ n) {bank : Fin n → SimpleGraph (V n ⊕ Fin h)}
    (hrob : isRobust bank) {e₁ e₂ : Fin n → V n}
    (hne : ∀ i, e₁ i ≠ e₂ i)
    (hcmp : ∀ i : Fin n, isCompares (bank i) (e₁ i) (e₂ i)) :
    ∀ v : V n, (inc e₁ e₂ v).card = 2 := by
  have hge2 : ∀ v : V n, 2 ≤ (inc e₁ e₂ v).card := by
    intro v
    let w : V n := if v.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hvw : v ≠ w := by
      dsimp only [w]
      split_ifs with hv0
      · intro heq
        have hval := congrArg Fin.val heq
        simp only [Fin.val_mk] at hval
        omega
      · intro heq
        have hval := congrArg Fin.val heq
        simp only [Fin.val_mk] at hval
        omega
    have hne_emp : (inc e₁ e₂ v).Nonempty := by
      rcases rtg_first_step hvw (del_conn hrob hcmp ⟨0, by omega⟩ v w) with ⟨z, i, _, h12⟩
      refine ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
      rcases h12 with ⟨rfl, _⟩ | ⟨_, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
    by_contra hlt2
    have hc1 : (inc e₁ e₂ v).card = 1 := by
      have := Finset.card_pos.2 hne_emp
      omega
    rcases Finset.card_eq_one.1 hc1 with ⟨j, hj⟩
    rcases rtg_first_step hvw (del_conn hrob hcmp j v w) with ⟨z, i, hij, h12⟩
    have himem : i ∈ inc e₁ e₂ v := by
      rw [inc, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases h12 with ⟨rfl, _⟩ | ⟨_, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
    rw [hj, Finset.mem_singleton] at himem
    exact hij himem
  have hsum : (∑ v : V n, (inc e₁ e₂ v).card) = 2 * n := by
    have h1 : (∑ v : V n, (inc e₁ e₂ v).card) =
        ∑ v : V n, ∑ i : Fin n, (if e₁ i = v ∨ e₂ i = v then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro v _
      rw [inc, Finset.card_filter]
    rw [h1, Finset.sum_comm]
    have h2 : ∀ i : Fin n, (∑ v : V n, (if e₁ i = v ∨ e₂ i = v then 1 else 0)) = 2 := by
      intro i
      rw [← Finset.card_filter]
      have hset : Finset.univ.filter (fun v : V n => e₁ i = v ∨ e₂ i = v) = {e₁ i, e₂ i} := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, eq_comm]
      rw [hset, Finset.card_pair (hne i)]
    have h3 : (∑ i : Fin n, ∑ v : V n, (if e₁ i = v ∨ e₂ i = v then 1 else 0)) =
        ∑ _i : Fin n, 2 := Finset.sum_congr rfl (fun i _ => h2 i)
    rw [h3, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    ring
  intro v
  by_contra hne2
  have hgt2 : 2 < (inc e₁ e₂ v).card := by have := hge2 v; omega
  have hsum_gt : 2 * n < ∑ u : V n, (inc e₁ e₂ u).card := by
    have hbase : (∑ _u : V n, 2) = 2 * n := by simp [mul_comm]
    rw [← hbase]
    exact Finset.sum_lt_sum (fun u _ => hge2 u) ⟨v, Finset.mem_univ v, hgt2⟩
  omega

lemma no_parallel {n h : ℕ} (hn : 3 ≤ n) {bank : Fin n → SimpleGraph (V n ⊕ Fin h)}
    (hrob : isRobust bank) {e₁ e₂ : Fin n → V n}
    (hne : ∀ i, e₁ i ≠ e₂ i)
    (hcmp : ∀ i : Fin n, isCompares (bank i) (e₁ i) (e₂ i))
    (hdeg : ∀ v : V n, (inc e₁ e₂ v).card = 2)
    {i₁ i₂ : Fin n}
    (hpar : (e₁ i₁ = e₁ i₂ ∧ e₂ i₁ = e₂ i₂) ∨ (e₁ i₁ = e₂ i₂ ∧ e₂ i₁ = e₁ i₂)) :
    i₁ = i₂ := by
  by_contra hij
  let u := e₁ i₁
  let v := e₂ i₁
  have huv : u ≠ v := hne i₁
  have hpair_card : ({u, v} : Finset (V n)).card = 2 := Finset.card_pair huv
  have hsdiff_pos : 0 < (Finset.univ \ ({u, v} : Finset (V n))).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hpair_card]
    omega
  rcases Finset.card_pos.1 hsdiff_pos with ⟨w, hw_mem⟩
  have hw_not : w ∉ ({u, v} : Finset (V n)) := (Finset.mem_sdiff.1 hw_mem).2
  have hinc_u : inc e₁ e₂ u = {i₁, i₂} := by
    apply (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rw [inc, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases hk with rfl | rfl
      · exact Or.inl rfl
      · rcases hpar with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Or.inl h1.symm
        · exact Or.inr h1.symm
    · rw [hdeg u, Finset.card_pair hij]
  have hinc_v : inc e₁ e₂ v = {i₁, i₂} := by
    apply (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rw [inc, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases hk with rfl | rfl
      · exact Or.inr rfl
      · rcases hpar with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact Or.inr h2.symm
        · exact Or.inl h2.symm
    · rw [hdeg v, Finset.card_pair hij]
  have hclosed : ∀ a b : V n, Relation.ReflTransGen (adjDel e₁ e₂ ⟨0, by omega⟩) a b →
      a ∈ ({u, v} : Finset (V n)) → b ∈ ({u, v} : Finset (V n)) := by
    intro a b hab
    induction hab with
    | refl => exact id
    | @tail m c _ hbc ih =>
      intro ha
      have hb' := ih ha
      rcases hbc with ⟨k, _, hk_end⟩
      have hk_inc : k ∈ inc e₁ e₂ m := by
        rw [inc, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rcases hk_end with ⟨rfl, _⟩ | ⟨_, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
      have hk12 : k = i₁ ∨ k = i₂ := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb'
        rcases hb' with rfl | rfl
        · rw [hinc_u, Finset.mem_insert, Finset.mem_singleton] at hk_inc; exact hk_inc
        · rw [hinc_v, Finset.mem_insert, Finset.mem_singleton] at hk_inc; exact hk_inc
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hk12 with rfl | rfl
      · rcases hk_end with ⟨_, rfl⟩ | ⟨rfl, _⟩
        · exact Or.inr rfl
        · exact Or.inl rfl
      · rcases hpar with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hk_end with ⟨_, rfl⟩ | ⟨rfl, _⟩
        · exact Or.inr h2.symm
        · exact Or.inl h1.symm
        · exact Or.inl h1.symm
        · exact Or.inr h2.symm
  have hw_in := hclosed u w (del_conn hrob hcmp ⟨0, by omega⟩ u w) (by simp)
  exact hw_not hw_in

-- Dart walk and cycle extraction

def otherEnd {n : ℕ} (e₁ e₂ : Fin n → V n) (i : Fin n) (v : V n) : V n :=
  if e₁ i = v then e₂ i else e₁ i

lemma otherEnd_mem_inc {n : ℕ} {e₁ e₂ : Fin n → V n} {i : Fin n} {v : V n}
    (hi : i ∈ inc e₁ e₂ v) : i ∈ inc e₁ e₂ (otherEnd e₁ e₂ i v) := by
  have h12 : e₁ i = v ∨ e₂ i = v := (Finset.mem_filter.1 hi).2
  rw [inc, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  unfold otherEnd
  rcases h12 with h1 | h2
  · simp [h1]
  · by_cases h1 : e₁ i = v
    · simp [h1]
    · simp [h1]

lemma otherEnd_invol {n : ℕ} {e₁ e₂ : Fin n → V n} (hne : ∀ i, e₁ i ≠ e₂ i)
    {i : Fin n} {v : V n} (hi : i ∈ inc e₁ e₂ v) :
    otherEnd e₁ e₂ i (otherEnd e₁ e₂ i v) = v := by
  have h12 : e₁ i = v ∨ e₂ i = v := (Finset.mem_filter.1 hi).2
  unfold otherEnd
  rcases h12 with h1 | h2
  · rw [h1]; simp only [↓reduceIte]; rw [← h1]; simp only [hne i, ↓reduceIte]
  · have hne1 : e₁ i ≠ v := by rw [← h2]; exact hne i
    simp only [hne1, ↓reduceIte, h2]

lemma otherEnd_ne {n : ℕ} {e₁ e₂ : Fin n → V n} (hne : ∀ i, e₁ i ≠ e₂ i)
    {i : Fin n} {v : V n} (hi : i ∈ inc e₁ e₂ v) :
    otherEnd e₁ e₂ i v ≠ v := by
  have h12 : e₁ i = v ∨ e₂ i = v := (Finset.mem_filter.1 hi).2
  unfold otherEnd
  rcases h12 with h1 | h2
  · rw [h1]; simp only [↓reduceIte]; rw [← h1]; exact (hne i).symm
  · by_cases h1 : e₁ i = v
    · exact absurd (h1.trans h2.symm) (hne i)
    · simp only [h1, ↓reduceIte]; rw [← h2]; exact hne i

lemma otherEnd_endpoints {n : ℕ} {e₁ e₂ : Fin n → V n} {i : Fin n} {v : V n}
    (hi : i ∈ inc e₁ e₂ v) :
    (e₁ i = v ∧ e₂ i = otherEnd e₁ e₂ i v) ∨ (e₁ i = otherEnd e₁ e₂ i v ∧ e₂ i = v) := by
  have h12 : e₁ i = v ∨ e₂ i = v := (Finset.mem_filter.1 hi).2
  unfold otherEnd
  rcases h12 with h1 | h2
  · exact Or.inl ⟨h1, by simp [h1]⟩
  · by_cases h1 : e₁ i = v
    · exact Or.inl ⟨h1, by simp [h1]⟩
    · exact Or.inr ⟨by simp [h1], h2⟩

noncomputable def otherEdge {n : ℕ} (e₁ e₂ : Fin n → V n)
    (hdeg : ∀ v : V n, (inc e₁ e₂ v).card = 2)
    (v : V n) (i : Fin n) (hi : i ∈ inc e₁ e₂ v) : Fin n :=
  ((inc e₁ e₂ v).erase i).min' (by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hi, hdeg v]
    omega)

lemma otherEdge_mem_and_ne {n : ℕ} {e₁ e₂ : Fin n → V n}
    (hdeg : ∀ v : V n, (inc e₁ e₂ v).card = 2)
    (v : V n) (i : Fin n) (hi : i ∈ inc e₁ e₂ v) :
    otherEdge e₁ e₂ hdeg v i hi ∈ inc e₁ e₂ v ∧ otherEdge e₁ e₂ hdeg v i hi ≠ i := by
  have hmem : otherEdge e₁ e₂ hdeg v i hi ∈ (inc e₁ e₂ v).erase i := Finset.min'_mem _ _
  exact ⟨Finset.mem_of_mem_erase hmem, (Finset.mem_erase.1 hmem).1⟩

lemma inc_eq_pair {n : ℕ} {e₁ e₂ : Fin n → V n}
    (hdeg : ∀ v : V n, (inc e₁ e₂ v).card = 2)
    (v : V n) (i : Fin n) (hi : i ∈ inc e₁ e₂ v) :
    inc e₁ e₂ v = {i, otherEdge e₁ e₂ hdeg v i hi} := by
  rcases otherEdge_mem_and_ne hdeg v i hi with ⟨hj_mem, hj_ne⟩
  apply (Finset.eq_of_subset_of_card_le ?_ ?_).symm
  · intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> assumption
  · rw [hdeg v, Finset.card_pair hj_ne.symm]

lemma otherEdge_invol {n : ℕ} {e₁ e₂ : Fin n → V n}
    (hdeg : ∀ v : V n, (inc e₁ e₂ v).card = 2)
    (v : V n) (i : Fin n) (hi : i ∈ inc e₁ e₂ v) :
    otherEdge e₁ e₂ hdeg v (otherEdge e₁ e₂ hdeg v i hi)
      (otherEdge_mem_and_ne hdeg v i hi).1 = i := by
  set j := otherEdge e₁ e₂ hdeg v i hi
  have hj_mem : j ∈ inc e₁ e₂ v := (otherEdge_mem_and_ne hdeg v i hi).1
  rcases otherEdge_mem_and_ne hdeg v j hj_mem with ⟨hk_mem, hk_ne⟩
  rw [inc_eq_pair hdeg v i hi, Finset.mem_insert, Finset.mem_singleton] at hk_mem
  rcases hk_mem with h1 | h2
  · exact h1
  · exact absurd h2 hk_ne

abbrev Dart {n : ℕ} (e₁ e₂ : Fin n → V n) : Type :=
  {p : V n × Fin n // p.2 ∈ inc e₁ e₂ p.1}

noncomputable def stepDart {n : ℕ} {e₁ e₂ : Fin n → V n} (hne : ∀ i, e₁ i ≠ e₂ i)
    (hdeg : ∀ v : V n, (inc e₁ e₂ v).card = 2) :
    Dart e₁ e₂ ≃ Dart e₁ e₂ where
  toFun d :=
    let w := otherEnd e₁ e₂ d.val.2 d.val.1
    have hw : d.val.2 ∈ inc e₁ e₂ w := otherEnd_mem_inc d.property
    ⟨(w, otherEdge e₁ e₂ hdeg w d.val.2 hw),
     (otherEdge_mem_and_ne hdeg w d.val.2 hw).1⟩
  invFun d :=
    let j := otherEdge e₁ e₂ hdeg d.val.1 d.val.2 d.property
    have hj : j ∈ inc e₁ e₂ d.val.1 := (otherEdge_mem_and_ne hdeg d.val.1 d.val.2 d.property).1
    ⟨(otherEnd e₁ e₂ j d.val.1, j), otherEnd_mem_inc hj⟩
  left_inv d := by
    apply Subtype.ext
    dsimp only
    have hw : d.val.2 ∈ inc e₁ e₂ (otherEnd e₁ e₂ d.val.2 d.val.1) := otherEnd_mem_inc d.property
    have hj_eq : otherEdge e₁ e₂ hdeg (otherEnd e₁ e₂ d.val.2 d.val.1)
        (otherEdge e₁ e₂ hdeg (otherEnd e₁ e₂ d.val.2 d.val.1) d.val.2 hw)
        (otherEdge_mem_and_ne hdeg _ d.val.2 hw).1 = d.val.2 :=
      otherEdge_invol hdeg _ d.val.2 hw
    apply Prod.ext
    · dsimp only
      rw [hj_eq, otherEnd_invol hne d.property]
    · dsimp only
      exact hj_eq
  right_inv d := by
    apply Subtype.ext
    dsimp only
    let j := otherEdge e₁ e₂ hdeg d.val.1 d.val.2 d.property
    have hj : j ∈ inc e₁ e₂ d.val.1 := (otherEdge_mem_and_ne hdeg d.val.1 d.val.2 d.property).1
    have hw_eq : otherEnd e₁ e₂ j (otherEnd e₁ e₂ j d.val.1) = d.val.1 :=
      otherEnd_invol hne hj
    apply Prod.ext
    · dsimp only
      exact hw_eq
    · dsimp only
      have hcongr : ∀ (w : V n) (hw : j ∈ inc e₁ e₂ w),
          w = d.val.1 → otherEdge e₁ e₂ hdeg w j hw = d.val.2 := by
        intro w hw heq
        subst heq
        exact otherEdge_invol hdeg d.val.1 d.val.2 d.property
      exact hcongr _ _ hw_eq

lemma exists_pos_period {α : Type*} [Fintype α] (f : α ≃ α) (x : α) :
    ∃ L : ℕ, 0 < L ∧ (f^[L]) x = x := by
  let g : Fin (Fintype.card α + 1) → α := fun k => (f^[k.val]) x
  have hnot_inj : ¬ Function.Injective g := by
    intro hinj
    have := Fintype.card_le_of_injective g hinj
    rw [Fintype.card_fin] at this
    omega
  have hex : ∃ a b : Fin (Fintype.card α + 1), a ≠ b ∧ g a = g b := by
    by_contra hall; push_neg at hall
    exact hnot_inj (fun a b hab => by_contra fun hne => hall a b hne hab)
  rcases hex with ⟨a, b, hab_ne, hab_eq⟩
  have hval_ne : a.val ≠ b.val := fun h' => hab_ne (Fin.ext h')
  rcases lt_or_gt_of_ne hval_ne with hlt | hgt
  · refine ⟨b.val - a.val, by omega, ?_⟩
    have hb_split : b.val = a.val + (b.val - a.val) := by omega
    have hiter : (f^[a.val]) ((f^[b.val - a.val]) x) = (f^[a.val]) x := by
      rw [← Function.iterate_add_apply, ← hb_split]
      exact hab_eq.symm
    exact f.injective.iterate a.val hiter
  · refine ⟨a.val - b.val, by omega, ?_⟩
    have ha_split : a.val = b.val + (a.val - b.val) := by omega
    have hiter : (f^[b.val]) ((f^[a.val - b.val]) x) = (f^[b.val]) x := by
      rw [← Function.iterate_add_apply, ← ha_split]
      exact hab_eq
    exact f.injective.iterate b.val hiter

def rot1 {n : ℕ} (hn : 3 ≤ n) : Equiv.Perm (V n) where
  toFun k := ⟨(k.val + 1) % n, Nat.mod_lt _ (by omega)⟩
  invFun k := ⟨(k.val + n - 1) % n, Nat.mod_lt _ (by omega)⟩
  left_inv k := by
    ext
    dsimp only
    by_cases hk : k.val + 1 < n
    · rw [Nat.mod_eq_of_lt hk]
      have : k.val + 1 + n - 1 = n + k.val := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt k.isLt]
    · have hkeq : k.val + 1 = n := by have := k.isLt; omega
      rw [hkeq, Nat.mod_self]
      have : 0 + n - 1 = k.val := by omega
      rw [this, Nat.mod_eq_of_lt k.isLt]
  right_inv k := by
    ext
    dsimp only
    by_cases hk0 : k.val = 0
    · rw [hk0, zero_add]
      have h1 : (n - 1) % n = n - 1 := Nat.mod_eq_of_lt (show n - 1 < n by omega)
      rw [h1]
      have h2 : n - 1 + 1 = n := by omega
      rw [h2, Nat.mod_self]
    · have h1 : k.val + n - 1 = n + (k.val - 1) := by omega
      have hlt1 : (k.val - 1) % n = k.val - 1 :=
        Nat.mod_eq_of_lt (show k.val - 1 < n by have := k.isLt; omega)
      rw [h1, Nat.add_mod_left, hlt1]
      have h2 : k.val - 1 + 1 = k.val := by omega
      rw [h2, Nat.mod_eq_of_lt k.isLt]

lemma rot1_iterate_val {n : ℕ} (hn : 3 ≤ n) (m : ℕ) (k : V n) :
    (((rot1 hn)^[m]) k).val = (k.val + m) % n := by
  induction m with
  | zero =>
    simp [Nat.mod_eq_of_lt k.isLt]
  | succ m ih =>
    have hstep : ((rot1 hn)^[m + 1]) k = rot1 hn (((rot1 hn)^[m]) k) :=
      Function.iterate_succ_apply' (rot1 hn) m k
    rw [hstep]
    change ((((rot1 hn)^[m]) k).val + 1) % n = (k.val + (m + 1)) % n
    rw [ih]
    conv_rhs => rw [← Nat.add_assoc, Nat.add_mod]
    simp [Nat.mod_eq_of_lt (show 1 < n by omega)]

lemma cycle_of_robust {n h : ℕ} (hn : 3 ≤ n) (bank : Fin n → SimpleGraph (V n ⊕ Fin h))
    (hrob : isRobust bank) :
    ∃ index next : Equiv.Perm (V n),
      (∀ u v : V n, ∃ k : ℕ, (next ^ k) u = v) ∧
      ∀ i : Fin n, isCompares (bank i) (index i) (next (index i)) := by
  have hall_pair : ∀ i : Fin n, ∃ u v : V n, u ≠ v ∧ isCompares (bank i) u v := by
    intro i
    let j : Fin n := if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hij : i ≠ j := by
      dsimp only [j]
      split_ifs with hi0
      · intro heq
        have hval := congrArg Fin.val heq
        simp only [Fin.val_mk] at hval
        omega
      · intro heq
        have hval := congrArg Fin.val heq
        simp only [Fin.val_mk] at hval
        omega
    have hb := part1 hn h n bank hrob j
    dsimp only at hb
    set b := (Finset.univ.filter (fun k : Fin n =>
      k ≠ j ∧ ¬ ∃ u v : V n, u ≠ v ∧ isCompares (bank k) u v)).card
    have hsub0 : n - n + b = b := by omega
    rw [hsub0] at hb
    have hb0 : b = 0 := by
      by_contra hpos
      have hlt : 16 ^ b < 27 ^ b := Nat.pow_lt_pow_left (by omega) hpos
      omega
    have hemp : Finset.univ.filter (fun k : Fin n =>
        k ≠ j ∧ ¬ ∃ u v : V n, u ≠ v ∧ isCompares (bank k) u v) = ∅ :=
      Finset.card_eq_zero.1 hb0
    by_contra hnot
    have himem : i ∈ Finset.univ.filter (fun k : Fin n =>
        k ≠ j ∧ ¬ ∃ u v : V n, u ≠ v ∧ isCompares (bank k) u v) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hij, hnot⟩
    rw [hemp] at himem
    simp at himem
  let e₁ : Fin n → V n := fun i => Classical.choose (hall_pair i)
  let e₂ : Fin n → V n := fun i => Classical.choose (Classical.choose_spec (hall_pair i))
  have hne : ∀ i : Fin n, e₁ i ≠ e₂ i := fun i =>
    (Classical.choose_spec (Classical.choose_spec (hall_pair i))).1
  have hcmp : ∀ i : Fin n, isCompares (bank i) (e₁ i) (e₂ i) := fun i =>
    (Classical.choose_spec (Classical.choose_spec (hall_pair i))).2
  have hdeg : ∀ v : V n, (inc e₁ e₂ v).card = 2 := inc_card_eq_two hn hrob hne hcmp
  have hnopar : ∀ {i₁ i₂ : Fin n},
      ((e₁ i₁ = e₁ i₂ ∧ e₂ i₁ = e₂ i₂) ∨ (e₁ i₁ = e₂ i₂ ∧ e₂ i₁ = e₁ i₂)) → i₁ = i₂ :=
    fun hp => no_parallel hn hrob hne hcmp hdeg hp
  let z₀ : V n := ⟨0, by omega⟩
  have hz₀_ne : (inc e₁ e₂ z₀).Nonempty := Finset.card_pos.1 (by rw [hdeg z₀]; omega)
  let i₀ : Fin n := (inc e₁ e₂ z₀).min' hz₀_ne
  let d₀ : Dart e₁ e₂ := ⟨(z₀, i₀), Finset.min'_mem (inc e₁ e₂ z₀) hz₀_ne⟩
  let T : Dart e₁ e₂ ≃ Dart e₁ e₂ := stepDart hne hdeg
  have hex_per := exists_pos_period T d₀
  let L : ℕ := Nat.find hex_per
  have hL_pos : 0 < L := (Nat.find_spec hex_per).1
  have hL_eq : (T^[L]) d₀ = d₀ := (Nat.find_spec hex_per).2
  have hL_min : ∀ m : ℕ, m < L → ¬ (0 < m ∧ (T^[m]) d₀ = d₀) :=
    fun m hm => Nat.find_min hex_per hm
  let d : ℕ → Dart e₁ e₂ := fun k => (T^[k]) d₀
  let v : ℕ → V n := fun k => (d k).val.1
  let ed : ℕ → Fin n := fun k => (d k).val.2
  have hd_succ : ∀ k : ℕ, d (k + 1) = T (d k) := fun k => Function.iterate_succ_apply' T k d₀
  have hv_succ : ∀ k : ℕ, v (k + 1) = otherEnd e₁ e₂ (ed k) (v k) := by
    intro k; dsimp only [v]; rw [hd_succ]; rfl
  have hv_ne1 : ∀ k : ℕ, v (k + 1) ≠ v k := by
    intro k; rw [hv_succ]; exact otherEnd_ne hne (d k).property
  have hed_ne1 : ∀ k : ℕ, ed (k + 1) ≠ ed k := by
    intro k
    have h : ed (k + 1) = (T (d k)).val.2 := congrArg (fun x => x.val.2) (hd_succ k)
    rw [h]
    exact (otherEdge_mem_and_ne hdeg _ (ed k) (otherEnd_mem_inc (d k).property)).2
  have hv_ne2 : ∀ k : ℕ, v (k + 2) ≠ v k := by
    intro k h2
    have he1 := otherEnd_endpoints (d k).property
    rw [← hv_succ k] at he1
    have he2 := otherEnd_endpoints (d (k + 1)).property
    have hv2 : v (k + 2) = otherEnd e₁ e₂ (ed (k + 1)) (v (k + 1)) := by
      dsimp only [v]; rw [show k + 2 = (k + 1) + 1 by omega, hd_succ]; rfl
    rw [← hv2, h2] at he2
    have hpar : (e₁ (ed k) = e₁ (ed (k + 1)) ∧ e₂ (ed k) = e₂ (ed (k + 1))) ∨
        (e₁ (ed k) = e₂ (ed (k + 1)) ∧ e₂ (ed k) = e₁ (ed (k + 1))) := by
      rcases he1 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases he2 with ⟨b1, b2⟩ | ⟨b1, b2⟩
      · exact Or.inr ⟨a1.trans b2.symm, a2.trans b1.symm⟩
      · exact Or.inl ⟨a1.trans b1.symm, a2.trans b2.symm⟩
      · exact Or.inl ⟨a1.trans b1.symm, a2.trans b2.symm⟩
      · exact Or.inr ⟨a1.trans b2.symm, a2.trans b1.symm⟩
    exact hed_ne1 k (hnopar hpar).symm
  have hd_per : ∀ k : ℕ, d (k + L) = d k := by
    intro k
    dsimp only [d]
    rw [Function.iterate_add_apply, hL_eq]
  have hv_per : ∀ k : ℕ, v (k + L) = v k := fun k => congrArg (fun x => x.val.1) (hd_per k)
  have hed_per : ∀ k : ℕ, ed (k + L) = ed k := fun k => congrArg (fun x => x.val.2) (hd_per k)
  have hv_delta_ne : ∀ δ : ℕ, 1 ≤ δ → δ < L → ∀ a : ℕ, v a ≠ v (a + δ) := by
    intro δ
    refine Nat.strongRecOn δ (fun δ ih hδ1 hδL a heq => ?_)
    by_cases hδ_eq1 : δ = 1
    · subst hδ_eq1; exact hv_ne1 a heq.symm
    · by_cases hδ_eq2 : δ = 2
      · subst hδ_eq2; exact hv_ne2 a heq.symm
      · have hδ3 : 3 ≤ δ := by omega
        let a' := a + L
        have ha'_pos : 1 ≤ a' := by omega
        have hva' : v a' = v (a' + δ) := by
          have h1 : v a' = v a := hv_per a
          have h2 : v (a' + δ) = v (a + δ) := by
            rw [show a' + δ = (a + δ) + L by omega, hv_per]
          rw [h1, h2, heq]
        set w := v a'
        have ha'_prev : a' - 1 + 1 = a' := by omega
        have hed_prev_mem : ed (a' - 1) ∈ inc e₁ e₂ w := by
          have hm := otherEnd_mem_inc (d (a' - 1)).property
          rw [← hv_succ (a' - 1), ha'_prev] at hm
          exact hm
        have hed_cur_mem : ed a' ∈ inc e₁ e₂ w := (d a').property
        have hed_prev_ne : ed a' ≠ ed (a' - 1) := by
          have := hed_ne1 (a' - 1); rwa [ha'_prev] at this
        have hinc_w : inc e₁ e₂ w = {ed (a' - 1), ed a'} := by
          apply (Finset.eq_of_subset_of_card_le ?_ ?_).symm
          · intro k hk
            simp only [Finset.mem_insert, Finset.mem_singleton] at hk
            rcases hk with rfl | rfl <;> assumption
          · rw [hdeg w, Finset.card_pair hed_prev_ne.symm]
        have hb_prev : a' + δ - 1 + 1 = a' + δ := by omega
        have hed_b_prev_mem : ed (a' + δ - 1) ∈ inc e₁ e₂ w := by
          have hm := otherEnd_mem_inc (d (a' + δ - 1)).property
          rw [← hv_succ (a' + δ - 1), hb_prev, ← hva'] at hm
          exact hm
        rw [hinc_w, Finset.mem_insert, Finset.mem_singleton] at hed_b_prev_mem
        rcases hed_b_prev_mem with hcase1 | hcase2
        · -- ed (a' + δ - 1) = ed (a' - 1) -> d (a' - 1) = d (a' + δ - 1)
          have hv_prev1 : v (a' - 1) = otherEnd e₁ e₂ (ed (a' - 1)) w := by
            have hin := otherEnd_invol hne (d (a' - 1)).property
            rw [← hv_succ (a' - 1), ha'_prev] at hin
            exact hin.symm
          have hv_prev2 : v (a' + δ - 1) = otherEnd e₁ e₂ (ed (a' + δ - 1)) w := by
            have hin := otherEnd_invol hne (d (a' + δ - 1)).property
            rw [← hv_succ (a' + δ - 1), hb_prev, ← hva'] at hin
            exact hin.symm
          have hd_eq : d (a' - 1) = d (a' + δ - 1) := by
            apply Subtype.ext
            apply Prod.ext
            · change v (a' - 1) = v (a' + δ - 1)
              rw [hv_prev1, hv_prev2, hcase1]
            · change ed (a' - 1) = ed (a' + δ - 1)
              exact hcase1.symm
          have hshift : a' + δ - 1 = (a' - 1) + δ := by omega
          rw [hshift] at hd_eq
          have hiter : (T^[a' - 1]) ((T^[δ]) d₀) = (T^[a' - 1]) d₀ := by
            rw [← Function.iterate_add_apply]
            exact hd_eq.symm
          have hper : (T^[δ]) d₀ = d₀ := T.injective.iterate (a' - 1) hiter
          exact hL_min δ hδL ⟨by omega, hper⟩
        · -- ed (a' + δ - 1) = ed a' -> v (a' + δ - 1) = v (a' + 1)
          have hv_prev2 : v (a' + δ - 1) = otherEnd e₁ e₂ (ed (a' + δ - 1)) w := by
            have hin := otherEnd_invol hne (d (a' + δ - 1)).property
            rw [← hv_succ (a' + δ - 1), hb_prev, ← hva'] at hin
            exact hin.symm
          have hv_eq : v (a' + 1) = v (a' + δ - 1) := by
            rw [hv_succ a', hv_prev2, hcase2]
          have hrew : a' + δ - 1 = (a' + 1) + (δ - 2) := by omega
          rw [hrew] at hv_eq
          exact ih (δ - 2) (by omega) (by omega) (by omega) (a' + 1) hv_eq
  have hv_inj_L : Function.Injective (fun k : Fin L => v k.val) := by
    intro r s hrs
    dsimp only at hrs
    by_contra hne_rs
    have hval_ne : r.val ≠ s.val := fun h' => hne_rs (Fin.ext h')
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · have : s.val = r.val + (s.val - r.val) := by omega
      rw [this] at hrs
      exact hv_delta_ne (s.val - r.val) (by omega) (by have := s.isLt; omega) r.val hrs
    · have : r.val = s.val + (r.val - s.val) := by omega
      rw [this] at hrs
      exact hv_delta_ne (r.val - s.val) (by omega) (by have := r.isLt; omega) s.val hrs.symm
  let S : Finset (V n) := Finset.univ.image (fun k : Fin L => v k.val)
  have hS_card : S.card = L := by
    rw [Finset.card_image_of_injective _ hv_inj_L, Finset.card_univ, Fintype.card_fin]
  have hv_mod : ∀ k : ℕ, v (k % L) = v k := by
    intro k
    have hdiv := (Nat.div_add_mod k L).symm
    conv_rhs => rw [hdiv]
    generalize k / L = q
    induction q with
    | zero => simp
    | succ q ih =>
      have : L * (q + 1) + k % L = (L * q + k % L) + L := by ring
      rw [this, hv_per, ih]
  have hed_mod : ∀ k : ℕ, ed (k % L) = ed k := by
    intro k
    have hdiv := (Nat.div_add_mod k L).symm
    conv_rhs => rw [hdiv]
    generalize k / L = q
    induction q with
    | zero => simp
    | succ q ih =>
      have : L * (q + 1) + k % L = (L * q + k % L) + L := by ring
      rw [this, hed_per, ih]
  have hS_closed : ∀ a b : V n, adjDel e₁ e₂ ⟨0, by omega⟩ a b → a ∈ S → b ∈ S := by
    intro a b hadj ha
    rcases hadj with ⟨i, _, hi_end⟩
    rcases Finset.mem_image.1 ha with ⟨k, _, rfl⟩
    let m := k.val + L
    have hm_pos : 1 ≤ m := by omega
    have hvm : v m = v k.val := hv_per k.val
    have hedm : ed m = ed k.val := hed_per k.val
    have hm_prev : m - 1 + 1 = m := by omega
    have hed_prev_mem : ed (m - 1) ∈ inc e₁ e₂ (v k.val) := by
      have hm1 := otherEnd_mem_inc (d (m - 1)).property
      rw [← hv_succ (m - 1), hm_prev, hvm] at hm1
      exact hm1
    have hed_cur_mem : ed m ∈ inc e₁ e₂ (v k.val) := by
      rw [← hvm]; exact (d m).property
    have hed_ne : ed m ≠ ed (m - 1) := by
      have := hed_ne1 (m - 1); rwa [hm_prev] at this
    have hinc_vk : inc e₁ e₂ (v k.val) = {ed (m - 1), ed m} := by
      apply (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      · rw [hdeg (v k.val), Finset.card_pair hed_ne.symm]
    have hi_inc : i ∈ inc e₁ e₂ (v k.val) := by
      rw [inc, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases hi_end with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact Or.inl h1
      · exact Or.inr h2
    have hb_eq : b = otherEnd e₁ e₂ i (v k.val) := by
      unfold otherEnd
      rcases hi_end with ⟨h1, rfl⟩ | ⟨rfl, h2⟩
      · simp [h1]
      · by_cases h1 : e₁ i = v k.val
        · exact absurd (h1.trans h2.symm) (hne i)
        · simp [h1]
    rw [hinc_vk, Finset.mem_insert, Finset.mem_singleton] at hi_inc
    rcases hi_inc with rfl | rfl
    · have hb_val : b = v (m - 1) := by
        rw [hb_eq, ← hvm]
        have hin := otherEnd_invol hne (d (m - 1)).property
        change otherEnd e₁ e₂ (ed (m - 1)) (otherEnd e₁ e₂ (ed (m - 1)) (v (m - 1))) = v (m - 1) at hin
        rw [← hv_succ (m - 1), hm_prev] at hin
        exact hin
      rw [hb_val, ← hv_mod (m - 1)]
      exact Finset.mem_image.2 ⟨⟨(m - 1) % L, Nat.mod_lt _ hL_pos⟩, Finset.mem_univ _, rfl⟩
    · have hb_val : b = v (m + 1) := by
        rw [hb_eq, ← hvm, ← hv_succ m]
      rw [hb_val, ← hv_mod (m + 1)]
      exact Finset.mem_image.2 ⟨⟨(m + 1) % L, Nat.mod_lt _ hL_pos⟩, Finset.mem_univ _, rfl⟩
  have hS_univ : S = Finset.univ := by
    ext w
    simp only [Finset.mem_univ, iff_true]
    have hv0_mem : v 0 ∈ S := Finset.mem_image.2 ⟨⟨0, hL_pos⟩, Finset.mem_univ _, rfl⟩
    have hpath := del_conn hrob hcmp ⟨0, by omega⟩ (v 0) w
    have hrtg : ∀ a b : V n, Relation.ReflTransGen (adjDel e₁ e₂ ⟨0, by omega⟩) a b →
        a ∈ S → b ∈ S := by
      intro a b hab
      induction hab with
      | refl => exact id
      | tail _ hbc ih => exact fun ha => hS_closed _ _ hbc (ih ha)
    exact hrtg (v 0) w hpath hv0_mem
  have hL_eq_n : L = n := by
    rw [← hS_card, hS_univ, Finset.card_univ, Fintype.card_fin]
  have hvFn_inj : Function.Injective (fun k : V n => v k.val) := by
    intro r s hrs
    have := @hv_inj_L ⟨r.val, by rw [hL_eq_n]; exact r.isLt⟩ ⟨s.val, by rw [hL_eq_n]; exact s.isLt⟩ hrs
    exact Fin.ext (congrArg (fun x : Fin L => x.val) this)
  let vEquiv : Equiv.Perm (V n) :=
    Equiv.ofBijective (fun k : V n => v k.val) (Finite.injective_iff_bijective.1 hvFn_inj)
  have hvEquiv_apply : ∀ k : V n, vEquiv k = v k.val := fun _ => rfl
  have hedFn_inj : Function.Injective (fun k : Fin n => ed k.val) := by
    intro r s hrs
    dsimp only at hrs
    have he_r := otherEnd_endpoints (d r.val).property
    change (e₁ (ed r.val) = v r.val ∧ e₂ (ed r.val) = otherEnd e₁ e₂ (ed r.val) (v r.val)) ∨
      (e₁ (ed r.val) = otherEnd e₁ e₂ (ed r.val) (v r.val) ∧ e₂ (ed r.val) = v r.val) at he_r
    rw [← hv_succ r.val, ← hv_mod (r.val + 1), hL_eq_n] at he_r
    have he_s := otherEnd_endpoints (d s.val).property
    change (e₁ (ed s.val) = v s.val ∧ e₂ (ed s.val) = otherEnd e₁ e₂ (ed s.val) (v s.val)) ∨
      (e₁ (ed s.val) = otherEnd e₁ e₂ (ed s.val) (v s.val) ∧ e₂ (ed s.val) = v s.val) at he_s
    rw [← hv_succ s.val, ← hv_mod (s.val + 1), hL_eq_n] at he_s
    rw [hrs] at he_r
    have hmatch : (v r.val = v s.val ∧ v ((r.val + 1) % n) = v ((s.val + 1) % n)) ∨
        (v r.val = v ((s.val + 1) % n) ∧ v ((r.val + 1) % n) = v s.val) := by
      rcases he_r with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases he_s with ⟨b1, b2⟩ | ⟨b1, b2⟩
      · exact Or.inl ⟨a1.symm.trans b1, a2.symm.trans b2⟩
      · exact Or.inr ⟨a1.symm.trans b1, a2.symm.trans b2⟩
      · exact Or.inr ⟨a2.symm.trans b2, a1.symm.trans b1⟩
      · exact Or.inl ⟨a2.symm.trans b2, a1.symm.trans b1⟩
    rcases hmatch with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact hvFn_inj h1
    · have hr_eq : r = rot1 hn s := hvFn_inj h1
      have hs_eq : rot1 hn r = s := hvFn_inj h2
      have hval1 := congrArg Fin.val hr_eq
      have hval2 := congrArg Fin.val hs_eq
      dsimp only [rot1, Equiv.coe_fn_mk] at hval1 hval2
      have hr_lt := r.isLt
      have hs_lt := s.isLt
      by_cases hs1 : s.val + 1 < n
      · rw [Nat.mod_eq_of_lt hs1] at hval1
        rw [hval1] at hval2
        by_cases hs2 : s.val + 1 + 1 < n
        · rw [Nat.mod_eq_of_lt hs2] at hval2; omega
        · have : s.val + 1 + 1 = n := by omega
          rw [this, Nat.mod_self] at hval2; omega
      · have hs_end : s.val + 1 = n := by omega
        rw [hs_end, Nat.mod_self] at hval1
        rw [hval1, show (0 + 1) % n = 1 from Nat.mod_eq_of_lt (by omega)] at hval2
        omega
  let edEquiv : Equiv.Perm (Fin n) :=
    Equiv.ofBijective (fun k : Fin n => ed k.val) (Finite.injective_iff_bijective.1 hedFn_inj)
  have hedEquiv_apply : ∀ k : Fin n, edEquiv k = ed k.val := fun _ => rfl
  let next : Equiv.Perm (V n) := vEquiv.symm.trans ((rot1 hn).trans vEquiv)
  let index : Equiv.Perm (V n) := edEquiv.symm.trans vEquiv
  have hnext_vEquiv : ∀ k : V n, next (vEquiv k) = vEquiv (rot1 hn k) := by
    intro k
    dsimp only [next]
    simp
  have hnext_iter : ∀ (m : ℕ) (k : V n), (next^[m]) (vEquiv k) = vEquiv (((rot1 hn)^[m]) k) := by
    intro m k
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, hnext_vEquiv, ← Function.iterate_succ_apply' (rot1 hn) m k]
  refine ⟨index, next, ?_, ?_⟩
  · intro u w
    let a := vEquiv.symm u
    let b := vEquiv.symm w
    let m := n - a.val + b.val
    refine ⟨m, ?_⟩
    rw [Equiv.Perm.coe_pow]
    have hu : u = vEquiv a := (Equiv.apply_symm_apply vEquiv u).symm
    have hw : w = vEquiv b := (Equiv.apply_symm_apply vEquiv w).symm
    rw [hu, hw, hnext_iter]
    congr 1
    ext
    rw [rot1_iterate_val]
    have : a.val + m = n + b.val := by have := a.isLt; omega
    rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt b.isLt]
  · intro i
    let k : Fin n := edEquiv.symm i
    have hk_ed : ed k.val = i := by
      rw [← hedEquiv_apply k]
      exact Equiv.apply_symm_apply edEquiv i
    have hidx : index i = vEquiv k := rfl
    rw [hidx, hnext_vEquiv k]
    rw [hvEquiv_apply k, hvEquiv_apply (rot1 hn k)]
    have hrot_val : (rot1 hn k).val = (k.val + 1) % L := by
      rw [hL_eq_n]; rfl
    have hrot_v : v (rot1 hn k).val = v (k.val + 1) := by
      rw [hrot_val]
      exact hv_mod (k.val + 1)
    rw [hrot_v, hv_succ k.val, hk_ed]
    have hi_inc : i ∈ inc e₁ e₂ (v k.val) := by
      rw [← hk_ed]; exact (d k.val).property
    rcases otherEnd_endpoints hi_inc with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h2, ← h1]
      exact hcmp i
    · rw [← h1, ← h2]
      exact isCompares_symm (hcmp i)

theorem main :
letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ n : Nat, 3 ≤ n →
  let V := Fin n
  let reply := fun {h : Nat} (J : SimpleGraph (V ⊕ Fin h)) (x : V → Bool) =>
    ∃ f : (V ⊕ Fin h) → Bool, (∀ v, f (Sum.inl v) = x v) ∧
      ∀ u v, J.Adj u v → f u ≠ f v
  let compares := fun {h : Nat} (J : SimpleGraph (V ⊕ Fin h)) (u v : V) =>
    ∃ b : Bool, ∀ x : V → Bool, reply J x ↔ ((x u = x v) ↔ b = true)
  let robust := fun {h m : Nat} (bank : Fin m → SimpleGraph (V ⊕ Fin h)) =>
    ∀ x y : V → Bool, (∃ u v, ¬ ((x u = x v) ↔ (y u = y v))) →
      2 ≤ (Finset.univ.filter (fun i =>
        decide (reply (bank i) x) ≠ decide (reply (bank i) y))).card
  (∀ h m : Nat, ∀ bank : Fin m → SimpleGraph (V ⊕ Fin h), robust bank →
    ∀ j : Fin m,
      let b := (Finset.univ.filter (fun i : Fin m =>
        i ≠ j ∧ ¬ ∃ u v : V, u ≠ v ∧ compares (bank i) u v)).card
      27^b ≤ 16^(m-n+b)) ∧
  (∀ h : Nat, ∀ bank : Fin n → SimpleGraph (V ⊕ Fin h),
    robust bank ↔ ∃ index next : Equiv.Perm V,
      (∀ u v : V, ∃ k : Nat, (next^k) u = v) ∧
      ∀ i : Fin n, compares (bank i) (index i) (next (index i))) := by
  intro n hn V' reply' compares' robust'
  have hrob_eq : ∀ {h m : ℕ} (bank : Fin m → SimpleGraph (V n ⊕ Fin h)),
      robust' bank ↔ isRobust bank := by
    intro h m bank
    dsimp only [robust', isRobust]
    constructor <;> intro hrob x y hdiff
    · refine le_trans (hrob x y hdiff) (le_of_eq ?_)
      congr 1
      ext i
      simp only [Finset.mem_filter, ne_eq, decide_eq_decide]
      rfl
    · refine le_trans (hrob x y hdiff) (le_of_eq ?_)
      congr 1
      ext i
      simp only [Finset.mem_filter, ne_eq, decide_eq_decide]
      rfl
  refine ⟨?_, ?_⟩
  · intro h m bank hrob j b'
    have hrob' : isRobust bank := (hrob_eq bank).1 hrob
    have hb_eq : b' = (Finset.univ.filter (fun i : Fin m =>
        i ≠ j ∧ ¬ ∃ u v : V n, u ≠ v ∧ isCompares (bank i) u v)).card := by
      dsimp only [b']
      congr 1
      ext i
      simp only [Finset.mem_filter]
      rfl
    rw [hb_eq]
    exact part1 hn h m bank hrob' j
  · intro h bank
    rw [hrob_eq bank]
    constructor
    · intro hrob
      exact cycle_of_robust hn bank hrob
    · rintro ⟨index, next, htrans, hcmp⟩
      exact robust_of_cycle bank index next htrans hcmp

end PEqualNP.Outside.L_lib_3190_aux

theorem PEqualNP.Outside.L_lib_3190 :
letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ n : Nat, 3 ≤ n →
  let V := Fin n
  let reply := fun {h : Nat} (J : SimpleGraph (V ⊕ Fin h)) (x : V → Bool) =>
    ∃ f : (V ⊕ Fin h) → Bool, (∀ v, f (Sum.inl v) = x v) ∧
      ∀ u v, J.Adj u v → f u ≠ f v
  let compares := fun {h : Nat} (J : SimpleGraph (V ⊕ Fin h)) (u v : V) =>
    ∃ b : Bool, ∀ x : V → Bool, reply J x ↔ ((x u = x v) ↔ b = true)
  let robust := fun {h m : Nat} (bank : Fin m → SimpleGraph (V ⊕ Fin h)) =>
    ∀ x y : V → Bool, (∃ u v, ¬ ((x u = x v) ↔ (y u = y v))) →
      2 ≤ (Finset.univ.filter (fun i =>
        decide (reply (bank i) x) ≠ decide (reply (bank i) y))).card
  (∀ h m : Nat, ∀ bank : Fin m → SimpleGraph (V ⊕ Fin h), robust bank →
    ∀ j : Fin m,
      let b := (Finset.univ.filter (fun i : Fin m =>
        i ≠ j ∧ ¬ ∃ u v : V, u ≠ v ∧ compares (bank i) u v)).card
      27^b ≤ 16^(m-n+b)) ∧
  (∀ h : Nat, ∀ bank : Fin n → SimpleGraph (V ⊕ Fin h),
    robust bank ↔ ∃ index next : Equiv.Perm V,
      (∀ u v : V, ∃ k : Nat, (next^k) u = v) ∧
      ∀ i : Fin n, compares (bank i) (index i) (next (index i))) :=
  PEqualNP.Outside.L_lib_3190_aux.main

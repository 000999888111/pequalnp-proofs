import PEqualNP.Defs
import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.Tactic
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.GroupTheory.Perm.DomMulAct
import Mathlib.Logic.Equiv.Fintype

namespace PEqualNP.Outside.L_lib_2467


open scoped BigOperators

abbrev Bank (n : ℕ) := {s : Finset (Fin (2*n)) // s.card = n}

variable {n : ℕ}

def bankCompl (X : Bank n) : Bank n :=
  ⟨X.valᶜ, by rw [Finset.card_compl, Fintype.card_fin, X.property]; omega⟩

@[simp] theorem bankCompl_val (X : Bank n) : (bankCompl X).val = X.valᶜ := rfl

@[simp] theorem bankCompl_involutive (X : Bank n) : bankCompl (bankCompl X) = X := by
  apply Subtype.ext
  simp

def bankComplPerm (n : ℕ) : Equiv.Perm (Bank n) :=
  ⟨bankCompl, bankCompl, bankCompl_involutive, bankCompl_involutive⟩

theorem bankCard (n : ℕ) : Fintype.card (Bank n) = (2*n).choose n := by
  have he := Fintype.card_of_subtype (p := fun s : Finset (Fin (2*n)) => s.card = n)
    ((Finset.univ : Finset (Fin (2*n))).powersetCard n) (by simp)
  simpa only [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] using he

theorem bank_disjoint_iff (X Y : Bank n) : Disjoint X.val Y.val ↔ X = bankCompl Y := by
  constructor
  · intro h
    refine Subtype.ext (Finset.compl_eq_of_disjoint_of_card_add_eq h.symm ?_).symm
    rw [X.property, Y.property, Finset.card_univ, Fintype.card_fin, two_mul]
  · rintro rfl
    exact Finset.subset_compl_iff_disjoint_right.1 (fun _ h => h)

theorem bank_inter_nonempty_iff (X Y : Bank n) :
    (X.val ∩ Y.val).Nonempty ↔ X ≠ bankCompl Y := by
  simpa only [Finset.nonempty_iff_ne_empty, Finset.disjoint_iff_inter_eq_empty] using
    not_congr (bank_disjoint_iff X Y)

def PairExact (A B : Bank n → Finset (Fin (2*n))) : Prop :=
  ∀ X Y, (X.val ∩ Y.val).Nonempty ↔ (A X ∩ B Y).Nonempty

private theorem pairOrderReflect {A B : Bank n → Finset (Fin (2*n))}
    (h : PairExact A B) {X Y : Bank n} (ha : A X ⊆ A Y) : X = Y := by
  by_contra hn
  have hp : (A X ∩ B (bankCompl Y)).Nonempty := by
    rw [← h, bank_inter_nonempty_iff, bankCompl_involutive]
    exact hn
  have hq : (A Y ∩ B (bankCompl Y)).Nonempty := by
    obtain ⟨j, hj⟩ := hp
    obtain ⟨hx, hy⟩ := Finset.mem_inter.1 hj
    exact ⟨j, Finset.mem_inter.2 ⟨ha hx, hy⟩⟩
  rw [← h, bank_inter_nonempty_iff, bankCompl_involutive] at hq
  exact hq rfl

private theorem chooseLeCenter (n k : ℕ) : (2*n).choose k ≤ (2*n).choose n := by
  have h : (2*n)/2 = n := by omega
  simpa only [h] using Nat.choose_le_middle k (2*n)

private theorem chooseBelowCenter {n k : ℕ} (h : k < n) :
    (2*n).choose k < (2*n).choose n := by
  have hp : 0 < (2*n).choose k := Nat.choose_pos (by omega)
  have hlt : k + 1 < 2*n - k := by omega
  have hm := Nat.mul_lt_mul_of_pos_left hlt hp
  rw [← Nat.choose_succ_right_eq] at hm
  exact (Nat.lt_of_mul_lt_mul_right hm).trans_le (chooseLeCenter n (k+1))

private theorem chooseLtCenter {n k : ℕ} (hb : k ≤ 2*n) (hne : k ≠ n) :
    (2*n).choose k < (2*n).choose n := by
  by_cases h : k < n
  · exact chooseBelowCenter h
  · rw [← Nat.choose_symm hb]
    exact chooseBelowCenter (by omega)

private theorem largestAntichainMiddle {family : Finset (Finset (Fin (2*n)))}
    (ha : IsAntichain (· ⊆ ·) (↑family : Set (Finset (Fin (2*n)))))
    (hcard : family.card = (2*n).choose n) (X : Finset (Fin (2*n))) (hx : X ∈ family) :
    X.card = n := by
  by_contra hne
  have hp (k : ℕ) (hk : k ≤ 2*n) : 0 < ((2*n).choose k : ℚ) := by
    exact_mod_cast Nat.choose_pos hk
  have hn := hp n (by omega)
  have hY (Y : Finset (Fin (2*n))) : Y.card ≤ 2*n := by
    simpa only [Fintype.card_fin] using Finset.card_le_univ Y
  have hlym := Finset.lubell_yamamoto_meshalkin_inequality_sum_inv_choose (𝕜 := ℚ) ha
  simp only [Fintype.card_fin] at hlym
  have hsum :
      (∑ Y ∈ family, ((2*n).choose n : ℚ)⁻¹) <
      (∑ Y ∈ family, ((2*n).choose Y.card : ℚ)⁻¹) := by
    apply Finset.sum_lt_sum
    · intro Y _
      refine (inv_le_inv₀ hn (hp Y.card (hY Y))).2 ?_
      exact_mod_cast chooseLeCenter n Y.card
    · refine ⟨X, hx, (inv_lt_inv₀ hn (hp X.card (hY X))).2 ?_⟩
      exact_mod_cast chooseLtCenter (hY X) hne
  rw [Finset.sum_const, nsmul_eq_mul, hcard, mul_inv_cancel₀ (ne_of_gt hn)] at hsum
  exact not_lt_of_ge hlym hsum

theorem pairSideCard {A B : Bank n → Finset (Fin (2*n))}
    (h : PairExact A B) (X : Bank n) : (A X).card = n := by
  classical
  let family : Finset (Finset (Fin (2*n))) := Finset.univ.image A
  have hinj : Function.Injective A := fun _ _ heq =>
    pairOrderReflect h (by rw [heq])
  have ha : IsAntichain (· ⊆ ·) (↑family : Set (Finset (Fin (2*n)))) := by
    intro U hu V hv hne hsub
    obtain ⟨X, _, rfl⟩ := Finset.mem_image.1 hu
    obtain ⟨Y, _, rfl⟩ := Finset.mem_image.1 hv
    exact hne (congrArg A (pairOrderReflect h hsub))
  have hcard : family.card = (2*n).choose n := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, bankCard]
  exact largestAntichainMiddle ha hcard _ (Finset.mem_image.2 ⟨X, Finset.mem_univ _, rfl⟩)

theorem PairExact.swap {A B : Bank n → Finset (Fin (2*n))}
    (h : PairExact A B) : PairExact B A := by
  intro X Y
  rw [Finset.inter_comm X.val Y.val, Finset.inter_comm (B X) (A Y)]
  exact h Y X

theorem pairRigidity {A B : Bank n → Finset (Fin (2*n))} (h : PairExact A B) :
    ∃ f : Equiv.Perm (Bank n), (∀ X, A X = (f X).val) ∧
      ∀ Y, B Y = (bankCompl (f (bankCompl Y))).val := by
  classical
  let emb : Bank n ↪ Bank n :=
    ⟨fun X => ⟨A X, pairSideCard h X⟩,
      fun X Y heq => pairOrderReflect h (by
        have he : A X = A Y := congrArg Subtype.val heq
        rw [he])⟩
  let f := emb.equivOfFiniteSelfEmbedding
  have hf (X : Bank n) : A X = (f X).val := rfl
  refine ⟨f, hf, fun Y => ?_⟩
  rw [bankCompl_val, ← hf]
  apply Eq.symm
  apply Finset.compl_eq_of_disjoint_of_card_add_eq
  · rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.not_nonempty_iff_eq_empty,
      ← h, bank_inter_nonempty_iff]
    simp
  · rw [pairSideCard h, pairSideCard h.swap, Finset.card_univ, Fintype.card_fin, two_mul]

theorem pairExactOfPerm (f : Equiv.Perm (Bank n)) :
    PairExact (fun X => (f X).val) (fun Y => (bankCompl (f (bankCompl Y))).val) := by
  intro X Y
  rw [bank_inter_nonempty_iff, bank_inter_nonempty_iff, bankCompl_involutive]
  exact not_congr f.injective.eq_iff.symm


namespace Trace


abbrev V (n : ℕ) := Fin (2*n)
abbrev Bank (n : ℕ) := {s : Finset (V n) // s.card = n}

variable {n : ℕ}

theorem fill {S U : Finset (V n)} (incl : S ⊆ U) (small : S.card ≤ n)
    (room : n-S.card ≤ ((Finset.univ : Finset (V n)) \ U).card) :
    ∃ X : Bank n, X.val ∩ U = S := by
  classical
  obtain ⟨A,ha,size⟩ := Finset.exists_subset_card_eq room
  have disj : Disjoint S A := by
    rw [Finset.disjoint_left]
    intro i hs hA
    exact (Finset.mem_sdiff.mp (ha hA)).2 (incl hs)
  have hc : (S ∪ A).card = n := by
    rw [Finset.card_union_of_disjoint disj, size]
    omega
  refine ⟨⟨S ∪ A,hc⟩, Finset.ext fun i => ?_⟩
  simp only [Finset.mem_inter, Finset.mem_union]
  constructor
  · rintro ⟨hS | hA, hU⟩
    · exact hS
    · exact False.elim ((Finset.mem_sdiff.mp (ha hA)).2 hU)
  · exact fun hs => ⟨Or.inl hs,incl hs⟩

theorem fillHalf {S : Finset (V n)} (U : Bank n) (incl : S ⊆ U.val) :
    ∃ X : Bank n, X.val ∩ U.val = S := by
  classical
  refine fill incl (le_trans (Finset.card_le_card incl) (le_of_eq U.property)) ?_
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), U.property]
  simp only [Finset.card_univ, Fintype.card_fin]
  omega

theorem chooseBit (pos : 0 < n) (a : V n) : ∃ X : Bank n, a ∈ X.val := by
  classical
  obtain ⟨X,hX⟩ := fill (S := {a}) (U := {a}) (by rfl) (by simpa) (by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp only [Finset.card_univ, Fintype.card_fin, Finset.card_singleton]
    omega)
  have hm : a ∈ X.val ∩ ({a} : Finset (V n)) := by rw [hX]; simp
  exact ⟨X,(Finset.mem_inter.mp hm).1⟩

theorem separates (pos : 0 < n) {a b : V n} (ne : a ≠ b) :
    ∃ X : Bank n, a ∈ X.val ∧ b ∉ X.val := by
  classical
  obtain ⟨X,hX⟩ := fill (S := {a}) (U := {a,b})
    (Finset.singleton_subset_iff.2 (by simp)) (by simpa) (by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
      simp only [Finset.card_univ, Fintype.card_fin, Finset.card_pair ne, Finset.card_singleton]
      omega)
  have ha : a ∈ X.val ∩ ({a,b} : Finset (V n)) := by rw [hX]; simp
  refine ⟨X,(Finset.mem_inter.mp ha).1,fun hb => ?_⟩
  have hm : b ∈ X.val ∩ ({a,b} : Finset (V n)) := by simp [hb]
  rw [hX, Finset.mem_singleton] at hm
  exact ne hm.symm

def Preserved (f : Equiv.Perm (Bank n)) (U C : Finset (V n)) : Prop :=
  ∀ X Y : Bank n, X.val ∩ U ⊆ Y.val ∩ U ↔ (f X).val ∩ C ⊆ (f Y).val ∩ C

theorem imageTop (pos : 0 < n) (f : Equiv.Perm (Bank n))
    (U : Bank n) {C : Finset (V n)} (h : Preserved f U.val C) :
    (f U).val = C := by
  classical
  have cIn : C ⊆ (f U).val := by
    intro i hi
    obtain ⟨W,hW⟩ := chooseBit pos i
    let Y := f.symm W
    have inc : Y.val ∩ U.val ⊆ U.val ∩ U.val := by
      rw [Finset.inter_self]
      exact Finset.inter_subset_right
    have trans := (h Y U).1 inc
    have yG : f Y = W := f.apply_symm_apply _
    have yi : i ∈ (f Y).val ∩ C := by rw [yG]; exact Finset.mem_inter.mpr ⟨hW,hi⟩
    exact (Finset.mem_inter.mp (trans yi)).1
  refine Finset.Subset.antisymm (fun a ha => ?_) cIn
  by_contra noA
  have bExist : ∃ b : V n, b ∉ (f U).val := by
    by_contra hn
    have inc : (Finset.univ : Finset (V n)) ⊆ (f U).val :=
      fun i _ => not_not.mp (fun hh => hn ⟨i,hh⟩)
    have card := Finset.card_le_card inc
    simp only [Finset.card_univ, Fintype.card_fin, (f U).property] at card
    omega
  obtain ⟨b,hb⟩ := bExist
  let vals := insert b ((f U).val.erase a)
  have hnew : b ∉ (f U).val.erase a := fun h => hb (Finset.mem_erase.mp h).2
  have valCard : vals.card = n := by
    dsimp [vals]
    rw [Finset.card_insert_of_notMem hnew, Finset.card_erase_of_mem ha, (f U).property]
    omega
  let W : Bank n := ⟨vals,valCard⟩
  have cW : C ⊆ W.val := by
    intro i hi
    exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun e => noA (e ▸ hi),cIn hi⟩)
  let Y := f.symm W
  have target : (f U).val ∩ C ⊆ (f Y).val ∩ C := by
    rw [show f Y = W from f.apply_symm_apply W, Finset.inter_eq_right.2 cIn,
      Finset.inter_eq_right.2 cW]
  have source := (h U Y).2 target
  have UY : U.val ⊆ Y.val := fun i hi =>
    (Finset.mem_inter.mp (source (Finset.mem_inter.mpr ⟨hi,hi⟩))).1
  have e : U = Y := Subtype.ext (Finset.eq_of_subset_of_card_le UY (by rw [U.property,Y.property]))
  have out : f U = W := (congrArg f e).trans (f.apply_symm_apply W)
  apply hb
  rw [out]
  exact Finset.mem_insert_self _ _

theorem traceEmpty (f : Equiv.Perm (Bank n)) (U W : Bank n)
    (h : Preserved f U.val W.val) (X : Bank n) :
    X.val ∩ U.val = ∅ ↔ (f X).val ∩ W.val = ∅ := by
  classical
  obtain ⟨Z,hz⟩ := fillHalf (S := ∅) W (Finset.empty_subset _)
  obtain ⟨Y,hy⟩ := fillHalf (S := ∅) U (Finset.empty_subset _)
  constructor
  · intro he
    let T := f.symm Z
    have inc : X.val ∩ U.val ⊆ T.val ∩ U.val := he ▸ Finset.empty_subset _
    have p := (h X T).1 inc
    rw [show f T = Z from f.apply_symm_apply Z, hz] at p
    exact Finset.subset_empty.mp p
  · intro he
    have inc : (f X).val ∩ W.val ⊆ (f Y).val ∩ W.val := he ▸ Finset.empty_subset _
    have p := (h X Y).2 inc
    rw [hy] at p
    exact Finset.subset_empty.mp p

theorem atomTag (pos : 0 < n) (f : Equiv.Perm (Bank n))
    (U : Bank n) {C : Finset (V n)} (h : Preserved f U.val C)
    {a : V n} (ha : a ∈ U.val) :
    ∃ b ∈ C, ∀ X : Bank n, a ∈ X.val ↔ b ∈ (f X).val := by
  classical
  have eq := imageTop pos f U h
  let W : Bank n := ⟨C,eq ▸ (f U).property⟩
  have hW : Preserved f U.val W.val := h
  obtain ⟨Xa,xa⟩ := fillHalf (S := {a}) U (Finset.singleton_subset_iff.2 ha)
  have nea : Xa.val ∩ U.val ≠ ∅ := by rw [xa]; simp
  have nel : (f Xa).val ∩ W.val ≠ ∅ := fun o => nea ((traceEmpty f U W hW Xa).2 o)
  obtain ⟨b,hb⟩ := Finset.nonempty_iff_ne_empty.2 nel
  obtain ⟨Z,z⟩ := fillHalf (S := {b}) W (Finset.singleton_subset_iff.2 (Finset.mem_inter.mp hb).2)
  let Y := f.symm Z
  have hy : (f Y).val ∩ W.val = {b} := by rw [show f Y = Z from f.apply_symm_apply Z,z]
  have small : Y.val ∩ U.val ⊆ Xa.val ∩ U.val := (hW Y Xa).2 (by
    rw [hy]
    exact Finset.singleton_subset_iff.2 hb)
  have noy : Y.val ∩ U.val ≠ ∅ := by
    intro z0
    have contradiction := (traceEmpty f U W hW Y).1 z0
    rw [hy] at contradiction
    simp at contradiction
  have same : Y.val ∩ U.val = {a} := by
    rw [xa] at small
    obtain ⟨v,hv⟩ := Finset.nonempty_iff_ne_empty.2 noy
    have ea : v = a := Finset.mem_singleton.mp (small hv)
    exact Finset.Subset.antisymm small (Finset.singleton_subset_iff.2 (ea ▸ hv))
  refine ⟨b,(Finset.mem_inter.mp hb).2,fun X => ?_⟩
  have trans := hW Y X
  rw [same,hy,Finset.singleton_subset_iff, Finset.singleton_subset_iff] at trans
  simpa only [Finset.mem_inter, ha, (Finset.mem_inter.mp hb).2, and_true] using trans


end Trace


open scoped BigOperators

variable {n : ℕ}

abbrev Visible (U : Finset (Fin (2*n))) := {a : Fin (2*n) // a ∈ U}

abbrev Tracks {U : Finset (Fin (2*n))} (e : Visible U ↪ Fin (2*n)) :=
  {f : Equiv.Perm (Bank n) // ∀ (a : Visible U) (X : Bank n),
    a.val ∈ X.val ↔ e a ∈ (f X).val}

abbrev Counted (U : Finset (Fin (2*n))) :=
  Σ e : Visible U ↪ Fin (2*n), Tracks e

private abbrev TraceIndex (U : Finset (Fin (2*n))) :=
  {s : Finset (Fin (2*n)) // s ⊆ U}

private def bankTrace (U : Finset (Fin (2*n))) (X : Bank n) : TraceIndex U :=
  ⟨X.val ∩ U, Finset.inter_subset_right⟩

private theorem bankTrace_eq_iff (U : Finset (Fin (2*n))) (X Y : Bank n) :
    bankTrace U X = bankTrace U Y ↔
      ∀ a : Visible U, a.val ∈ X.val ↔ a.val ∈ Y.val := by
  constructor
  · intro h a
    have he : X.val ∩ U = Y.val ∩ U := congrArg Subtype.val h
    have hm := Iff.of_eq (congrArg (fun s : Finset (Fin (2*n)) => a.val ∈ s) he)
    simpa only [Finset.mem_inter, a.property, and_true] using hm
  · intro h
    apply Subtype.ext
    ext a
    change a ∈ X.val ∩ U ↔ a ∈ Y.val ∩ U
    by_cases ha : a ∈ U
    · simpa only [Finset.mem_inter, ha, and_true] using h ⟨a, ha⟩
    · simp only [Finset.mem_inter, ha, and_false]

private def relabelBank (τ : Equiv.Perm (Fin (2*n))) : Equiv.Perm (Bank n) :=
  Equiv.subtypeEquiv (Equiv.finsetCongr τ) fun _ => by simp [Equiv.finsetCongr_apply]

private theorem relabelBank_mem (τ : Equiv.Perm (Fin (2*n))) (X : Bank n)
    (a : Fin (2*n)) : τ a ∈ (relabelBank τ X).val ↔ a ∈ X.val := by
  change τ a ∈ X.val.map τ.toEmbedding ↔ a ∈ X.val
  simp

private noncomputable def tracksEquiv {U : Finset (Fin (2*n))}
    (e : Visible U ↪ Fin (2*n)) :
    {g : Equiv.Perm (Bank n) // bankTrace U ∘ g = bankTrace U} ≃ Tracks e := by
  classical
  let τ := e.toEquivRange.extendSubtype
  have hτ (a : Visible U) : τ a.val = e a :=
    e.toEquivRange.extendSubtype_apply_of_mem a.val a.property
  let P := relabelBank τ
  let L : Equiv.Perm (Bank n) ≃ Equiv.Perm (Bank n) :=
    ⟨fun g => g.trans P, fun f => f.trans P.symm, by intro g; ext x; simp,
      by intro f; ext x; simp⟩
  refine Equiv.subtypeEquiv L fun g => ?_
  have hm (a : Visible U) (X : Bank n) :
      e a ∈ (L g X).val ↔ a.val ∈ (g X).val := by
    rw [← hτ a]
    exact relabelBank_mem τ (g X) a.val
  constructor
  · intro h a X
    exact ((bankTrace_eq_iff U _ _).1 (congrFun h X) a).symm.trans (hm a X).symm
  · intro h
    funext X
    exact (bankTrace_eq_iff U _ _).2 fun a => ((h a X).trans (hm a X)).symm

private theorem traceFiberCard (U : Finset (Fin (2*n))) (T : TraceIndex U)
    (hT : T.val.card ≤ n) :
    Fintype.card {X : Bank n // bankTrace U X = T} =
      (2*n-U.card).choose (n-T.val.card) := by
  let family := ((Uᶜ ∪ T.val).powersetCard n).filter (T.val ⊆ ·)
  have hmem (s : Finset (Fin (2*n))) :
      s ∈ family ↔ s.card = n ∧ s ∩ U = T.val := by
    simp only [family, Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨hsub, hcard⟩, hTs⟩
      refine ⟨hcard, Finset.Subset.antisymm ?_ ?_⟩
      · intro x hx
        obtain ⟨hxs, hxU⟩ := Finset.mem_inter.1 hx
        exact (Finset.mem_union.1 (hsub hxs)).resolve_left (fun hc => (Finset.mem_compl.1 hc) hxU)
      · intro x hx
        exact Finset.mem_inter.2 ⟨hTs hx, T.property hx⟩
    · rintro ⟨hcard, heq⟩
      refine ⟨⟨?_, hcard⟩, ?_⟩
      · intro x hx
        by_cases hu : x ∈ U
        · exact Finset.mem_union_right _ (heq ▸ Finset.mem_inter.2 ⟨hx, hu⟩)
        · exact Finset.mem_union_left _ (Finset.mem_compl.2 hu)
      · intro x hx
        have hxi : x ∈ s ∩ U := heq.symm ▸ hx
        exact (Finset.mem_inter.1 hxi).1
  let E : {X : Bank n // bankTrace U X = T} ≃ (↑family : Type) :=
    ⟨fun X => ⟨X.val.val, (hmem _).2 ⟨X.val.property, congrArg Subtype.val X.property⟩⟩,
      fun X => ⟨⟨X.val, ((hmem _).1 X.property).1⟩, Subtype.ext ((hmem _).1 X.property).2⟩,
      fun X => Subtype.ext (Subtype.ext rfl), fun X => Subtype.ext rfl⟩
  have hdis : Disjoint Uᶜ T.val :=
    Finset.disjoint_left.2 fun _ hx ht => (Finset.mem_compl.1 hx) (T.property ht)
  rw [Fintype.card_congr E, Fintype.card_coe]
  rw [Finset.card_filter_powersetCard_subset _ _ _ Finset.subset_union_right hT,
    Finset.card_union_of_disjoint hdis, Finset.card_compl, Fintype.card_fin, Nat.add_sub_cancel]

private theorem traceFiberFactorial (U : Finset (Fin (2*n))) (T : TraceIndex U) :
    (Fintype.card {X : Bank n // bankTrace U X = T}).factorial =
      ((2*n-U.card).choose (n-T.val.card)).factorial := by
  by_cases hT : T.val.card ≤ n
  · rw [traceFiberCard U T hT]
  · have hempty : IsEmpty {X : Bank n // bankTrace U X = T} := ⟨fun X => hT (by
      have ht : X.val.val ∩ U = T.val := congrArg Subtype.val X.property
      rw [← ht]
      exact (Finset.card_le_card Finset.inter_subset_left).trans_eq X.val.property)⟩
    simp [Fintype.card_eq_zero, Nat.sub_eq_zero_of_le (le_of_not_ge hT)]

private theorem traceFactorialProduct (U : Finset (Fin (2*n))) :
    (∏ T : TraceIndex U, (Fintype.card {X : Bank n // bankTrace U X = T}).factorial) =
      ∏ r ∈ Finset.range (n+1), ((Nat.choose (2*n-U.card) (n-r)).factorial) ^ (Nat.choose U.card r) := by
  let w (r : ℕ) := ((2*n-U.card).choose (n-r)).factorial
  have hmap : ∀ T ∈ U.powerset, T.card ∈ Finset.range (2*n+1) := by
    intro T _
    have ht := Finset.card_le_univ T
    simp only [Fintype.card_fin] at ht
    exact Finset.mem_range.2 (by omega)
  calc
    _ = ∏ T : TraceIndex U, w T.val.card := by
      exact Finset.prod_congr rfl fun T _ => traceFiberFactorial U T
    _ = ∏ T ∈ U.powerset, w T.card :=
      (Finset.prod_subtype (p := fun T => T ⊆ U) U.powerset
        (fun _ => Finset.mem_powerset) (fun T => w T.card)).symm
    _ = ∏ r ∈ Finset.range (2*n+1), ∏ T ∈ U.powerset with T.card = r, w r :=
      (Finset.prod_fiberwise_of_maps_to' hmap w).symm
    _ = ∏ r ∈ Finset.range (2*n+1), w r ^ (U.card.choose r) := by
      refine Finset.prod_congr rfl fun r _ => ?_
      rw [Finset.prod_const, ← Finset.powersetCard_eq_filter, Finset.card_powersetCard]
    _ = ∏ r ∈ Finset.range (n+1), w r ^ (U.card.choose r) := by
      symm
      refine Finset.prod_subset (Finset.range_mono (by omega)) fun r _ hr => ?_
      have h : n-r = 0 := by
        simp only [Finset.mem_range] at hr
        omega
      simp [w, h]

theorem tracksCard (U : Finset (Fin (2*n))) (e : Visible U ↪ Fin (2*n)) :
    Fintype.card (Tracks e) =
      ∏ r ∈ Finset.range (n+1), ((Nat.choose (2*n-U.card) (n-r)).factorial) ^ (Nat.choose U.card r) := by
  rw [← Fintype.card_congr (tracksEquiv e), DomMulAct.stabilizer_card]
  exact traceFactorialProduct U

theorem cardCounted (U : Finset (Fin (2*n))) :
    let d := 2*n-U.card
    Fintype.card (Counted U) = ((2*n).factorial / d.factorial) *
      ∏ r ∈ Finset.range (n+1), ((Nat.choose d (n-r)).factorial) ^ (Nat.choose U.card r) := by
  change Fintype.card (Σ e : Visible U ↪ Fin (2*n), Tracks e) = _
  rw [Fintype.card_sigma]
  simp_rw [tracksCard U]
  have hu : U.card ≤ 2*n := by
    simpa only [Fintype.card_fin] using Finset.card_le_univ U
  rw [Finset.sum_const, Nat.nsmul_eq_mul, Finset.card_univ, Fintype.card_embedding_eq,
    Fintype.card_fin, Fintype.card_coe, Nat.descFactorial_eq_div hu]



abbrev Labels (n : ℕ) := Fin (2*n)
abbrev Context {n : ℕ} (F : Finset (Bank n)) := {s : Bank n // s ∈ F}
abbrev Side (n : ℕ) := Bank n → Finset (Labels n)
abbrev Code {n : ℕ} (F : Finset (Bank n)) :=
  Side n × Side n × (Context F → Finset (Labels n))

variable {n : ℕ} {F : Finset (Bank n)}

def Good (F : Finset (Bank n)) (code : Code F) : Prop :=
  (∀ S T : Bank n, (∃ j : Labels n, j ∉ S.val ∧ j ∉ T.val) ↔
    ∃ j, j ∈ code.1 S ∧ j ∈ code.2.1 T) ∧
  (∀ S T : Bank n, ∀ R : Context F,
    (∃ j : Labels n, j ∉ S.val ∧ j ∉ T.val ∧ j ∉ R.val.val) ↔
      ∃ j, j ∈ code.1 S ∧ j ∈ code.2.1 T ∧ j ∈ code.2.2 R)

def seen (F : Finset (Bank n)) : Finset (Labels n) :=
  F.biUnion fun U => (bankCompl U).val

abbrev Seen (F : Finset (Bank n)) := {a : Labels n // a ∈ seen F}

def allows (f : Equiv.Perm (Bank n)) (e : Seen F ↪ Labels n) : Prop :=
  ∀ (a : Seen F) (X : Bank n), a.val ∈ X.val ↔ e a ∈ (f X).val

def encode (F : Finset (Bank n)) (f : Equiv.Perm (Bank n)) : Code F :=
  (fun S => (f (bankCompl S)).val,
   fun T => (bankCompl (f T)).val,
   fun R => (f (bankCompl R.val)).val)

theorem notMemberCompl (X : Bank n) (j : Labels n) :
    j ∉ (bankCompl X).val ↔ j ∈ X.val := by
  classical
  simp [bankCompl_val]

theorem subsetTrace {A B U : Finset (Labels n)} :
    A ∩ U ⊆ B ∩ U ↔ ¬ ∃ j, j ∈ A ∧ j ∉ B ∧ j ∈ U := by
  classical
  constructor
  · rintro inc ⟨j,a,b,u⟩
    exact b (Finset.mem_inter.mp (inc (Finset.mem_inter.mpr ⟨a,u⟩))).1
  · intro no j hj
    obtain ⟨a,u⟩ := Finset.mem_inter.mp hj
    exact Finset.mem_inter.mpr ⟨not_not.mp (fun b => no ⟨j,a,b,u⟩),u⟩

theorem preservedBy {code : Code F} (h : Good F code) (f : Equiv.Perm (Bank n))
    (a : ∀ X, code.1 (bankCompl X) = (f X).val)
    (b : ∀ Y, code.2.1 Y = (bankCompl (f Y)).val) (R : Context F) :
    Trace.Preserved f (bankCompl R.val).val (code.2.2 R) := by
  classical
  intro X Y
  rw [subsetTrace, subsetTrace]
  have he := h.2 (bankCompl X) Y R
  rw [a X,b Y] at he
  simpa only [notMemberCompl, bankCompl_val, Finset.mem_compl, not_not] using he.not

theorem seenAcross (R : Context F) :
    (bankCompl R.val).val ⊆ seen F := by
  intro i hi
  exact Finset.mem_biUnion.2 ⟨R.val,R.property,hi⟩

theorem embeddingFor (pos : 0 < n) (f : Equiv.Perm (Bank n))
    (C : Context F → Finset (Labels n))
    (h : ∀ R, Trace.Preserved f (bankCompl R.val).val (C R)) :
    ∃ e : Seen F ↪ Labels n, allows f e := by
  classical
  have witnesses (a : Seen F) : ∃ j : Labels n, ∀ X : Bank n,
      a.val ∈ X.val ↔ j ∈ (f X).val := by
    obtain ⟨U,hU,ha⟩ := Finset.mem_biUnion.mp a.property
    obtain ⟨j,_,flags⟩ := Trace.atomTag pos f (bankCompl U) (h ⟨U,hU⟩) ha
    exact ⟨j,flags⟩
  choose tag htag using witnesses
  have inj : Function.Injective tag := by
    intro a b same
    apply Subtype.ext
    by_contra ne
    obtain ⟨X,pre,notB⟩ := Trace.separates pos ne
    exact notB ((htag b X).2 (same ▸ (htag a X).1 pre))
  exact ⟨⟨tag,inj⟩,htag⟩

theorem uniqueEmbedding (pos : 0 < n) (f : Equiv.Perm (Bank n))
    {a b : Seen F ↪ Labels n} (ha : allows f a) (hb : allows f b) : a = b := by
  classical
  apply Function.Embedding.ext
  intro j
  by_contra ne
  obtain ⟨X,yes,no⟩ := Trace.separates pos ne
  have aImage : a j ∈ (f (f.symm X)).val := by simpa only [Equiv.apply_symm_apply] using yes
  have bImage := (hb j (f.symm X)).1 ((ha j (f.symm X)).2 aImage)
  exact no (by simpa only [Equiv.apply_symm_apply] using bImage)

theorem classify (pos : 0 < n) {code : Code F} (h : Good F code) :
    ∃ (f : Equiv.Perm (Bank n)) (e : Seen F ↪ Labels n), allows f e ∧ encode F f = code := by
  classical
  have folded : PairExact (code.1 ∘ bankCompl) (code.2.1 ∘ bankCompl) := by
    intro X Y
    simpa only [Function.comp_apply, Finset.Nonempty, Finset.mem_inter, notMemberCompl]
      using h.1 (bankCompl X) (bankCompl Y)
  obtain ⟨f,a,b⟩ := pairRigidity folded
  have bb (Y : Bank n) : code.2.1 Y = (bankCompl (f Y)).val := by
    simpa only [Function.comp_apply, bankCompl_involutive Y] using b (bankCompl Y)
  have align (R : Context F) := preservedBy h f a bb R
  obtain ⟨e,he⟩ := embeddingFor pos f code.2.2 align
  refine ⟨f,e,he,Prod.ext ?_ (Prod.ext ?_ ?_)⟩
  · funext S
    simpa only [encode, Function.comp_apply, bankCompl_involutive S] using (a (bankCompl S)).symm
  · funext Y
    exact (bb Y).symm
  · funext R
    exact Trace.imageTop pos f (bankCompl R.val) (align R)

theorem atSeenImage (f : Equiv.Perm (Bank n)) {e : Seen F ↪ Labels n} (h : allows f e)
    {U : Bank n} (inc : U.val ⊆ seen F) {b : Labels n} (hb : b ∈ (f U).val) :
    ∃ a : Seen F, a.val ∈ U.val ∧ e a = b := by
  classical
  let emb : {u : Labels n // u ∈ U.val} ↪ Labels n :=
    ⟨fun a => e ⟨a.val,inc a.property⟩, fun _ _ eq => Subtype.ext (congrArg (fun s : Seen F => s.val) (e.injective eq))⟩
  let im := U.val.attach.map emb
  have sub : im ⊆ (f U).val := by
    intro j hj
    obtain ⟨u,_,rfl⟩ := Finset.mem_map.1 hj
    exact (h ⟨u.val,inc u.property⟩ U).1 u.property
  have size : im.card = (f U).val.card := by
    simp only [im,Finset.card_map,Finset.card_attach,U.property,(f U).property]
  have eq : im = (f U).val := Finset.eq_of_subset_of_card_le sub (le_of_eq size.symm)
  have inIm : b ∈ im := eq ▸ hb
  obtain ⟨a,_,same⟩ := Finset.mem_map.1 inIm
  exact ⟨⟨a.val,inc a.property⟩,a.property,same⟩

theorem encodeExact (f : Equiv.Perm (Bank n)) {e : Seen F ↪ Labels n} (h : allows f e) :
    Good F (encode F f) := by
  classical
  constructor
  · intro S T
    have pair := pairExactOfPerm f (bankCompl S) (bankCompl T)
    simpa only [encode, Finset.Nonempty, Finset.mem_inter, bankCompl_val,
      Finset.mem_compl, bankCompl_involutive T] using pair
  · intro S T R
    let U := bankCompl R.val
    have incl := seenAcross R
    change (∃ j : Labels n, j ∉ S.val ∧ j ∉ T.val ∧ j ∉ R.val.val) ↔
      ∃ j, j ∈ (f (bankCompl S)).val ∧ j ∈ (bankCompl (f T)).val ∧ j ∈ (f U).val
    simp only [bankCompl_val, Finset.mem_compl]
    constructor
    · rintro ⟨j,s,t,r⟩
      have inU : j ∈ U.val := by simpa only [U,bankCompl_val,Finset.mem_compl] using r
      let a : Seen F := ⟨j,incl inU⟩
      refine ⟨e a,(h a (bankCompl S)).1 ?_,fun no => t ((h a T).2 no),(h a U).1 inU⟩
      simpa only [a,bankCompl_val,Finset.mem_compl] using s
    · rintro ⟨j,s,t,r⟩
      obtain ⟨a,inU,rfl⟩ := atSeenImage f h incl r
      refine ⟨a.val,?_,fun yes => t ((h a T).1 yes),?_⟩
      · simpa only [bankCompl_val,Finset.mem_compl] using (h a (bankCompl S)).2 s
      · simpa only [U,bankCompl_val,Finset.mem_compl] using inU

theorem encodeInjective (F : Finset (Bank n)) : Function.Injective (encode F) := by
  intro f g eq
  apply Equiv.ext
  intro X
  have val : (f X).val = (g X).val := by
    have same := congrArg (fun c : Code F => c.1 (bankCompl X)) eq
    simpa only [encode,bankCompl_involutive X] using same
  exact Subtype.ext val

theorem unseen_eq (F : Finset (Bank n)) :
    ((Finset.univ : Finset (Labels n)) \ seen F) =
      Finset.univ.filter (fun j : Labels n => ∀ R ∈ F, j ∈ R.val) := by
  classical
  ext i
  simp only [Finset.mem_sdiff,Finset.mem_filter,Finset.mem_univ,true_and,seen,
    Finset.mem_biUnion,bankCompl_val,Finset.mem_compl]
  push Not
  rfl



open scoped BigOperators

variable {n : ℕ}

def packageCode (F : Finset (Bank n)) : Counted (seen F) → {z : Code F // Good F z}
  | ⟨_, ⟨f,h⟩⟩ => ⟨encode F f, encodeExact f h⟩

theorem packageInjective (pos : 0 < n) (F : Finset (Bank n)) :
    Function.Injective (packageCode F) := by
  rintro ⟨e,x⟩ ⟨g,y⟩ eq
  have eqf : x.val = y.val := encodeInjective F (congrArg Subtype.val eq)
  have yg : allows x.val g := by rw [eqf]; exact y.property
  have eqe : e = g := uniqueEmbedding pos x.val x.property yg
  subst g
  have inf : x = y := Subtype.ext eqf
  rw [inf]

theorem packageSurjective (pos : 0 < n) (F : Finset (Bank n)) :
    Function.Surjective (packageCode F) := by
  intro z
  obtain ⟨f,e,allows,eq⟩ := classify pos z.property
  exact ⟨⟨e,⟨f,allows⟩⟩,Subtype.ext eq⟩

noncomputable def packageEquiv (pos : 0 < n) (F : Finset (Bank n)) :
    Counted (seen F) ≃ {z : Code F // Good F z} :=
  Equiv.ofBijective (packageCode F) ⟨packageInjective pos F,packageSurjective pos F⟩

noncomputable def goodCodes (F : Finset (Bank n)) : Finset (Code F) := by
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  exact Finset.univ.filter (Good F)

noncomputable def hidden (F : Finset (Bank n)) : ℕ := by
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  exact (Finset.univ.filter (fun j : Labels n => ∀ R ∈ F, j ∈ R.val)).card

theorem hidden_eq (F : Finset (Bank n)) : hidden F = 2*n-(seen F).card := by
  classical
  have apart : ((Finset.univ : Finset (Labels n)) \ seen F) =
      Finset.univ.filter (fun j : Labels n => ∀ R ∈ F, j ∈ R.val) := unseen_eq F
  have es : hidden F = ((Finset.univ : Finset (Labels n)) \ seen F).card := by
    rw [apart]
    unfold hidden
    congr 1
    apply Finset.ext
    simp [Finset.mem_filter]
  rw [es,Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  simp only [Finset.card_univ,Fintype.card_fin]

theorem countGood (pos : 0 < n) (F : Finset (Bank n)) :
    (goodCodes F).card =
      ((2*n).factorial / (hidden F).factorial) *
      ∏ r ∈ Finset.range (n+1), (((hidden F).choose (n-r)).factorial) ^
        ((2*n-hidden F).choose r) := by
  classical
  have spec (z : Code F) : z ∈ goodCodes F ↔ Good F z := by
    simp [goodCodes]
  let equiv : (↑(goodCodes F) : Type) ≃ {z : Code F // Good F z} :=
    ⟨fun z => ⟨z.val,(spec z.val).1 z.property⟩,
      fun z => ⟨z.val,(spec z.val).2 z.property⟩,
      fun _ => rfl,fun _ => rfl⟩
  have result : (goodCodes F).card = Fintype.card (Counted (seen F)) := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr (equiv.trans (packageEquiv pos F).symm)
  have subset : (seen F).card ≤ 2*n := by
    simpa only [Fintype.card_fin] using Finset.card_le_univ (seen F)
  have seenCard : 2*n - hidden F = (seen F).card := by rw [hidden_eq]; omega
  rw [result,seenCard,hidden_eq]
  exact cardCounted (seen F)


end PEqualNP.Outside.L_lib_2467

theorem PEqualNP.Outside.L_lib_2467 : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ k : Nat,
  let n := k+1
  let p := 2*n
  let Bank := {s : Finset (Fin p) // s.card = n}
  ∀ F : Finset Bank,
    let Context := {s : Bank // s ∈ F}
    let Side := Bank → Finset (Fin p)
    let Test := Context → Finset (Fin p)
    let exact := fun (code : Side × Side × Test) =>
      let A := code.1
      let B := code.2.1
      let C := code.2.2
      (∀ S T, (∃ j : Fin p, j ∉ S.val ∧ j ∉ T.val) ↔
        ∃ j, j ∈ A S ∧ j ∈ B T) ∧
      (∀ S T (R : Context), (∃ j : Fin p, j ∉ S.val ∧ j ∉ T.val ∧ j ∉ R.val.val) ↔
        ∃ j, j ∈ A S ∧ j ∈ B T ∧ j ∈ C R)
    let d := (Finset.univ.filter (fun j : Fin p => ∀ R ∈ F, j ∈ R.val)).card
    (Finset.univ.filter exact).card =
      (p.factorial / d.factorial) *
        ∏ r ∈ Finset.range (n+1), ((Nat.choose d (n-r)).factorial) ^ (Nat.choose (p-d) r)) := by
  dsimp only
  intro k F
  have h := PEqualNP.Outside.L_lib_2467.countGood (n := k+1) (by omega) F
  unfold PEqualNP.Outside.L_lib_2467.goodCodes PEqualNP.Outside.L_lib_2467.hidden
    PEqualNP.Outside.L_lib_2467.Good at h
  convert h using 1

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Finite

import Mathlib.Data.Nat.Choose.Central
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace PEqualNP.Outside.L_pcx_584


namespace ParityLattice

def Closed {α : Type} [DecidableEq α] (F : Finset (Finset α)) :=
  F.Nonempty ∧ ∀ X ∈ F, ∀ Y ∈ F, X ∩ Y ∈ F ∧ X ∪ Y ∈ F

lemma intersections {α : Type} [DecidableEq α] {F : Finset (Finset α)} (cl : Closed F)
    {H : Finset (Finset α)} (hn : H.Nonempty) (sub : H ⊆ F) :
    ∃ U ∈ F, ∀ i, i ∈ U ↔ ∀ V ∈ H, i ∈ V := by
  classical
  induction H using Finset.induction_on with
  | empty => simp at hn
  | @insert a H na ih =>
    have af := sub (Finset.mem_insert_self a H)
    by_cases he : H.Nonempty
    · obtain ⟨B,bf,rep⟩ := ih he (fun x hx => sub (Finset.mem_insert_of_mem hx))
      refine ⟨a ∩ B,(cl.2 a af B bf).1,?_⟩
      intro i
      simp only [Finset.mem_inter,rep,Finset.forall_mem_insert]
    · have h := Finset.not_nonempty_iff_eq_empty.mp he
      subst H
      exact ⟨a,af,by simp⟩

lemma unions {α : Type} [DecidableEq α] {F : Finset (Finset α)} (cl : Closed F)
    {H : Finset (Finset α)} (hn : H.Nonempty) (sub : H ⊆ F) :
    ∃ U ∈ F, ∀ i, i ∈ U ↔ ∃ V ∈ H, i ∈ V := by
  classical
  induction H using Finset.induction_on with
  | empty => simp at hn
  | @insert a H na ih =>
    have af := sub (Finset.mem_insert_self a H)
    by_cases he : H.Nonempty
    · obtain ⟨B,bf,rep⟩ := ih he (fun x hx => sub (Finset.mem_insert_of_mem hx))
      refine ⟨a ∪ B,(cl.2 a af B bf).2,?_⟩
      intro i
      simp only [Finset.mem_union,rep,Finset.exists_mem_insert]
    · have h := Finset.not_nonempty_iff_eq_empty.mp he
      subst H
      exact ⟨a,af,by simp⟩


theorem profile_pair {α : Type} [DecidableEq α] {F : Finset (Finset α)}
    (closed : Closed F) (c : Nat) (parity : ∀ X ∈ F, X.card % 2 = c)
    {i : α} (hin : ∃ X ∈ F, i ∈ X) (hout : ∃ X ∈ F, i ∉ X) :
    ∃ j : α, j ≠ i ∧ ∀ X ∈ F, i ∈ X ↔ j ∈ X := by
  classical
  let P := F.filter (i ∈ ·)
  let Q := F.filter (i ∉ ·)
  obtain ⟨X, hX, hi⟩ := hin
  obtain ⟨Y, hY, hni⟩ := hout
  have p : P.Nonempty := ⟨X, Finset.mem_filter.mpr ⟨hX, hi⟩⟩
  have q : Q.Nonempty := ⟨Y, Finset.mem_filter.mpr ⟨hY, hni⟩⟩
  obtain ⟨A, hA, mA⟩ := intersections closed p (Finset.filter_subset _ _)
  obtain ⟨B, hB, mB⟩ := unions closed q (Finset.filter_subset _ _)
  have ia : i ∈ A := (mA i).2 (fun _ h => (Finset.mem_filter.mp h).2)
  have ib : i ∉ B := by
    rintro h
    obtain ⟨Z, hZ, h⟩ := (mB i).1 h
    exact (Finset.mem_filter.mp hZ).2 h
  have ix : i ∈ A \ B := Finset.mem_sdiff.mpr ⟨ia, ib⟩
  have card := Finset.card_sdiff_add_card_inter A B
  have pA := parity A hA
  have pAB := parity _ (closed.2 A hA B hB).1
  have hbig : 1 < (A \ B).card := by
    have hp := Finset.card_pos.mpr ⟨i, ix⟩
    omega
  obtain ⟨j, hj, hne⟩ := Finset.exists_mem_ne hbig i
  have pair := Finset.mem_sdiff.mp hj
  refine ⟨j, hne, ?_⟩
  intro Z hZ
  constructor
  · intro h
    exact (mA j).1 pair.1 Z (Finset.mem_filter.mpr ⟨hZ, h⟩)
  · intro hjZ
    by_contra hiZ
    exact pair.2 ((mB j).2 ⟨Z, Finset.mem_filter.mpr ⟨hZ, hiZ⟩, hjZ⟩)

end ParityLattice


namespace ParityLattice

variable {α : Type} [DecidableEq α]

def layer (F : Finset (Finset α)) (w : Nat) := F.filter (fun X => X.card = w)

def Lattice (F : Finset (Finset α)) :=
  ∀ X ∈ F, ∀ Y ∈ F, X ∩ Y ∈ F ∧ X ∪ Y ∈ F

theorem pairs_cover (q : Nat) (A : Finset α) (F : Finset (Finset α))
    (hA : A.card = 2*q) (cl : Lattice F)
    (hF : ∀ X ∈ F, X ⊆ A ∧ X.card % 2 = 0) :
    ∃ P : Finset (Finset α), P.card = q ∧
      (∀ e ∈ P, e ⊆ A ∧ e.card = 2) ∧
      (∀ e ∈ P, ∀ f ∈ P, e ≠ f → Disjoint e f) ∧
      (∀ x ∈ A, ∃ e ∈ P, x ∈ e) ∧
      ∀ X ∈ F, ∀ e ∈ P, e ⊆ X ∨ Disjoint e X := by
  classical
  induction q generalizing A F with
  | zero =>
    have h : A = ∅ := Finset.card_eq_zero.mp (by omega)
    exact ⟨∅,by simp,by simp,by simp,by simp [h],by simp⟩
  | succ q ih =>
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
    let G := insert A (insert ∅ F)
    have memG (X : Finset α) : X ∈ G ↔ X = A ∨ X = ∅ ∨ X ∈ F := by simp [G]
    have gsub {X : Finset α} (xG : X ∈ G) : X ⊆ A := by
      rcases (memG _).mp xG with rfl|rfl|h
      · exact Finset.Subset.rfl
      · exact Finset.empty_subset _
      · exact (hF _ h).1
    have gpar : ∀ X ∈ G, X.card % 2 = 0 := by
      intro X hx
      rcases (memG _).mp hx with rfl|rfl|h
      · omega
      · simp
      · exact (hF _ h).2
    have cG : Closed G := by
      refine ⟨⟨A,(memG _).2 (Or.inl rfl)⟩,?_⟩
      intro X hx Y hy
      have xs := gsub hx
      have ys := gsub hy
      rcases (memG _).mp hx with rfl|rfl|xF
      · simpa [Finset.inter_eq_right.mpr ys,Finset.union_eq_left.mpr ys] using
          And.intro hy ((memG _).2 (Or.inl rfl))
      · simpa using And.intro ((memG ∅).2 (Or.inr (Or.inl rfl))) hy
      rcases (memG _).mp hy with rfl|rfl|yF
      · simpa [Finset.inter_eq_left.mpr xs,Finset.union_eq_right.mpr xs] using
          And.intro hx ((memG _).2 (Or.inl rfl))
      · simpa using And.intro ((memG ∅).2 (Or.inr (Or.inl rfl))) hx
      exact ⟨(memG _).2 (Or.inr (Or.inr (cl _ xF _ yF).1)),
        (memG _).2 (Or.inr (Or.inr (cl _ xF _ yF).2))⟩
    obtain ⟨t, ht, hp⟩ := profile_pair cG 0 gpar
      ⟨A,(memG _).2 (Or.inl rfl),hi⟩ ⟨∅,(memG _).2 (Or.inr (Or.inl rfl)),by simp⟩
    let b : Finset α := {i,t}
    have bc : b.card = 2 := by simp [b,Ne.symm ht]
    have bi : i ∈ b := by simp [b]
    have bs : b ⊆ A := by
      exact Finset.insert_subset hi (Finset.singleton_subset_iff.mpr
        ((hp A ((memG _).2 (Or.inl rfl))).mp hi))
    have respect (X : Finset α) (hx : X ∈ F) : b ⊆ X ∨ Disjoint b X := by
      have e := hp X ((memG _).2 (Or.inr (Or.inr hx)))
      by_cases h : i ∈ X
      · exact Or.inl (Finset.insert_subset h (Finset.singleton_subset_iff.mpr (e.mp h)))
      · right; exact Finset.disjoint_left.mpr (by
          intro x hx1 hx2
          rcases (Finset.mem_insert.mp hx1) with rfl|h2
          · exact h hx2
          · exact h (e.mpr ((Finset.mem_singleton.mp h2) ▸ hx2)))
    let A' := A \ b
    let F' := F.image (fun X => X \ b)
    have ac : A'.card = 2*q := by
      have z := Finset.card_sdiff_add_card_eq_card bs
      dsimp [A']; omega
    have cf : Lattice F' := by
      intro X hx Y hy
      obtain ⟨X,xF,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨Y,yF,rfl⟩ := Finset.mem_image.mp hy
      constructor
      · refine Finset.mem_image.mpr ⟨X∩Y,(cl _ xF _ yF).1,?_⟩
        ext z; simp; tauto
      · refine Finset.mem_image.mpr ⟨X∪Y,(cl _ xF _ yF).2,?_⟩
        ext z; simp; tauto
    have prop : ∀ X ∈ F', X ⊆ A' ∧ X.card % 2 = 0 := by
      rintro _ hx
      obtain ⟨X,xF,rfl⟩ := Finset.mem_image.mp hx
      refine ⟨fun z hz => Finset.mem_sdiff.mpr
        ⟨(hF X xF).1 (Finset.mem_sdiff.mp hz).1,(Finset.mem_sdiff.mp hz).2⟩,?_⟩
      have even := (hF _ xF).2
      rcases respect X xF with h|h
      · have z := Finset.card_sdiff_add_card_eq_card h; omega
      · rwa [Finset.sdiff_eq_self_of_disjoint h.symm]
    obtain ⟨P,size,edges,sep,allx,hits⟩ := ih A' F' ac cf prop
    have sepB {e : Finset α} (he : e ∈ P) : Disjoint e b :=
      Finset.disjoint_left.mpr (fun z hz => (Finset.mem_sdiff.mp ((edges _ he).1 hz)).2)
    have bn : b ∉ P := by
      intro hb
      exact Finset.disjoint_left.mp (sepB hb) bi bi
    refine ⟨insert b P,by simp [bn,size],?_,?_,?_,?_⟩
    · intro e he
      rcases Finset.mem_insert.mp he with rfl|he
      · exact ⟨bs,bc⟩
      · exact ⟨(edges _ he).1.trans (Finset.sdiff_subset), (edges _ he).2⟩
    · intro e he f hf ne
      rcases Finset.mem_insert.mp he with rfl|he <;> rcases Finset.mem_insert.mp hf with rfl|hf
      · exact (ne rfl).elim
      · exact (sepB hf).symm
      · exact sepB he
      · exact sep _ he _ hf ne
    · intro x hx
      by_cases xb : x ∈ b
      · exact ⟨b,Finset.mem_insert_self _ _,xb⟩
      · obtain ⟨e,he,xe⟩ := allx x (Finset.mem_sdiff.mpr ⟨hx,xb⟩)
        exact ⟨e,Finset.mem_insert_of_mem he,xe⟩
    · intro X hx e he
      rcases Finset.mem_insert.mp he with rfl|he
      · exact respect X hx
      · rcases hits (X \ b) (Finset.mem_image_of_mem _ hx) e he with incl|dis
        · exact Or.inl (incl.trans Finset.sdiff_subset)
        · exact Or.inr (Finset.disjoint_left.mpr (fun z ze zx =>
            Finset.disjoint_left.mp dis ze (Finset.mem_sdiff.mpr
              ⟨zx,Finset.disjoint_left.mp (sepB he) ze⟩)))

theorem proper_implication (A : Finset α) (hA : 2 ≤ A.card) (F : Finset (Finset α))
    (cl : Lattice F) (sF : ∀ X ∈ F, X ⊆ A) (proper : F ≠ A.powerset) :
    ∃ i ∈ A, ∃ k ∈ A, i ≠ k ∧ ∀ X ∈ F, i ∈ X → k ∈ X := by
  classical
  by_contra! h
  have single (i : α) (hi : i ∈ A) : {i} ∈ F := by
    let P := F.filter (i ∈ ·)
    obtain ⟨k,hk,hki⟩ := Finset.exists_mem_ne (show 1 < A.card by omega) i
    obtain ⟨X,hX,iX,_⟩ := h i hi k hk (Ne.symm hki)
    obtain ⟨U,hU,hU'⟩ := intersections ⟨⟨X,hX⟩,cl⟩
      (show P.Nonempty from ⟨X,Finset.mem_filter.mpr ⟨hX,iX⟩⟩) (Finset.filter_subset _ _)
    convert hU using 1
    ext k
    simp only [Finset.mem_singleton]
    constructor
    · rintro rfl; exact (hU' _).2 (fun _ hz => (Finset.mem_filter.mp hz).2)
    · intro ku
      by_contra ne
      obtain ⟨Y,hy,iy,nky⟩ := h i hi k (sF U hU ku) (Ne.symm ne)
      exact nky ((hU' k).1 ku Y (Finset.mem_filter.mpr ⟨hy,iy⟩))
  have emp : ∅ ∈ F := by
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
    obtain ⟨k,hk,ne⟩ := Finset.exists_mem_ne (show 1 < A.card by omega) i
    have e := (cl _ (single i hi) _ (single k hk)).1
    simpa [Finset.singleton_inter_of_notMem,Ne.symm ne] using e
  apply proper
  ext X
  rw [Finset.mem_powerset]
  refine ⟨sF X,?_⟩
  induction X using Finset.induction_on with
  | empty => intro _; exact emp
  | @insert x X hx ih =>
    intro hs
    simpa using (cl _ (single x (hs (Finset.mem_insert_self _ _))) _
      (ih (Finset.Subset.trans (Finset.subset_insert _ _) hs))).2

theorem proper_middle (A : Finset α) (hA : 2 ≤ A.card) (F : Finset (Finset α))
    (cl : Lattice F) (sF : ∀ X ∈ F, X ⊆ A) (proper : F ≠ A.powerset)
    (j : Nat) (hj : 0 < j) :
    (layer F j).card + (A.card-2).choose (j-1) ≤ A.card.choose j := by
  classical
  obtain ⟨i,hi,k,hk,ne,imp⟩ := proper_implication A hA F cl sF proper
  let R := (A.erase k).erase i
  let D := R.powersetCard (j-1)
  let E := D.image (insert i)
  have iA : i ∈ A.erase k := Finset.mem_erase.mpr ⟨ne,hi⟩
  have cardR : R.card = A.card-2 := by
    simp only [R,Finset.card_erase_of_mem iA,Finset.card_erase_of_mem hk]; omega
  have form {X : Finset α} (hX : X ∈ D) :
      i ∉ X ∧ k ∉ X ∧ X ⊆ A ∧ X.card = j-1 := by
    obtain ⟨sub,sz⟩ := Finset.mem_powersetCard.mp hX
    exact ⟨fun hx => Finset.notMem_erase _ _ (sub hx),
      fun hx => Finset.notMem_erase _ _ (Finset.mem_erase.mp (sub hx)).2,
      fun x hx => (Finset.mem_erase.mp (Finset.mem_erase.mp (sub hx)).2).2,sz⟩
  have esize : E.card = (A.card-2).choose (j-1) := by
    change (D.image (insert i)).card = _
    rw [Finset.card_image_of_injOn,Finset.card_powersetCard,cardR]
    intro X hX Y hY eq
    have h := congrArg (fun Z : Finset α => Z.erase i) eq
    simpa [(form hX).1,(form hY).1] using h
  have sep : Disjoint (layer F j) E := by
    apply Finset.disjoint_left.mpr
    intro X hf he
    obtain ⟨Y,hy,rfl⟩ := Finset.mem_image.mp he
    have kY := imp _ (Finset.mem_filter.mp hf).1 (Finset.mem_insert_self _ _)
    exact (form hy).2.1 ((Finset.mem_insert.mp kY).resolve_left (Ne.symm ne))
  have sub : layer F j ∪ E ⊆ A.powersetCard j := by
    intro X hx
    rcases Finset.mem_union.mp hx with h|h
    · exact Finset.mem_powersetCard.mpr ⟨sF _ (Finset.mem_filter.mp h).1,(Finset.mem_filter.mp h).2⟩
    · obtain ⟨Y,hy,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨ni,_,inc,sz⟩ := form hy
      refine Finset.mem_powersetCard.mpr ⟨Finset.insert_subset hi inc,?_⟩
      rw [Finset.card_insert_of_notMem ni,sz]; omega
  simpa only [Finset.card_union_of_disjoint sep,esize,Finset.card_powersetCard]
    using Finset.card_le_card sub

theorem cube_coordinates (A : Finset α) (F P : Finset (Finset α))
    (cl : Lattice F) (sub : ∀ X ∈ F, X ⊆ A)
    (edges : ∀ e ∈ P, e ⊆ A ∧ e.card = 2)
    (sep : ∀ e ∈ P, ∀ f ∈ P, e ≠ f → Disjoint e f)
    (covers : ∀ x ∈ A, ∃ e ∈ P, x ∈ e)
    (respects : ∀ X ∈ F, ∀ e ∈ P, e ⊆ X ∨ Disjoint e X) :
    ∃ G : Finset (Finset (Finset α)), (∀ Y ∈ G, Y ⊆ P) ∧ Lattice G ∧
      F.card = G.card ∧ ∀ j, (layer F (2*j)).card = (layer G j).card := by
  classical
  let bits (X : Finset α) := P.filter (fun e => e ⊆ X)
  have decode {X : Finset α} (hx : X ∈ F) : (bits X).biUnion id = X := by
    ext x
    constructor
    · intro h; obtain ⟨e,he,xe⟩ := Finset.mem_biUnion.mp h
      exact (Finset.mem_filter.mp he).2 xe
    · intro h
      obtain ⟨e,he,xe⟩ := covers x (sub X hx h)
      exact Finset.mem_biUnion.mpr ⟨e,Finset.mem_filter.mpr ⟨he,
        (respects X hx e he).resolve_right (fun d => Finset.disjoint_left.mp d xe h)⟩,xe⟩
  have inj : Set.InjOn bits (↑F) := by
    intro X hx Y hy eq
    rw [← decode hx,← decode hy,eq]
  have sz {X : Finset α} (hx : X ∈ F) : X.card = 2 * (bits X).card := by
    calc
      X.card = ((bits X).biUnion id).card := congrArg Finset.card (decode hx).symm
      _ = ∑ e ∈ bits X, e.card := by
        apply Finset.card_biUnion
        intro e he f hf ne
        exact sep _ (Finset.mem_filter.mp he).1 _ (Finset.mem_filter.mp hf).1 ne
      _ = ∑ _e ∈ bits X, 2 := Finset.sum_congr rfl
        (fun e he => (edges _ (Finset.mem_filter.mp he).1).2)
      _ = _ := by simp [mul_comm]
  refine ⟨F.image bits, ?_, ?_, (Finset.card_image_of_injOn inj).symm,?_⟩
  · intro Y hY
    obtain ⟨X,_,rfl⟩ := Finset.mem_image.mp hY
    exact Finset.filter_subset _ _
  · intro U hU V hV
    obtain ⟨X,hX,rfl⟩ := Finset.mem_image.mp hU
    obtain ⟨Y,hY,rfl⟩ := Finset.mem_image.mp hV
    constructor
    · refine Finset.mem_image.mpr ⟨_,(cl _ hX _ hY).1,?_⟩
      ext e
      simp [bits,Finset.subset_inter_iff]; tauto
    · refine Finset.mem_image.mpr ⟨_,(cl _ hX _ hY).2,?_⟩
      ext e
      simp only [bits,Finset.mem_filter,Finset.mem_union]
      constructor
      · rintro ⟨he,hs⟩
        rcases respects X hX e he with yes|no
        · exact Or.inl ⟨he,yes⟩
        · exact Or.inr ⟨he,fun x hx => (Finset.mem_union.mp (hs hx)).resolve_left
            (Finset.disjoint_left.mp no hx)⟩
      · rintro (⟨he,hx⟩|⟨he,hy⟩)
        · exact ⟨he,hx.trans Finset.subset_union_left⟩
        · exact ⟨he,hy.trans Finset.subset_union_right⟩
  · intro j
    have eq : (layer F (2*j)).image bits = layer (F.image bits) j := by
      ext Y
      constructor
      · intro h; obtain ⟨X,hX,rfl⟩ := Finset.mem_image.mp h
        obtain ⟨hf,hc⟩ := Finset.mem_filter.mp hX
        exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hf,by have := sz hf; omega⟩
      · intro h
        obtain ⟨hi,hc⟩ := Finset.mem_filter.mp h
        obtain ⟨X,hX,rfl⟩ := Finset.mem_image.mp hi
        exact Finset.mem_image.mpr ⟨X,Finset.mem_filter.mpr ⟨hX,by rw [sz hX,hc]⟩,rfl⟩
    rw [← eq, Finset.card_image_of_injOn]
    exact inj.mono (fun x hx => (Finset.mem_filter.mp hx).1)


theorem slice_stats (q : Nat) (hq : 2 ≤ q) (F : Finset (Finset (Fin (2*q))))
    (cl : Lattice F) (par : ∀ X ∈ F, X.card % 2 = 0) :
    ((if F.card=2^q then 0 else (q-2).choose (q/2-1)) +
      (layer F (2*(q/2))).card ≤ q.choose (q/2)) ∧
      (F.card=2^q → ∀ j, (layer F (2*j)).card = q.choose j) := by
  classical
  obtain ⟨P,pc,edges,sep,cover,hits⟩ := pairs_cover q Finset.univ F
    (by simp) cl (fun X hx => ⟨Finset.subset_univ _,par X hx⟩)
  obtain ⟨G,sub,lat,cc,sl⟩ := cube_coordinates Finset.univ F P cl
    (fun X _ => Finset.subset_univ _) edges sep cover hits
  have sub' : G ⊆ P.powerset := fun X hx => Finset.mem_powerset.mpr (sub _ hx)
  have full : F.card=2^q ↔ G=P.powerset := by
    constructor
    · intro h
      apply Finset.eq_of_subset_of_card_le sub'
      simp [← cc,pc,h]
    · rintro rfl
      simp [cc,pc]
  have level (j : Nat) : layer P.powerset j = P.powersetCard j := by
    ext X; simp [layer,Finset.mem_powersetCard]
  by_cases h : F.card=2^q
  · have e (j : Nat) : (layer F (2*j)).card = q.choose j := by
      rw [sl j,full.mp h,level,Finset.card_powersetCard,pc]
    exact ⟨by simp [h,e],fun _ => e⟩
  · have loss := proper_middle P (by simpa [pc] using hq) G lat sub (fun e => h (full.mpr e))
      (q/2) (by omega)
    rw [pc,← sl] at loss
    exact ⟨by simpa [h,add_comm] using loss,fun e => (h e).elim⟩

noncomputable def mu {q r : Nat} (F : Fin r → Finset (Finset (Fin (2*q))))
    (X : Finset (Fin (2*q))) := (Finset.univ.filter (fun i => X ∈ F i)).card

theorem incidence {q r : Nat} (F : Fin r → Finset (Finset (Fin (2*q)))) (w : Nat) :
    (∑ X ∈ (Finset.univ : Finset (Fin (2*q))).powersetCard w, mu F X) =
      ∑ i : Fin r, (layer (F i) w).card := by
  classical
  simp only [mu,Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  have e : ((Finset.univ : Finset (Fin (2*q))).powersetCard w).filter
      (fun X => X ∈ F i) = layer (F i) w := by
    ext X; simp [layer,Finset.mem_powersetCard,and_comm]
  simpa only [Finset.card_filter] using congrArg Finset.card e

theorem middle_price (q : Nat) (hq : 2 ≤ q) (r b : Nat)
    (F : Fin r → Finset (Finset (Fin (2*q))))
    (cl : ∀ i, Lattice (F i)) (par : ∀ i, ∀ X ∈ F i, X.card % 2=0)
    (cover : ∀ X, X.card % 2=0 → b ≤ mu F X) :
    (r-(Finset.univ.filter (fun i => (F i).card=2^q)).card) * (q-2).choose (q/2-1)
      + b * (2*q).choose (2*(q/2)) ≤ r*q.choose (q/2) := by
  classical
  let w := 2*(q/2)
  let S := (Finset.univ : Finset (Fin (2*q))).powersetCard w
  let B := (q-2).choose (q/2-1)
  have low : b * (2*q).choose w ≤ ∑ i, (layer (F i) w).card := by
    rw [← incidence]
    calc
      _ = ∑ _X ∈ S, b := by simp [S,mul_comm,Finset.card_powersetCard]
      _ ≤ _ := Finset.sum_le_sum (fun X hx => cover X (by
        have e := (Finset.mem_powersetCard.mp hx).2; dsimp [w] at e; omega))
  have size : (Finset.univ.filter (fun i => (F i).card≠2^q)).card =
      r - (Finset.univ.filter (fun i => (F i).card=2^q)).card := by
    have e := Finset.card_filter_add_card_filter_not (s:=(Finset.univ : Finset (Fin r)))
      (fun i => (F i).card=2^q)
    apply Nat.eq_sub_of_add_eq
    rw [add_comm]
    simpa only [Finset.card_univ,Fintype.card_fin] using e
  have cost : ∑ i, (if (F i).card=2^q then 0 else B) =
      (r-(Finset.univ.filter (fun i => (F i).card=2^q)).card)*B := by
    calc
      _ = ∑ i, (if (F i).card ≠ 2^q then B else 0) :=
        Finset.sum_congr rfl (fun i _ => by by_cases hi : (F i).card=2^q <;> simp [hi])
      _ = _ := by rw [← Finset.sum_filter]; simp [size]
  calc
    _ ≤ (∑ i, if (F i).card=2^q then 0 else B) + ∑ i, (layer (F i) w).card := by
      rw [cost]; exact Nat.add_le_add_left low _
    _ = ∑ i, ((if (F i).card=2^q then 0 else B)+(layer (F i) w).card) :=
      Finset.sum_add_distrib.symm
    _ ≤ ∑ _i : Fin r, q.choose (q/2) :=
      Finset.sum_le_sum (fun i _ => (slice_stats q hq (F i) (cl i) (par i)).1)
    _ = _ := by simp

end ParityLattice


private def cprod (n i : Nat) := i.centralBinom * (n-i).centralBinom

private theorem weighted (n : Nat) :
    n * (∑ i ∈ Finset.range (n+1), cprod n i) =
      2 * ∑ i ∈ Finset.range (n+1), i * cprod n i := by
  have rev : (∑ i ∈ Finset.range (n+1), (n-i) * cprod n i) =
      ∑ i ∈ Finset.range (n+1), i * cprod n i := by
    rw [← Finset.sum_range_reflect (fun i => i * cprod n i) (n+1)]
    apply Finset.sum_congr rfl
    intro i hi
    have h : i ≤ n := by simpa using Finset.mem_range.mp hi
    simp [cprod,Nat.sub_sub_self h,mul_comm]
  calc
    _ = ∑ i ∈ Finset.range (n+1), ((n-i)*cprod n i + i*cprod n i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [← add_mul]
      have h := Finset.mem_range.mp hi
      congr 1; omega
    _ = _ := by rw [Finset.sum_add_distrib, rev, two_mul]

theorem convolution (n : Nat) :
    ∑ i ∈ Finset.range (n+1), cprod n i = 4^n := by
  induction n with
  | zero => simp [cprod]
  | succ n ih =>
    let R := Finset.range (n+1)
    have shifted : (∑ i ∈ Finset.range (n+1+1), i*cprod (n+1) i) =
        ∑ i ∈ R, 2*(2*i+1)*cprod n i := by
      rw [Finset.sum_range_succ']
      simp only [zero_mul,add_zero]
      apply Finset.sum_congr rfl
      intro i hi
      simp only [cprod,Nat.succ_sub_succ_eq_sub]
      rw [← mul_assoc,Nat.succ_mul_centralBinom_succ]
      ring
    have e : 2*(∑ i ∈ R, 2*(2*i+1)*cprod n i) =
        4*(2*∑ i ∈ R, i*cprod n i) + 4*(∑ i ∈ R, cprod n i) := by
      simp only [Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _; ring
    have win := weighted (n+1)
    rw [shifted,e,← weighted n,ih] at win
    apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n)
    rw [win,pow_succ,Nat.succ_eq_add_one]; ring

theorem coefficient (q j : Nat) (hj : j ≤ q) :
    q.centralBinom * q.choose j ^ 2 =
      (2*q).choose (2*j) * (j.centralBinom * (q-j).centralBinom) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj
  simp only [Nat.add_sub_cancel_left,Nat.centralBinom]
  have e1 := Nat.choose_mul (n:=2*(j+k)) (k:=j+k) (s:=j) (by omega)
  have e2 := Nat.choose_mul (n:=2*(j+k)) (k:=2*j) (s:=j) (by omega)
  have e3 := Nat.choose_mul (n:=2*(j+k)-j) (k:=j+k) (s:=j) (by omega)
  have sym := Nat.choose_symm (n:=2*(j+k)-j) (k:=k) (by omega)
  rw [show 2*(j+k)-j-k = j+k by omega] at sym
  rw [show j+k-j=k by omega,show 2*(j+k)-j-j=2*k by omega] at e3
  rw [show j+k-j=k by omega] at e1
  rw [show 2*j-j=j by omega] at e2
  calc
    _ = ((2*(j+k)).choose (j+k) * (j+k).choose j)*(j+k).choose j := by ring
    _ = (2*(j+k)).choose j * ((2*(j+k)-j).choose (j+k)*(j+k).choose j) := by rw [e1,sym]; ring
    _ = ((2*(j+k)).choose j * (2*(j+k)-j).choose j) * (2*k).choose k := by rw [e3]; ring
    _ = _ := by rw [← e2]; ring


namespace ParityLattice

theorem sum_even_layers {q : Nat} (f : Finset (Fin (2*q)) → Nat)
    (odd : ∀ X, X.card % 2 ≠ 0 → f X=0) :
    (∑ j ∈ Finset.range (q+1), ∑ X ∈
      (Finset.univ : Finset (Fin (2*q))).powersetCard (2*j), f X) = ∑ X, f X := by
  classical
  have eq (j : Nat) : (Finset.univ : Finset (Fin (2*q))).powersetCard (2*j) =
      Finset.univ.filter (fun X : Finset (Fin (2*q)) => X.card = 2*j) := by
    ext; simp [Finset.mem_powersetCard]
  simp_rw [eq,Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro X _
  have bound : X.card ≤ 2*q := by simpa using X.card_le_univ
  by_cases he : X.card % 2=0
  · have iff' (j : Nat) : X.card=2*j ↔ j=X.card/2 := by omega
    simp_rw [iff']
    simp [Finset.mem_range,show X.card/2 < q+1 by omega]
  · have ne (j : Nat) : X.card ≠ 2*j := by omega
    simp [ne,odd X he]

theorem moment_lower (q : Nat) (hq : 2 ≤ q) (r : Nat)
    (F : Fin r → Finset (Finset (Fin (2*q))))
    (cl : ∀ i, Lattice (F i)) (par : ∀ i, ∀ X ∈ F i, X.card % 2=0) :
    (Finset.univ.filter (fun i => (F i).card=2^q)).card^2 * 4^q ≤
      (2*q).choose q * ∑ X, (mu F X)^2 := by
  classical
  let K := Finset.univ.filter (fun i => (F i).card=2^q)
  let S (j : Nat) := (Finset.univ : Finset (Fin (2*q))).powersetCard (2*j)
  have each (j : Nat) (hj : j ≤ q) : K.card^2*cprod q j ≤
      q.centralBinom * ∑ X ∈ S j, (mu F X)^2 := by
    have hits : K.card*q.choose j ≤ ∑ X ∈ S j, mu F X := by
      rw [incidence]
      calc
        _ = ∑ i ∈ K, (layer (F i) (2*j)).card := by
          calc
            _ = ∑ _i ∈ K, q.choose j := by simp
            _ = _ := Finset.sum_congr rfl (fun i hi => ((slice_stats q hq (F i)
              (cl i) (par i)).2 (Finset.mem_filter.mp hi).2 j).symm)
        _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    have cauchy := Finset.sum_mul_sq_le_sq_mul_sq (S j) (fun _ => (1:Nat)) (mu F)
    have hsq : (K.card*q.choose j)^2 ≤ (2*q).choose (2*j)* ∑ X ∈ S j, (mu F X)^2 :=
      (Nat.pow_le_pow_left hits 2).trans (by simpa [S,Finset.card_powersetCard] using cauchy)
    apply Nat.le_of_mul_le_mul_left (c:=(2*q).choose (2*j))
    · calc
        _ = K.card^2 * ((2*q).choose (2*j)*cprod q j) := by ring
        _ = q.centralBinom * (K.card*q.choose j)^2 := by
          rw [show (2*q).choose (2*j)*cprod q j = _ from (coefficient q j hj).symm]; ring
        _ ≤ _ := (Nat.mul_le_mul_left _ hsq).trans_eq (by ring)
    · exact Nat.choose_pos (by omega)
  have odd (X : Finset (Fin (2*q))) (h : X.card % 2 ≠ 0) : (mu F X)^2=0 := by
    simp [mu]
    exact fun i hx => h (par i X hx)
  calc
    _ = ∑ j ∈ Finset.range (q+1), K.card^2*cprod q j := by
      rw [← Finset.mul_sum,convolution]
    _ ≤ ∑ j ∈ Finset.range (q+1), q.centralBinom * ∑ X ∈ S j, (mu F X)^2 :=
      Finset.sum_le_sum (fun j hj => each j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
    _ = _ := by rw [← Finset.mul_sum,sum_even_layers _ odd]; rfl

theorem moment_eq {q r : Nat} (f : Finset (Fin (2*q)) → Nat)
    (zeroOdd : ∀ X, X.card % 2≠0 → f X=0)
    (uniform : ∀ j ≤ q, ∃ v, (2*q).choose (2*j)*v = r*q.choose j ∧
      ∀ X, X.card=2*j → f X=v) :
    r^2*4^q = (2*q).choose q * ∑ X, (f X)^2 := by
  classical
  let S (j : Nat) := (Finset.univ : Finset (Fin (2*q))).powersetCard (2*j)
  have each (j : Nat) (hj : j ≤ q) : r^2*cprod q j =
      q.centralBinom * ∑ X ∈ S j, (f X)^2 := by
    obtain ⟨v,hv,con⟩ := uniform j hj
    have eq : ∑ X ∈ S j, (f X)^2 = (2*q).choose (2*j)*v^2 := by
      calc
        _ = ∑ _X ∈ S j, v^2 := Finset.sum_congr rfl (fun X hx => by
          rw [con X (Finset.mem_powersetCard.mp hx).2])
        _ = _ := by simp [S,Finset.card_powersetCard]
    apply Nat.eq_of_mul_eq_mul_left (Nat.choose_pos (show 2*j ≤ 2*q by omega))
    calc
      _ = r^2 * ((2*q).choose (2*j)*cprod q j) := by ring
      _ = q.centralBinom * (r*q.choose j)^2 := by
        rw [show (2*q).choose (2*j)*cprod q j = _ from (coefficient q j hj).symm]; ring
      _ = _ := by rw [← hv,eq]; ring
  calc
    _ = ∑ j ∈ Finset.range (q+1), r^2*cprod q j := by
      rw [← Finset.mul_sum,convolution]
    _ = ∑ j ∈ Finset.range (q+1), q.centralBinom * ∑ X ∈ S j, (f X)^2 :=
      Finset.sum_congr rfl (fun j hj => each j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
    _ = _ := by
      rw [← Finset.mul_sum,sum_even_layers _ (fun X h => by simp [zeroOdd X h])]; rfl

end ParityLattice
namespace PigeonParity

theorem pairCube (m c : Nat) (hc : c ≤ m) :
    ∃ G : Finset (Finset (Fin m)),
      (∀ X ∈ G, X.card % 2 = c % 2) ∧
      (∀ X ∈ G, ∀ Y ∈ G, X ∩ Y ∈ G ∧ X ∪ Y ∈ G) ∧
      ∀ j, (G.filter (fun X => X.card = 2*j+c)).card = ((m-c)/2).choose j := by
  classical
  let k := (m-c)/2
  let baseMap : Fin c → Fin m := fun i => ⟨i.val,by omega⟩
  let left : Fin k → Fin m := fun i => ⟨c+2*i.val,by dsimp [k] at i; omega⟩
  let right : Fin k → Fin m := fun i => ⟨c+2*i.val+1,by dsimp [k] at i; omega⟩
  have linj : Function.Injective left := by
    intro i j eq; have e := congrArg Fin.val eq; apply Fin.ext; dsimp [left] at e; omega
  have rinj : Function.Injective right := by
    intro i j eq; have e := congrArg Fin.val eq; apply Fin.ext; dsimp [right] at e; omega
  have binj : Function.Injective baseMap := by
    intro i j e
    apply Fin.ext
    exact congrArg (fun x : Fin m => x.val) e
  have lr (i j : Fin k) : left i ≠ right j := by
    intro h; have e := congrArg Fin.val h; dsimp [left,right] at e; omega
  let B := (Finset.univ : Finset (Fin c)).image baseMap
  have base_lt {x : Fin m} (h : x ∈ B) : x.val < c := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact i.isLt
  have nbl (i : Fin k) : left i ∉ B := by
    intro h; have b := base_lt h; dsimp [left] at b; omega
  have nbr (i : Fin k) : right i ∉ B := by
    intro h; have b := base_lt h; dsimp [right] at b; omega
  let word := fun (S : Finset (Fin k)) => (B ∪ S.image left) ∪ S.image right
  have less (S : Finset (Fin k)) (i : Fin k) : left i ∈ word S ↔ i ∈ S := by
    simp only [word,Finset.mem_union,Finset.mem_image]
    constructor
    · rintro ((h | ⟨j,hj,e⟩) | ⟨j,hj,e⟩)
      · exact (nbl i h).elim
      · exact linj e ▸ hj
      · exact (lr i j e.symm).elim
    · intro h; exact Or.inl (Or.inr ⟨i,h,rfl⟩)
  have inj : Function.Injective word := by
    intro S T h; ext i; rw [← less S i,h,less T i]
  have ww (S : Finset (Fin k)) : (word S).card = 2*S.card + c := by
    have d1 : Disjoint B (S.image left) := by
      rw [Finset.disjoint_left]
      intro x h hi
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hi
      exact nbl i h
    have d2 : Disjoint (B ∪ S.image left) (S.image right) := by
      rw [Finset.disjoint_left]
      intro x h h'
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h'
      rcases Finset.mem_union.mp h with h | h
      · exact nbr j h
      · obtain ⟨i,_,e⟩ := Finset.mem_image.mp h
        exact lr i j e
    simp only [word,Finset.card_union_of_disjoint d2,Finset.card_union_of_disjoint d1,
      Finset.card_image_of_injective _ linj,Finset.card_image_of_injective _ rinj,B,
      Finset.card_image_of_injective _ binj,Finset.card_univ,Fintype.card_fin]
    omega
  have more (S : Finset (Fin k)) (i : Fin k) : right i ∈ word S ↔ i ∈ S := by
    simp only [word,Finset.mem_union,Finset.mem_image]
    constructor
    · rintro ((h | ⟨j,hj,e⟩) | ⟨j,hj,e⟩)
      · exact (nbr i h).elim
      · exact (lr j i e).elim
      · exact rinj e ▸ hj
    · intro h; exact Or.inr ⟨i,h,rfl⟩
  have interW (S T : Finset (Fin k)) : word S ∩ word T = word (S ∩ T) := by
    ext x
    by_cases h : x ∈ B
    · simp [word,h]
    by_cases l : ∃ i, left i = x
    · obtain ⟨i,rfl⟩ := l; simp [less]
    by_cases r : ∃ i, right i = x
    · obtain ⟨i,rfl⟩ := r; simp [more]
    have out (Q : Finset (Fin k)) : x ∉ word Q := by
      simp only [word,Finset.mem_union,Finset.mem_image]
      rintro ((hx | ⟨i,_,e⟩) | ⟨i,_,e⟩)
      · exact h hx
      · exact l ⟨i,e⟩
      · exact r ⟨i,e⟩
    simp [out]
  have unionW (S T : Finset (Fin k)) : word S ∪ word T = word (S ∪ T) := by
    ext x; simp only [word,Finset.image_union,Finset.mem_union]; tauto
  let G := (Finset.univ : Finset (Finset (Fin k))).image word
  refine ⟨G,?_,?_,?_⟩
  · intro X h; obtain ⟨S,_,rfl⟩ := Finset.mem_image.mp h; rw [ww]; omega
  · intro X hX Y hY
    obtain ⟨S,_,rfl⟩ := Finset.mem_image.mp hX
    obtain ⟨T,_,rfl⟩ := Finset.mem_image.mp hY
    rw [interW,unionW]
    exact ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
      Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  · intro j
    have eq : G.filter (fun X => X.card=2*j+c) =
        ((Finset.univ : Finset (Fin k)).powersetCard j).image word := by
      ext X
      constructor
      · intro h
        obtain ⟨hX,e⟩ := Finset.mem_filter.mp h
        obtain ⟨S,_,rfl⟩ := Finset.mem_image.mp hX
        refine Finset.mem_image.mpr ⟨S,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,?_⟩,rfl⟩
        rw [ww] at e; omega
      · intro h
        obtain ⟨S,hS,rfl⟩ := Finset.mem_image.mp h
        have e := (Finset.mem_powersetCard.mp hS).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),by rw [ww,e]⟩
    rw [eq, Finset.card_image_of_injective _ inj,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]

end PigeonParity

namespace PigeonParity

noncomputable section
open scoped BigOperators

variable {m : Nat}
abbrev Board (m : Nat) := Finset (Finset (Fin m))
abbrev Perm (m : Nat) := Equiv.Perm (Fin m)

def action (F : Board m) (σ : Perm m) : Board m := by
  classical
  exact Finset.univ.filter (fun X => X.map σ.toEmbedding ∈ F)

def multiplicity (F : Board m) (X : Finset (Fin m)) : Nat := by
  classical
  exact (Finset.univ.filter (fun σ : Perm m => X ∈ action F σ)).card

@[simp] private theorem in_action (F : Board m) (σ : Perm m) (X : Finset (Fin m)) :
    X ∈ action F σ ↔ X.map σ.toEmbedding ∈ F := by classical simp [action]

private theorem permutes {X Y : Finset (Fin m)} (eq : X.card = Y.card) :
    ∃ σ : Perm m, X.map σ.toEmbedding = Y := by
  classical
  have n : Fintype.card {i // i ∈ X} = Fintype.card {i // i ∈ Y} := by simpa using eq
  let e : {i // i ∈ X} ≃ {i // i ∈ Y} := Fintype.equivOfCardEq n
  let ρ : Perm m := e.extendSubtype
  refine ⟨ρ,Finset.eq_of_subset_of_card_le ?_ (by simp [ρ,eq])⟩
  intro i hi
  obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hi
  exact Equiv.extendSubtype_mem e z hz

private theorem shift_card_le (F : Board m) {X Y : Finset (Fin m)} (eq : X.card = Y.card) :
    multiplicity F Y ≤ multiplicity F X := by
  classical
  obtain ⟨ρ,rfl⟩ := permutes eq
  unfold multiplicity
  apply Finset.card_le_card_of_injOn (fun σ => σ*ρ)
  · intro σ h
    simp only [Finset.mem_coe,Finset.mem_filter,Finset.mem_univ,true_and,in_action] at h ⊢
    rwa [Finset.map_map] at h
  · intro σ _ τ _ h; exact mul_right_cancel h

theorem multiplicity_eq (F : Board m) {X Y : Finset (Fin m)} (eq : X.card = Y.card) :
    multiplicity F X = multiplicity F Y :=
  le_antisymm (shift_card_le F eq.symm) (shift_card_le F eq)

private theorem level_result (F : Board m) (σ : Perm m) (w : Nat) :
    ((action F σ).filter (fun X => X.card=w)).card =
      (F.filter (fun X => X.card=w)).card := by
  classical
  apply Finset.card_bij (fun X _ => X.map σ.toEmbedding)
  · intro X h
    obtain ⟨hX,hw⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨(in_action _ _ _).1 hX,by simpa using hw⟩
  · intro X _ Y _ h
    exact Finset.map_injective σ.toEmbedding h
  · intro Y h
    let X := Y.map σ.symm.toEmbedding
    have e : X.map σ.toEmbedding = Y := by
      ext y
      simp [X]
    refine ⟨X,Finset.mem_filter.mpr ⟨(in_action _ _ _).2 (e.symm ▸ (Finset.mem_filter.mp h).1),?_⟩,e⟩
    simpa [X] using (Finset.mem_filter.mp h).2

theorem orbit_count (F : Board m) (w : Nat) (X : Finset (Fin m)) (hX : X.card=w) :
    m.choose w * multiplicity F X = Fintype.card (Perm m) * (F.filter (fun S => S.card=w)).card := by
  classical
  let S := (Finset.univ : Finset (Fin m)).powersetCard w
  have inc : (∑ Y ∈ S, multiplicity F Y) =
      ∑ σ : Perm m, ((action F σ).filter (fun Y => Y.card=w)).card := by
    simp only [multiplicity,Finset.card_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro σ _
    have e : S.filter (fun Y => Y ∈ action F σ) = (action F σ).filter (fun Y => Y.card=w) := by
      ext Y; simp [S,Finset.mem_powersetCard,and_comm]
    simpa only [Finset.card_filter] using congrArg Finset.card e
  calc
    _ = ∑ _Y ∈ S, multiplicity F X := by simp [S,Finset.card_powersetCard]
    _ = ∑ Y ∈ S, multiplicity F Y := Finset.sum_congr rfl (fun Y hy =>
      multiplicity_eq F (hX.trans (Finset.mem_powersetCard.mp hy).2.symm))
    _ = _ := inc
    _ = _ := by simp [level_result]

end
end PigeonParity


namespace PigeonParity
noncomputable section

theorem middle_min {q r : Nat} (v : Nat → Nat)
    (counts : ∀ j ≤ q, (2*q).choose (2*j)*v j = r*q.choose j) :
    ∀ j ≤ q, v (q/2) ≤ v j := by
  have step (i : Nat) (hi : i < q/2) : v (i+1) ≤ v i := by
    let m := (2*q).choose (2*i)
    let n := (2*q).choose (2*(i+1))
    let b := 2*i+1
    let a := 2*q-(2*i+1)
    have h1 := Nat.choose_succ_right_eq (2*q) (2*i)
    have h2 := Nat.choose_succ_right_eq (2*q) (2*i+1)
    have fe : 2*(i+1)=2*i+1+1 := by omega
    have fe' : 2*q-2*i=2*(q-i) := by omega
    have prod : n*(2*(i+1))*b = m*(2*(q-i))*a := by
      dsimp [n,m,a,b]; rw [fe,h2,show
        (2*q).choose (2*i+1)*(2*q-(2*i+1))*(2*i+1) =
        ((2*q).choose (2*i+1)*(2*i+1))*(2*q-(2*i+1)) by ring,h1,fe']
    have cv1 : n*v (i+1)=r*q.choose (i+1) := counts _ (by omega)
    have cv0 : m*v i = r*q.choose i := counts _ (by omega)
    have cstep := Nat.choose_succ_right_eq q i
    have eq : (m*(2*(q-i)))*(a*v (i+1)) = (m*(2*(q-i)))*(b*v i) := by
      calc
        _ = (m*(2*(q-i))*a)*v (i+1) := by ring
        _ = (n*v (i+1))*(2*(i+1))*b := by rw [← prod]; ring
        _ = (q.choose (i+1)*(i+1))*(2*r*b) := by rw [cv1]; ring
        _ = (m*v i)*(2*(q-i))*b := by rw [cstep,cv0]; ring
        _ = _ := by ring
    have pos : 0 < m*(2*(q-i)) := Nat.mul_pos (Nat.choose_pos (by omega)) (by omega)
    have cors := Nat.eq_of_mul_eq_mul_left pos eq
    have hba : b ≤ a := by dsimp [b,a]; omega
    have rel := (Nat.mul_le_mul_right (v (i+1)) hba).trans_eq cors
    exact Nat.le_of_mul_le_mul_left rel (by dsimp [b]; omega)
  have go : ∀ k ≤ q/2, ∀ t ≤ k, v k ≤ v t := by
    intro k; induction k with
    | zero => intro _ t h; simp [show t=0 by omega]
    | succ k ih =>
      intro hk t ht
      by_cases h : t=k+1
      · simp [h]
      · exact (step k (by omega)).trans (ih (by omega) t (by omega))
  intro j hj
  by_cases lo : j ≤ q/2
  · exact go _ (Nat.le_refl _) _ lo
  · have eqc := counts (q-j) (by omega)
    have cc := Nat.choose_symm (n:=2*q) (k:=2*j) (by omega)
    have cq := Nat.choose_symm (n:=q) (k:=j) hj
    rw [show 2*(q-j)=2*q-2*j by omega,cc,cq,← counts j hj] at eqc
    have e := Nat.eq_of_mul_eq_mul_left (Nat.choose_pos (show 2*j ≤ 2*q by omega)) eqc
    rw [← e]
    exact go _ (Nat.le_refl _) _ (by omega)

theorem price_attained (q : Nat) (hq : 2 ≤ q) :
    ∃ (r b : Nat) (F : Fin r → Board (2*q)), 0 < b ∧
      (∀ i, (∀ X ∈ F i, X.card % 2 = 0) ∧
        ParityLattice.Lattice (F i)) ∧
      (∀ X, X.card % 2=0 → b ≤ ParityLattice.mu F X) ∧
      r*q.choose (q/2)=b*(2*q).choose (2*(q/2)) ∧
      r^2*4^q = (2*q).choose q * ∑ X, (ParityLattice.mu F X)^2 := by
  classical
  obtain ⟨T,par,cl,sizes⟩ := pairCube (2*q) 0 (Nat.zero_le _)
  let r := Fintype.card (Perm (2*q))
  let e : Fin r ≃ Perm (2*q) := (Fintype.equivFin _).symm
  let F (i : Fin r) := action T (e i)
  have hits (X : Finset (Fin (2*q))) : ParityLattice.mu F X = multiplicity T X := by
    simp only [ParityLattice.mu,multiplicity,Finset.card_filter]
    exact e.sum_comp (fun σ => if X ∈ action T σ then (1:Nat) else 0)
  have chooseRep (j : Nat) (hj : j ≤ q) : ∃ X : Finset (Fin (2*q)), X.card=2*j := by
    obtain ⟨X,_,hx⟩ := Finset.exists_subset_card_eq (s:=(Finset.univ : Finset (Fin (2*q))))
      (show 2*j ≤ Finset.univ.card by simpa using Nat.mul_le_mul_left 2 hj)
    exact ⟨X,hx⟩
  let v (j : Nat) := if hj : j ≤ q then multiplicity T (chooseRep j hj).choose else 0
  have const (j) (hj : j ≤ q) (X : Finset (Fin (2*q))) (hs : X.card=2*j) :
      ParityLattice.mu F X=v j := by
    rw [hits]; simp only [v,dite_eq_left hj]
    exact multiplicity_eq _ (hs.trans (chooseRep j hj).choose_spec.symm)
  have counts (j : Nat) (hj : j ≤ q) :
      (2*q).choose (2*j)*v j = r*q.choose j := by
    rw [show v j = multiplicity T (chooseRep j hj).choose by simp [v,hj]]
    rw [orbit_count _ _ _ (chooseRep j hj).choose_spec]
    have h := sizes j
    simpa [r] using congrArg (r*·) h
  have hm : q/2 ≤ q := by omega
  have pos : 0 < v (q/2) := by
    have h := counts (q/2) hm
    have t : 0 < r*q.choose (q/2) := Nat.mul_pos Fintype.card_pos (Nat.choose_pos hm)
    by_contra! z; rw [show v (q/2)=0 by omega,mul_zero] at h; omega
  have lattice : ∀ i, (∀ X ∈ F i, X.card % 2=0) ∧ ParityLattice.Lattice (F i) := by
    intro i
    constructor
    · intro X hX
      simpa using par _ ((in_action _ _ _).1 hX)
    · intro X hX Y hY
      obtain ⟨hI,hU⟩ := cl _ ((in_action _ _ _).1 hX) _ ((in_action _ _ _).1 hY)
      constructor
      · apply (in_action _ _ _).2; simpa only [Finset.map_inter] using hI
      · apply (in_action _ _ _).2; simpa only [Finset.map_union] using hU
  refine ⟨r,v (q/2),F,pos,lattice,?_,?_,?_⟩
  · intro X hx
    have bound : X.card ≤ 2*q := by simpa using X.card_le_univ
    have hj : X.card/2 ≤ q := by omega
    rw [const _ hj X (by omega)]
    exact middle_min v counts _ hj
  · rw [mul_comm (v _)]; exact (counts (q/2) hm).symm
  · apply ParityLattice.moment_eq
    · intro X hx
      simp [ParityLattice.mu]
      exact fun i h => hx ((lattice i).1 X h)
    · intro j hj; exact ⟨_,counts j hj,const j hj⟩

end
end PigeonParity

end PEqualNP.Outside.L_pcx_584

theorem PEqualNP.Outside.L_pcx_584 : letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ q : Nat, 2 ≤ q →
  let V := Fin (2*q)
  let j := q/2
  let A := q.choose j
  let B := (q-2).choose (j-1)
  let M := (2*q).choose (2*j)
  let μ := fun {r : Nat} (F : Fin r → Finset (Finset V)) (X : Finset V) =>
    (Finset.univ.filter (fun i => X ∈ F i)).card
  let cover := fun (r b : Nat) (F : Fin r → Finset (Finset V)) =>
    (∀ i, (∀ X ∈ F i, X.card % 2 = 0) ∧
      ∀ X ∈ F i, ∀ Y ∈ F i, X ∩ Y ∈ F i ∧ X ∪ Y ∈ F i) ∧
    ∀ X : Finset V, X.card % 2 = 0 → b ≤ μ F X
  (∀ r b F, cover r b F →
    let g := (Finset.univ.filter (fun i => (F i).card = 2^q)).card
    (r-g)*B + b*M ≤ r*A ∧
      g^2 * 4^q ≤ (2*q).choose q * Finset.univ.sum (fun X => (μ F X)^2)) ∧
  ∃ (r b : Nat) (F : Fin r → Finset (Finset V)), 0 < b ∧ cover r b F ∧
    r*A = b*M ∧ r^2*4^q = (2*q).choose q * Finset.univ.sum (fun X => (μ F X)^2) := by
  classical
  intro q hq
  dsimp only
  have decEq : (fun x y : Fin (2*q) => Classical.propDecidable (x = y)) =
      instDecidableEqFin (2*q) := Subsingleton.elim _ _
  rw [decEq]
  have count_eq {r : Nat} (p : Fin r → Prop) (d e : DecidablePred p) :
      (@Finset.filter _ p d Finset.univ).card = (@Finset.filter _ p e Finset.univ).card := by
    cases Subsingleton.elim d e
    rfl
  have hits {r : Nat} (F : Fin r → Finset (Finset (Fin (2*q)))) (X : Finset (Fin (2*q))) :
      (@Finset.filter _ (fun i => X ∈ F i) (fun _ => Classical.propDecidable _) Finset.univ).card =
        PEqualNP.Outside.L_pcx_584.ParityLattice.mu F X := count_eq _ _ _
  have groups {r : Nat} (F : Fin r → Finset (Finset (Fin (2*q)))) :
      (@Finset.filter _ (fun i => (F i).card = 2^q) (fun _ => Classical.propDecidable _) Finset.univ).card =
        (Finset.univ.filter (fun i => (F i).card = 2^q)).card := count_eq _ _ _
  simp only [hits,groups]
  constructor
  · intro r b F cov
    exact ⟨PEqualNP.Outside.L_pcx_584.ParityLattice.middle_price q hq r b F (fun i => (cov.1 i).2) (fun i => (cov.1 i).1) cov.2,
      PEqualNP.Outside.L_pcx_584.ParityLattice.moment_lower q hq r F (fun i => (cov.1 i).2) (fun i => (cov.1 i).1)⟩
  · obtain ⟨r,b,F,pos,lat,cov,price,mom⟩ := PEqualNP.Outside.L_pcx_584.PigeonParity.price_attained q hq
    exact ⟨r,b,F,pos,⟨lat,cov⟩,price,mom⟩

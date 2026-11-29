import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Algebra.Order.BigOperators.Group.Finset

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

import Mathlib.Algebra.BigOperators.Ring.Finset


namespace PEqualNP.Outside.L_pcx_590


theorem quota_divisor {q r : Nat} (hq : 2 ≤ q) (v : Nat → Nat)
    (counts : ∀ j ≤ q, (2*q).choose (2*j)*v j = r*q.choose j) :
    (if q % 2 = 0 then q-1 else q-2) ∣ v (q/2) := by
  have step (i : Nat) (hi : i < q/2) :
      (2*q-(2*i+1))*v (i+1) = (2*i+1)*v i := by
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
    exact Nat.eq_of_mul_eq_mul_left pos eq
  let i := q/2-1
  have hi : i < q/2 := by dsimp [i]; omega
  have hi' : i+1 = q/2 := by dsimp [i]; omega
  let d := 2*i+1
  have eq := step i hi
  change (2*q-d)*v (i+1) = d*v i at eq
  rw [hi'] at eq
  have two : d.Coprime 2 := Nat.coprime_two_right.mpr ⟨i, rfl⟩
  have cancel (c : Nat) (co : d.Coprime c) (hc : 2*q-d = d+c) : d ∣ v (q/2) := by
    rw [hc, add_mul] at eq
    apply co.dvd_of_dvd_mul_left
    apply (Nat.dvd_add_iff_right (dvd_mul_right d (v (q/2)))).2
    rw [eq]
    exact dvd_mul_right _ _
  by_cases h : q%2=0
  · rw [ite_eq_left h,show q-1 = d by dsimp [d,i]; omega]
    exact cancel 2 two (by dsimp [d,i]; omega)
  · rw [ite_eq_right h,show q-2 = d by dsimp [d,i]; omega]
    exact cancel 4 (two.mul_right two) (by dsimp [d,i]; omega)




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


theorem full_and_uniform (q : Nat) (hq : 2 ≤ q) (r b : Nat)
    (F : Fin r → Finset (Finset (Fin (2*q))))
    (cl : ∀ i, Lattice (F i)) (par : ∀ i, ∀ X ∈ F i, X.card % 2=0)
    (cover : ∀ X, X.card % 2=0 → b ≤ mu F X)
    (tight : r*q.choose (q/2) = b*(2*q).choose (2*(q/2))) :
    (∀ i, (F i).card = 2^q) ∧ ∀ X, X.card=2*(q/2) → mu F X=b := by
  classical
  let K := Finset.univ.filter (fun i => (F i).card=2^q)
  have price := middle_price q hq r b F cl par cover
  rw [tight] at price
  have zero : (r-K.card)*(q-2).choose (q/2-1) = 0 := by
    change (r-K.card)*(q-2).choose (q/2-1) + _ ≤ _ at price
    omega
  have pos : 0 < (q-2).choose (q/2-1) := Nat.choose_pos (by omega)
  have full : ∀ i, (F i).card=2^q := by
    have loss := (Nat.mul_eq_zero.mp zero).resolve_right (Nat.ne_of_gt pos)
    have le : K.card ≤ r := by simpa using K.card_le_univ
    have complete : K.card=(Finset.univ : Finset (Fin r)).card := by simp; omega
    exact fun i => Finset.card_filter_eq_iff.mp complete i (Finset.mem_univ i)
  refine ⟨full,?_⟩
  let w := 2*(q/2)
  let S := (Finset.univ : Finset (Fin (2*q))).powersetCard w
  have ub : (∑ X ∈ S, mu F X) = r*q.choose (q/2) := by
    rw [incidence]
    calc
      _ = ∑ _i : Fin r, q.choose (q/2) := Finset.sum_congr rfl (fun i _ =>
        (slice_stats q hq (F i) (cl i) (par i)).2 (full i) (q/2))
      _ = _ := by simp
  have same : (∑ _X ∈ S, b) = ∑ X ∈ S, mu F X := by
    rw [ub,tight]; simp [S,w,Finset.card_powersetCard,mul_comm]
  have lower (Y : Finset (Fin (2*q))) (hy : Y ∈ S) : b ≤ mu F Y :=
    cover _ (by have eq := (Finset.mem_powersetCard.mp hy).2; dsimp [w] at eq; omega)
  intro X hx
  have xs : X ∈ S := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hx⟩
  by_contra ne
  have strict := Finset.sum_lt_sum lower ⟨X,xs,lt_of_le_of_ne (lower X xs) (Ne.symm ne)⟩
  omega



theorem supersets_formula (P H : Finset α) (sub : H ⊆ P) (j : Nat) (hj : j ≤ P.card) :
    ((P.powersetCard j).filter (H ⊆ ·)).card = (P.card-H.card).choose (P.card-j) := by
  classical
  have le := Finset.card_le_card sub
  by_cases h : H.card ≤ j
  · rw [Finset.card_filter_powersetCard_subset _ _ _ sub h]
    have sym := Nat.choose_symm (n:=P.card-H.card) (k:=P.card-j) (by omega)
    rwa [show P.card-H.card-(P.card-j)=j-H.card by omega] at sym
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    apply Finset.card_eq_zero.mpr
    apply Finset.filter_eq_empty_iff.mpr
    intro Y hY subY
    have k := Finset.card_le_card subY
    have eq := (Finset.mem_powersetCard.mp hY).2
    omega

theorem binomial_descent (q j s t : Nat) (hs : s ≤ q-j) (ht : t ≤ s) :
    (t+(q-2*s)).choose (q-j) =
      ∑ k ∈ Finset.range (s+1), t.choose k * (q-2*s).choose (q-j-k) := by
  rw [Nat.add_choose_eq,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  symm
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro k hk hko
  have hks : s < k := by
    simp only [Finset.mem_range] at hko
    omega
  rw [Nat.choose_eq_zero_of_lt (show t < k by omega),zero_mul]

theorem cube_level_descent (P H I : Finset α) (q j s : Nat)
    (hc : P.card=q) (hH : H ⊆ P) (hI : I ⊆ P)
    (total : H.card+I.card=2*s) (small : I.card ≤ s)
    (weight : 2*s ≤ q) (hj : j ≤ q) (hs : s ≤ q-j) :
    ((P.powersetCard j).filter (H ⊆ ·)).card =
      ∑ k ∈ Finset.range (s+1), ((P.powersetCard k).filter (· ⊆ I)).card *
        (q-2*s).choose (q-j-k) := by
  classical
  have lower (k : Nat) : (P.powersetCard k).filter (· ⊆ I) = I.powersetCard k := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans hI,h.2⟩,h.1⟩⟩
  rw [supersets_formula _ _ hH j (by omega),hc]
  simp only [lower,Finset.card_powersetCard]
  rw [show q-H.card=I.card+(q-2*s) by omega]
  exact binomial_descent q j s I.card hs small


theorem pairing_descent (P : Finset (Finset α)) (X : Finset α) (q j s : Nat)
    (hc : P.card=q) (esize : ∀ e ∈ P, e.card=2)
    (apart : ∀ e ∈ P, ∀ f ∈ P, e ≠ f → Disjoint e f)
    (covered : ∀ x ∈ X, ∃ e ∈ P, x ∈ e)
    (weight : X.card=2*s) (hsq : 2*s ≤ q) (hj : j ≤ q) (hs : s ≤ q-j) :
    let F := P.powerset.image (fun D => D.biUnion id)
    (F.filter (fun Y => Y.card=2*j ∧ X ⊆ Y)).card =
      ∑ k ∈ Finset.range (s+1), (F.filter (fun Y => Y.card=2*k ∧ Y ⊆ X)).card *
        (q-2*s).choose (q-j-k) := by
  classical
  let join (D : Finset (Finset α)) := D.biUnion id
  let F := P.powerset.image join
  let H := P.filter (fun e => (e ∩ X).Nonempty)
  let I := P.filter (· ⊆ X)
  have esub {e f : Finset α} (he : e ∈ P) (hf : f ∈ P) {x : α}
      (xe : x ∈ e) (xf : x ∈ f) : e=f := by
    by_contra h
    exact Finset.disjoint_left.mp (apart e he f hf h) xe xf
  have inject {D E : Finset (Finset α)} (ds : D ⊆ P) (es : E ⊆ P)
      (h : join D ⊆ join E) : D ⊆ E := by
    intro e ed
    obtain ⟨x,xe⟩ := Finset.card_pos.mp (show 0 < e.card by rw [esize e (ds ed)]; decide)
    obtain ⟨f,fe,xf⟩ := Finset.mem_biUnion.mp (h (Finset.mem_biUnion.mpr ⟨e,ed,xe⟩))
    rwa [esub (ds ed) (es fe) xe xf]
  have countD (D : Finset (Finset α)) (ds : D ⊆ P) : (join D).card = 2*D.card := by
    unfold join
    rw [Finset.card_biUnion (t:=id) (fun e he f hf h => apart e (ds he) f (ds hf) h)]
    calc
      _ = ∑ _e ∈ D, 2 := Finset.sum_congr rfl (fun e he => esize e (ds he))
      _ = _ := by simp [mul_comm]
  have countFilter (k : Nat) (a : Finset α → Prop) (b : Finset (Finset α) → Prop)
      [DecidablePred a] [DecidablePred b]
      (con : ∀ D ⊆ P, a (join D) ↔ b D) :
      (F.filter (fun Y => Y.card=2*k ∧ a Y)).card =
        ((P.powersetCard k).filter b).card := by
    symm
    apply Finset.card_bij (fun D _ => join D)
    · intro D hd
      obtain ⟨p,hb⟩ := Finset.mem_filter.mp hd
      obtain ⟨ds,sz⟩ := Finset.mem_powersetCard.mp p
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
        ⟨D,Finset.mem_powerset.mpr ds,rfl⟩,by rw [countD _ ds,sz],(con D ds).2 hb⟩
    · intro D hd E he eq
      have ds := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hd).1).1
      have es := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).1
      exact Finset.Subset.antisymm (inject ds es eq.le) (inject es ds eq.ge)
    · intro Y hy
      obtain ⟨hF,sz,hy⟩ := Finset.mem_filter.mp hy
      obtain ⟨D,hD,rfl⟩ := Finset.mem_image.mp hF
      have ds := Finset.mem_powerset.mp hD
      refine ⟨D,Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨ds,by have z := countD D ds; omega⟩,(con D ds).1 hy⟩,rfl⟩
  have encUpper (D : Finset (Finset α)) (ds : D ⊆ P) : X ⊆ join D ↔ H ⊆ D := by
    constructor
    · intro sub e eh
      obtain ⟨ep,x,xe⟩ := Finset.mem_filter.mp eh
      obtain ⟨xE,xX⟩ := Finset.mem_inter.mp xe
      obtain ⟨f,fd,xf⟩ := Finset.mem_biUnion.mp (sub xX)
      rwa [esub ep (ds fd) xE xf]
    · intro sub x xx
      obtain ⟨e,ep,xe⟩ := covered x xx
      exact Finset.mem_biUnion.mpr ⟨e,sub (Finset.mem_filter.mpr
        ⟨ep,⟨x,Finset.mem_inter.mpr ⟨xe,xx⟩⟩⟩),xe⟩
  have encLower (D : Finset (Finset α)) (ds : D ⊆ P) : join D ⊆ X ↔ D ⊆ I := by
    constructor
    · intro sub e ed
      exact Finset.mem_filter.mpr ⟨ds ed, fun x xe => sub (Finset.mem_biUnion.mpr ⟨e,ed,xe⟩)⟩
    · intro sub x hx
      obtain ⟨e,ed,xe⟩ := Finset.mem_biUnion.mp hx
      exact (Finset.mem_filter.mp (sub ed)).2 xe
  have decomposition : P.biUnion (fun e => e ∩ X) = X := by
    ext x
    constructor
    · intro h; obtain ⟨e,_,xe⟩ := Finset.mem_biUnion.mp h; exact (Finset.mem_inter.mp xe).2
    · intro hx; obtain ⟨e,ep,xe⟩ := covered x hx
      exact Finset.mem_biUnion.mpr ⟨e,ep,Finset.mem_inter.mpr ⟨xe,hx⟩⟩
  have sumX : (∑ e ∈ P, (e∩X).card) = X.card := by
    calc
      _ = (P.biUnion (fun e => e∩X)).card := by
        symm
        apply Finset.card_biUnion
        intro e he f hf ne
        exact (apart _ he _ hf ne).mono Finset.inter_subset_left Finset.inter_subset_left
      _ = _ := congrArg Finset.card decomposition
  have onEdge (e : Finset α) (he : e ∈ P) : (e∩X).card =
      (if (e∩X).Nonempty then 1 else 0) + (if e ⊆ X then 1 else 0) := by
    by_cases h : e ⊆ X
    · have ep := esize e he
      have en : e.Nonempty := Finset.card_pos.mp (by omega)
      simp [h,ep,en]
    · have less : (e∩X).card < 2 := by
        by_contra! bad
        have ee := Finset.eq_of_subset_of_card_le
          (show e∩X ⊆ e from Finset.inter_subset_left) (by simpa [esize e he] using bad)
        apply h; rw [← ee]; exact Finset.inter_subset_right
      by_cases non : (e∩X).Nonempty
      · have pos := Finset.card_pos.mpr non; simp [non,h]; omega
      · have zero := Finset.not_nonempty_iff_eq_empty.mp non; simp [h,zero]
  have sizes : H.card+I.card=2*s := by
    rw [← weight,← sumX]
    simp only [H,I,Finset.card_filter,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun e he => (onEdge e he).symm)
  have inc : I ⊆ H := by
    intro e he
    obtain ⟨ep,sub⟩ := Finset.mem_filter.mp he
    obtain ⟨x,xe⟩ := Finset.card_pos.mp (show 0 < e.card by rw [esize e ep]; decide)
    exact Finset.mem_filter.mpr ⟨ep,⟨x,Finset.mem_inter.mpr ⟨xe,sub xe⟩⟩⟩
  change (F.filter (fun Y => Y.card=2*j ∧ X ⊆ Y)).card = _
  rw [countFilter j (X ⊆ ·) (H ⊆ ·) encUpper]
  have lower (k : Nat) := countFilter k (· ⊆ X) (· ⊆ I) encLower
  change _ = ∑ k ∈ Finset.range (s+1), (F.filter (fun Y => Y.card=2*k ∧ Y ⊆ X)).card * _
  simp_rw [lower]
  exact cube_level_descent P H I q j s hc (Finset.filter_subset _ _)
    (Finset.filter_subset _ _) sizes (by have := Finset.card_le_card inc; omega) hsq hj hs

omit [DecidableEq α] in
theorem triangular_uniform (μ : Finset α → Nat) (q j : Nat) (jmid : j=q/2)
    (row : ∀ s ≤ j, ∀ X Y : Finset α, X.card=2*s → Y.card=2*s →
      (∑ k ∈ Finset.range (s+1),
        (∑ Z ∈ X.powersetCard (2*k), μ Z) * (q-2*s).choose (q-j-k)) =
      ∑ k ∈ Finset.range (s+1),
        (∑ Z ∈ Y.powersetCard (2*k), μ Z) * (q-2*s).choose (q-j-k)) :
    ∀ s ≤ j, ∀ X Y : Finset α, X.card=2*s → Y.card=2*s → μ X=μ Y := by
  classical
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs X Y hx hy
    have eq := row s hs X Y hx hy
    rw [Finset.sum_range_succ,Finset.sum_range_succ] at eq
    have same (k : Nat) (hk : k < s) :
        (∑ Z ∈ X.powersetCard (2*k), μ Z) = ∑ Z ∈ Y.powersetCard (2*k), μ Z := by
      obtain ⟨A,_,sz⟩ := Finset.exists_subset_card_eq (s:=X) (show 2*k ≤ X.card by omega)
      have uniform (W : Finset α) (hW : W.card=2*s) :
          (∑ Z ∈ W.powersetCard (2*k), μ Z) = (2*s).choose (2*k)*μ A := by
        calc
          _ = ∑ _Z ∈ W.powersetCard (2*k), μ A := Finset.sum_congr rfl
            (fun Z hZ => ih k hk (by omega) Z A (Finset.mem_powersetCard.mp hZ).2 sz)
          _ = _ := by simp [Finset.card_powersetCard,hW]
      exact (uniform X hx).trans (uniform Y hy).symm
    have smaller :
        (∑ k ∈ Finset.range s, (∑ Z ∈ X.powersetCard (2*k), μ Z) *
          (q-2*s).choose (q-j-k)) =
        ∑ k ∈ Finset.range s, (∑ Z ∈ Y.powersetCard (2*k), μ Z) *
          (q-2*s).choose (q-j-k) :=
      Finset.sum_congr rfl (fun k hk => by rw [same k (Finset.mem_range.mp hk)])
    rw [smaller] at eq
    have diag := Nat.add_left_cancel eq
    have a : X.powersetCard (2*s)={X} := by rw [← hx,Finset.powersetCard_self]
    have b : Y.powersetCard (2*s)={Y} := by rw [← hy,Finset.powersetCard_self]
    simp only [a,b,Finset.sum_singleton] at diag
    exact Nat.eq_of_mul_eq_mul_right (Nat.choose_pos (show q-j-s ≤ q-2*s by omega)) diag


theorem full_pairing_cube {q : Nat} (F : Finset (Finset (Fin (2*q))))
    (cl : Lattice F) (par : ∀ X ∈ F, X.card % 2=0) (full : F.card=2^q) :
    ∃ P : Finset (Finset (Fin (2*q))), P.card=q ∧ (∀ e ∈ P, e.card=2) ∧
      (∀ e ∈ P, ∀ f ∈ P, e ≠ f → Disjoint e f) ∧
      (∀ x, ∃ e ∈ P, x ∈ e) ∧ F=P.powerset.image (fun D => D.biUnion id) := by
  classical
  obtain ⟨P,pc,edges,gap,cov,hit⟩ := pairs_cover q Finset.univ F
    (by simp) cl (fun X hx => ⟨Finset.subset_univ _,par X hx⟩)
  refine ⟨P,pc,fun e he => (edges e he).2,gap,fun x => cov x (Finset.mem_univ x),?_⟩
  apply Finset.eq_of_subset_of_card_le
  · intro X hx
    let D := P.filter (· ⊆ X)
    refine Finset.mem_image.mpr ⟨D,Finset.mem_powerset.mpr (Finset.filter_subset _ _),?_⟩
    ext x
    constructor
    · intro h
      obtain ⟨e,he,xe⟩ := Finset.mem_biUnion.mp h
      exact (Finset.mem_filter.mp he).2 xe
    · intro xx
      obtain ⟨e,he,xe⟩ := cov x (Finset.mem_univ x)
      exact Finset.mem_biUnion.mpr ⟨e,Finset.mem_filter.mpr ⟨he,
        (hit X hx e he).resolve_right (fun no => Finset.disjoint_left.mp no xe xx)⟩,xe⟩
  · calc
      _ ≤ P.powerset.card := Finset.card_image_le
      _ = F.card := by simp [full,pc]

theorem closed_complement {q : Nat} (F : Finset (Finset (Fin (2*q))))
    (cl : Lattice F) (par : ∀ X ∈ F, X.card % 2=0) (full : F.card=2^q)
    (X : Finset (Fin (2*q))) : X ∈ F → Xᶜ ∈ F := by
  classical
  obtain ⟨P,_,_,apart,cov,rfl⟩ := full_pairing_cube F cl par full
  intro h
  obtain ⟨D,hD,rfl⟩ := Finset.mem_image.mp h
  have ds := Finset.mem_powerset.mp hD
  refine Finset.mem_image.mpr ⟨P \ D,Finset.mem_powerset.mpr Finset.sdiff_subset,?_⟩
  ext x
  simp only [Finset.mem_compl,Finset.mem_biUnion,Finset.mem_sdiff,id_eq]
  constructor
  · rintro ⟨e,⟨ep,ed⟩,xe⟩ ⟨f,fd,xf⟩
    have ne : e ≠ f := fun eq => ed (eq ▸ fd)
    exact Finset.disjoint_left.mp (apart e ep f (ds fd) ne) xe xf
  · intro no
    obtain ⟨e,ep,xe⟩ := cov x
    exact ⟨e,⟨ep,fun ed => no ⟨e,ed,xe⟩⟩,xe⟩

theorem count_members {q r : Nat} (F : Fin r → Finset (Finset (Fin (2*q))))
    (p : Finset (Fin (2*q)) → Prop) [DecidablePred p] :
    (∑ i : Fin r, ((F i).filter p).card) =
      ∑ X ∈ Finset.univ.filter p, mu F X := by
  classical
  unfold mu
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  have e : (F i).filter p = (Finset.univ.filter p).filter (· ∈ F i) := by
    ext X; simp [and_comm]
  simpa only [Finset.card_filter] using congrArg Finset.card e

theorem low_rigidity {q r b : Nat} (F : Fin r → Finset (Finset (Fin (2*q))))
    (cl : ∀ i, Lattice (F i)) (par : ∀ i, ∀ X ∈ F i, X.card % 2=0)
    (full : ∀ i, (F i).card=2^q)
    (mid : ∀ X, X.card=2*(q/2) → mu F X=b) :
    ∀ s ≤ q/2, ∀ X Y, X.card=2*s → Y.card=2*s → mu F X=mu F Y := by
  classical
  let j := q/2
  apply triangular_uniform (mu F) q j rfl
  intro s hs
  have walk (X : Finset (Fin (2*q))) (hx : X.card=2*s) :
      (∑ k ∈ Finset.range (s+1), (∑ Z ∈ X.powersetCard (2*k), mu F Z) *
        (q-2*s).choose (q-j-k)) = (2*q-2*s).choose (2*q-2*j) * b := by
    let lo (k : Nat) (Z : Finset (Fin (2*q))) := Z.card=2*k ∧ Z ⊆ X
    let up (Z : Finset (Fin (2*q))) := Z.card=2*j ∧ X ⊆ Z
    have lower (k : Nat) : Finset.univ.filter (lo k) = X.powersetCard (2*k) := by
      ext Z; simp [lo,Finset.mem_powersetCard,and_comm]
    have upper : Finset.univ.filter up =
        ((Finset.univ : Finset (Fin (2*q))).powersetCard (2*j)).filter (X ⊆ ·) := by
      ext Z; simp [up,Finset.mem_powersetCard]
    have each (i : Fin r) : ((F i).filter up).card =
        ∑ k ∈ Finset.range (s+1), ((F i).filter (lo k)).card * (q-2*s).choose (q-j-k) := by
      obtain ⟨P,pc,sz,dis,cov,eq⟩ := full_pairing_cube _ (cl i) (par i) (full i)
      rw [eq]
      exact pairing_descent P X q j s pc sz dis (fun x _ => cov x) hx
        (by dsimp [j] at hs; omega) (by dsimp [j]; omega) (by dsimp [j] at *; omega)
    calc
      _ = ∑ k ∈ Finset.range (s+1), (∑ i : Fin r, ((F i).filter (lo k)).card) *
          (q-2*s).choose (q-j-k) := Finset.sum_congr rfl (fun k _ => by
            rw [count_members,lower])
      _ = ∑ i : Fin r, ∑ k ∈ Finset.range (s+1), ((F i).filter (lo k)).card *
          (q-2*s).choose (q-j-k) := by simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      _ = ∑ i : Fin r, ((F i).filter up).card :=
        Finset.sum_congr rfl (fun i _ => (each i).symm)
      _ = ∑ Z ∈ Finset.univ.filter up, mu F Z := count_members F up
      _ = ∑ _Z ∈ Finset.univ.filter up, b := Finset.sum_congr rfl
        (fun Z hZ => mid Z (Finset.mem_filter.mp hZ).2.1)
      _ = _ := by
        rw [Finset.sum_const,upper,supersets_formula _ _ (Finset.subset_univ X) _
          (by simp; dsimp [j]; omega)]
        simp [hx]
  intro X Y hx hy
  exact (walk X hx).trans (walk Y hy).symm

theorem all_rigidity {q r b : Nat} (hq : 2 ≤ q) (F : Fin r → Finset (Finset (Fin (2*q))))
    (cl : ∀ i, Lattice (F i)) (par : ∀ i, ∀ X ∈ F i, X.card % 2=0)
    (cover : ∀ X, X.card % 2=0 → b ≤ mu F X)
    (tight : r*q.choose (q/2) = b*(2*q).choose (2*(q/2))) :
    (∀ i, (F i).card=2^q) ∧
      (∀ X, X.card % 2=0 → mu F X * (2*q).choose X.card = r*q.choose (X.card/2)) ∧
      (if q % 2 = 0 then q-1 else q-2) ∣ b := by
  classical
  obtain ⟨full,mid⟩ := full_and_uniform q hq r b F cl par cover tight
  have small := low_rigidity F cl par full mid
  have comp (X : Finset (Fin (2*q))) : mu F X = mu F Xᶜ := by
    unfold mu
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ,true_and]
    refine ⟨closed_complement _ (cl i) (par i) (full i) X,?_⟩
    intro hx
    simpa using closed_complement _ (cl i) (par i) (full i) Xᶜ hx
  have allEq (s : Nat) (hs : s ≤ q) (X Y : Finset (Fin (2*q)))
      (hx : X.card=2*s) (hy : Y.card=2*s) : mu F X=mu F Y := by
    by_cases h : s ≤ q/2
    · exact small s h X Y hx hy
    · rw [comp X,comp Y]
      apply small (q-s) (by omega)
      · rw [Finset.card_compl,hx,Fintype.card_fin]; omega
      · rw [Finset.card_compl,hy,Fintype.card_fin]; omega
  have pick (s : Nat) (hs : s ≤ q) : ∃ X : Finset (Fin (2*q)), X.card=2*s := by
    obtain ⟨X,_,hx⟩ := Finset.exists_subset_card_eq (s:=(Finset.univ : Finset (Fin (2*q))))
      (show 2*s ≤ Finset.univ.card by simpa using Nat.mul_le_mul_left 2 hs)
    exact ⟨X,hx⟩
  let v (s : Nat) := if hs : s ≤ q then mu F (pick s hs).choose else 0
  have fixed (s : Nat) (hs : s ≤ q) (X : Finset (Fin (2*q))) (hx : X.card=2*s) :
      mu F X = v s := by
    simp only [v,dite_eq_left hs]
    exact allEq s hs X _ hx (pick s hs).choose_spec
  have counts (s : Nat) (hs : s ≤ q) : (2*q).choose (2*s)*v s = r*q.choose s := by
    let S := (Finset.univ : Finset (Fin (2*q))).powersetCard (2*s)
    calc
      _ = ∑ _X ∈ S, v s := by simp [S,Finset.card_powersetCard]
      _ = ∑ X ∈ S, mu F X := Finset.sum_congr rfl (fun X hx =>
        (fixed s hs X (Finset.mem_powersetCard.mp hx).2).symm)
      _ = ∑ i, (layer (F i) (2*s)).card := incidence F _
      _ = ∑ _i : Fin r, q.choose s := Finset.sum_congr rfl
        (fun i _ => (slice_stats q hq (F i) (cl i) (par i)).2 (full i) s)
      _ = _ := by simp
  refine ⟨full,?_,?_⟩
  · intro X odd
    have bound : X.card ≤ 2*q := by simpa using X.card_le_univ
    have hs : X.card/2 ≤ q := by omega
    have hx : X.card=2*(X.card/2) := by omega
    rw [fixed _ hs X hx,mul_comm]
    conv_lhs => lhs; rw [hx]
    exact counts _ hs
  · have hm : q/2 ≤ q := by omega
    obtain ⟨X,hx⟩ := pick (q/2) hm
    rw [← mid X hx,fixed _ hm X hx]
    exact quota_divisor hq v counts

end ParityLattice
end PEqualNP.Outside.L_pcx_590

theorem PEqualNP.Outside.L_pcx_590 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ q r b : Nat, 2 ≤ q → 0 < b →
  let V := Fin (2*q)
  let j := q/2
  ∀ F : Fin r → Finset (Finset V),
    let μ := fun (X : Finset V) => (Finset.univ.filter (fun i => X ∈ F i)).card
    (∀ i, (∀ X ∈ F i, X.card % 2 = 0) ∧
      ∀ X ∈ F i, ∀ Y ∈ F i, X ∩ Y ∈ F i ∧ X ∪ Y ∈ F i) →
    (∀ X : Finset V, X.card % 2 = 0 → b ≤ μ X) →
    r * q.choose j = b * (2*q).choose (2*j) →
      (∀ i, (F i).card = 2^q) ∧
      (∀ X : Finset V, X.card % 2 = 0 →
        μ X * (2*q).choose X.card = r * q.choose (X.card/2)) ∧
      (if q % 2 = 0 then q-1 else q-2) ∣ b := by

  classical
  intro q r b hq _
  dsimp only
  intro F
  have decEq : (fun x y : Fin (2*q) => Classical.propDecidable (x = y)) =
      instDecidableEqFin (2*q) := Subsingleton.elim _ _
  rw [decEq]
  have count_eq (p : Fin r → Prop) (d e : DecidablePred p) :
      (@Finset.filter _ p d Finset.univ).card = (@Finset.filter _ p e Finset.univ).card := by
    cases Subsingleton.elim d e
    rfl
  have hits (X : Finset (Fin (2*q))) :
      (@Finset.filter _ (fun i => X ∈ F i) (fun _ => Classical.propDecidable _) Finset.univ).card =
        PEqualNP.Outside.L_pcx_590.ParityLattice.mu F X := count_eq _ _ _
  simp only [hits]
  intro lat cov tight
  have parityDecision : Classical.propDecidable (q % 2 = 0) =
      instDecidableEqNat (q % 2) 0 := Subsingleton.elim _ _
  rw [parityDecision]
  exact PEqualNP.Outside.L_pcx_590.ParityLattice.all_rigidity hq F
    (fun i => (lat i).2) (fun i => (lat i).1) cov tight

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

namespace PEqualNP.Outside.L_pcx_579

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

private lemma boundsBySize (n : Nat) : ∀ (A : Finset α), A.card = n →
    ∀ (F : Finset (Finset α)) (c : Nat), c < 2 → Lattice F →
    (∀ X ∈ F, X ⊆ A ∧ X.card % 2 = c) →
    ∀ j : Nat, (layer F (2*j+c)).card ≤ ((A.card-c)/2).choose j := by
  classical
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A nA F c hc closed hF
    by_cases varying : ∃ i : α, (∃ X ∈ F, i ∈ X) ∧ (∃ Y ∈ F, i ∉ Y)
    · obtain ⟨i, hI, hO⟩ := varying
      obtain ⟨X, hX, hiX⟩ := hI
      obtain ⟨v, hne, same⟩ := profile_pair (closed := ⟨⟨X,hX⟩,closed⟩) c
        (fun Y hY => (hF Y hY).2) ⟨X,hX,hiX⟩ hO
      let B : Finset α := {i,v}
      have bcard : B.card = 2 := by simp [B,Ne.symm hne]
      have incl (Y : Finset α) (hY : Y ∈ F) (hi : i ∈ Y) : B ⊆ Y := by
        intro z hz
        simp only [B, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact hi
        · exact (same Y hY).1 hi
      have rem (Y : Finset α) (hY : Y ∈ F) (hi : i ∉ Y) : Y \ B = Y := by
        ext z
        simp only [Finset.mem_sdiff]
        refine ⟨And.left, fun hz => ⟨hz, ?_⟩⟩
        intro e
        simp only [B, Finset.mem_insert, Finset.mem_singleton] at e
        rcases e with rfl | rfl
        · exact hi hz
        · exact hi ((same Y hY).2 hz)
      have bA : B ⊆ A := (incl X hX hiX).trans (hF X hX).1
      let A' := A \ B
      let F' := F.image (fun Y => Y \ B)
      have mA : A'.card + 2 = A.card := by simpa [A',bcard] using Finset.card_sdiff_add_card_eq_card bA
      have reduce (Y : Finset α) (hY : Y ∈ F) (hi : i ∈ Y) :
          (Y \ B).card + 2 = Y.card := by
        simpa [bcard] using Finset.card_sdiff_add_card_eq_card (incl Y hY hi)
      have cF' : Lattice F' := by
        intro U hU V hV
        obtain ⟨U,uMem,rfl⟩ := Finset.mem_image.mp hU
        obtain ⟨V,vMem,rfl⟩ := Finset.mem_image.mp hV
        constructor
        · refine Finset.mem_image.mpr ⟨U∩V,(closed U uMem V vMem).1,?_⟩
          ext x; simp; tauto
        · refine Finset.mem_image.mpr ⟨U∪V,(closed U uMem V vMem).2,?_⟩
          ext x; simp; tauto
      have supF' : ∀ Y ∈ F', Y ⊆ A' ∧ Y.card % 2 = c := by
        rintro _ hY
        obtain ⟨Y,yMem,rfl⟩ := Finset.mem_image.mp hY
        refine ⟨fun x hx => Finset.mem_sdiff.mpr ⟨(hF Y yMem).1 (Finset.mem_sdiff.mp hx).1,
          (Finset.mem_sdiff.mp hx).2⟩, ?_⟩
        have h := (hF Y yMem).2
        by_cases hi : i ∈ Y
        · have := reduce Y yMem hi; omega
        · rw [rem Y yMem hi]; exact h
      have smaller := ih A'.card (by omega) A' rfl F' c hc cF' supF'
      have ac : c ≤ A'.card := by
        have e := Finset.mem_image_of_mem (fun Y => Y \ B) hX
        have ⟨s,t⟩ := supF' _ e
        have := Finset.card_le_card s
        omega
      have splitK : (A.card-c)/2 = (A'.card-c)/2+1 := by omega
      intro j
      let W := layer F (2*j+c)
      have ofW {Y} (hY : Y ∈ W) : Y ∈ F ∧ Y.card = 2*j+c := Finset.mem_filter.mp hY
      let W0 := W.filter (i ∉ ·)
      let W1 := W.filter (i ∈ ·)
      have count : W1.card + W0.card = W.card := Finset.card_filter_add_card_filter_not (s:=W) (fun Y => i ∈ Y)
      have noBound : W0.card ≤ ((A'.card-c)/2).choose j := by
        apply le_trans _ (smaller j)
        apply Finset.card_le_card
        intro Y hY
        have ⟨hw, hni⟩ := Finset.mem_filter.mp hY
        have ⟨hy, w⟩ := ofW hw
        exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨Y,hy,rem Y hy hni⟩,w⟩
      change W.card ≤ _
      rw [splitK]
      cases j with
      | zero =>
        have w1 : W1 = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro Y hy
          obtain ⟨hw, hi⟩ := Finset.mem_filter.mp hy
          obtain ⟨hy, hcard⟩ := ofW hw
          have := reduce Y hy hi
          omega
        simp only [w1,Finset.card_empty,Nat.zero_add] at count
        simpa [←count] using noBound
      | succ j =>
        have yesBound : W1.card ≤ ((A'.card-c)/2).choose j := by
          apply le_trans _ (smaller j)
          apply Finset.card_le_card_of_injOn (fun Y => Y \ B)
          · intro Y hy
            obtain ⟨hw, hi⟩ := Finset.mem_filter.mp hy
            obtain ⟨hy, hyc⟩ := ofW hw
            have u := reduce Y hy hi
            exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hy,by change (Y \ B).card = 2*j+c; omega⟩
          · intro Y hy Z hz eq
            obtain ⟨hy',hi⟩ := Finset.mem_filter.mp hy
            obtain ⟨hz',hi'⟩ := Finset.mem_filter.mp hz
            have u := congrArg (· ∪ B) eq
            simpa [Finset.sdiff_union_of_subset (incl Y (ofW hy').1 hi),
              Finset.sdiff_union_of_subset (incl Z (ofW hz').1 hi')] using u
        rw [Nat.choose_succ_succ']
        omega
    · intro j
      have tiny : F.card ≤ 1 := by
        by_contra! h
        obtain ⟨X,hX,Y,hY,hne⟩ := Finset.one_lt_card.mp h
        apply hne
        ext i
        constructor
        · intro h; by_contra hy; exact varying ⟨i,⟨X,hX,h⟩,⟨Y,hY,hy⟩⟩
        · intro h; by_contra hx; exact varying ⟨i,⟨Y,hY,h⟩,⟨X,hX,hx⟩⟩
      by_cases hj : j ≤ (A.card-c)/2
      · have h := Nat.choose_pos hj
        have s := Finset.card_le_card (Finset.filter_subset (fun X : Finset α => X.card = 2*j+c) F)
        change (F.filter _).card ≤ _
        omega
      · have e : layer F (2*j+c) = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro X h
          obtain ⟨hx,eq⟩ := Finset.mem_filter.mp h
          have a := Finset.card_le_card (hF X hx).1
          omega
        simp [e]

theorem layer_bound (A : Finset α) (F : Finset (Finset α)) (c : Nat) (hc : c < 2)
    (closed : Lattice F) (hF : ∀ X ∈ F, X ⊆ A ∧ X.card % 2 = c) (j : Nat) :
    (layer F (2*j+c)).card ≤ ((A.card-c)/2).choose j :=
  boundsBySize A.card A rfl F c hc closed hF j

end ParityLattice

namespace ParityLattice

theorem quota_lower (m c r u : Nat) (hc : c < 2) (G : Fin r → Finset (Finset (Fin m)))
    (closed : ∀ i, Lattice (G i)) (parity : ∀ i, ∀ X ∈ G i, X.card % 2 = c)
    (need : Fin ((m-c)/2+1) → Nat)
    (covers : ∀ j, ∀ X : Finset (Fin m), X.card = 2*j.val+c →
      u * need j ≤ (Finset.univ.filter (fun i => X ∈ G i)).card)
    (j : Fin ((m-c)/2+1)) :
    u * need j * m.choose (2*j.val+c) ≤ r * ((m-c)/2).choose j.val := by
  classical
  let w := 2*j.val+c
  let S := (Finset.univ : Finset (Fin m)).powersetCard w
  have id : (∑ X ∈ S, (Finset.univ.filter (fun i => X ∈ G i)).card) =
      ∑ i : Fin r, ((G i).filter (fun X => X.card = w)).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    have e : S.filter (fun X => X ∈ G i) = (G i).filter (fun X => X.card = w) := by
      ext X; simp [S,Finset.mem_powersetCard,and_comm]
    simpa only [Finset.card_filter] using congrArg Finset.card e
  calc
    _ = ∑ _X ∈ S, u * need j := by simp [S,w,Finset.card_powersetCard,mul_comm]
    _ ≤ ∑ X ∈ S, (Finset.univ.filter (fun i => X ∈ G i)).card := by
      apply Finset.sum_le_sum
      intro X h
      exact covers j X (Finset.mem_powersetCard.mp h).2
    _ = _ := id
    _ ≤ ∑ _i : Fin r, ((m-c)/2).choose j.val := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [layer,w,Finset.card_univ,Fintype.card_fin] using layer_bound Finset.univ (G i) c hc
        (closed i) (fun X hX => ⟨Finset.subset_univ _,parity i X hX⟩) j.val
    _ = _ := by simp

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
open scoped BigOperators

private theorem maxRatio {ι : Type} [Fintype ι] [Nonempty ι] (N M : ι → Nat)
    (pos : ∀ i, 0 < M i) : ∃ b, ∀ j, N j * M b ≤ N b * M j := by
  classical
  have chooseMax (S : Finset ι) (ne : S.Nonempty) :
      ∃ b ∈ S, ∀ j ∈ S, N j * M b ≤ N b * M j := by
    induction S using Finset.induction_on with
    | empty => simp at ne
    | @insert a S ha ih =>
      by_cases nS : S.Nonempty
      · obtain ⟨b,hb,hmax⟩ := ih nS
        by_cases test : N b * M a ≤ N a * M b
        · refine ⟨a,Finset.mem_insert_self _ _,?_⟩
          intro j hj
          rcases Finset.mem_insert.mp hj with rfl | hj
          · exact le_rfl
          · apply Nat.le_of_mul_le_mul_right _ (pos b)
            calc
              _ = (N j * M b) * M a := by ac_rfl
              _ ≤ (N b * M j) * M a := Nat.mul_le_mul_right _ (hmax j hj)
              _ = (N b * M a) * M j := by ac_rfl
              _ ≤ (N a * M b) * M j := Nat.mul_le_mul_right _ test
              _ = _ := by ac_rfl
        · refine ⟨b,Finset.mem_insert_of_mem hb,?_⟩
          intro j hj
          rcases Finset.mem_insert.mp hj with rfl | hj
          · omega
          · exact hmax j hj
      · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp nS
        exact ⟨a,by simp,by simp⟩
  obtain ⟨i,_,hi⟩ := chooseMax Finset.univ Finset.univ_nonempty
  exact ⟨i,fun j => hi j (Finset.mem_univ _)⟩

theorem attainable (m c : Nat) (hc : c < 2) (hm : c ≤ m)
    (need : Fin ((m-c)/2+1) → Nat) :
    ∃ (r u : Nat) (G : Fin r → Board m), 0 < u ∧
      (∀ i, (∀ X ∈ G i, X.card % 2 = c) ∧
          ∀ X ∈ G i, ∀ Y ∈ G i, X∩Y ∈ G i ∧ X∪Y ∈ G i) ∧
      (∀ j, ∀ X : Finset (Fin m), X.card = 2*j.val+c →
        u * need j ≤ (Finset.univ.filter (fun i => X ∈ G i)).card) ∧
      ∃ j : Fin ((m-c)/2+1), u * need j * m.choose (2*j.val+c) = r * ((m-c)/2).choose j.val := by
  classical
  let k := (m-c)/2
  let J := Fin (k+1)
  obtain ⟨F,hp,hl,layer⟩ := pairCube m c hm
  have pick (j : J) : ∃ X : Finset (Fin m), X.card = 2*j.val+c := by
    have lim : 2*j.val+c ≤ (Finset.univ : Finset (Fin m)).card := by
      have h := j.isLt; change j.val < (m-c)/2+1 at h
      simp; omega
    obtain ⟨X,_,eq⟩ := Finset.exists_subset_card_eq lim
    exact ⟨X,eq⟩
  choose reps hrep using pick
  let M (j : J) := multiplicity F (reps j)
  have counts (j : J) : m.choose (2*j.val+c) * M j =
      Fintype.card (Perm m) * k.choose j.val := by
    simpa only [layer] using orbit_count F _ (reps j) (hrep j)
  have pos (j : J) : 0 < M j := by
    have p : 0 < Fintype.card (Perm m) * k.choose j.val :=
      Nat.mul_pos Fintype.card_pos (Nat.choose_pos (Nat.le_of_lt_succ j.isLt))
    by_contra! h
    have z : M j = 0 := by omega
    rw [← counts j,z,Nat.mul_zero] at p
    exact p.false
  obtain ⟨b,hmax⟩ := maxRatio need M pos
  let T := Fin (need b) × Perm m
  let r := Fintype.card T
  let e : Fin r ≃ T := (Fintype.equivFin T).symm
  let G (i : Fin r) := action F (e i).2
  have hits (X : Finset (Fin m)) :
      (Finset.univ.filter (fun i => X ∈ G i)).card = need b * multiplicity F X := by
    simp only [multiplicity,Finset.card_filter]
    calc
      _ = ∑ z : T, (if X ∈ action F z.2 then 1 else 0 : Nat) :=
        e.sum_comp (fun z : T => if X ∈ action F z.2 then 1 else 0)
      _ = _ := by
        rw [Fintype.sum_prod_type]
        change (∑ _i : Fin (need b), (∑ s : Perm m, if X ∈ action F s then (1 : Nat) else 0)) =
          need b * ∑ s : Perm m, if X ∈ action F s then (1 : Nat) else 0
        rw [Finset.sum_const]
        simp
  refine ⟨r,M b,G,pos b,?_,?_,b,?_⟩
  · intro i
    constructor
    · intro X hX
      simpa [Nat.mod_eq_of_lt hc] using hp _ ((in_action _ _ _).1 hX)
    · intro X hX Y hY
      obtain ⟨hI,hU⟩ := hl _ ((in_action _ _ _).1 hX) _ ((in_action _ _ _).1 hY)
      constructor
      · apply (in_action _ _ _).2; simpa only [Finset.map_inter] using hI
      · apply (in_action _ _ _).2; simpa only [Finset.map_union] using hU
  · intro j X hX
    rw [hits, multiplicity_eq F (hX.trans (hrep j).symm)]
    simpa only [Nat.mul_comm (M b)] using hmax j
  · calc
      _ = need b * (m.choose (2*b.val+c) * M b) := by ac_rfl
      _ = need b * (Fintype.card (Perm m) * k.choose b.val) := by rw [counts]
      _ = _ := by simp [r,T,k,Nat.mul_assoc]

end
end PigeonParity

end PEqualNP.Outside.L_pcx_579

theorem PEqualNP.Outside.L_pcx_579 : letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ m c : Nat, c < 2 → c ≤ m →
  let V := Fin m
  let k := (m-c)/2
  let ok := fun (F : Finset (Finset V)) =>
    (∀ X ∈ F, X.card % 2 = c) ∧
    ∀ X ∈ F, ∀ Y ∈ F, X ∩ Y ∈ F ∧ X ∪ Y ∈ F
  ∀ need : Fin (k+1) → Nat,
    let covers := fun (r u : Nat) (G : Fin r → Finset (Finset V)) =>
      (∀ i, ok (G i)) ∧ ∀ (j : Fin (k+1)) (X : Finset V), X.card = 2*j.val+c →
        u * need j ≤ (Finset.univ.filter (fun i => X ∈ G i)).card
    (∀ r u G, covers r u G → ∀ j : Fin (k+1),
      u * need j * m.choose (2*j.val+c) ≤ r * k.choose j.val) ∧
    ∃ (r u : Nat) (G : Fin r → Finset (Finset V)), 0 < u ∧ covers r u G ∧
      ∃ j : Fin (k+1), u * need j * m.choose (2*j.val+c) = r * k.choose j.val := by
  classical
  intro m c hc hm
  dsimp only
  have decEq : (fun x y : Fin m => Classical.propDecidable (x = y)) = instDecidableEqFin m :=
    Subsingleton.elim _ _
  rw [decEq]
  intro need
  have switchFilter {r x : Nat} (p : Fin r → Prop) {d e : DecidablePred p}
      (h : x ≤ (@Finset.filter (Fin r) p d Finset.univ).card) :
      x ≤ (@Finset.filter (Fin r) p e Finset.univ).card := by
    have eq : d = e := Subsingleton.elim _ _
    cases eq
    exact h
  constructor
  · intro r u G h j
    obtain ⟨ok,covers⟩ := h
    exact PEqualNP.Outside.L_pcx_579.ParityLattice.quota_lower m c r u hc G
      (fun i => (ok i).2) (fun i => (ok i).1) need
      (fun y X hy => switchFilter (fun i => X ∈ G i) (covers y X hy)) j
  · obtain ⟨r,u,G,hu,ok,covers,tight⟩ :=
      PEqualNP.Outside.L_pcx_579.PigeonParity.attainable m c hc hm need
    exact ⟨r,u,G,hu,⟨ok,fun y X hy => switchFilter (fun i => X ∈ G i) (covers y X hy)⟩,tight⟩

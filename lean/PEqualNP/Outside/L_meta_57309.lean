import PEqualNP.Defs
import PEqualNP.Library.Helpers.GraphSampleDistance

namespace PEqualNP.Outside.L_meta_57309

open scoped Classical

abbrev Cut (c : Nat) := Finset (Finset (Fin c))

def properCut (K : Finset (Fin c)) (A : Cut c) : Prop :=
  A.Nonempty ∧ A ⊆ K.powerset ∧ K ∉ A ∧ ∀ T ∈ A, ∀ U ⊆ T, U ∈ A

noncomputable def boundary (A : Cut c) (j : Fin c) : Nat :=
  (A.filter (fun T => j ∉ T ∧ insert j T ∉ A)).card

def pathMass (l : List (Cut c)) : Nat := (l.map Finset.card).sum

noncomputable def pathCost (l : List (Cut c)) (j : Fin c) : Nat :=
  (l.map (fun A => boundary A j)).sum

def residues (o : Nat) (l : List (Cut c)) : List Nat :=
  (List.range (l.length+1)).map (fun i => pathMass (l.take i) % o)

noncomputable def stack (l : List (Cut c)) (T : Finset (Fin c)) : Nat :=
  (l.map (fun A => if T ∈ A then 1 else 0)).sum

noncomputable def floorFaces (K : Finset (Fin c)) (j : Fin c) :=
  K.powerset.filter (fun T => j ∉ T)

theorem pathMass_append (l r : List (Cut c)) : pathMass (l ++ r) = pathMass l + pathMass r := by
  simp [pathMass]

theorem pathCost_append (l r : List (Cut c)) (j : Fin c) :
    pathCost (l ++ r) j = pathCost l j + pathCost r j := by
  simp [pathCost]

theorem residues_simple (o : Nat) (ho : 0 < o) (l : List (Cut c)) :
    ∃ r : List (Cut c), r.length < o ∧ (∀ A ∈ r, A ∈ l) ∧ (residues o r).Nodup ∧
      pathMass r ≤ pathMass l ∧ pathMass r % o = pathMass l % o ∧
      ∀ j, pathCost r j ≤ pathCost l j := by
  let P (r : List (Cut c)) := (∀ A ∈ r, A ∈ l) ∧ pathMass r ≤ pathMass l ∧
    pathMass r % o = pathMass l % o ∧ ∀ j, pathCost r j ≤ pathCost l j
  let Q (k : Nat) := ∃ r, r.length = k ∧ P r
  have hex : ∃ k, Q k := ⟨_, l, rfl, fun _ h => h, le_rfl, rfl, fun _ => le_rfl⟩
  obtain ⟨r, hr, hsub, hmass, hmod, hcost⟩ := Nat.find_spec hex
  have hget (i : Nat) (hi : i < (residues o r).length) :
      (residues o r)[i] = pathMass (r.take i) % o := by simp [residues]
  have hlen : (residues o r).length = r.length+1 := by simp [residues]
  have hs : ∀ i j, i < j → j ≤ r.length → pathMass (r.take i) % o ≠ pathMass (r.take j) % o := by
    intro i j hij hj heq
    let a := r.take i
    let b := (r.drop i).take (j-i)
    let d := r.drop j
    have hab : a ++ b = r.take j := by
      unfold a b
      rw [← List.take_add, Nat.add_sub_of_le hij.le]
    have hall : r = a ++ b ++ d := by rw [hab]; exact (List.take_append_drop _ _).symm
    have hshort : (a ++ d).length < r.length := by
      have ha : a.length = i := by simp [a, Nat.min_eq_left (hij.le.trans hj)]
      have hd : d.length = r.length-j := by simp [d]
      simp only [List.length_append, ha, hd]; omega
    have hmid : pathMass (a ++ d) % o = pathMass r % o := by
      calc
        pathMass (a ++ d) % o = (pathMass a % o + pathMass d % o) % o := by
          rw [pathMass_append, Nat.add_mod]
        _ = (pathMass (r.take j) % o + pathMass d % o) % o := by rw [← heq]
        _ = pathMass r % o := by
          rw [← Nat.add_mod, ← pathMass_append, ← hab, ← hall]
    have hp : P (a ++ d) := by
      refine ⟨?_, ?_, hmid.trans hmod, ?_⟩
      · intro A hA
        apply hsub A
        rw [hall, List.mem_append, List.mem_append]
        rcases List.mem_append.mp hA with hA | hA
        · exact Or.inl (Or.inl hA)
        · exact Or.inr hA
      · apply Nat.le_trans _ hmass
        have e := congrArg pathMass hall
        simp only [pathMass_append] at e ⊢
        omega
      · intro j
        apply Nat.le_trans _ (hcost j)
        have e := congrArg (fun r => pathCost r j) hall
        simp only [pathCost_append] at e ⊢
        omega
    exact (Nat.not_le_of_lt (hshort.trans_eq hr)) (Nat.find_min' hex ⟨a ++ d, rfl, hp⟩)
  have hnodup : (residues o r).Nodup := by
    rw [List.nodup_iff_injective_get]
    intro i j hij
    change (residues o r)[i.val] = (residues o r)[j.val] at hij
    rw [hget, hget] at hij
    have hi : i.val < r.length+1 := by simpa only [hlen] using i.isLt
    have hj : j.val < r.length+1 := by simpa only [hlen] using j.isLt
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with h | h | h
    · exact (hs _ _ h (by omega) hij).elim
    · exact h
    · exact (hs _ _ h (by omega) hij.symm).elim
  let f (i : Fin (residues o r).length) : Fin o := ⟨(residues o r)[i.val], by
    rw [hget]; exact Nat.mod_lt _ ho⟩
  have hcard := Fintype.card_le_of_injective f (fun i j h =>
    (List.nodup_iff_injective_get.mp hnodup) (congrArg Fin.val h))
  simp only [Fintype.card_fin, hlen] at hcard
  exact ⟨r, by omega, hsub, hnodup, hmass, hmod, hcost⟩

theorem stack_le (l : List (Cut c)) (T : Finset (Fin c)) : stack l T ≤ l.length := by
  induction l with
  | nil => simp [stack]
  | cons A l ih =>
    simp only [stack, List.map_cons, List.sum_cons, List.length_cons] at *
    split <;> omega

theorem stack_antitone {K : Finset (Fin c)} {l : List (Cut c)}
    (hl : ∀ A ∈ l, properCut K A) {T U : Finset (Fin c)} (h : T ⊆ U) : stack l U ≤ stack l T := by
  induction l with
  | nil => simp [stack]
  | cons A l ih =>
    have ha := hl A (by simp)
    have hr := ih (fun B hb => hl B (by simp [hb]))
    change (if U ∈ A then 1 else 0) + stack l U ≤ (if T ∈ A then 1 else 0) + stack l T
    by_cases hu : U ∈ A
    · simp [hu, ha.2.2.2 U hu T h, hr]
    · simp only [hu, ite_false, zero_add]; exact hr.trans (Nat.le_add_left _ _)

theorem layer_stack {K : Finset (Fin c)} (v : Finset (Fin c) → Nat)
    (hv : ∀ T ⊆ K, ∀ U ⊆ T, v T ≤ v U) (top : v K = 0) :
    ∃ l : List (Cut c), (∀ A ∈ l, properCut K A) ∧ ∀ T ⊆ K, stack l T = v T := by
  have aux (b : Nat) : ∀ v : Finset (Fin c) → Nat, v ∅ = b →
      (∀ T ⊆ K, ∀ U ⊆ T, v T ≤ v U) → v K = 0 →
      ∃ l : List (Cut c), (∀ A ∈ l, properCut K A) ∧ ∀ T ⊆ K, stack l T = v T := by
    induction b with
    | zero =>
      intro v hv₀ hv _
      refine ⟨[], by simp, fun T hT => ?_⟩
      have h := hv T hT ∅ (Finset.empty_subset _)
      simp [stack]; omega
    | succ b ih =>
      intro v hv₀ hv top
      let A := K.powerset.filter (fun T => 0 < v T)
      have ha : properCut K A := by
        refine ⟨⟨∅, by simp [A, hv₀]⟩, Finset.filter_subset _ _, by simp [A, top], ?_⟩
        intro T hT U hU
        have ht := Finset.mem_filter.mp hT
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hU.trans (Finset.mem_powerset.mp ht.1)), ?_⟩
        exact ht.2.trans_le (hv T (Finset.mem_powerset.mp ht.1) U hU)
      obtain ⟨l, hl, hlval⟩ := ih (fun T => v T - 1) (by simp [hv₀])
        (fun T hT U hU => Nat.sub_le_sub_right (hv T hT U hU) 1) (by simp [top])
      refine ⟨A :: l, ?_, ?_⟩
      · intro B hB
        rcases List.mem_cons.mp hB with rfl | hh
        · exact ha
        · exact hl B hh
      · intro T hT
        change (if T ∈ A then 1 else 0) + stack l T = v T
        rw [hlval T hT]
        by_cases hp : 0 < v T <;> simp [A, hT, hp] <;> omega
  exact aux (v ∅) v rfl hv top

theorem stack_mass {K : Finset (Fin c)} {l : List (Cut c)} (hl : ∀ A ∈ l, properCut K A) :
    K.powerset.sum (stack l) = pathMass l := by
  induction l with
  | nil => simp [stack, pathMass]
  | cons A l ih =>
    have ha := (hl A (by simp)).2.1
    have hr := ih (fun B hb => hl B (by simp [hb]))
    have e : K.powerset.filter (fun T => T ∈ A) = A := by
      ext T; simp only [Finset.mem_filter]; exact ⟨And.right, fun ht => ⟨ha ht, ht⟩⟩
    change (∑ T ∈ K.powerset, ((if T ∈ A then 1 else 0) + stack l T)) = A.card + pathMass l
    rw [Finset.sum_add_distrib, hr, ← Finset.sum_filter, e]
    simp

theorem stack_variation {K : Finset (Fin c)} {l : List (Cut c)} (hl : ∀ A ∈ l, properCut K A)
    (j : Fin c) : (floorFaces K j).sum (fun T => stack l T - stack l (insert j T)) = pathCost l j := by
  induction l with
  | nil => simp [stack, pathCost]
  | cons A l ih =>
    have ha := hl A (by simp)
    have hrest : ∀ B ∈ l, properCut K B := fun B hb => hl B (by simp [hb])
    have e : (floorFaces K j).filter (fun T => T ∈ A ∧ insert j T ∉ A) =
        A.filter (fun T => j ∉ T ∧ insert j T ∉ A) := by
      ext T; simp only [floorFaces, Finset.mem_filter]
      constructor
      · rintro ⟨⟨_, h⟩, hA, hn⟩; exact ⟨hA, h, hn⟩
      · rintro ⟨hA, h, hn⟩; exact ⟨⟨ha.2.1 hA, h⟩, hA, hn⟩
    calc
      _ = (floorFaces K j).sum (fun T => (if T ∈ A ∧ insert j T ∉ A then 1 else 0) +
          (stack l T - stack l (insert j T))) := by
        apply Finset.sum_congr rfl
        intro T _
        have hh := stack_antitone hrest (Finset.subset_insert j T)
        change ((if T ∈ A then 1 else 0) + stack l T) -
          ((if insert j T ∈ A then 1 else 0) + stack l (insert j T)) = _
        by_cases hU : insert j T ∈ A
        · have hT := ha.2.2.2 _ hU _ (Finset.subset_insert j T)
          simp [hU, hT]; omega
        · by_cases hT : T ∈ A <;> simp [hU, hT] <;> omega
      _ = _ := by
        change _ = boundary A j + pathCost l j
        rw [Finset.sum_add_distrib, ih hrest, ← Finset.sum_filter, e]
        simp [boundary]

end PEqualNP.Outside.L_meta_57309

namespace PEqualNP.Outside.L_meta_57309
open scoped Classical
variable {α : Type} [DecidableEq α]
abbrev Row (α : Type) := Finset α
theorem notBoth {B x : Row α} (ne : B.Nonempty) (l : Disjoint x B) : ¬ B⊆x := by
  obtain ⟨a,ha⟩ := ne;exact fun h => Finset.disjoint_left.mp l (h ha) ha
theorem loErase (x B : Row α) : Disjoint (x\B) B := Finset.sdiff_disjoint
theorem recover {B x : Row α} (h : Disjoint x B) : (x∪B)\B=x := Finset.union_sdiff_cancel_right h
theorem restore {B x : Row α} (h : B⊆x) : x\B∪B=x := Finset.sdiff_union_of_subset h
theorem high (x B : Row α) : B⊆x∪B := Finset.subset_union_right
theorem pairsSum (S : Finset (Row α)) (B : Row α) (ne : B.Nonempty)
    (closed : ∀x,Disjoint x B → (x∈S ↔ x∪B∈S)) (f : Row α → ℕ) :
    S.sum f=(S.filter (fun x => Disjoint x B)).sum (fun x => f x+f (x∪B))+
      (S.filter (fun x => ¬Disjoint x B ∧ ¬B⊆x)).sum f := by
  classical
  let L := S.filter (fun x => Disjoint x B)
  let H := S.filter (fun x => B⊆x)
  let R := S.filter (fun x => ¬Disjoint x B ∧ ¬B⊆x)
  have hi : H=L.image (fun x => x∪B) := by
    ext x;simp only [H,L,Finset.mem_filter,Finset.mem_image]
    constructor
    · rintro ⟨inside,h⟩; have eq := restore h
      exact ⟨x\B,⟨(closed _ (loErase _ _)).mpr (by rwa [eq]),loErase _ _⟩,eq⟩
    · rintro ⟨y,⟨inside,h⟩,rfl⟩;exact ⟨(closed _ h).mp inside,high _ _⟩
  have hl : Disjoint L H := Finset.disjoint_left.mpr (fun x h k => notBoth ne (Finset.mem_filter.mp h).2 (Finset.mem_filter.mp k).2)
  have hr : Disjoint (L∪H) R := by
    apply Finset.disjoint_left.mpr;intro x h k;rcases Finset.mem_union.mp h with l|u
    · exact (Finset.mem_filter.mp k).2.1 (Finset.mem_filter.mp l).2
    · exact (Finset.mem_filter.mp k).2.2 (Finset.mem_filter.mp u).2
  have decomp : (L∪H)∪R=S := by ext x;simp [L,H,R];tauto
  have inj : Set.InjOn (fun x : Row α => x∪B) L := by
    intro x hx y hy h
    simpa only [recover (Finset.mem_filter.mp hx).2,recover (Finset.mem_filter.mp hy).2] using congrArg (fun t : Row α => t\B) h
  change S.sum f=L.sum _+R.sum f
  calc
    S.sum f = ((L∪H)∪R).sum f := by rw [decomp]
    _ = (L.sum f+H.sum f)+R.sum f := by rw [Finset.sum_union hr,Finset.sum_union hl]
    _ = _ := by rw [hi,Finset.sum_image inj,Finset.sum_add_distrib]
theorem pairCompare (S : Finset (Row α)) (B : Row α) (ne : B.Nonempty)
    (closed : ∀x,Disjoint x B → (x∈S ↔ x∪B∈S)) (f g : Row α → ℕ)
    (pairs : ∀x∈S,Disjoint x B → f x+f (x∪B) ≤ g x+g (x∪B))
    (other : ∀x∈S,¬Disjoint x B → ¬ B⊆x → f x≤g x) : S.sum f ≤ S.sum g := by
  rw [pairsSum S B ne closed f,pairsSum S B ne closed g];apply Nat.add_le_add
  · apply Finset.sum_le_sum; intro x h;exact pairs x (Finset.mem_filter.mp h).1 (Finset.mem_filter.mp h).2
  · apply Finset.sum_le_sum; intro x h;obtain ⟨h,a,b⟩ := Finset.mem_filter.mp h;exact other x h a b
noncomputable def sortW (B : Row α) (w : Row α → Nat) (x : Row α) :=
  if Disjoint x B then max (w x) (w (x∪B)) else if B⊆x then min (w (x\B)) (w x) else w x
theorem lowValue (B : Row α) (w : Row α → ℕ) {x} (l : Disjoint x B) :
    sortW B w x=max (w x) (w (x∪B)) := by simp [sortW,l]
theorem highValue (B : Row α) (ne : B.Nonempty) (w : Row α → ℕ) {x} (l : Disjoint x B) :
    sortW B w (x∪B)=min (w x) (w (x∪B)) := by
  have h := high x B
  have n : ¬Disjoint (x∪B) B := fun d => notBoth ne d h
  simp [sortW,n,h,recover l]
theorem outsideValue (B : Row α) (w : Row α → ℕ) {x} (h : ¬Disjoint x B) (n : ¬B⊆x) :
    sortW B w x=w x := by simp [sortW,h,n]
end PEqualNP.Outside.L_meta_57309

namespace PEqualNP.Outside.L_meta_57309
open scoped Classical
variable {α : Type} [DecidableEq α] [Fintype α]
def lowSet (C : Row α) := Finset.univ.filter (fun x : Row α => Disjoint x C)
def overlap (C : Row α) (w : Row α → Nat) := (lowSet C).sum (fun x => min (w x) (w (x∪C)))
def sortedAt (C : Row α) (w : Row α → Nat) := ∀x,Disjoint x C → w (x∪C) ≤ w x
theorem switch (x B C : Row α) : x∪B∪C=x∪C∪B := by ext a;simp;tauto
theorem sameLow (x : Row α) {B C : Row α} (bc : Disjoint B C) : Disjoint (x∪C) B ↔ Disjoint x B := by simp [Finset.disjoint_union_left,bc.symm]
theorem sameHigh (x : Row α) {B C : Row α} (bc : Disjoint B C) : B⊆x∪C ↔ B⊆x := by
  constructor
  · intro h a ha;rcases Finset.mem_union.mp (h ha) with hx|hc
    · exact hx
    · exact (Finset.disjoint_left.mp bc ha hc).elim
  · intro h;exact h.trans Finset.subset_union_left
theorem erasedUnion (x : Row α) {B C : Row α} (bc : Disjoint B C) : (x∪C)\B=x\B∪C := by
  rw [Finset.union_sdiff_distrib,Finset.sdiff_eq_self_of_disjoint bc.symm]
theorem sortsSelf (B : Row α) (ne : B.Nonempty) (w : Row α → Nat) : sortedAt B (sortW B w) := by
  intro x l;rw [highValue _ ne _ l,lowValue _ _ l];omega
theorem keepsSorted {B C : Row α} (bc : Disjoint B C) (w : Row α → Nat) (h : sortedAt C w) :
    sortedAt C (sortW B w) := by
  intro x lc
  have up := h x lc
  by_cases lb : Disjoint x B
  · have up' := h (x∪B) (by simp [Finset.disjoint_union_left,lc,bc])
    rw [lowValue _ _ ((sameLow _ bc).mpr lb),lowValue _ _ lb,switch x C B]
    omega
  by_cases hb : B⊆x
  · have l : Disjoint (x\B) C := Finset.disjoint_of_subset_left Finset.sdiff_subset lc
    have up' := h (x\B) l
    simp only [sortW,sameLow x bc,lb,sameHigh x bc,hb,ite_true,ite_false,erasedUnion x bc]
    omega
  · simpa only [sortW,sameLow x bc,lb,sameHigh x bc,hb,ite_false] using up
theorem overlapSelf (B : Row α) (ne : B.Nonempty) (w : Row α → Nat) : overlap B w=overlap B (sortW B w) := by
  unfold overlap;apply Finset.sum_congr rfl
  intro x hx;have d := (Finset.mem_filter.mp hx).2
  rw [lowValue _ _ d,highValue _ ne _ d];omega
theorem overlapGrows {B C : Row α} (ne : B.Nonempty) (bc : Disjoint B C) (w : Row α → Nat) :
    overlap C w ≤ overlap C (sortW B w) := by
  apply pairCompare (lowSet C) B ne
  · intro x _;simp [lowSet,Finset.disjoint_union_left,bc]
  · intro x _ lb
    have lb' := (sameLow x bc).mpr lb
    simp only [lowValue _ _ lb,lowValue _ _ lb',highValue _ ne _ lb,switch x B C,highValue _ ne _ lb']
    omega
  · intro x _ lb hb
    have lb' : ¬Disjoint (x∪C) B := fun z => lb ((sameLow x bc).mp z)
    have hb' : ¬ B⊆x∪C := fun z => hb ((sameHigh x bc).mp z)
    simp only [outsideValue _ _ lb hb,outsideValue _ _ lb' hb',le_refl]
end PEqualNP.Outside.L_meta_57309

namespace PEqualNP.Outside.L_meta_57309
open scoped Classical
abbrev Word (n : ℕ) := Finset (Fin n)
def block (color : Fin n → Fin c) (j : Fin c) := Finset.univ.filter (fun i => color i=j)
theorem inBlock (color : Fin n → Fin c) (a : Fin n) (j : Fin c) : a∈block color j ↔ color a=j := by simp [block]
theorem blocksApart (color : Fin n → Fin c) {j k : Fin c} (ne : j≠k) : Disjoint (block color j) (block color k) := by
  apply Finset.disjoint_left.mpr;intro a hj hk;exact ne (((inBlock _ _ _).mp hj).symm.trans ((inBlock _ _ _).mp hk))
theorem blockNe {color : Fin n → Fin c} (onto : Function.Surjective color) (j) : (block color j).Nonempty := by
  obtain ⟨a,h⟩ := onto j;exact ⟨a,(inBlock _ _ _).mpr h⟩
noncomputable def norm (color : Fin n → Fin c) (x : Word n) := x.filter (fun i => ¬ block color (color i) ⊆ x)
theorem normPair (color : Fin n → Fin c) (j : Fin c) {x : Word n} (l : Disjoint x (block color j)) :
    norm color (x∪block color j)=norm color x := by
  ext i; by_cases s : color i=j
  · have no : i∉x := fun hi => Finset.disjoint_left.mp l hi ((inBlock _ _ _).mpr s)
    simp [norm,s,no,high]
  · have absent : i∉block color j := by simpa only [inBlock] using s
    have eq : block color (color i) ⊆ x∪block color j ↔ block color (color i) ⊆ x := by
      constructor
      · intro h a ha;rcases Finset.mem_union.mp (h ha) with hx|hj
        · exact hx
        · exact (Finset.disjoint_left.mp (blocksApart color s) ha hj).elim
      · intro h;exact h.trans Finset.subset_union_left
    simp only [norm,Finset.mem_filter,Finset.mem_union,absent,or_false,eq]
noncomputable def zMass (color : Fin n → Fin c) (w : Word n → Nat) (z : Word n) := (Finset.univ.filter (fun x => norm color x=z)).sum w
theorem sortMass {color : Fin n → Fin c} (onto : Function.Surjective color) (j) (w : Word n → Nat) :
    zMass color (sortW (block color j) w) = zMass color w := by
  funext z
  let B := block color j
  let S := Finset.univ.filter (fun x => norm color x=z)
  have cl (x : Word n) (l : Disjoint x B) : x∈S ↔ x∪B∈S := by simp [S,B,normPair color j l]
  change S.sum (sortW B w)=S.sum w
  rw [pairsSum S B (blockNe onto j) cl (sortW B w),pairsSum S B (blockNe onto j) cl w]
  congr 1
  · apply Finset.sum_congr rfl;intro x hx;have l := (Finset.mem_filter.mp hx).2
    rw [lowValue _ _ l,highValue _ (blockNe onto j) _ l];dsimp only [B];omega
  · apply Finset.sum_congr rfl;intro x hx;have h := (Finset.mem_filter.mp hx).2
    exact outsideValue _ _ h.1 h.2
end PEqualNP.Outside.L_meta_57309

namespace PEqualNP.Outside.L_meta_57309
open scoped Classical
def val (f : Word n → Bool) (x : Word n) : Int := (f x).toNat
def delta (color : Fin n → Fin c) (f : Word n → Bool) (j : Fin c) := val f (block color j)-val f ∅
def regular (color : Fin n → Fin c) (f : Word n → Bool) := ∀ j x, Disjoint x (block color j) →
    val f (x∪block color j)-val f x=delta color f j
theorem constantReg (color : Fin n → Fin c) (b : Bool) : regular color (fun _ => b) := by simp [regular,val,delta]
def pin (a : Fin n) (x : Word n) := decide (a∈x)
theorem twoReg (color : Fin n → Fin c) (a b : Fin n) (eqc : color a=color b) (p : Bool → Bool → Bool) :
    regular color (fun x => p (pin a x) (pin b x)) := by
  intro j x lo;by_cases u : color a=j
  · have v := eqc.symm.trans u
    have ha := (inBlock color a j).mpr u;have hb := (inBlock color b j).mpr v
    have na : a∉x := fun z => Finset.disjoint_left.mp lo z ha
    have nb : b∉x := fun z => Finset.disjoint_left.mp lo z hb
    simp [delta,val,pin,ha,hb,na,nb]
  · have v : color b≠j := fun z => u (eqc.trans z)
    have ha : a∉block color j := by simpa only [inBlock] using u
    have hb : b∉block color j := by simpa only [inBlock] using v
    simp [delta,val,pin,ha,hb]
theorem edgeColors {color : Fin n → Fin c} (E : Finset (Fin n × Fin n))
    (part : ∀Z : Word n,(∀e∈E,e.1∈Z ↔ e.2∈Z) ↔ ∀i j,color i=color j → (i∈Z ↔ j∈Z))
    {e : Fin n × Fin n} (he : e∈E) : color e.1=color e.2 := by
  let B := block color (color e.2)
  have h := (part B).mpr (by intro i j eq; simp [B,inBlock,eq])
  exact (inBlock _ _ _).mp ((h e he).mpr ((inBlock _ _ _).mpr rfl))
theorem differenceNorm {color : Fin n → Fin c} (onto : Function.Surjective color)
    {f g : Word n → Bool} (rf : regular color f) (rg : regular color g)
    (same : delta color f=delta color g) (x : Word n) :
    val f x-val g x=val f (norm color x)-val g (norm color x) := by
  induction x using Finset.strongInductionOn
  rename_i x ih
  by_cases found : ∃ j,block color j⊆x
  · obtain ⟨j,sub⟩ := found
    let B := block color j
    let y := x\B
    have low : Disjoint y B := loErase _ _
    have up : y∪B=x := restore sub
    have lt : y ⊂ x := by
      apply Finset.ssubset_iff_subset_ne.mpr;refine ⟨Finset.sdiff_subset,?_⟩
      intro eq; have h : Disjoint x B := eq ▸ low
      exact notBoth (blockNe onto j) h sub
    have h := ih y lt
    have normEq := normPair color j low; rw [show y∪block color j=x from up] at normEq
    have hf := rf j y low; have hg := rg j y low
    rw [show y∪block color j=x from up] at hf hg
    rw [show delta color f j=delta color g j from congrFun same j] at hf
    rw [normEq];omega
  · have unchanged : norm color x=x := by ext a;simp [norm,show ∀j,¬block color j⊆x from not_exists.mp found]
    rw [unchanged]
end PEqualNP.Outside.L_meta_57309

namespace PEqualNP.Outside.L_meta_57309
open scoped Classical
noncomputable def distance (w : Word n → Nat) (f g : Word n → Bool) :=
  (Finset.univ.filter (fun x => f x≠g x)).sum w
theorem distanceNorm {color : Fin n → Fin c} (onto : Function.Surjective color)
    {f g : Word n → Bool} (rf : regular color f) (rg : regular color g)
    (same : delta color f=delta color g) (w : Word n → ℕ) : distance (zMass color w) f g=distance w f g := by
  classical
  have nz (a b : Bool) : (a.toNat : Int)-b.toNat ≠ 0 ↔ a≠b := by cases a <;> cases b <;> decide
  have agree (x : Word n) : f (norm color x)≠g (norm color x) ↔ f x≠g x := by
    rw [←nz,←nz]; exact (not_congr (congrArg (·=0) (differenceNorm onto rf rg same x)).to_iff).symm
  unfold distance zMass
  rw [Finset.sum_fiberwise_eq_sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext x;simp [agree]
theorem distanceFlip {color : Fin n → Fin c} (onto : Function.Surjective color)
    {f g : Word n → Bool} (rf : regular color f) (rg : regular color g)
    (j : Fin c) (diff : delta color f j≠delta color g j) (w : Word n → ℕ) :
    overlap (block color j) w ≤ distance w f g := by
  classical
  let B := block color j
  let a (x : Word n) := if Disjoint x B then min (w x) (w (x∪B)) else 0
  let b (x : Word n) := if f x≠g x then w x else 0
  have c : Finset.univ.sum a ≤ Finset.univ.sum b := by
    apply pairCompare Finset.univ B (blockNe onto _) (by simp)
    · intro x _ l
      have hit : f x≠g x ∨ f (x∪B)≠g (x∪B) := by
        by_contra! h
        have v := rf j x l; have z := rg j x l
        change val f (x∪B)-val f x=_ at v
        change val g (x∪B)-val g x=_ at z
        unfold val at v z; rw [h.1,h.2] at v; exact diff (v.symm.trans z)
      have nl : ¬Disjoint (x∪B) B := fun k => notBoth (blockNe onto j) k (high _ _)
      simp only [a,l,nl,ite_true,ite_false,Nat.add_zero,b]
      rcases hit with hit|hit <;> simp [hit]
    · intro x _ l _;simp [a,l]
  simpa only [a,b,←Finset.sum_filter,overlap,lowSet,distance,B] using c
end PEqualNP.Outside.L_meta_57309

namespace PEqualNP.Outside.L_meta_57309
theorem compress {color : Fin n → Fin c} (onto : Function.Surjective color) (w : Word n → Nat) :
    ∃v : Word n → Nat, zMass color v=zMass color w ∧ (∀j,sortedAt (block color j) v) ∧
      ∀j,overlap (block color j) w ≤ overlap (block color j) v := by
  classical
  have sweep (J : Finset (Fin c)) :
      ∃v : Word n → Nat, zMass color v=zMass color w ∧ (∀ j∈J,sortedAt (block color j) v) ∧
        ∀ j,overlap (block color j) w ≤ overlap (block color j) v := by
    induction J using Finset.induction_on with
    | empty => exact ⟨w,rfl,by simp,fun _ => le_rfl⟩
    | @insert j J nj ih =>
      obtain ⟨v,z,s,g⟩ := ih
      refine ⟨sortW (block color j) v,(sortMass onto j v).trans z,?_,?_⟩
      · intro k h; rcases Finset.mem_insert.mp h with rfl|hk
        · exact sortsSelf _ (blockNe onto _) _
        · exact keepsSorted (blocksApart color (show j ≠ k from fun eq => nj (eq.symm ▸ hk))) _ (s k hk)
      · intro k;apply (g k).trans;by_cases h : j=k
        · subst k;exact (overlapSelf _ (blockNe onto j) _).le
        · exact overlapGrows (blockNe onto _) (blocksApart color h) _
  obtain ⟨v,z,s,g⟩ := sweep Finset.univ;exact ⟨v,z,fun j => s j (Finset.mem_univ _),g⟩
end PEqualNP.Outside.L_meta_57309

namespace PEqualNP.Outside.L_meta_57309
open scoped Classical
open GraphInversionSeeds GraphSampleDistance
theorem asInj : Function.Injective (@asWord n) := by
  intro f g eq;funext s
  let x := Finset.univ.filter (fun i => s i=true)
  have read : (fun i => decide (i∈x))=s := by funext i;cases h : s i <;> simp [x,h]
  have h := congrFun eq x
  unfold asWord at h
  convert h using 1 <;> rw [←read]
theorem fromPins {color : Fin n → Fin c} (a b : Fin n) (eq : color a=color b) (p : Bool → Bool → Bool) :
    regular color (asWord (fun x => p (x a) (x b))) := by
  have e : asWord (fun x => p (x a) (x b)) = (fun x => p (pin a x) (pin b x)) := by
    funext x;unfold asWord pin;congr 1
  rw [e];exact twoReg color a b eq p
theorem targetReg {color : Fin n → Fin c} (E : Finset (Edge n)) (part : GraphPriceCalibration.classes E color)
    (f : F n) (hf : f∈target E) : regular color (asWord f) := by
  simp only [target,Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and] at hf
  rcases hf with ((⟨i,rfl⟩|⟨e,he,rfl⟩)|⟨e,he,rfl⟩)|⟨e,he,rfl⟩
  · exact fromPins i i rfl (fun a _ => !a)
  · exact fromPins e.1 e.2 (edgeColors E part he) (fun a b => !a && !b)
  · exact fromPins e.1 e.2 (edgeColors E part he) (fun a b => a && !b)
  · exact fromPins e.1 e.2 (edgeColors E part he) (fun a b => !a && b)
theorem rawReg {color : Fin n → Fin c} (E : Finset (Edge n)) (part : GraphPriceCalibration.classes E color)
    (f : F n) (hf : f∈raw E) : regular color (asWord f) := by
  simp only [raw,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_image,Finset.mem_univ,true_and] at hf
  rcases hf with (((rfl|rfl)|⟨i,rfl⟩)|⟨e,he,rfl⟩)|⟨e,he,rfl⟩
  · exact constantReg color false
  · exact constantReg color true
  · exact fromPins i i rfl (fun a _ => a)
  · exact fromPins e.1 e.2 (edgeColors E part he) (fun a b => a==b)
  · exact fromPins e.1 e.2 (edgeColors E part he) xor
end PEqualNP.Outside.L_meta_57309

namespace PEqualNP.Outside.L_meta_57309
open scoped Classical
open GraphInversionSeeds GraphSampleDistance
def valid (E : Finset (Edge n)) (color : Fin n → Fin c) (D : Nat) (w : Word n → Nat) :=
  ∀ lost : Word n → Nat, (∑x,lost x)<D → keeps (Finset.univ.filter (fun x => lost x<w x)) E color
noncomputable def fullGap (w : Word n → Nat) (f g : Word n → Bool) :=
  (Finset.univ.filter (fun x => f x≠g x)).sum w
theorem fullCriterion (E : Finset (Edge n)) (color : Fin n → Fin c)
    (sorted : ∀e∈E,e.1<e.2) (onto : Function.Surjective color) (part : GraphPriceCalibration.classes E color)
    (w : Word n → Nat) (D : Nat) :
    valid E color D w ↔ (∀ j,D≤overlap (block color j) w) ∧
    (∀ f∈target E,∀g∈target E,f≠g → D≤fullGap w (asWord f) (asWord g)) ∧
    ∀ f∈target E,∀g∈raw E,D≤fullGap w (asWord f) (asWord g) := by
  classical
  cases D with
  | zero => simp [valid]
  | succ d =>
    let A := Finset.univ.filter (fun x => 0<w x)
    have mem (x) : x∈A ↔ 0<w x := by simp [A]
    let gap (f g : F n) := (A.filter (fun x => asWord f x≠asWord g x)).sum w
    have h := GraphSampleDistance.criterion n c E color onto sorted part A w d (fun x hx => (mem x).mp hx)
    change (∀ lost : Word n → Nat, A.sum lost≤d → keeps (A.filter (fun x => lost x<w x)) E color) ↔
      (∀ j,d<(A.filter (fun x => Disjoint x (block color j) ∧ x∪block color j∈A)).sum
        (fun x => min (w x) (w (x∪block color j)))) ∧
      (∀f∈target E,∀g∈target E,f≠g → d<gap f g) ∧ ∀f∈target E,∀g∈raw E,d<gap f g at h
    have geq (f g) : gap f g=fullGap w (asWord f) (asWord g) := by
      simp only [gap,fullGap,A,Finset.sum_filter]
      apply Finset.sum_congr rfl;intro x _
      by_cases hx : 0<w x
      · simp [hx]
      · have z : w x=0 := by omega
        simp [z]
    have oeq (j) : (A.filter (fun x => Disjoint x (block color j) ∧ x∪block color j∈A)).sum
        (fun x => min (w x) (w (x∪block color j))) = overlap (block color j) w := by
      simp only [mem,A,overlap,lowSet,Finset.sum_filter]
      apply Finset.sum_congr rfl;intro x _
      by_cases hx : 0<w x
      · by_cases hy : 0<w (x∪block color j)
        · simp [hx,hy]
        · have z : w (x∪block color j)=0 := by omega
          simp [hx,z]
      · have z : w x=0 := by omega
        simp [z]
    simp only [oeq,geq] at h
    apply Iff.trans _ h
    constructor
    · intro good lost cost
      let cut (x : Word n) := if x∈A then lost x else 0
      have bill : (∑x,cut x)=A.sum lost := by
        simp only [cut,←Finset.sum_filter]
        congr 1;ext x;simp
      have same : Finset.univ.filter (fun x => cut x<w x) = A.filter (fun x => lost x<w x) := by
        ext x;by_cases hx : x∈A
        · simp [cut,hx]
        · have z : w x=0 := by have := (mem x).not.mp hx;omega
          simp [cut,hx,z]
      rw [←same];exact good cut (by omega)
    · intro good lost cost
      have bill : A.sum lost≤∑x,lost x := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      have same : A.filter (fun x => lost x<w x)=Finset.univ.filter (fun x => lost x<w x) := by
        ext x;simp only [Finset.mem_filter,Finset.mem_univ,true_and,mem];omega
      rw [←same];exact good lost (by omega)
end PEqualNP.Outside.L_meta_57309

namespace PEqualNP.Outside.L_meta_57309
open scoped Classical
open GraphInversionSeeds GraphSampleDistance
noncomputable def inputs (E : Finset (Edge n)) := (raw E).image asWord
def compare (E : Finset (Edge n)) (color : Fin n → Fin c) (f g : Word n → Bool) :=
  f∈req E ∧ (g∈inputs E ∨ (g∈req E ∧ f≠g)) ∧ delta color f=delta color g
theorem exactCriterion (E : Finset (Edge n)) (color : Fin n → Fin c)
    (sorted : ∀e∈E,e.1<e.2) (onto : Function.Surjective color) (part : GraphPriceCalibration.classes E color)
    (w : Word n → Nat) (D : Nat) : valid E color D w ↔
    (∀j,D≤overlap (block color j) w) ∧ ∀f g,compare E color f g → D≤distance (zMass color w) f g := by
  classical
  rw [fullCriterion E color sorted onto part]
  constructor
  · rintro ⟨axes,tt,tr⟩;refine ⟨axes,?_⟩
    rintro _ g ⟨ft,hg,same⟩
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp ft
    rcases hg with hr|⟨ht,ne⟩
    · obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hr
      rw [distanceNorm onto (targetReg E part f hf) (rawReg E part g hg) same];exact tr f hf g hg
    · obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp ht
      rw [distanceNorm onto (targetReg E part f hf) (targetReg E part g hg) same]
      exact tt f hf g hg (fun eq => ne (congrArg asWord eq))
  · rintro ⟨axes,all⟩
    have bound (f g : Word n → Bool) (ft : f∈req E) (gg : g∈inputs E ∨ (g∈req E ∧ f≠g))
        (rf : regular color f) (rg : regular color g) : D≤distance w f g := by
      by_cases same : delta color f=delta color g
      · rw [←distanceNorm onto rf rg same]; exact all f g ⟨ft,gg,same⟩
      · obtain ⟨j,ne⟩ : ∃j,delta color f j≠delta color g j := by
          by_contra! h;exact same (funext h)
        exact (axes j).trans (distanceFlip onto rf rg j ne w)
    refine ⟨axes,?_,?_⟩
    · intro f hf g hg ne;apply bound _ _ (Finset.mem_image_of_mem _ hf)
        (Or.inr ⟨Finset.mem_image_of_mem _ hg,fun eq => ne (asInj eq)⟩)
        (targetReg E part f hf) (targetReg E part g hg)
    · intro f hf g hg;apply bound _ _ (Finset.mem_image_of_mem _ hf)
        (Or.inl (Finset.mem_image_of_mem _ hg)) (targetReg E part f hf) (rawReg E part g hg)
end PEqualNP.Outside.L_meta_57309

namespace PEqualNP.Outside.L_meta_57309
noncomputable def chooseF {α : Type*} (P : α → Prop) (A : Finset α) := @Finset.filter α P (fun _ => Classical.propDecidable _) A
theorem normFilter {α : Type*} (P : α → Prop) (d : DecidablePred P) (A : Finset α) : @Finset.filter α P d A=chooseF P A := by
  ext j; simp only [chooseF,Finset.mem_filter]
def allRows (n : ℕ) : Finset (Word n) := Finset.univ
theorem anyUniverse (n : ℕ) (h : Fintype (Word n)) : @Finset.univ (Word n) h=allRows n := by
  ext x;simp [allRows]
end PEqualNP.Outside.L_meta_57309

namespace PEqualNP.Outside.L_meta_57309

open scoped Classical

variable {n c : Nat} {color : Fin n → Fin c}

def full (color : Fin n → Fin c) (x : Word n) : Finset (Fin c) :=
  Finset.univ.filter (fun j => block color j ⊆ x)

noncomputable def active (color : Fin n → Fin c) (z : Word n) : Finset (Fin c) :=
  Finset.univ.filter (fun j => Disjoint z (block color j))

noncomputable def axes (color : Fin n → Fin c) (J : Finset (Fin c)) (z : Word n) :=
  J.filter (fun j => Disjoint z (block color j))

noncomputable def omitted (color : Fin n → Fin c) (J : Finset (Fin c)) (z : Word n) :=
  active color z \ J

noncomputable def orbit (color : Fin n → Fin c) (J : Finset (Fin c)) (z : Word n) : Nat :=
  2 ^ (axes color J z).card

def fill (color : Fin n → Fin c) (z : Word n) (T : Finset (Fin c)) : Word n :=
  z ∪ T.biUnion (block color)

theorem mem_full {j : Fin c} {x : Word n} : j ∈ full color x ↔ block color j ⊆ x := by
  simp [full]

theorem mem_active {j : Fin c} {x : Word n} : j ∈ active color x ↔ Disjoint x (block color j) := by
  simp [active]

theorem mem_axes {J : Finset (Fin c)} {j : Fin c} {z : Word n} :
    j ∈ axes color J z ↔ j ∈ J ∧ j ∈ active color z := by simp [axes, active]

theorem norm_sub (x : Word n) : norm color x ⊆ x := Finset.filter_subset _ _

theorem norm_idem (x : Word n) : norm color (norm color x) = norm color x := by
  ext i
  constructor
  · intro hi; exact norm_sub _ hi
  · intro hi
    exact Finset.mem_filter.mpr ⟨hi, fun hs => (Finset.mem_filter.mp hi).2 (hs.trans (norm_sub _))⟩

theorem full_norm_subset (x : Word n) : full color x ⊆ active color (norm color x) := by
  intro j hj
  apply mem_active.mpr
  rw [Finset.disjoint_left]
  intro i hi hij
  exact (Finset.mem_filter.mp hi).2 ((inBlock _ _ _).mp hij ▸ mem_full.mp hj)

theorem mem_fill {z : Word n} {T : Finset (Fin c)} {i : Fin n} :
    i ∈ fill color z T ↔ i ∈ z ∨ color i ∈ T := by
  simp only [fill, Finset.mem_union, Finset.mem_biUnion, inBlock]
  constructor
  · rintro (h | ⟨j, hj, rfl⟩)
    · exact Or.inl h
    · exact Or.inr hj
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr ⟨_, h, rfl⟩

theorem fill_decompose (x : Word n) : fill color (norm color x) (full color x) = x := by
  ext i
  simp only [mem_fill, norm, Finset.mem_filter, mem_full]
  constructor
  · rintro (⟨h, _⟩ | h)
    · exact h
    · exact h ((inBlock _ _ _).mpr rfl)
  · intro h
    by_cases hs : block color (color i) ⊆ x
    · exact Or.inr hs
    · exact Or.inl ⟨h, hs⟩

theorem full_fill (onto : Function.Surjective color) {z : Word n} (hz : norm color z = z)
    (T : Finset (Fin c)) : full color (fill color z T) = T := by
  ext j
  simp only [mem_full]
  constructor
  · intro h
    by_contra hnot
    have hs : block color j ⊆ z := by
      intro i hi
      rcases mem_fill.mp (h hi) with hx | ht
      · exact hx
      · exact False.elim (hnot ((inBlock _ _ _).mp hi ▸ ht))
    obtain ⟨i, hi⟩ := blockNe onto j
    have hn : i ∈ norm color z := hz.symm ▸ hs hi
    exact (Finset.mem_filter.mp hn).2 ((inBlock _ _ _).mp hi ▸ hs)
  · intro hj i hi
    exact mem_fill.mpr (Or.inr ((inBlock _ _ _).mp hi ▸ hj))

theorem norm_fill (onto : Function.Surjective color) {z : Word n} (hz : norm color z = z)
    {T : Finset (Fin c)} (hT : T ⊆ active color z) : norm color (fill color z T) = z := by
  ext i
  have hf : block color (color i) ⊆ fill color z T ↔ color i ∈ T := by
    rw [← mem_full, full_fill onto hz]
  simp only [norm, Finset.mem_filter, mem_fill, hf]
  constructor
  · rintro ⟨h | h, hnot⟩
    · exact h
    · exact (hnot h).elim
  · intro hi
    refine ⟨Or.inl hi, fun hc => ?_⟩
    exact Finset.disjoint_left.mp (mem_active.mp (hT hc)) hi ((inBlock _ _ _).mpr rfl)

theorem fill_insert (z : Word n) (T : Finset (Fin c)) (j : Fin c) :
    fill color z (insert j T) = fill color z T ∪ block color j := by
  ext i
  simp only [mem_fill, Finset.mem_union, Finset.mem_insert, inBlock]
  tauto

theorem fill_low (onto : Function.Surjective color) {z : Word n} {T : Finset (Fin c)} {j : Fin c}
    (h : j ∈ active color z) :
    Disjoint (fill color z T) (block color j) ↔ j ∉ T := by
  constructor
  · intro hl ht
    obtain ⟨i,hi⟩ := blockNe onto j
    exact Finset.disjoint_left.mp hl (mem_fill.mpr (Or.inr ((inBlock _ _ _).mp hi ▸ ht))) hi
  · intro hn
    apply Finset.disjoint_left.mpr
    intro i hi hj
    rcases mem_fill.mp hi with hz | ht
    · exact Finset.disjoint_left.mp (mem_active.mp h) hz hj
    · exact hn ((inBlock _ _ _).mp hj ▸ ht)

theorem axes_subset {J : Finset (Fin c)} {z : Word n} : axes color J z ⊆ active color z :=
  fun _ h => (mem_axes.mp h).2

theorem omitted_subset {J : Finset (Fin c)} {z : Word n} : omitted color J z ⊆ active color z :=
  Finset.sdiff_subset

theorem split_union {J : Finset (Fin c)} {z : Word n} {T U : Finset (Fin c)}
    (hT : T ⊆ axes color J z) (hU : U ⊆ omitted color J z) : T ∪ U ⊆ active color z :=
  Finset.union_subset (hT.trans axes_subset) (hU.trans omitted_subset)

theorem split_left {J : Finset (Fin c)} {z : Word n} {T U : Finset (Fin c)}
    (hT : T ⊆ axes color J z) (hU : U ⊆ omitted color J z) : (T ∪ U) ∩ J = T := by
  ext j
  have h1 : j ∈ T → j ∈ J := fun h => (mem_axes.mp (hT h)).1
  have h2 : j ∈ U → j ∉ J := fun h => (Finset.mem_sdiff.mp (hU h)).2
  simp only [Finset.mem_inter, Finset.mem_union]
  tauto

theorem split_right {J : Finset (Fin c)} {z : Word n} {T U : Finset (Fin c)}
    (hT : T ⊆ axes color J z) (hU : U ⊆ omitted color J z) : (T ∪ U) \ J = U := by
  ext j
  have h1 : j ∈ T → j ∈ J := fun h => (mem_axes.mp (hT h)).1
  have h2 : j ∈ U → j ∉ J := fun h => (Finset.mem_sdiff.mp (hU h)).2
  simp only [Finset.mem_sdiff, Finset.mem_union]
  tauto

theorem left_subset (x : Word n) (J : Finset (Fin c)) : full color x ∩ J ⊆ axes color J (norm color x) :=
  fun _ h => mem_axes.mpr ⟨(Finset.mem_inter.mp h).2, full_norm_subset x (Finset.mem_inter.mp h).1⟩

theorem right_subset (x : Word n) (J : Finset (Fin c)) : full color x \ J ⊆ omitted color J (norm color x) :=
  fun _ h => Finset.mem_sdiff.mpr ⟨full_norm_subset x (Finset.mem_sdiff.mp h).1, (Finset.mem_sdiff.mp h).2⟩

theorem left_right (s J : Finset (Fin c)) : s ∩ J ∪ (s \ J) = s := by
  ext j; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto

theorem fiber_product (onto : Function.Surjective color) (J : Finset (Fin c)) {z : Word n}
    (hz : norm color z = z) (f : Word n → Nat) : zMass color f z =
      ∑ T ∈ (axes color J z).powerset, ∑ U ∈ (omitted color J z).powerset,
        f (fill color z (T ∪ U)) := by
  rw [← Finset.sum_product' _ _ (fun T U => f (fill color z (T ∪ U)))]
  unfold zMass
  symm
  apply Finset.sum_nbij' (fun p => fill color z (p.1 ∪ p.2))
    (fun x => (full color x ∩ J, full color x \ J))
  · rintro ⟨T,U⟩ hp
    obtain ⟨hT,hU⟩ := Finset.mem_product.mp hp
    simp [norm_fill onto hz (split_union (Finset.mem_powerset.mp hT) (Finset.mem_powerset.mp hU))]
  · intro x hx
    have hh : norm color x = z := (Finset.mem_filter.mp hx).2
    exact Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr (hh ▸ left_subset x J),
      Finset.mem_powerset.mpr (hh ▸ right_subset x J)⟩
  · rintro ⟨T,U⟩ hp
    obtain ⟨hT,hU⟩ := Finset.mem_product.mp hp
    simp only [full_fill onto hz, split_left (Finset.mem_powerset.mp hT) (Finset.mem_powerset.mp hU),
      split_right (Finset.mem_powerset.mp hT) (Finset.mem_powerset.mp hU)]
  · intro x hx
    have hh : norm color x = z := (Finset.mem_filter.mp hx).2
    rw [← hh, left_right, fill_decompose]
  · intro p _; rfl

end PEqualNP.Outside.L_meta_57309

namespace PEqualNP.Outside.L_meta_57309

open scoped Classical

variable {n c : Nat} {color : Fin n → Fin c}

def gap (a b : Nat) : Nat := (a-b)+(b-a)

noncomputable def occupied (M : Word n → Nat) := Finset.univ.filter (fun z => 0 < M z)

noncomputable def neutral (color : Fin n → Fin c) (M : Word n → Nat) (j : Fin c) :=
  (lowSet (block color j)).sum M

noncomputable def allowance (color : Fin n → Fin c) (J : Finset (Fin c)) (M : Word n → Nat) (j : Fin c) :=
  ((lowSet (block color j)).filter (fun x => 0 < M (norm color x))).sum (fun x => orbit color J (norm color x))

noncomputable def variation (color : Fin n → Fin c) (w : Word n → Nat) (j : Fin c) :=
  (lowSet (block color j)).sum (fun x => gap (w x) (w (x ∪ block color j)))

noncomputable def localVar (color : Fin n → Fin c) (w : Word n → Nat) (j : Fin c) (z : Word n) :=
  zMass color (fun x => if Disjoint x (block color j) then gap (w x) (w (x ∪ block color j)) else 0) z

theorem norm_low_iff (x : Word n) (j : Fin c) :
    Disjoint (norm color x) (block color j) ↔ Disjoint x (block color j) ∨ block color j ⊆ x := by
  constructor
  · intro h
    by_contra! hc
    obtain ⟨i, hi, hj⟩ := Finset.not_disjoint_iff.mp hc.1
    have hn : i ∈ norm color x := Finset.mem_filter.mpr ⟨hi, (inBlock _ _ _).mp hj ▸ hc.2⟩
    exact Finset.disjoint_left.mp h hn hj
  · rintro (h | h)
    · exact Finset.disjoint_of_subset_left (norm_sub _) h
    · apply Finset.disjoint_left.mpr
      intro i hi hj
      exact (Finset.mem_filter.mp hi).2 ((inBlock _ _ _).mp hj ▸ h)

theorem balance (onto : Function.Surjective color) (w M : Word n → Nat)
    (hm : zMass color w = M) (j : Fin c) :
    2 * overlap (block color j) w + variation color w j = neutral color M j := by
  let B := block color j
  let S := Finset.univ.filter (fun x : Word n => Disjoint (norm color x) B)
  have hs : S.sum w = neutral color M j := by
    rw [← hm]
    unfold neutral zMass
    rw [Finset.sum_fiberwise_eq_sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext x; simp [S, lowSet, B]
  have hclosed (x : Word n) (hx : Disjoint x B) : x ∈ S ↔ x ∪ B ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, B, normPair color j hx]
  have hlo : S.filter (fun x => Disjoint x B) = lowSet B := by
    ext x
    simp only [S, lowSet, Finset.mem_filter, Finset.mem_univ, true_and, B, norm_low_iff]
    tauto
  have hmid : S.filter (fun x => ¬Disjoint x B ∧ ¬B ⊆ x) = ∅ := by
    ext x
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, B, norm_low_iff, Finset.notMem_empty]
    tauto
  rw [pairsSum S B (blockNe onto j) hclosed w, hlo, hmid, Finset.sum_empty, Nat.add_zero] at hs
  rw [← hs]
  unfold overlap variation
  change 2 * (lowSet B).sum _ + (lowSet B).sum _ = _
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  change 2 * min (w x) (w (x ∪ B)) + gap (w x) (w (x ∪ B)) = w x + w (x ∪ B)
  unfold gap
  omega

theorem zero_fiber (w M : Word n → Nat) (hm : zMass color w = M) {x z : Word n}
    (hx : norm color x = z) (hz : M z = 0) : w x = 0 := by
  have hle : w x ≤ M z := by
    rw [← hm]
    exact Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (by simp [hx])
  omega

theorem variation_split (w M : Word n → Nat) (hm : zMass color w = M) (j : Fin c) :
    variation color w j = ((occupied M).filter (fun z => j ∈ active color z)).sum (localVar color w j) := by
  have htot : variation color w j = ∑ z, localVar color w j z := by
    unfold localVar zMass variation lowSet
    rw [Finset.sum_fiberwise_eq_sum_filter, Finset.sum_filter]
    simp
  rw [htot]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro z _ hz
  unfold localVar zMass
  apply Finset.sum_eq_zero
  intro x hx
  have hn : norm color x = z := (Finset.mem_filter.mp hx).2
  by_cases hl : Disjoint x (block color j)
  · have ha : j ∈ active color z := by
      rw [← hn, mem_active]; exact Finset.disjoint_of_subset_left (norm_sub _) hl
    have h0 : M z = 0 := by simpa [occupied, ha] using hz
    rw [ite_eq_left hl, zero_fiber w M hm hn h0, zero_fiber w M hm ((normPair color j hl).trans hn) h0]
    rfl
  · simp [hl]

theorem fiber_low (onto : Function.Surjective color) (J : Finset (Fin c)) {z : Word n}
    (hz : norm color z = z) (j : Fin c) (hj : j ∈ active color z) (f : Word n → Nat) :
    zMass color (fun x => if Disjoint x (block color j) then f x else 0) z =
      ∑ T ∈ floorFaces (axes color J z) j, ∑ U ∈ floorFaces (omitted color J z) j,
        f (fill color z (T ∪ U)) := by
  rw [fiber_product onto J hz]
  unfold floorFaces
  simp only [Finset.sum_filter, fill_low onto hj, Finset.mem_union, not_or]
  apply Finset.sum_congr rfl
  intro T _
  by_cases ht : j ∈ T <;> simp [ht]

theorem floor_eq {K : Finset (Fin c)} {j : Fin c} (hj : j ∉ K) : floorFaces K j = K.powerset := by
  ext T
  simp only [floorFaces, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨And.left, fun ht => ⟨ht, fun hj' => hj (ht hj')⟩⟩

theorem sorted_fill (onto : Function.Surjective color) {w : Word n → Nat}
    (sw : ∀ j, sortedAt (block color j) w) {z : Word n} {P Q : Finset (Fin c)}
    (hPQ : P ⊆ Q) (hQ : Q ⊆ active color z) : w (fill color z Q) ≤ w (fill color z P) := by
  have aux (R : Finset (Fin c)) : R ⊆ active color z → Disjoint R P →
      w (fill color z (R ∪ P)) ≤ w (fill color z P) := by
    induction R using Finset.induction_on with
    | empty => simp
    | @insert j R hj ih =>
      intro hR hd
      have hp : j ∉ P := fun h => Finset.disjoint_left.mp hd (Finset.mem_insert_self _ _) h
      have hc : Disjoint (fill color z (R ∪ P)) (block color j) :=
        (fill_low onto (hR (Finset.mem_insert_self _ _))).mpr (by simp [hj, hp])
      have hb := sw j _ hc
      rw [← fill_insert, ← Finset.insert_union] at hb
      exact hb.trans (ih (fun _ h => hR (Finset.mem_insert_of_mem h))
        (Finset.disjoint_of_subset_left (Finset.subset_insert _ _) hd))
  have h := aux (Q \ P) (Finset.sdiff_subset.trans hQ) Finset.sdiff_disjoint
  rwa [Finset.sdiff_union_of_subset hPQ] at h

end PEqualNP.Outside.L_meta_57309

namespace PEqualNP.Outside.L_meta_57309

open scoped Classical

variable {n c : Nat} {color : Fin n → Fin c}

noncomputable def pathOK (K : Finset (Fin c)) (m : Nat) (l : List (Cut c)) : Prop :=
  l.length < 2^K.card ∧ (∀ A ∈ l, properCut K A) ∧ (residues (2^K.card) l).Nodup ∧
    pathMass l ≤ m ∧ pathMass l % (2^K.card) = m % (2^K.card)

theorem height_path (K : Finset (Fin c)) (h : Finset (Fin c) → Nat)
    (ha : ∀ T ⊆ K, ∀ U ⊆ T, h T ≤ h U) :
    ∃ l : List (Cut c), pathOK K (K.powerset.sum h) l ∧
      ∀ j ∈ K, pathCost l j ≤ (floorFaces K j).sum (fun T => h T - h (insert j T)) := by
  let v (T : Finset (Fin c)) := h T - h K
  obtain ⟨r, hr, he⟩ := layer_stack v (fun T ht U hu => Nat.sub_le_sub_right (ha T ht U hu) _) (by simp [v])
  have hstack (T : Finset (Fin c)) (hT : T ⊆ K) : h T = h K + stack r T := by
    rw [he T hT]
    have hh := ha K (Finset.Subset.refl K) T hT
    unfold v; omega
  have hsum : K.powerset.sum h = 2^K.card * h K + pathMass r := by
    calc
      K.powerset.sum h = K.powerset.sum (fun T => h K + stack r T) :=
        Finset.sum_congr rfl (fun T hT => hstack T (Finset.mem_powerset.mp hT))
      _ = _ := by rw [Finset.sum_add_distrib, stack_mass hr]; simp
  have ho : 0 < (2:Nat)^K.card := pow_pos (by decide) _
  obtain ⟨l, hlength, hsub, hn, hm, hmod, hc⟩ := residues_simple _ ho r
  refine ⟨l, ⟨hlength, fun A hA => hr A (hsub A hA), hn, ?_, ?_⟩, ?_⟩
  · omega
  · rw [hsum, Nat.mul_add_mod]; exact hmod
  · intro j hj
    apply (hc j).trans_eq
    rw [← stack_variation hr j]
    apply Finset.sum_congr rfl
    intro T hT
    have ht := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
    rw [hstack T ht, hstack (insert j T) (Finset.insert_subset hj ht)]
    omega

theorem balanced_base (R : Finset (Fin c)) (q : Nat) :
    ∃ (b : Nat) (f : Finset (Fin c) → Nat), R.powerset.sum f = q ∧ ∀ U, b ≤ f U ∧ f U ≤ b+1 := by
  let s := R.powerset
  have hcard : 0 < s.card := Finset.card_pos.mpr ⟨∅, by simp [s]⟩
  let b := q / s.card
  obtain ⟨S, hS, hc⟩ := Finset.exists_subset_card_eq (Nat.mod_lt q hcard).le
  let f (U : Finset (Fin c)) := b + if U ∈ S then 1 else 0
  refine ⟨b, f, ?_, fun U => ?_⟩
  · have hfilter : s.filter (fun U => U ∈ S) = S := by ext U; simp only [Finset.mem_filter]; exact ⟨And.right, fun h => ⟨hS h, h⟩⟩
    change s.sum f = q
    rw [show f = (fun U => b + if U ∈ S then 1 else 0) from rfl, Finset.sum_add_distrib, ← Finset.sum_filter, hfilter]
    simp only [Finset.sum_const, smul_eq_mul, Nat.mul_one, hc]
    exact (Nat.add_comm _ _).trans (Nat.mod_add_div q s.card)
  · unfold f; split <;> omega

theorem profile (K R : Finset (Fin c)) (m : Nat) (l : List (Cut c)) (h : pathOK K m l) :
    ∃ p : Finset (Fin c) → Finset (Fin c) → Nat,
      (∑ T ∈ K.powerset, ∑ U ∈ R.powerset, p T U) = m ∧
      (∀ j, (∑ T ∈ floorFaces K j, ∑ U ∈ R.powerset, gap (p T U) (p (insert j T) U)) = pathCost l j) ∧
      ∀ T U T' U', gap (p T U) (p T' U') ≤ 2^K.card := by
  let o : Nat := 2^K.card
  have he : o * (m / o) - o * (pathMass l / o) + pathMass l = m := by
    have hm := Nat.mod_add_div m o
    have hl := Nat.mod_add_div (pathMass l) o
    have same : pathMass l % o = m % o := h.2.2.2.2
    have hmass : pathMass l ≤ m := h.2.2.2.1
    omega
  let q := m / o - pathMass l / o
  have hq : o*q + pathMass l = m := by rw [Nat.mul_sub_left_distrib]; exact he
  obtain ⟨b,f,hf,hb⟩ := balanced_base R q
  let p (T U : Finset (Fin c)) := f U + if U = ∅ then stack l T else 0
  have hs (k : Nat) : (∑ U ∈ R.powerset, if U = ∅ then k else 0) = k := by simp
  refine ⟨p, ?_, ?_, ?_⟩
  · calc
      _ = ∑ T ∈ K.powerset, (q + stack l T) := by
        apply Finset.sum_congr rfl
        intro T _
        simp only [p, Finset.sum_add_distrib, hf, hs]
      _ = _ := by
        rw [Finset.sum_add_distrib, stack_mass h.2.1]
        simpa using hq
  · intro j
    rw [← stack_variation h.2.1 j]
    apply Finset.sum_congr rfl
    intro T _
    rw [← hs (stack l T - stack l (insert j T))]
    apply Finset.sum_congr rfl
    intro U _
    have hh := stack_antitone h.2.1 (Finset.subset_insert j T)
    unfold p gap
    by_cases hu : U = ∅ <;> simp [hu] <;> omega
  · intro T U T' U'
    have hs (V W : Finset (Fin c)) : b ≤ p V W ∧ p V W ≤ b+1+l.length := by
      have hf := hb W
      have hh := stack_le l V
      unfold p; split <;> omega
    have h₁ := hs T U
    have h₂ := hs T' U'
    have hn : l.length < o := h.1
    change gap (p T U) (p T' U') ≤ o
    unfold gap; omega

noncomputable def aggregate (color : Fin n → Fin c) (J : Finset (Fin c)) (w : Word n → Nat)
    (z : Word n) (T : Finset (Fin c)) :=
  (omitted color J z).powerset.sum (fun U => w (fill color z (T ∪ U)))

theorem aggregate_antitone (onto : Function.Surjective color) (J : Finset (Fin c)) {w : Word n → Nat}
    (sw : ∀ j, sortedAt (block color j) w) (z : Word n) {T S : Finset (Fin c)}
    (ht : T ⊆ axes color J z) (hs : S ⊆ T) : aggregate color J w z T ≤ aggregate color J w z S := by
  apply Finset.sum_le_sum
  intro U hu
  exact sorted_fill onto sw (Finset.union_subset_union hs (Finset.Subset.refl U)) (split_union ht (Finset.mem_powerset.mp hu))

theorem aggregate_variation (onto : Function.Surjective color) (J : Finset (Fin c)) {w : Word n → Nat}
    (sw : ∀ j, sortedAt (block color j) w) {z : Word n} (hz : norm color z = z)
    {j : Fin c} (hj : j ∈ axes color J z) :
    localVar color w j z = (floorFaces (axes color J z) j).sum
      (fun T => aggregate color J w z T - aggregate color J w z (insert j T)) := by
  have hj' := mem_axes.mp hj
  have hn : j ∉ omitted color J z := fun h => (Finset.mem_sdiff.mp h).2 hj'.1
  rw [localVar, fiber_low onto J hz j hj'.2, floor_eq hn]
  apply Finset.sum_congr rfl
  intro T ht
  have hT := Finset.mem_filter.mp ht
  have heq (U : Finset (Fin c)) : fill color z (T ∪ U) ∪ block color j = fill color z (insert j T ∪ U) := by
    rw [Finset.insert_union, fill_insert]
  have hle (U : Finset (Fin c)) (hU : U ∈ (omitted color J z).powerset) :
      w (fill color z (insert j T ∪ U)) ≤ w (fill color z (T ∪ U)) := by
    have hu : j ∉ U := fun h => hn (Finset.mem_powerset.mp hU h)
    rw [← heq]
    exact sw j _ ((fill_low onto hj'.2).mpr (by simp [hT.2,hu]))
  unfold aggregate
  rw [← Finset.sum_tsub_distrib _ hle]
  apply Finset.sum_congr rfl
  intro U hU
  rw [heq]
  have h := hle U hU
  unfold gap; omega

end PEqualNP.Outside.L_meta_57309

namespace PEqualNP.Outside.L_meta_57309

open scoped Classical

variable {n c : Nat} {color : Fin n → Fin c}

noncomputable def certificate (color : Fin n → Fin c) (M : Word n → Nat) (D : Nat) (J : Finset (Fin c)) : Prop :=
  ∃ paths : Word n → List (Cut c),
    (∀ z ∈ occupied M, pathOK (axes color J z) (M z) (paths z)) ∧
    ∀ j ∈ J, 2*D + ((occupied M).filter (fun z => j ∈ axes color J z)).sum
      (fun z => pathCost (paths z) j) ≤ neutral color M j

theorem certificate_iff (onto : Function.Surjective color) (M : Word n → Nat)
    (hM : ∀ z, norm color z ≠ z → M z = 0) (D : Nat) (J : Finset (Fin c))
    (slack : ∀ j ∉ J, 2*D + allowance color J M j ≤ neutral color M j) :
    (∃ w : Word n → Nat, zMass color w = M ∧ ∀ j, D ≤ overlap (block color j) w) ↔
      certificate color M D J := by
  have fix (z : Word n) (hz : z ∈ occupied M) : norm color z = z := by
    by_contra hf
    simpa [occupied, hM z hf] using hz
  constructor
  · rintro ⟨w, hw, hoverlap⟩
    obtain ⟨v, hv, sv, up⟩ := compress onto w
    have hm := hv.trans hw
    have each (z : Word n) : ∃ l, z ∈ occupied M → pathOK (axes color J z) (M z) l ∧
        ∀ j ∈ axes color J z, pathCost l j ≤ localVar color v j z := by
      by_cases hz : z ∈ occupied M
      · obtain ⟨l, hl, hc⟩ := height_path (axes color J z) (aggregate color J v z)
          (fun _ hT _ hU => aggregate_antitone onto J sv z hT hU)
        have hmass : (axes color J z).powerset.sum (aggregate color J v z) = M z := by
          rw [← hm, fiber_product onto J (fix z hz)]
          rfl
        exact ⟨l, fun _ => ⟨hmass ▸ hl, fun j hj => (hc j hj).trans_eq (aggregate_variation onto J sv (fix z hz) hj).symm⟩⟩
      · exact ⟨[], fun h => (hz h).elim⟩
    choose l hl using each
    refine ⟨l, fun z hz => (hl z hz).1, ?_⟩
    intro j hj
    have he : (occupied M).filter (fun z => j ∈ axes color J z) = (occupied M).filter (fun z => j ∈ active color z) := by
      ext z; simp [mem_axes, hj]
    have hs : ((occupied M).filter (fun z => j ∈ axes color J z)).sum (fun z => pathCost (l z) j) ≤ variation color v j := by
      rw [variation_split v M hm j, ← he]
      exact Finset.sum_le_sum (fun z hz => (hl z (Finset.mem_filter.mp hz).1).2 j (Finset.mem_filter.mp hz).2)
    have ho := (hoverlap j).trans (up j)
    have hb := balance onto v M hm j
    omega
  · rintro ⟨l, hl, hbudget⟩
    have each (z : Word n) : ∃ p : Finset (Fin c) → Finset (Fin c) → Nat,
        (∑ T ∈ (axes color J z).powerset, ∑ U ∈ (omitted color J z).powerset, p T U) = M z ∧
        (z ∈ occupied M →
          (∀ j, (∑ T ∈ floorFaces (axes color J z) j, ∑ U ∈ (omitted color J z).powerset,
            gap (p T U) (p (insert j T) U)) = pathCost (l z) j) ∧
          ∀ T U T' U', gap (p T U) (p T' U') ≤ orbit color J z) ∧
        (z ∉ occupied M → ∀ T U, p T U = 0) := by
      by_cases hz : z ∈ occupied M
      · obtain ⟨p,hm,hvar,hb⟩ := profile (axes color J z) (omitted color J z) (M z) (l z) (hl z hz)
        exact ⟨p,hm,fun _ => ⟨hvar,hb⟩,fun h => (h hz).elim⟩
      · have hm : M z = 0 := by simpa [occupied] using hz
        exact ⟨fun _ _ => 0, by simp [hm], fun h => (hz h).elim, fun _ _ _ => rfl⟩
    choose p hp using each
    let w (x : Word n) := p (norm color x) (full color x ∩ J) (full color x \ J)
    have unpack {z : Word n} (hz : norm color z = z) {T U : Finset (Fin c)}
        (hT : T ⊆ axes color J z) (hU : U ⊆ omitted color J z) :
        w (fill color z (T ∪ U)) = p z T U := by
      simp only [w, norm_fill onto hz (split_union hT hU), full_fill onto hz, split_left hT hU, split_right hT hU]
    have hm : zMass color w = M := by
      funext z
      by_cases hz : norm color z = z
      · rw [fiber_product onto J hz, ← (hp z).1]
        apply Finset.sum_congr rfl
        intro T hT
        exact Finset.sum_congr rfl (fun U hU => unpack hz (Finset.mem_powerset.mp hT) (Finset.mem_powerset.mp hU))
      · rw [hM z hz]
        unfold zMass
        apply Finset.sum_eq_zero
        intro x hx
        have h : norm color x = z := (Finset.mem_filter.mp hx).2
        exact (hz ((congrArg (norm color) h).symm.trans ((norm_idem x).trans h))).elim
    refine ⟨w, hm, fun j => ?_⟩
    have hb := balance onto w M hm j
    have hv : 2*D + variation color w j ≤ neutral color M j := by
      by_cases hj : j ∈ J
      · have he : (occupied M).filter (fun z => j ∈ axes color J z) = (occupied M).filter (fun z => j ∈ active color z) := by
          ext z; simp [mem_axes, hj]
        rw [variation_split w M hm j, ← he]
        have heq : ((occupied M).filter (fun z => j ∈ axes color J z)).sum (localVar color w j) =
            ((occupied M).filter (fun z => j ∈ axes color J z)).sum (fun z => pathCost (l z) j) := by
          apply Finset.sum_congr rfl
          intro z hz
          obtain ⟨ho, ha⟩ := Finset.mem_filter.mp hz
          have ha' := mem_axes.mp ha
          have hnot : j ∉ omitted color J z := fun h => (Finset.mem_sdiff.mp h).2 hj
          have hn := fix z ho
          rw [localVar, fiber_low onto J hn j ha'.2, floor_eq hnot, ← ((hp z).2.1 ho).1 j]
          apply Finset.sum_congr rfl
          intro T hT
          have ht := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
          apply Finset.sum_congr rfl
          intro U hU
          have hu := Finset.mem_powerset.mp hU
          rw [← fill_insert, ← Finset.insert_union, unpack hn ht hu, unpack hn (Finset.insert_subset ha ht) hu]
        rw [heq]
        exact hbudget j hj
      · have hbound : variation color w j ≤ allowance color J M j := by
          unfold variation allowance
          rw [Finset.sum_filter]
          apply Finset.sum_le_sum
          intro x hx
          have hd := (Finset.mem_filter.mp hx).2
          by_cases ho : 0 < M (norm color x)
          · rw [ite_eq_left ho]
            have occ : norm color x ∈ occupied M := by simpa [occupied] using ho
            have hs := ((hp (norm color x)).2.1 occ).2
            dsimp only [w]
            rw [normPair color j hd]
            exact hs _ _ _ _
          · rw [ite_eq_right ho]
            have hz : norm color x ∉ occupied M := by simpa [occupied] using ho
            have hzero := (hp (norm color x)).2.2 hz
            simp only [w, normPair color j hd, hzero, gap, Nat.sub_zero, Nat.add_zero, Nat.le_refl]
        exact (Nat.add_le_add_left hbound _).trans (slack j hj)
    omega

theorem erasure_iff (E : Finset (Fin n × Fin n)) (color : Fin n → Fin c)
    (edges : ∀ e ∈ E, e.1 < e.2) (onto : Function.Surjective color) (part : GraphPriceCalibration.classes E color)
    (M : Word n → Nat) (hM : ∀ z, norm color z ≠ z → M z = 0) (D : Nat) (J : Finset (Fin c))
    (slack : ∀ j ∉ J, 2*D + allowance color J M j ≤ neutral color M j) :
    (∃ w : Word n → Nat, zMass color w = M ∧ valid E color D w) ↔
      (∀ f g, compare E color f g → D ≤ distance M f g) ∧ certificate color M D J := by
  constructor
  · rintro ⟨w, hw, hv⟩
    obtain ⟨hoff, hdist⟩ := (exactCriterion E color edges onto part w D).mp hv
    exact ⟨hw ▸ hdist, (certificate_iff onto M hM D J slack).mp ⟨w, hw, hoff⟩⟩
  · rintro ⟨hdist, hcert⟩
    obtain ⟨w, hw, hoff⟩ := (certificate_iff onto M hM D J slack).mpr hcert
    exact ⟨w, hw, (exactCriterion E color edges onto part w D).mpr ⟨hoff, hw.symm ▸ hdist⟩⟩

end PEqualNP.Outside.L_meta_57309
open PEqualNP PEqualNP.Outside.L_meta_57309 in
theorem PEqualNP.Outside.L_meta_57309 : ∀ (n c : Nat) (E : Finset (Fin n × Fin n)) (color : Fin n → Fin c),
  (∀ e ∈ E, e.1 < e.2) → Function.Surjective color →
  (∀ Z : Finset (Fin n), (∀ e ∈ E, e.1 ∈ Z ↔ e.2 ∈ Z) ↔
    ∀ i j, color i = color j → (i ∈ Z ↔ j ∈ Z)) →
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let W := Finset (Fin n)
  let bit := fun (i : Fin n) (x : W) => decide (i ∈ x)
  let neg := fun (i : Fin n) (x : W) => !(bit i x)
  let same := fun (e : Fin n × Fin n) (x : W) => bit e.1 x == bit e.2 x
  let raw : Finset (W → Bool) := {fun _ => false,fun _ => true} ∪ Finset.univ.image bit ∪
    E.image same ∪ E.image (fun e x => !(same e x))
  let need := Finset.univ.image neg ∪ E.image (fun e x => neg e.1 x && neg e.2 x) ∪
    E.image (fun e x => bit e.1 x && neg e.2 x) ∪ E.image (fun e x => neg e.1 x && bit e.2 x)
  let keeps := fun A : Finset W => ∀ (S : W) (p : Nat),
    let L := (raw ∪ S.image neg).toList
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
      C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ f ∈ need, ∃ j < L.length+C.size,
        ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
    (∀ j, ∃ i ∈ S, color i = j) ∧ n+3*E.card-S.card ≤ p
  let valid := fun (D : Nat) (w : W → Nat) =>
    ∀ lost : W → Nat, (∑ x, lost x) < D →
      keeps (Finset.univ.filter (fun x => lost x < w x))
  let comp := fun j : Fin c => Finset.univ.filter (fun i : Fin n => color i = j)
  let norm := fun x : W => x.filter (fun i => ¬ comp (color i) ⊆ x)
  let delta := fun (f : W → Bool) (j : Fin c) =>
    ((f (comp j)).toNat : Int) - ((f ∅).toNat : Int)
  let canonMass := fun (w : W → Nat) (z : W) =>
    (Finset.univ.filter (fun x : W => norm x = z)).sum w
  let comparable := fun (f g : W → Bool) =>
    f ∈ need ∧ (g ∈ raw ∨ (g ∈ need ∧ f ≠ g)) ∧ delta f = delta g
  let dist := fun (M : W → Nat) (f g : W → Bool) =>
    (Finset.univ.filter (fun z : W => f z ≠ g z)).sum M
  let low := fun j : Fin c => Finset.univ.filter (fun x : W => Disjoint x (comp j))
  let neutral := fun (M : W → Nat) (j : Fin c) => (low j).sum M
  0 < c → ∀ (M : W → Nat), (∀ z, norm z ≠ z → M z = 0) →
    ∀ (D : Nat) (J : Finset (Fin c)),
    let occupied := Finset.univ.filter (fun z : W => 0 < M z)
    let axes := fun z : W => J.filter (fun j => Disjoint z (comp j))
    let orbit := fun z : W => 2^(axes z).card
    let allowance := fun j : Fin c =>
      ((low j).filter (fun x => 0 < M (norm x))).sum (fun x => orbit (norm x))
    let Cut := Finset (Finset (Fin c))
    let properCut := fun (z : W) (A : Cut) =>
      A.Nonempty ∧ A ⊆ (axes z).powerset ∧ axes z ∉ A ∧
        ∀ T ∈ A, ∀ U ⊆ T, U ∈ A
    let boundary := fun (A : Cut) (j : Fin c) =>
      (A.filter (fun T => j ∉ T ∧ insert j T ∉ A)).card
    let mass := fun (l : List Cut) => (l.map Finset.card).sum
    (∀ j ∉ J, 2*D + allowance j ≤ neutral M j) →
      ((∃ w : W → Nat, canonMass w = M ∧ valid D w) ↔
        (∀ f g, comparable f g → D ≤ dist M f g) ∧
        ∃ paths : W → List Cut,
          (∀ z ∈ occupied, let l := paths z
            l.length < orbit z ∧ (∀ A ∈ l, properCut z A) ∧
            (List.range (l.length+1) |>.map (fun i => mass (l.take i) % orbit z)).Nodup ∧
            mass l ≤ M z ∧ mass l % orbit z = M z % orbit z) ∧
          ∀ j ∈ J, 2*D + (occupied.filter (fun z => j ∈ axes z)).sum
              (fun z => ((paths z).map (fun A => boundary A j)).sum) ≤ neutral M j) := by
  classical
  intro n c E color edges onto part
  intro W' bit' neg' same' raw' need' keeps' valid' comp' norm' delta' mass' comparable' dist' low' neutral'
  intro _ M hM D J occupied' axes' orbit' allowance' Cut' properCut' boundary' pathMass' slack
  have bitEq (i : Fin n) (x : W') : bit' i x=GraphSeedSamples.bit i x := by
    dsimp only [bit',GraphSeedSamples.bit]; congr 1
  have negEq (i : Fin n) : neg' i=GraphSeedSamples.inv i := by
    funext x; by_cases h : i∈x <;> simp [neg',bit',GraphSeedSamples.inv,h]
  have sameEq (e : Fin n × Fin n) : same' e=GraphSeedSamples.same e := by
    funext x; by_cases h : e.1∈x <;> by_cases k : e.2∈x <;> simp [same',bit',GraphSeedSamples.same,h,k]
  have valEq (i : Fin n) (x : W') (dec : Decidable (i∈x)) : @decide _ dec=bit' i x := by
    dsimp only [bit']; congr 1
  have valN (i : Fin n) : GraphSampleDistance.asWord (GraphInversionSeeds.neg i)=(fun x => !bit' i x) := by
    funext x
    dsimp only [GraphSampleDistance.asWord,GraphInversionSeeds.neg]
    simp only [valEq]
  have valZ (e : Fin n × Fin n) : GraphSampleDistance.asWord (GraphInversionSeeds.zz e)=(fun x => !bit' e.1 x && !bit' e.2 x) := by
    funext x
    dsimp only [GraphSampleDistance.asWord,GraphInversionSeeds.zz]
    simp only [valEq]
  have valO (e : Fin n × Fin n) : GraphSampleDistance.asWord (GraphInversionSeeds.oz e)=(fun x => bit' e.1 x && !bit' e.2 x) := by
    funext x
    dsimp only [GraphSampleDistance.asWord,GraphInversionSeeds.oz]
    simp only [valEq]
  have valT (e : Fin n × Fin n) : GraphSampleDistance.asWord (GraphInversionSeeds.zo e)=(fun x => !bit' e.1 x && bit' e.2 x) := by
    funext x
    dsimp only [GraphSampleDistance.asWord,GraphInversionSeeds.zo]
    simp only [valEq]
  have reqEq : GraphSampleDistance.req E=need' := by
    ext f
    simp only [GraphSampleDistance.req,GraphInversionSeeds.target,Finset.image_union,
      Finset.image_image,Function.comp_def,Finset.mem_union,Finset.mem_image,
      Finset.mem_univ,true_and,need',neg',valN,valZ,valO,valT]
  have keepEq (A : Finset W') : keeps' A ↔ GraphSampleDistance.keeps A E color := by
    unfold keeps' GraphSampleDistance.keeps
    apply forall_congr'; intro S
    apply forall_congr'; intro p
    dsimp only
    generalize hl : Finset.toList _ = actual
    have eq : actual=GraphSampleDistance.wire E S := by
      rw [←hl]
      congr 1
      ext f
      simp only [raw',GraphSeedSamples.bank,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,
        Finset.mem_image,Finset.mem_univ,true_and,funext (fun i => funext (bitEq i)),funext negEq,
        funext sameEq,GraphSeedSamples.cross]
      rfl
    rw [eq]
    simp only [GraphSampleDistance.fitsAt,reqEq,GraphSeedSamples.cover]
    rfl
  have valP (i : Fin n) : GraphSampleDistance.asWord (GraphInversionSeeds.pos i)=bit' i := by
    funext x; exact valEq i x _
  have valE (e : Fin n × Fin n) : GraphSampleDistance.asWord (GraphInversionSeeds.eqBit e)=same' e := by
    funext x; by_cases h : e.1∈x <;> by_cases k : e.2∈x <;> simp [GraphSampleDistance.asWord,GraphInversionSeeds.eqBit,same',bit',h,k]
  have valX (e : Fin n × Fin n) : GraphSampleDistance.asWord (GraphInversionSeeds.xorBit e)=(fun x => !(same' e x)) := by
    funext x; by_cases h : e.1∈x <;> by_cases k : e.2∈x <;> simp [GraphSampleDistance.asWord,GraphInversionSeeds.xorBit,same',bit',h,k]
  have rawEq : inputs E=raw' := by
    ext f
    simp only [inputs,GraphInversionSeeds.raw,Finset.image_union,Finset.image_image,Function.comp_def,
      Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and,raw',Finset.image_insert,Finset.image_singleton,
      Finset.mem_insert,Finset.mem_singleton,valP,valE,valX]
    rfl
  have compEq (j) : comp' j=block color j := by ext i;simp only [comp',block,Finset.mem_filter]
  have normEq (x) : norm' x=norm color x := by ext i;simp only [norm',L_meta_57309.norm,compEq,Finset.mem_filter]
  have massEq (w) : mass' w=zMass color w := by funext z;simp only [mass',zMass,normEq,normFilter,W',Word,Row,anyUniverse]
  have deltaEq (f) : delta' f=delta color f := by funext j;simp only [delta',delta,val,compEq]
  have cmpEq (f g) : comparable' f g ↔ compare E color f g := by
    simp only [comparable',L_meta_57309.compare,reqEq,rawEq,deltaEq]
  have lowEq (j) : low' j=lowSet (block color j) := by
    ext x;simp only [low',lowSet,compEq,Finset.mem_filter]
  have distEq (w f g) : dist' w f g=distance w f g := by simp only [dist',distance,normFilter,W',Word,Row,anyUniverse]
  have validEq (D w) : valid' D w ↔ valid E color D w := by
    simp only [valid',valid,keepEq,normFilter,W',Word,Row,anyUniverse]
  have occEq : occupied' = occupied M := by
    ext z; simp only [occupied', occupied, Finset.mem_filter, Finset.mem_univ, true_and]
  have axesEq (z) : axes' z = axes color J z := by
    ext j; simp only [axes', axes, compEq, Finset.mem_filter]
  have orbitEq (z) : orbit' z = orbit color J z := by
    simp only [orbit', orbit, axesEq]
  have allowEq (j) : allowance' j = allowance color J M j := by
    unfold allowance' allowance
    apply Finset.sum_congr
    · ext x; simp only [Finset.mem_filter, lowEq, normEq]
    · intro x _; rw [orbitEq, normEq]
  have neutralEq (j) : neutral' M j = neutral color M j := by
    simp only [neutral', neutral, lowEq]
  have cutEq (z : W') (A : Cut') : properCut' z A ↔ properCut (axes color J z) A := by
    simp only [properCut', properCut, axesEq]
  have boundEq (A : Cut') (j : Fin c) : boundary' A j = boundary A j := by
    unfold boundary' boundary
    congr 1
    ext T
    have insertEq (d d' : DecidableEq (Fin c)) :
        @Insert.insert _ _ (@Finset.instInsert _ d) j T = @Insert.insert _ _ (@Finset.instInsert _ d') j T := by
      ext i; simp only [Finset.mem_insert]
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨hT,hj,h⟩ => ⟨hT,hj,fun hm => h (insertEq _ _ ▸ hm)⟩,
      fun ⟨hT,hj,h⟩ => ⟨hT,hj,fun hm => h (insertEq _ _ ▸ hm)⟩⟩
  have pathMassEq (l : List Cut') : pathMass' l = pathMass l := rfl
  simp only [massEq, validEq, cmpEq, distEq, occEq, axesEq, orbitEq, neutralEq, cutEq, boundEq, pathMassEq]
  have hm : ∀ z, norm color z ≠ z → M z = 0 := by
    simpa only [normEq] using hM
  have hs : ∀ j ∉ J, 2*D + allowance color J M j ≤ neutral color M j := by
    simpa only [allowEq, neutralEq] using slack
  simpa only [certificate, pathOK, residues, pathCost, orbit] using
    erasure_iff E color edges onto part M hm D J hs

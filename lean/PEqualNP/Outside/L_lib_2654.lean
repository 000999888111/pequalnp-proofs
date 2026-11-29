import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2654
abbrev Mask (n : Nat) := Finset (Fin n)
def maskOf {D : Type} [DecidableEq D] {n : Nat} (port : Fin n → D) (T : Finset D) :=
  Finset.univ.filter (fun i => port i∉T)
def cover {D : Type} [DecidableEq D] (G : SimpleGraph D) (T : Finset D) :=
  ∀ u v, G.Adj u v → u∈T ∨ v∈T
def best {D : Type} [DecidableEq D] (G : SimpleGraph D) (w : D → Nat) (T : Finset D) :=
  cover G T ∧ ∀ V, cover G V → T.sum w ≤ V.sum w
def fiber {D : Type} [DecidableEq D] {n : Nat} (G : SimpleGraph D) (w : D → Nat) (port : Fin n → D)
    (X : Mask n) (T : Finset D) := best G w T ∧ maskOf port T=X
abbrev hits {A : Type} (p : A → Prop) := ∃ a, p a
abbrev twice {A : Type} (p : A → Prop) := ∃ a, p a ∧ ∃ b, p b ∧ a≠b
def realizes {D : Type} [DecidableEq D] {n : Nat} (G : SimpleGraph D) (w : D → Nat) (port : Fin n → D)
    (S : Finset (Mask n)) := ∀ X, hits (fiber G w port X) ∧ (X∈S ↔ twice (fiber G w port X))
noncomputable def publicMask {D : Type} {n : Nat} (port : Fin n → D) (T : Finset D) : Mask n :=
  letI : ∀ q : Prop, Decidable q := Classical.propDecidable
  Finset.univ.filter (fun i => port i∉T)
theorem publicMaskEq {D : Type} [DecidableEq D] {n : Nat} (port : Fin n → D) (T : Finset D) :
    publicMask port T=maskOf port T := by
  unfold publicMask maskOf
  congr 1
theorem fiberCounts {D : Type} [Fintype D] [inst : DecidableEq D] {n : Nat} (G : SimpleGraph D) (w : D → Nat) (port : Fin n → D)
    (S : Finset (Mask n)) (X : Mask n) : (letI : ∀ q : Prop, Decidable q := Classical.propDecidable
      let cnt := (Finset.univ.filter (fun T : Finset D => cover G T ∧ publicMask port T=X ∧ ∀ V, cover G V → T.sum w ≤ V.sum w)).card
      0<cnt ∧ (X∈S ↔ 1<cnt)) ↔ hits (fiber G w port X) ∧ (X∈S ↔ twice (fiber G w port X)) := by
  classical
  dsimp only
  simp only [Finset.card_pos,Finset.one_lt_card,Finset.Nonempty,Finset.mem_filter,Finset.mem_univ,true_and]
  have fe (T : Finset D) : (cover G T ∧ publicMask port T=X ∧ ∀ V, cover G V → T.sum w ≤ V.sum w) ↔ fiber G w port X T := by rw [publicMaskEq]; unfold fiber best; tauto
  constructor
  · rintro ⟨⟨T,ht⟩,more⟩
    refine ⟨⟨T,(fe _).mp ht⟩,?_⟩
    constructor
    · intro hx
      obtain ⟨A,ha,B,hb,ne⟩ := more.mp hx
      exact ⟨A,(fe _).mp ha,B,(fe _).mp hb,ne⟩
    · rintro ⟨A,ha,B,hb,ne⟩
      exact more.mpr ⟨A,(fe _).mpr ha,B,(fe _).mpr hb,ne⟩
  · rintro ⟨⟨T,ht⟩,more⟩
    refine ⟨⟨T,(fe _).mpr ht⟩,?_⟩
    constructor
    · intro hx
      obtain ⟨A,ha,B,hb,ne⟩ := more.mp hx
      exact ⟨A,(fe _).mpr ha,B,(fe _).mpr hb,ne⟩
    · rintro ⟨A,ha,B,hb,ne⟩
      exact more.mpr ⟨A,(fe _).mp ha,B,(fe _).mp hb,ne⟩
def flipMask {n : Nat} (X F : Mask n) := (X \ F) ∪ (F \ X)
theorem flipCancel {n : Nat} (X F : Mask n) : flipMask (flipMask X F) F=X := by
  ext i
  by_cases hx : i∈X <;> by_cases hf : i∈F <;> simp [flipMask,hx,hf]
abbrev Nodes {n : Nat} (U L : Finset (Mask n)) := Fin n ⊕ ({A // A∈U} ⊕ {B // B∈L})
def impliesEdge {n : Nat} {U L : Finset (Mask n)} (x y : Nodes U L) : Prop :=
  x=y ∨ (match x,y with
    | .inr (.inl A),.inl i => i∈A.val
    | .inl i,.inr (.inr B) => i∈B.val
    | _,_ => False)
def closedBits {V : Type} [DecidableEq V] (rel : V → V → Prop) (Z : Finset V) := ∀ x y, rel x y → x∈Z → y∈Z
def doubleGraph {V : Type} (rel : V → V → Prop) : SimpleGraph (V ⊕ V) where
  Adj x y := match x,y with
    | .inl a,.inr b => rel a b
    | .inr b,.inl a => rel a b
    | _,_ => False
  symm := ⟨by rintro (a|a) (b|b) h <;> exact h⟩
  loopless := ⟨by rintro (a|a) <;> exact id⟩
noncomputable def paired {V : Type} [Fintype V] [DecidableEq V] (Z : Finset V) : Finset (V ⊕ V) :=
  by classical
     exact Finset.univ.filter (fun x => x.elim (fun i => i∉Z) (fun i => i∈Z))
theorem pairedCover {V : Type} [Fintype V] [DecidableEq V] (rel : V → V → Prop) (Z : Finset V) :
    cover (doubleGraph rel) (paired Z) ↔ closedBits rel Z := by
  classical
  have l (i) : Sum.inl i∈paired Z ↔ i∉Z := by simp [paired]
  have r (i) : Sum.inr i∈paired Z ↔ i∈Z := by simp [paired]
  constructor
  · intro h x y edge hx
    exact (r _).mp ((h (.inl x) (.inr y) edge).resolve_left (fun he => (l _).mp he hx))
  · rintro h (x|x) (y|y) edge
    · exact edge.elim
    · by_cases hx : x∈Z
      · exact Or.inr ((r _).mpr (h _ _ edge hx))
      · exact Or.inl ((l _).mpr hx)
    · by_cases hy : y∈Z
      · exact Or.inl ((r _).mpr (h _ _ edge hy))
      · exact Or.inr ((l _).mpr hy)
    · exact edge.elim
end PEqualNP.Outside.L_lib_2654

namespace PEqualNP.Outside.L_lib_2654
def pairPrice {V : Type} (w : V → Nat) : V ⊕ V → Nat := Sum.elim w w
theorem pairedCost {V : Type} [Fintype V] [DecidableEq V] (w : V → Nat) (Z : Finset V) :
    (paired Z).sum (pairPrice w)=∑ i, w i := by
  classical
  rw [paired,Finset.sum_filter,Fintype.sum_sum_type,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i∈Z <;> simp [pairPrice,hi]
def rightBits {V : Type} [Fintype V] [DecidableEq V] (T : Finset (V ⊕ V)) :=
  Finset.univ.filter (fun i => Sum.inr i ∈ T)
theorem readPair {V : Type} [Fintype V] [DecidableEq V] (Z : Finset V) : rightBits (paired Z)=Z := by
  ext i
  simp [rightBits,paired]
theorem mateSubset {V : Type} [Fintype V] [DecidableEq V] {rel : V → V → Prop} (diag : ∀ i,rel i i)
    {T : Finset (V ⊕ V)} (ok : cover (doubleGraph rel) T) : paired (rightBits T) ⊆ T := by
  classical
  rintro (i|i) hi
  · have no : Sum.inr i ∉ T := by
      change Sum.inl i ∈ paired (rightBits T) at hi
      exact fun v => (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,v⟩)
    exact (ok (.inl i) (.inr i) (diag i)).resolve_right no
  · change Sum.inr i ∈ paired (rightBits T) at hi
    exact (Finset.mem_filter.mp (show i∈rightBits T from (Finset.mem_filter.mp hi).2)).2
theorem bestPair {V : Type} [Fintype V] [DecidableEq V] {rel : V → V → Prop} (diag : ∀ i,rel i i)
    (w : V → Nat) (pos : ∀ i,0<w i) (T : Finset (V ⊕ V)) :
    best (doubleGraph rel) (pairPrice w) T ↔ ∃ Z, closedBits rel Z ∧ T=paired Z := by
  classical
  have bot : closedBits rel ∅ := by intro x y _ h; simp at h
  have bound {H : Finset (V ⊕ V)} (ok : cover (doubleGraph rel) H) : (∑ i,w i) ≤ H.sum (pairPrice w) := by
    rw [← pairedCost w (rightBits H)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (mateSubset diag ok) (by intros; omega)
  constructor
  · intro opt
    have sub := mateSubset diag opt.1
    have le := opt.2 _ ((pairedCover _ _).mpr bot)
    rw [pairedCost] at le
    have eq : T=paired (rightBits T) := by
      apply Finset.Subset.antisymm _ sub
      intro v hv
      by_contra miss
      have lt := Finset.sum_lt_sum_of_subset sub hv miss
        (show 0<pairPrice w v by cases v <;> apply pos) (fun _ _ _ => Nat.zero_le _)
      rw [pairedCost] at lt
      exact (not_lt_of_ge le) lt
    exact ⟨_,(pairedCover _ _).mp (eq ▸ opt.1),eq⟩
  · rintro ⟨Z,cl,rfl⟩
    exact ⟨(pairedCover _ _).mpr cl,fun H ok => (pairedCost w Z) ▸ bound ok⟩
end PEqualNP.Outside.L_lib_2654

namespace PEqualNP.Outside.L_lib_2654
def portBits {n : Nat} {U L : Finset (Mask n)} (Z : Finset (Nodes U L)) : Mask n :=
  Finset.univ.filter (fun i => Sum.inl i∈Z)
noncomputable def chooseBits {n : Nat} {U L : Finset (Mask n)} (Y : Mask n)
    (on : {A // A∈U} → Prop) (keep : {B // B∈L} → Prop) : Finset (Nodes U L) := by
  classical
  exact Finset.univ.filter (fun x => x.elim (fun i => i∈Y) (Sum.elim on keep))
theorem choosePort {n : Nat} {U L : Finset (Mask n)} (Y : Mask n) (on : {A // A∈U} → Prop) (keep : {B // B∈L} → Prop) :
    portBits (chooseBits Y on keep)=Y := by ext i; simp [portBits,chooseBits]
theorem choiceClosed {n : Nat} {U L : Finset (Mask n)} (Y : Mask n) (on : {A // A∈U} → Prop) (keep : {B // B∈L} → Prop)
    (hi : ∀ A,on A → A.val ⊆ Y) (lo : ∀ B, ¬keep B → Disjoint B.val Y) :
    closedBits impliesEdge (chooseBits Y on keep) := by
  classical
  intro x y edge hx
  rcases edge with rfl|adj
  · exact hx
  · rcases x with i|(A|B) <;> rcases y with j|(C|D) <;> try contradiction
    · have h := (Finset.mem_filter.mp hx).2
      change i∈Y at h
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      change keep D
      by_contra no
      exact Finset.disjoint_left.mp (lo D no) adj h
    · apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _,hi A (Finset.mem_filter.mp hx).2 adj⟩
def optional {n : Nat} (U L : Finset (Mask n)) (Y : Mask n) := (∃ A∈U, A⊆Y) ∨ ∃ B∈L, Disjoint B Y
theorem extensions {n : Nat} (U L : Finset (Mask n)) (Y : Mask n) :
    let ext := fun Z : Finset (Nodes U L) => closedBits impliesEdge Z ∧ portBits Z=Y
    hits ext ∧ (optional U L Y ↔ twice ext) := by
  classical
  let base : Finset (Nodes U L) := chooseBits Y (fun _ => False) (fun _ => True)
  have main : closedBits impliesEdge base ∧ portBits base=Y :=
    ⟨choiceClosed _ _ _ (by simp) (by simp),choosePort _ _ _⟩
  refine ⟨⟨base,main⟩,?_,?_⟩
  · rintro (⟨A,ha,sub⟩|⟨B,hb,dis⟩)
    · let a : {A // A∈U} := ⟨A,ha⟩
      let Z : Finset (Nodes U L) := chooseBits Y (fun t => t=a) (fun _ => True)
      refine ⟨base,main,Z,⟨choiceClosed _ _ _ (by rintro _ rfl; exact sub) (by simp),choosePort _ _ _⟩,?_⟩
      intro eq
      have mem : Sum.inr (Sum.inl a)∈Z := by simp [Z,chooseBits]
      rw [← eq] at mem
      simpa [base,chooseBits] using mem
    · let b : {B // B∈L} := ⟨B,hb⟩
      let Z : Finset (Nodes U L) := chooseBits Y (fun _ => False) (fun t => t≠b)
      refine ⟨Z,⟨choiceClosed _ _ _ (by simp) (by intro t h; have e : t=b := not_not.mp h; exact e ▸ dis),choosePort _ _ _⟩,base,main,?_⟩
      intro eq
      have mem : Sum.inr (Sum.inr b)∈base := by simp [base,chooseBits]
      rw [← eq] at mem
      simpa [Z,chooseBits] using mem
  · rintro ⟨Z,z,W,w,ne⟩
    by_contra no
    apply ne
    have unique (T : Finset (Nodes U L)) (h : closedBits impliesEdge T ∧ portBits T=Y) : T=base := by
      ext x
      rcases x with i|(a|b)
      · have port := Finset.ext_iff.mp h.2 i
        simpa [portBits,base,chooseBits] using port
      · have off : Sum.inr (Sum.inl a) ∉ T := by
          intro included
          apply no
          refine Or.inl ⟨a.val,a.property,fun i hi => ?_⟩
          rw [← h.2]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.1 _ _ (Or.inr hi) included⟩
        simp [off,base,chooseBits]
      · have on : Sum.inr (Sum.inr b) ∈ T := by
          by_contra absent
          apply no
          refine Or.inr ⟨b.val,b.property,Finset.disjoint_left.mpr ?_⟩
          intro i hi hy
          rw [← h.2] at hy
          exact absent (h.1 _ _ (Or.inr hi) (Finset.mem_filter.mp hy).2)
        simp [on,base,chooseBits]
    exact (unique _ z).trans (unique _ w).symm
end PEqualNP.Outside.L_lib_2654

namespace PEqualNP.Outside.L_lib_2654
theorem transportReal {D H : Type} [DecidableEq D] [DecidableEq H] {n : Nat} (e : D ≃ H)
    (G : SimpleGraph D) (w : D → Nat) (port : Fin n → D) (S : Finset (Mask n)) (real : realizes G w port S) :
    realizes (G.comap e.symm) (fun h => w (e.symm h)) (fun i => e (port i)) S := by
  classical
  let f := e.finsetCongr
  have mem (x : D) (T : Finset D) : e x∈f T ↔ x∈T := by simp [f,Equiv.finsetCongr_apply,Finset.mem_map_equiv]
  have legal (T : Finset D) : cover (G.comap e.symm) (f T) ↔ cover G T := by
    constructor
    · intro ok x y xy
      have ed : (G.comap e.symm).Adj (e x) (e y) := by simpa using xy
      exact (or_congr (mem _ _) (mem _ _)).mp (ok _ _ ed)
    · intro ok x y xy
      obtain ⟨a,rfl⟩ := e.surjective x
      obtain ⟨b,rfl⟩ := e.surjective y
      have ed : G.Adj a b := by simpa using xy
      exact (or_congr (mem _ _) (mem _ _)).mpr (ok _ _ ed)
  have cost (T : Finset D) : (f T).sum (fun h => w (e.symm h)) = T.sum w := by simp [f,Equiv.finsetCongr_apply]
  have fi (X : Mask n) (T : Finset D) :
      fiber (G.comap e.symm) (fun h => w (e.symm h)) (fun i => e (port i)) X (f T) ↔ fiber G w port X T := by
    have mt : maskOf (fun i => e (port i)) (f T) = maskOf port T := by ext i; simp only [maskOf,Finset.mem_filter,mem]
    unfold fiber best
    rw [mt,legal,cost]
    constructor
    · rintro ⟨⟨ok,opt⟩,mask⟩
      exact ⟨⟨ok,fun V cv => (cost V) ▸ opt _ ((legal _).mpr cv)⟩,mask⟩
    · rintro ⟨⟨ok,opt⟩,mask⟩
      refine ⟨⟨ok,?_⟩,mask⟩
      intro V cv
      obtain ⟨W,rfl⟩ := f.surjective V
      rw [cost]
      exact opt _ ((legal _).mp cv)
  intro X
  obtain ⟨⟨T,ht⟩,many⟩ := real X
  refine ⟨⟨f T,(fi _ _).mpr ht⟩,?_,?_⟩
  · intro hx
    obtain ⟨A,ha,B,hb,ne⟩ := many.mp hx
    exact ⟨_,(fi _ _).mpr ha,_,(fi _ _).mpr hb,fun eq => ne (f.injective eq)⟩
  · rintro ⟨A,ha,B,hb,ne⟩
    obtain ⟨C,rfl⟩ := f.surjective A
    obtain ⟨D,rfl⟩ := f.surjective B
    exact many.mpr ⟨C,(fi _ _).mp ha,D,(fi _ _).mp hb,fun eq => ne (congrArg f eq)⟩
end PEqualNP.Outside.L_lib_2654

namespace PEqualNP.Outside.L_lib_2654
def physicalPort {n : Nat} (U L : Finset (Mask n)) (F : Mask n) (i : Fin n) : Nodes U L ⊕ Nodes U L :=
  if i∈F then .inr (.inl i) else .inl (.inl i)
theorem physicalInj {n : Nat} (U L : Finset (Mask n)) (F : Mask n) : Function.Injective (physicalPort U L F) := by
  intro i j eq
  by_cases h : i∈F <;> by_cases g : j∈F <;> simpa [physicalPort,h,g] using eq
theorem physicalMask {n : Nat} {U L : Finset (Mask n)} (F : Mask n) (Z : Finset (Nodes U L)) :
    maskOf (physicalPort U L F) (paired Z) = flipMask (portBits Z) F := by
  ext i
  simp only [maskOf,Finset.mem_filter,Finset.mem_univ,true_and]
  by_cases h : i∈F <;> simp [paired,physicalPort,h,flipMask,portBits]
def nodePrice {n : Nat} (U L : Finset (Mask n)) (a : Fin n → Nat) : Nodes U L → Nat :=
  Sum.elim a (fun _ => 1)
theorem physicalReal {n : Nat} (U L : Finset (Mask n)) (F : Mask n) (a : Fin n → Nat) (ha : ∀ i,0<a i)
    (S : Finset (Mask n)) (faces : ∀ X, X∈S ↔ optional U L (flipMask X F)) :
    realizes (doubleGraph (@impliesEdge n U L)) (pairPrice (nodePrice U L a)) (physicalPort U L F) S := by
  classical
  let w := nodePrice U L a
  have pos : ∀ z,0<w z := by rintro (i|z); exact ha i; exact Nat.zero_lt_one
  have bestT := bestPair (rel:=@impliesEdge n U L) (fun x => Or.inl rfl) w pos
  intro X
  let Y := flipMask X F
  let valid (Z : Finset (Nodes U L)) := closedBits impliesEdge Z ∧ portBits Z=Y
  have conv (Z : Finset (Nodes U L)) : valid Z →
    fiber (doubleGraph impliesEdge) (pairPrice w) (physicalPort U L F) X (paired Z) := by
    rintro ⟨ok,mask⟩
    exact ⟨(bestT _).mpr ⟨_,ok,rfl⟩,by rw [physicalMask,mask]; exact flipCancel X F⟩
  have inv {T} (h : fiber (doubleGraph impliesEdge) (pairPrice w) (physicalPort U L F) X T) :
      ∃ Z, valid Z ∧ T=paired Z := by
    obtain ⟨Z,cl,eq⟩ := (bestT _).mp h.1
    have mask := h.2
    rw [eq,physicalMask] at mask
    exact ⟨Z,⟨cl,by change portBits Z=flipMask X F; rw [← mask,flipCancel]⟩,eq⟩
  obtain ⟨⟨Z,ok⟩,count⟩ := extensions U L Y
  refine ⟨⟨_,conv _ ok⟩,?_,?_⟩
  · intro xs
    obtain ⟨A,ac,B,bc,ne⟩ := count.mp ((faces X).mp xs)
    refine ⟨_,conv _ ac,_,conv _ bc,?_⟩
    intro eq
    have back := congrArg rightBits eq
    exact ne (by simpa only [readPair] using back)
  · rintro ⟨T,ht,V,hv,ne⟩
    obtain ⟨A,ac,rfl⟩ := inv ht
    obtain ⟨B,bc,rfl⟩ := inv hv
    exact (faces X).mpr (count.mpr ⟨A,ac,B,bc,fun eq => ne (congrArg paired eq)⟩)
end PEqualNP.Outside.L_lib_2654

namespace PEqualNP.Outside.L_lib_2654
def orient {D : Type} [Fintype D] [DecidableEq D] (L Z : Finset D) :=
  Finset.univ.filter (fun x => if x∈L then x∉Z else x∈Z)
theorem memOrient {D : Type} [Fintype D] [DecidableEq D] (L Z : Finset D) (x : D) :
    x∈orient L Z ↔ (if x∈L then x∉Z else x∈Z) := by simp [orient]
theorem orientInv {D : Type} [Fintype D] [DecidableEq D] (L Z : Finset D) : orient L (orient L Z)=Z := by
  ext x
  by_cases left : x∈L <;> simp [memOrient,left]
theorem coverAsClosed {D : Type} [Fintype D] [DecidableEq D] (G : SimpleGraph D) (L Z : Finset D)
    (side : ∀ u v,G.Adj u v → (u∈L ↔ v∉L)) : cover G (orient L Z) ↔
    closedBits (fun x y => x∈L ∧ G.Adj x y) Z := by
  classical
  constructor
  · rintro h x y ⟨lx,edge⟩ hx
    have ly := (side _ _ edge).mp lx
    have choice := h _ _ edge
    simpa [memOrient,lx,ly,hx] using choice
  · intro h x y edge
    by_cases lx : x∈L
    · have ly := (side _ _ edge).mp lx
      by_cases hx : x∈Z
      · have hy := h _ _ ⟨lx,edge⟩ hx
        simp [memOrient,ly,hy]
      · simp [memOrient,lx,hx]
    · have ly : y∈L := by by_contra no; exact lx ((side _ _ edge).mpr no)
      by_cases hy : y∈Z
      · have hx := h _ _ ⟨ly,edge.symm⟩ hy
        simp [memOrient,lx,hx]
      · simp [memOrient,ly,hy]
theorem orientModular {D : Type} [Fintype D] [DecidableEq D] (L Z W : Finset D) (w : D → Nat) :
    (orient L (Z∪W)).sum w+(orient L (Z∩W)).sum w=(orient L Z).sum w+(orient L W).sum w := by
  simp only [orient,Finset.sum_filter,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases l : x∈L <;> by_cases z : x∈Z <;> by_cases q : x∈W <;> simp [l,z,q]
theorem rowsLattice {D : Type} [Fintype D] [DecidableEq D] (G : SimpleGraph D) (L : Finset D) (w : D → Nat)
    (side : ∀ u v,G.Adj u v → (u∈L ↔ v∉L)) {Z W : Finset D}
    (a : best G w (orient L Z)) (b : best G w (orient L W)) :
    best G w (orient L (Z∪W)) ∧ best G w (orient L (Z∩W)) := by
  have ca := (coverAsClosed G L Z side).mp a.1
  have cb := (coverAsClosed G L W side).mp b.1
  have cup := (coverAsClosed G L (Z∪W) side).mpr (by
    intro x y h hx
    exact (Finset.mem_union.mp hx).elim (fun v => Finset.mem_union_left _ (ca _ _ h v))
      (fun v => Finset.mem_union_right _ (cb _ _ h v)))
  have cap := (coverAsClosed G L (Z∩W) side).mpr (by
    intro x y h hx
    exact Finset.mem_inter.mpr ⟨ca _ _ h (Finset.mem_inter.mp hx).1,cb _ _ h (Finset.mem_inter.mp hx).2⟩)
  have eq := orientModular L Z W w
  have hu := a.2 _ cup
  have hi := b.2 _ cap
  exact ⟨⟨cup,fun H h => (show (orient L (Z∪W)).sum w=(orient L Z).sum w by omega) ▸ a.2 H h⟩,
    ⟨cap,fun H h => (show (orient L (Z∩W)).sum w=(orient L W).sum w by omega) ▸ b.2 H h⟩⟩
end PEqualNP.Outside.L_lib_2654

namespace PEqualNP.Outside.L_lib_2654
theorem leastMember {D : Type} [DecidableEq D] (R : Finset D → Prop) (some : ∃ Z,R Z)
    (inter : ∀ Z W,R Z → R W → R (Z∩W)) : ∃ Z,R Z ∧ ∀ W,R W → Z ⊆ W := by
  classical
  let p (i : Nat) := ∃ Z,R Z ∧ Z.card=i
  have ex : ∃ i,p i := by obtain ⟨Z,ok⟩ := some; exact ⟨_,Z,ok,rfl⟩
  obtain ⟨Z,ok,size⟩ := Nat.find_spec ex
  refine ⟨Z,ok,fun W h => ?_⟩
  have bound := Nat.find_min' ex (show p (Z∩W).card from ⟨_,inter Z W ok h,rfl⟩)
  rw [← size] at bound
  have eq := Finset.eq_of_subset_of_card_le (Finset.inter_subset_left : Z∩W ⊆ Z) bound
  exact eq ▸ (Finset.inter_subset_right : Z∩W ⊆ W)
theorem greatestMember {D : Type} [Fintype D] [DecidableEq D] (R : Finset D → Prop) (some : ∃ Z,R Z)
    (union : ∀ Z W,R Z → R W → R (Z∪W)) : ∃ Z,R Z ∧ ∀ W,R W → W ⊆ Z := by
  classical
  obtain ⟨Z,ok,below⟩ := leastMember (fun z : Finset D => R zᶜ)
    (by obtain ⟨a,ha⟩ := some; exact ⟨aᶜ,by simpa using ha⟩)
    (fun a b ha hb => by simpa using union aᶜ bᶜ ha hb)
  refine ⟨Zᶜ,ok,fun W hw => ?_⟩
  have h := below Wᶜ (by simpa using hw)
  intro i hi
  apply Finset.mem_compl.mpr
  exact fun iz => (Finset.mem_compl.mp (h iz)) hi
def rowImplies {D : Type} (R : Finset D → Prop) (x y : D) := ∀ Z,R Z → x∈Z → y∈Z
theorem closureTest {D : Type} [Fintype D] [DecidableEq D] (R : Finset D → Prop)
    (both : ∀ Z W,R Z → R W → R (Z∪W) ∧ R (Z∩W)) (T : Finset D)
    (bottom : ∃ Z,R Z ∧ Z ⊆ T) (active : ∀ x∈T, ∃ W,R W ∧ x∈W)
    (up : closedBits (rowImplies R) T) : R T := by
  classical
  obtain ⟨M,⟨ok,sub⟩,maximal⟩ := greatestMember (fun Z => R Z ∧ Z ⊆ T) bottom
    (fun Z W h g => ⟨(both Z W h.1 g.1).1,Finset.union_subset h.2 g.2⟩)
  have eq : T=M := by
    apply Finset.Subset.antisymm _ sub
    intro x hx
    obtain ⟨P,⟨hp,here⟩,minimal⟩ := leastMember (fun Z => R Z ∧ x∈Z) (active x hx)
      (fun a b h g => ⟨(both a b h.1 g.1).2,Finset.mem_inter.mpr ⟨h.2,g.2⟩⟩)
    have inside : P ⊆ T := fun y hy => up x y (fun W hw xw => minimal W ⟨hw,xw⟩ hy) hx
    exact maximal P ⟨hp,inside⟩ here
  exact eq ▸ ok
end PEqualNP.Outside.L_lib_2654

namespace PEqualNP.Outside.L_lib_2654
def twins {D : Type} (R : Finset D → Prop) (x y : D) := ∀ T,R T → (x∈T ↔ y∈T)
theorem classJump {D : Type} [Fintype D] [DecidableEq D] (R : Finset D → Prop)
    (both : ∀ Z W,R Z → R W → R (Z∪W) ∧ R (Z∩W)) (x : D)
    (on : ∃ T,R T ∧ x∈T) (off : ∃ T,R T ∧ x∉T) :
    ∃ P W,R P ∧ R W ∧ W ⊆ P ∧ x∈P ∧ x∉W ∧ ∀ y, y∈P \ W ↔ twins R x y := by
  classical
  obtain ⟨P,⟨ok,hx⟩,min⟩ := leastMember (fun T => R T ∧ x∈T) on
    (fun A B a b => ⟨(both A B a.1 b.1).2,Finset.mem_inter.mpr ⟨a.2,b.2⟩⟩)
  obtain ⟨O,okO,xO⟩ := off
  obtain ⟨W,⟨okW,sub,no⟩,max⟩ := greatestMember (fun T => R T ∧ T ⊆ P ∧ x∉T)
    (by exact ⟨O∩P,(both O P okO ok).2,Finset.inter_subset_right,fun h => xO (Finset.mem_inter.mp h).1⟩)
    (fun A B a b => ⟨(both A B a.1 b.1).1,Finset.union_subset a.2.1 b.2.1,by simpa using And.intro a.2.2 b.2.2⟩)
  refine ⟨P,W,ok,okW,sub,hx,no,fun y => ⟨?_,?_⟩⟩
  · intro mem T rt
    obtain ⟨yp,yw⟩ := Finset.mem_sdiff.mp mem
    refine ⟨fun xt => min T ⟨rt,xt⟩ yp,?_⟩
    intro yt
    by_contra xt
    have sm : T∩P ⊆ W := max _ ⟨(both T P rt ok).2,Finset.inter_subset_right,fun h => xt (Finset.mem_inter.mp h).1⟩
    exact yw (sm (Finset.mem_inter.mpr ⟨yt,yp⟩))
  · intro same
    exact Finset.mem_sdiff.mpr ⟨(same P ok).mp hx,fun h => no ((same W okW).mpr h)⟩
theorem shoresPerClass {D : Type} [Fintype D] [DecidableEq D] (G : SimpleGraph D) (L : Finset D) (w : D → Nat)
    (pos : ∀ i,0<w i) (side : ∀ u v,G.Adj u v → (u∈L ↔ v∉L)) (x : D) :
    let R := fun T => best G w (orient L T)
    (∃ T,R T ∧ x∈T) → (∃ T,R T ∧ x∉T) →
      (∃ a, a∈L ∧ twins R x a) ∧ (∃ b, b∉L ∧ twins R x b) := by
  classical
  intro R on off
  obtain ⟨P,W,p,q,sub,xp,xw,mem⟩ := classJump R (fun _ _ a b => rowsLattice _ _ _ side a b) x on off
  have cp := p.2 _ q.1
  have cq := q.2 _ p.1
  constructor
  · by_contra! absent
    have inc : orient L W ⊆ orient L P := by
      intro y h
      by_cases yl : y∈L
      · have hn : y∉W := by simpa [memOrient,yl] using h
        have no : y∉P := fun yp => absent y yl ((mem y).mp (Finset.mem_sdiff.mpr ⟨yp,hn⟩))
        simp [memOrient,yl,no]
      · have yw : y∈W := by simpa [memOrient,yl] using h
        simp [memOrient,yl,sub yw]
    have xl : x∉L := fun h => absent x h (fun _ _ => Iff.rfl)
    have lt := Finset.sum_lt_sum_of_subset (f:=w) inc (i:=x) (by simp [memOrient,xl,xp])
      (by simp [memOrient,xl,xw]) (pos x) (by intros; omega)
    exact (not_lt_of_ge cp) lt
  · by_contra! absent
    have inc : orient L P ⊆ orient L W := by
      intro y h
      by_cases yl : y∈L
      · have no : y∉P := by simpa [memOrient,yl] using h
        have nw : y∉W := fun yw => no (sub yw)
        simp [memOrient,yl,nw]
      · have yp : y∈P := by simpa [memOrient,yl] using h
        have yw : y∈W := by by_contra no; exact absent y yl ((mem y).mp (Finset.mem_sdiff.mpr ⟨yp,no⟩))
        simp [memOrient,yl,yw]
    have xl : x∈L := by by_contra h; exact absent x h (fun _ _ => Iff.rfl)
    have lt := Finset.sum_lt_sum_of_subset (f:=w) inc (i:=x) (by simp [memOrient,xl,xw])
      (by simp [memOrient,xl,xp]) (pos x) (by intros; omega)
    exact (not_lt_of_ge cq) lt
end PEqualNP.Outside.L_lib_2654

namespace PEqualNP.Outside.L_lib_2654
def agrees {D : Type} {n : Nat} (p : Fin n → D) (Y : Mask n) (T : Finset D) := ∀ i, p i∈T ↔ i∈Y
theorem freedom {D : Type} [Fintype D] [DecidableEq D] {n : Nat} (R : Finset D → Prop)
    (both : ∀ Z W,R Z → R W → R (Z∪W) ∧ R (Z∩W)) (p : Fin n → D) (Y : Mask n)
    (base : ∃ T,R T ∧ agrees p Y T) (x : D) (on : ∃ T,R T ∧ x∈T) (off : ∃ T,R T ∧ x∉T) :
    ((∃ T,R T ∧ agrees p Y T ∧ x∈T) ∧ ∃ T,R T ∧ agrees p Y T ∧ x∉T) ↔
      (∀ i,rowImplies R x (p i) → i∈Y) ∧ (∀ i,rowImplies R (p i) x → i∉Y) := by
  classical
  constructor
  · rintro ⟨⟨T,rt,ag,hx⟩,W,rw,aw,nx⟩
    exact ⟨fun i h => (ag i).mp (h T rt hx), fun i h iy => nx (h W rw ((aw i).mpr iy))⟩
  · rintro ⟨hi,lo⟩
    obtain ⟨B,rb,ab⟩ := base
    obtain ⟨P,⟨rp,xp⟩,min⟩ := leastMember (fun T => R T ∧ x∈T) on
      (fun A B a b => ⟨(both A B a.1 b.1).2,Finset.mem_inter.mpr ⟨a.2,b.2⟩⟩)
    obtain ⟨W,⟨rw,xw⟩,max⟩ := greatestMember (fun T => R T ∧ x∉T) off
      (fun A B a b => ⟨(both A B a.1 b.1).1,by simpa using And.intro a.2 b.2⟩)
    refine ⟨⟨P∪B,(both P B rp rb).1,?_,Finset.mem_union_left _ xp⟩,
      ⟨W∩B,(both W B rw rb).2,?_,fun hx => xw (Finset.mem_inter.mp hx).1⟩⟩
    · intro i
      rw [Finset.mem_union]
      exact ⟨fun h => h.elim (fun hit => hi i (fun T rt xt => min T ⟨rt,xt⟩ hit)) (ab i).mp,
        fun h => Or.inr ((ab i).mpr h)⟩
    · intro i
      rw [Finset.mem_inter]
      refine ⟨fun h => (ab i).mp h.2,fun h => ⟨?_,(ab i).mpr h⟩⟩
      by_contra miss
      apply lo i _ h
      intro T rt pt
      by_contra xt
      exact miss (max T ⟨rt,xt⟩ pt)
end PEqualNP.Outside.L_lib_2654

namespace PEqualNP.Outside.L_lib_2654
def varies {D : Type} (R : Finset D → Prop) (x : D) := (∃ Z,R Z ∧ x∈Z) ∧ ∃ Z,R Z ∧ x∉Z
def hiddenNode {D : Type} {n : Nat} (R : Finset D → Prop) (p : Fin n → D) (x : D) :=
  varies R x ∧ ∀ i, ¬twins R x (p i)
noncomputable def fore {D : Type} {n : Nat} (R : Finset D → Prop) (p : Fin n → D) (x : D) : Mask n := by
  classical
  exact Finset.univ.filter (fun i => rowImplies R x (p i))
noncomputable def back {D : Type} {n : Nat} (R : Finset D → Prop) (p : Fin n → D) (x : D) : Mask n := by
  classical
  exact Finset.univ.filter (fun i => rowImplies R (p i) x)
theorem portSeparate {D : Type} {n : Nat} (R : Finset D → Prop) (p : Fin n → D)
    (full : ∀ Y, ∃ Z,R Z ∧ agrees p Y Z) {i j : Fin n} (h : rowImplies R (p i) (p j)) : i=j := by
  obtain ⟨Z,rz,ok⟩ := full {i}
  have hj := (ok j).mp (h Z rz ((ok i).mpr (Finset.mem_singleton_self _)))
  exact (Finset.mem_singleton.mp hj).symm
theorem portVaries {D : Type} {n : Nat} (R : Finset D → Prop) (p : Fin n → D)
    (full : ∀ Y, ∃ Z,R Z ∧ agrees p Y Z) (i : Fin n) : varies R (p i) := by
  obtain ⟨Z,rz,hz⟩ := full {i}
  obtain ⟨W,rw,hw⟩ := full ∅
  exact ⟨⟨Z,rz,(hz i).mpr (Finset.mem_singleton_self _)⟩,W,rw,fun h => Finset.notMem_empty _ ((hw i).mp h)⟩
theorem noSandwich {D : Type} {n : Nat} (R : Finset D → Prop) (p : Fin n → D)
    (full : ∀ Y, ∃ Z,R Z ∧ agrees p Y Z) (x : D) (hide : hiddenNode R p x) :
    back R p x=∅ ∨ fore R p x=∅ := by
  classical
  by_contra! h
  obtain ⟨i,hi⟩ := h.1
  obtain ⟨j,hj⟩ := h.2
  have b : rowImplies R (p i) x := (Finset.mem_filter.mp hi).2
  have f : rowImplies R x (p j) := (Finset.mem_filter.mp hj).2
  have eq := portSeparate R p full (fun Z rz iz => f Z rz (b Z rz iz))
  subst j
  exact hide.2 i (fun Z rz => ⟨f Z rz,b Z rz⟩)
noncomputable def label {D : Type} {n : Nat} (R : Finset D → Prop) (p : Fin n → D)
    (x : D) : Fin n ⊕ (Mask n ⊕ Mask n) := by
  classical
  exact if h : ∃ i,twins R x (p i) then .inl (Classical.choose h)
    else if back R p x=∅ then .inr (.inl (fore R p x)) else .inr (.inr (back R p x))
theorem portLabel {D : Type} {n : Nat} (R : Finset D → Prop) (p : Fin n → D)
    (full : ∀ Y, ∃ Z,R Z ∧ agrees p Y Z) (i : Fin n) : label R p (p i)=.inl i := by
  classical
  have ex : ∃ j,twins R (p i) (p j) := ⟨i,fun _ _ => Iff.rfl⟩
  rw [label,dif_pos ex]
  exact congrArg Sum.inl (portSeparate R p full (fun Z rz hx => ((Classical.choose_spec ex) Z rz).mpr hx))
theorem twinLabel {D : Type} {n : Nat} (R : Finset D → Prop) (p : Fin n → D)
    (full : ∀ Y, ∃ Z,R Z ∧ agrees p Y Z) {x y : D} (xy : twins R x y) : label R p x=label R p y := by
  classical
  have eq (i) : twins R x (p i) ↔ twins R y (p i) :=
    ⟨fun h Z rz => (xy Z rz).symm.trans (h Z rz),fun h Z rz => (xy Z rz).trans (h Z rz)⟩
  by_cases ex : ∃ i,twins R x (p i)
  · have ey : ∃ i,twins R y (p i) := ⟨_,(eq _).mp ex.choose_spec⟩
    rw [label,label,dif_pos ex,dif_pos ey]
    exact congrArg Sum.inl (portSeparate R p full (fun Z rz h => (ey.choose_spec Z rz).mp ((xy Z rz).mp ((ex.choose_spec Z rz).mpr h))))
  · have ey : ¬∃ i,twins R y (p i) := fun ⟨i,h⟩ => ex ⟨i,(eq _).mpr h⟩
    have sameF : fore R p x=fore R p y := by
      ext i
      simp only [fore,Finset.mem_filter,Finset.mem_univ,true_and]
      exact ⟨fun h Z rz hy => h Z rz ((xy Z rz).mpr hy),fun h Z rz hx => h Z rz ((xy Z rz).mp hx)⟩
    have sameB : back R p x=back R p y := by
      ext i
      simp only [back,Finset.mem_filter,Finset.mem_univ,true_and]
      exact ⟨fun h Z rz hi => (xy Z rz).mp (h Z rz hi),fun h Z rz hi => (xy Z rz).mpr (h Z rz hi)⟩
    rw [label,label,dif_neg ex,dif_neg ey,sameF,sameB]
end PEqualNP.Outside.L_lib_2654

namespace PEqualNP.Outside.L_lib_2654
noncomputable def upperFaces {D : Type} [Fintype D] {n : Nat} (R : Finset D → Prop) (p : Fin n → D) : Finset (Mask n) := by
  classical
  exact (Finset.univ.filter (fun x => hiddenNode R p x ∧ back R p x=∅)).image (fore R p)
noncomputable def lowerFaces {D : Type} [Fintype D] {n : Nat} (R : Finset D → Prop) (p : Fin n → D) : Finset (Mask n) := by
  classical
  exact (Finset.univ.filter (fun x => hiddenNode R p x ∧ back R p x≠∅)).image (back R p)
theorem toggles {D : Type} [Fintype D] [DecidableEq D] {n : Nat} (R : Finset D → Prop)
    (both : ∀ Z W,R Z → R W → R (Z∪W) ∧ R (Z∩W)) (p : Fin n → D)
    (full : ∀ Y,∃ Z,R Z ∧ agrees p Y Z) (Y : Mask n) (x : D) (hide : hiddenNode R p x) :
    ((∃ T,R T ∧ agrees p Y T ∧ x∈T) ∧ ∃ T,R T ∧ agrees p Y T ∧ x∉T) ↔
      fore R p x ⊆ Y ∧ Disjoint (back R p x) Y := by
  classical
  rw [freedom R both p Y (full Y) x hide.1.1 hide.1.2,Finset.disjoint_left]
  simp [fore,back,Finset.subset_iff]
theorem rowFaces {D : Type} [Fintype D] [DecidableEq D] {n : Nat} (R : Finset D → Prop)
    (both : ∀ Z W,R Z → R W → R (Z∪W) ∧ R (Z∩W)) (p : Fin n → D)
    (full : ∀ Y,∃ Z,R Z ∧ agrees p Y Z) (Y : Mask n) :
    twice (fun Z => R Z ∧ agrees p Y Z) ↔ optional (upperFaces R p) (lowerFaces R p) Y := by
  classical
  have issue (Z W : Finset D) (z : R Z ∧ agrees p Y Z) (w : R W ∧ agrees p Y W) (x : D)
      (xz : x∈Z) (xw : x∉W) : optional (upperFaces R p) (lowerFaces R p) Y := by
    have hidden : hiddenNode R p x :=
      ⟨⟨⟨Z,z.1,xz⟩,W,w.1,xw⟩,fun i tw => xw ((tw W w.1).mpr ((w.2 i).mpr ((z.2 i).mp ((tw Z z.1).mp xz))))⟩
    have test := (toggles R both p full Y x hidden).mp ⟨⟨Z,z.1,z.2,xz⟩,W,w.1,w.2,xw⟩
    by_cases b : back R p x=∅
    · exact Or.inl ⟨_,Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hidden,b⟩,rfl⟩,test.1⟩
    · exact Or.inr ⟨_,Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hidden,b⟩,rfl⟩,test.2⟩
  constructor
  · rintro ⟨Z,z,W,w,ne⟩
    by_contra no
    apply ne
    ext x
    exact ⟨fun xz => by by_contra xw; exact no (issue Z W z w x xz xw),
      fun xw => by by_contra xz; exact no (issue W Z w z x xw xz)⟩
  · have mk (x : D) (hh : hiddenNode R p x) (f : fore R p x ⊆ Y) (b : Disjoint (back R p x) Y) :
        twice (fun Z => R Z ∧ agrees p Y Z) := by
      obtain ⟨⟨Z,rz,az,xz⟩,W,rw,aw,xw⟩ := (toggles R both p full Y x hh).mpr ⟨f,b⟩
      exact ⟨Z,⟨rz,az⟩,W,⟨rw,aw⟩,fun e => xw (e ▸ xz)⟩
    rintro (⟨A,ha,sub⟩|⟨B,hb,dis⟩)
    · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨hh,empty⟩ := (Finset.mem_filter.mp hx).2
      exact mk x hh sub (by rw [empty]; simp)
    · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨hh,non⟩ := (Finset.mem_filter.mp hx).2
      have empty := (noSandwich R p full x hh).resolve_left non
      exact mk x hh (by rw [empty]; simp) dis
end PEqualNP.Outside.L_lib_2654

namespace PEqualNP.Outside.L_lib_2654
def nodeName {n : Nat} {U L : Finset (Mask n)} : Nodes U L → Fin n ⊕ (Mask n ⊕ Mask n)
  | .inl i => .inl i
  | .inr (.inl A) => .inr (.inl A.val)
  | .inr (.inr B) => .inr (.inr B.val)
theorem nodeInj {n : Nat} {U L : Finset (Mask n)} : Function.Injective (@nodeName n U L) := by
  rintro (i|(a|b)) (j|(c|d)) eq <;>
    simp only [nodeName,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq] at eq ⊢ <;>
    first | contradiction | exact eq | exact Subtype.ext eq
theorem rowBudget {D : Type} [Fintype D] [DecidableEq D] {n : Nat} (R : Finset D → Prop) (p : Fin n → D)
    (shore : Finset D) (full : ∀ Y,∃ Z,R Z ∧ agrees p Y Z)
    (rich : ∀ x,varies R x → (∃ a,a∈shore ∧ twins R x a) ∧ ∃ b,b∉shore ∧ twins R x b) :
    2*(n+(upperFaces R p).card+(lowerFaces R p).card) ≤ Fintype.card D := by
  classical
  let V := Nodes (upperFaces R p) (lowerFaces R p)
  have representative (y : V) : ∃ x,varies R x ∧ label R p x=nodeName y := by
    rcases y with i|(a|b)
    · exact ⟨p i,portVaries R p full i,portLabel R p full i⟩
    · obtain ⟨x,m,h⟩ := Finset.mem_image.mp a.property
      obtain ⟨hide,empty⟩ := (Finset.mem_filter.mp m).2
      have none : ¬∃ i, twins R x (p i) := fun ⟨i,e⟩ => hide.2 i e
      exact ⟨x,hide.1,by simp [label,none,empty,nodeName,h]⟩
    · obtain ⟨x,m,h⟩ := Finset.mem_image.mp b.property
      obtain ⟨hide,non⟩ := (Finset.mem_filter.mp m).2
      have none : ¬∃ i, twins R x (p i) := fun ⟨i,e⟩ => hide.2 i e
      exact ⟨x,hide.1,by rw [label,dif_neg none,if_neg non,h]; rfl⟩
  have pair (y : V) : (∃ x,x∈shore ∧ label R p x=nodeName y) ∧ (∃ z,z∉shore ∧ label R p z=nodeName y) := by
    obtain ⟨x,active,h⟩ := representative y
    obtain ⟨⟨a,ha,ta⟩,b,hb,tb⟩ := rich x active
    exact ⟨⟨a,ha,(twinLabel _ _ full ta).symm.trans h⟩,b,hb,(twinLabel _ _ full tb).symm.trans h⟩
  choose a left using fun y => (pair y).1
  choose b right using fun y => (pair y).2
  have ai : Function.Injective a := fun x y e => nodeInj (((left x).2.symm.trans (congrArg (label R p) e)).trans (left y).2)
  have bi : Function.Injective b := fun x y e => nodeInj (((right x).2.symm.trans (congrArg (label R p) e)).trans (right y).2)
  have dis (x y : V) : a x ≠ b y := fun e => (right y).1 (e ▸ (left x).1)
  have inject : Function.Injective (Sum.elim a b) := by
    rintro (x|x) (y|y) e
    · exact congrArg Sum.inl (ai e)
    · exact False.elim (dis x y e)
    · exact False.elim (dis y x e.symm)
    · exact congrArg Sum.inr (bi e)
  have eq : Fintype.card (V ⊕ V) = 2*(n+(upperFaces R p).card+(lowerFaces R p).card) := by
    simp [V,Nodes,Fintype.card_sum,Nat.two_mul,Nat.add_assoc]
  rw [← eq]
  exact Fintype.card_le_of_injective _ inject
end PEqualNP.Outside.L_lib_2654

namespace PEqualNP.Outside.L_lib_2654
def projected {D : Type} [DecidableEq D] {n : Nat} (p : Fin n → D) (Z : Finset D) := Finset.univ.filter (fun i => p i∈Z)
def flipPorts {D : Type} [DecidableEq D] {n : Nat} (p : Fin n → D) (L : Finset D) := Finset.univ.filter (fun i => p i∉L)
theorem projectedEq {D : Type} [DecidableEq D] {n : Nat} (p : Fin n → D) (Z : Finset D) (Y : Mask n) :
    projected p Z=Y ↔ agrees p Y Z := by simp [agrees,Finset.ext_iff,projected]
theorem inputMask {D : Type} [Fintype D] [DecidableEq D] {n : Nat} (p : Fin n → D) (L Z : Finset D) :
    maskOf p (orient L Z)=flipMask (projected p Z) (flipPorts p L) := by
  classical
  ext i
  simp only [maskOf,Finset.mem_filter,Finset.mem_univ,true_and]
  by_cases pl : p i∈L <;> by_cases pz : p i∈Z <;> simp [flipMask,projected,flipPorts,memOrient,pl,pz]
theorem necessity {D : Type} [Fintype D] [DecidableEq D] {n : Nat} (G : SimpleGraph D) (p : Fin n → D) (L : Finset D)
    (w : D → Nat) (pos : ∀ x,0<w x) (side : ∀ u v,G.Adj u v → (u∈L ↔ v∉L)) (S : Finset (Mask n))
    (real : realizes G w p S) :
    ∃ F U H, 2*(n+U.card+H.card) ≤ Fintype.card D ∧ ∀ X, X∈S ↔ optional U H (flipMask X F) := by
  classical
  let R := fun Z => best G w (orient L Z)
  let F := flipPorts p L
  have both (Z W) (a : R Z) (b : R W) : R (Z∪W) ∧ R (Z∩W) := rowsLattice G L w side a b
  have transfer (X T) : fiber G w p X T ↔ R (orient L T) ∧ agrees p (flipMask X F) (orient L T) := by
    unfold fiber R
    rw [orientInv,← projectedEq]
    have h := inputMask p L (orient L T)
    rw [orientInv] at h
    rw [h]
    constructor
    · rintro ⟨b,e⟩
      rw [← e,flipCancel]
      exact ⟨b,rfl⟩
    · rintro ⟨b,e⟩
      exact ⟨b,by rw [e,flipCancel]⟩
  have full (Y : Mask n) : ∃ Z,R Z ∧ agrees p Y Z := by
    obtain ⟨T,fib⟩ := (real (flipMask Y F)).1
    have rt := (transfer _ _).mp fib
    rw [flipCancel] at rt
    exact ⟨_,rt⟩
  have budget := rowBudget R p L full (fun x va => shoresPerClass G L w pos side x va.1 va.2)
  refine ⟨F,upperFaces R p,lowerFaces R p,budget,fun X => ?_⟩
  rw [← rowFaces R both p full,(real X).2]
  constructor
  · rintro ⟨T,ft,W,fw,ne⟩
    refine ⟨_,(transfer _ _).mp ft,_,(transfer _ _).mp fw,fun h => ne ?_⟩
    simpa only [orientInv] using congrArg (orient L) h
  · rintro ⟨Z,rz,W,rw,ne⟩
    have flip (T : Finset D) (rt : R T ∧ agrees p (flipMask X F) T) : fiber G w p X (orient L T) :=
      (transfer _ _).mpr (by simpa only [orientInv] using rt)
    refine ⟨_,flip _ rz,_,flip _ rw,fun h => ne ?_⟩
    simpa only [orientInv] using congrArg (orient L) h
end PEqualNP.Outside.L_lib_2654


namespace PEqualNP.Outside.L_lib_2654
def relationOrder {D : Type} (R : D → D → Prop) :=
  (∀ i,R i i) ∧ (∀ i j k,R i j → R j k → R i k) ∧ (∀ i j,R i j → R j i → i=j)
def downset {D : Type} (R : D → D → Prop) (T : Finset D) := ∀ i j,R i j → j∈T → i∈T
noncomputable def idealList {D : Type} [Fintype D] (R : D → D → Prop) : Finset (Finset D) := by
  classical
  exact Finset.univ.filter (downset R)
noncomputable def posetCost (m : Nat) := sInf {d : Nat | ∃ R : Fin d → Fin d → Prop, relationOrder R ∧ (idealList R).card=m}
theorem chainIdeals (d : Nat) : (idealList ((· ≤ ·) : Fin d → Fin d → Prop)).card=d+1 := by
  classical
  let init (t : Fin (d+1)) := Finset.univ.filter (fun i : Fin d => i.val<t.val)
  have size (t : Fin (d+1)) : (init t).card=t.val := by
    rw [show (init t).card=min d t.val from Fin.card_filter_val_lt, min_eq_right (by have := t.isLt; omega)]
  have eq : idealList ((· ≤ ·) : Fin d → Fin d → Prop) = Finset.univ.image init := by
    ext T
    constructor
    · intro ht
      have down : downset (· ≤ ·) T := (Finset.mem_filter.mp ht).2
      let t : Fin (d+1) := ⟨T.card,Nat.lt_succ_of_le (by simpa using Finset.card_le_univ T)⟩
      refine Finset.mem_image.mpr ⟨t,Finset.mem_univ _,?_⟩
      ext i
      change i∈Finset.univ.filter (fun j : Fin d => j.val<t.val) ↔ i∈T
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      change i.val<T.card ↔ i∈T
      constructor
      · intro hi
        by_contra miss
        have sub : T ⊆ Finset.Iio i := by
          intro j hj
          exact Finset.mem_Iio.mpr (lt_of_not_ge (fun ge => miss (down i j ge hj)))
        have bound := Finset.card_le_card sub
        rw [Fin.card_Iio] at bound
        omega
      · intro hi
        have sub : Finset.Iic i ⊆ T := fun j h => down j i (Finset.mem_Iic.mp h) hi
        have bound := Finset.card_le_card sub
        rw [Fin.card_Iic] at bound
        omega
    · intro ht
      obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp ht
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _,fun i j ij hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_of_le_of_lt (show i.val ≤ j.val from ij) (Finset.mem_filter.mp hj).2⟩⟩
  rw [eq,Finset.card_image_of_injective]
  · simp
  · intro t q h
    exact Fin.ext ((size t).symm.trans ((congrArg Finset.card h).trans (size q)))
theorem realizeCost {m : Nat} (pos : 0 < m) : ∃ R : Fin (posetCost m) → Fin (posetCost m) → Prop,
    relationOrder R ∧ (idealList R).card=m := by
  let good := fun d : Nat => ∃ R : Fin d → Fin d → Prop,relationOrder R ∧ (idealList R).card=m
  have ex : ∃ d,good d := by
    refine ⟨m-1,(· ≤ ·),⟨fun _ => le_rfl,fun _ _ _ => le_trans,fun _ _ => le_antisymm⟩,?_⟩
    rw [chainIdeals]
    omega
  exact Nat.sInf_mem (show ({d | good d} : Set Nat).Nonempty from ex)
theorem budgetOfOrder {d m : Nat} (R : Fin d → Fin d → Prop) (ord : relationOrder R) (eq : (idealList R).card=m) :
    posetCost m ≤ d := Nat.sInf_le ⟨R,ord,eq⟩
end PEqualNP.Outside.L_lib_2654

namespace PEqualNP.Outside.L_lib_2654
theorem optionalBetween {n : Nat} (U L : Finset (Mask n)) {X Y Z : Mask n} (xy : X ⊆ Y) (yz : Y ⊆ Z)
    (opt : optional U L Y) : optional U L X ∨ optional U L Z := by
  rcases opt with ⟨A,ha,sub⟩|⟨B,hb,dis⟩
  · exact Or.inr (Or.inl ⟨A,ha,sub.trans yz⟩)
  · exact Or.inl (Or.inr ⟨B,hb,Finset.disjoint_left.mpr (fun i hi hx => Finset.disjoint_left.mp dis hi (xy hx))⟩)
theorem uniformFlip {n r : Nat} (hr : 0<r) (rn : r<n) (F : Mask n) (U L : Finset (Mask n))
    (mid : ∀ X : Mask n, X.card=r → ¬optional U L (flipMask X F))
    (low : ∀ T : Mask n,T.card+1=r → optional U L (flipMask T F)) : F=∅ ∨ F=Finset.univ := by
  classical
  by_contra! h
  obtain ⟨i,hi⟩ := h.1
  have ex : ∃ j : Fin n,j∉F := by by_contra! no; exact h.2 (Finset.eq_univ_of_forall no)
  obtain ⟨j,hj⟩ := ex
  have ij : i≠j := fun e => hj (e ▸ hi)
  let pool := ((Finset.univ : Mask n).erase i).erase j
  have enough : r-1 ≤ pool.card := by
    simp [pool,Finset.card_erase_of_mem,ij,Ne.symm ij]
    omega
  obtain ⟨T,sub,size⟩ := Finset.exists_subset_card_eq enough
  have ni : i∉T := by intro hit; have take := sub hit; simp [pool] at take
  have nj : j∉T := by intro hit; have take := sub hit; simp [pool] at take
  have l : flipMask (insert i T) F ⊆ flipMask T F := by
    intro x hx
    by_cases e : x=i
    · subst x
      simp [flipMask,hi] at hx
    · simpa [flipMask,e] using hx
  have u : flipMask T F ⊆ flipMask (insert j T) F := by
    intro x hx
    by_cases e : x=j
    · subst x
      simp [flipMask,hj]
    · simpa [flipMask,e] using hx
  have a := mid (insert i T) (by rw [Finset.card_insert_of_notMem ni]; omega)
  have b := mid (insert j T) (by rw [Finset.card_insert_of_notMem nj]; omega)
  exact (optionalBetween U L l u (low T (by omega))).elim a b
end PEqualNP.Outside.L_lib_2654

namespace PEqualNP.Outside.L_lib_2654
theorem faceRanks {n r : Nat} (rn : r≤n) (U L : Finset (Mask n))
    (none : ∀ X : Mask n, X.card=r → ¬optional U L X) :
    (∀ A∈U,r<A.card) ∧ ∀ B∈L,Bᶜ.card<r := by
  classical
  constructor
  · intro A ha
    by_contra! small
    obtain ⟨T,atT,eq⟩ := Finset.exists_superset_card_eq small (by simpa using rn : r≤Fintype.card (Fin n))
    exact none T eq (Or.inl ⟨A,ha,atT⟩)
  · intro B hb
    by_contra! large
    obtain ⟨T,sub,eq⟩ := Finset.exists_subset_card_eq large
    exact none T eq (Or.inr ⟨B,hb,Finset.disjoint_left.mpr (fun i bi ti => Finset.mem_compl.mp (sub ti) bi)⟩)
theorem upperAtRank {n r : Nat} (rn : r≤n) (U L : Finset (Mask n)) (none : ∀ X : Mask n,X.card=r → ¬optional U L X)
    (X : Mask n) (size : X.card=r+1) :
    (∀ A∈U,A ⊆ X → A=X) ∧ ∀ B∈L,¬Disjoint B X := by
  obtain ⟨hi,lo⟩ := faceRanks rn U L none
  constructor
  · intro A ha h
    have large := hi A ha
    exact Finset.eq_of_subset_of_card_le h (by omega)
  · intro B hb dis
    have sub : X ⊆ Bᶜ := fun i hx => Finset.mem_compl.mpr (fun bi => Finset.disjoint_left.mp dis bi hx)
    have h := Finset.card_le_card sub
    have s := lo B hb
    omega
theorem lowerAtRank {n r : Nat} (rn : r≤n) (U L : Finset (Mask n)) (none : ∀ X : Mask n,X.card=r → ¬optional U L X)
    (X : Mask n) (size : X.card+1=r) :
    (∀ A∈U,¬A ⊆ X) ∧ ∀ B∈L,Disjoint B X → Bᶜ=X := by
  obtain ⟨hi,lo⟩ := faceRanks rn U L none
  constructor
  · intro A ha s
    have large := hi A ha
    have h := Finset.card_le_card s
    omega
  · intro B hb dis
    have sub : X ⊆ Bᶜ := fun i hx => Finset.mem_compl.mpr (fun bi => Finset.disjoint_left.mp dis bi hx)
    have s := lo B hb
    exact (Finset.eq_of_subset_of_card_le sub (by omega)).symm
end PEqualNP.Outside.L_lib_2654

namespace PEqualNP.Outside.L_lib_2654
def parallelRel {A : Type} {V : A → Type} (R : ∀ a,V a → V a → Prop) (x y : Sigma V) : Prop :=
  ∃ e : x.1=y.1, R y.1 (e ▸ x.2) y.2
noncomputable def idealProduct {A : Type} [Fintype A] [DecidableEq A] {V : A → Type}
    [∀ a,Fintype (V a)] [∀ a,DecidableEq (V a)] (R : ∀ a,V a → V a → Prop) :
    {T // downset (parallelRel R) T} ≃ ((a : A) → {Z // downset (R a) Z}) := by
  classical
  let cut (T : Finset (Sigma V)) (a : A) := Finset.univ.filter (fun i : V a => Sigma.mk a i∈T)
  let join (g : (a : A) → {Z // downset (R a) Z}) := Finset.univ.filter (fun x : Sigma V => x.2∈(g x.1).val)
  refine ⟨fun T a => ⟨cut T.val a,?_⟩,fun g => ⟨join g,?_⟩,?_,?_⟩
  · intro i j rel hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,T.property ⟨a,i⟩ ⟨a,j⟩ ⟨rfl,rel⟩ (Finset.mem_filter.mp hj).2⟩
  · rintro ⟨a,i⟩ ⟨b,j⟩ ⟨eq,rel⟩ hj
    change a=b at eq
    subst b
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(g a).property i j rel (Finset.mem_filter.mp hj).2⟩
  · intro T
    apply Subtype.ext
    ext x
    simp [join,cut]
  · intro g
    funext a
    apply Subtype.ext
    ext i
    simp [join,cut]
theorem idealSize {V : Type} [Fintype V] (R : V → V → Prop) :
    Nat.card {T // downset R T} = (idealList R).card := by
  classical
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_subtype _
theorem parallelCount {A : Type} [Fintype A] [DecidableEq A] {V : A → Type}
    [∀ a,Fintype (V a)] [∀ a,DecidableEq (V a)] (R : ∀ a,V a → V a → Prop) :
    (idealList (parallelRel R)).card = ∏ a,(idealList (R a)).card := by
  classical
  rw [← idealSize,Nat.card_congr (idealProduct R),Nat.card_pi]
  simp only [idealSize]
end PEqualNP.Outside.L_lib_2654

namespace PEqualNP.Outside.L_lib_2654
def blockEnabled {n : Nat} (up : Bool) (A X : Mask n) : Prop :=
  if up then A ⊆ X else X ⊆ A
def blockDefault {V : Type} [Fintype V] (up : Bool) : Finset V :=
  if up then ∅ else Finset.univ
def blockChoice {V : Type} [Fintype V] {n : Nat} (R : V → V → Prop)
    (up : Bool) (A X : Mask n) (T : Finset V) : Prop :=
  downset R T ∧ (¬ blockEnabled up A X → T=blockDefault up)
theorem defaultDown {V : Type} [Fintype V] (R : V → V → Prop) (up : Bool) :
    downset R (blockDefault up) := by
  cases up <;> simp [blockDefault,downset]
theorem blockChoiceCount {V : Type} [Fintype V] {n : Nat} (R : V → V → Prop)
    (up : Bool) (A X : Mask n) :
    Nat.card {T // blockChoice R up A X T} =
      (if @decide (blockEnabled up A X) (Classical.propDecidable _) then (idealList R).card else 1) := by
  classical
  by_cases h : blockEnabled up A X
  · simp only [h,decide_true,ite_true]
    rw [← idealSize]
    apply Nat.card_congr
    exact ⟨fun t => ⟨t.val,t.property.1⟩,fun t => ⟨t.val,t.property,fun no => (no h).elim⟩,
      fun _ => rfl,fun _ => rfl⟩
  · simp only [h,decide_false,Bool.false_eq_true,ite_false]
    have e : {T // blockChoice R up A X T} ≃ Unit :=
      ⟨fun _ => (),fun _ => ⟨blockDefault up, defaultDown R up,fun _ => rfl⟩,
        fun t => Subtype.ext (t.property.2 h).symm,by intro t; cases t; rfl⟩
    simpa using Nat.card_congr e
end PEqualNP.Outside.L_lib_2654

namespace PEqualNP.Outside.L_lib_2654
def blockRel {n : Nat} {G : Type} {V : G → Type} (R : ∀ g,V g → V g → Prop)
    (up : G → Bool) (A : G → Mask n) : (Fin n ⊕ Sigma V) → (Fin n ⊕ Sigma V) → Prop
  | .inl i,.inl j => i=j
  | .inl i,.inr y => up y.1=false ∧ i∉A y.1
  | .inr x,.inl j => up x.1=true ∧ j∈A x.1
  | .inr x,.inr y => parallelRel R y x
theorem blockDiag {n : Nat} {G : Type} {V : G → Type} (R : ∀ g,V g → V g → Prop)
    (hr : ∀ g x,R g x x) (up : G → Bool) (A : G → Mask n) (x) : blockRel R up A x x := by
  rcases x with i|⟨g,v⟩
  · rfl
  · exact ⟨rfl,hr g v⟩
set_option maxHeartbeats 1200000 in
noncomputable def blockSplit {n : Nat} {G : Type} [Fintype G] [DecidableEq G]
    {V : G → Type} [∀ g,Fintype (V g)] [∀ g,DecidableEq (V g)]
    (R : ∀ g,V g → V g → Prop) (up : G → Bool) (A : G → Mask n) (X : Mask n) :
    {Z // closedBits (blockRel R up A) Z ∧ ∀ i,Sum.inl i∈Z ↔ i∈X} ≃
      ((g:G) → {T // blockChoice (R g) (up g) (A g) X T}) := by
  classical
  let cut (Z : Finset (Fin n ⊕ Sigma V)) (g : G) := Finset.univ.filter (fun v : V g => Sum.inr (Sigma.mk g v)∈Z)
  let join (c : (g:G) → {T // blockChoice (R g) (up g) (A g) X T}) :=
    Finset.univ.filter (fun z : Fin n ⊕ Sigma V => z.elim (fun i => i∈X) (fun y => y.2∈(c y.1).val))
  have cutM (Z) g (v : V g) : v∈cut Z g ↔ Sum.inr (Sigma.mk g v)∈Z := by simp [cut]
  have lm (c) (i : Fin n) : Sum.inl i∈join c ↔ i∈X := by simp [join]
  have rm (c) g (v : V g) : Sum.inr (Sigma.mk g v)∈join c ↔ v∈(c g).val := by simp [join]
  refine ⟨fun Z g => ⟨cut Z.val g,?_,?_⟩,fun c => ⟨join c,?_,lm c⟩,?_,?_⟩
  · intro i j hij hj
    exact (cutM _ _ _).mpr (Z.property.1 (.inr ⟨g,j⟩) (.inr ⟨g,i⟩) ⟨rfl,hij⟩ ((cutM _ _ _).mp hj))
  · intro no
    cases h : up g
    · have bad : ¬ X⊆A g := by simpa [blockEnabled,h] using no
      obtain ⟨i,hi,ha⟩ := Finset.not_subset.mp bad
      apply Finset.eq_univ_of_forall
      intro v
      exact (cutM _ _ _).mpr (Z.property.1 (.inl i) (.inr ⟨g,v⟩) ⟨h,ha⟩ ((Z.property.2 i).mpr hi))
    · have bad : ¬ A g⊆X := by simpa [blockEnabled,h] using no
      obtain ⟨i,ha,hi⟩ := Finset.not_subset.mp bad
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro v hv
      exact hi ((Z.property.2 i).mp (Z.property.1 (.inr ⟨g,v⟩) (.inl i) ⟨h,ha⟩ ((cutM _ _ _).mp hv)))
  · rintro (i|⟨g,v⟩) (j|⟨k,w⟩) edge hx
    · exact (show i=j from edge) ▸ hx
    · obtain ⟨mode,hj⟩ := edge
      apply (rm _ _ _).mpr
      have no : ¬blockEnabled (up k) (A k) X := by
        simp only [blockEnabled,mode,Bool.false_eq_true,ite_false]
        exact fun sub => hj (sub ((lm _ _).mp hx))
      rw [(c k).property.2 no]
      simp [blockDefault,mode]
    · obtain ⟨mode,hj⟩ := edge
      apply (lm _ _).mpr
      by_contra no
      have off : ¬blockEnabled (up g) (A g) X := by
        simp only [blockEnabled,mode,ite_true]
        exact fun sub => no (sub hj)
      have hv := (rm _ _ _).mp hx
      rw [(c g).property.2 off] at hv
      simpa [blockDefault,mode] using hv
    · obtain ⟨eq,rel⟩ := edge
      change k=g at eq
      subst k
      exact (rm _ _ _).mpr ((c g).property.1 w v rel ((rm _ _ _).mp hx))
  · intro Z
    apply Subtype.ext
    ext x
    rcases x with i|⟨g,v⟩
    · simpa [join] using (Z.property.2 i).symm
    · simp [join,cut]
  · intro c
    funext g
    apply Subtype.ext
    ext v
    simp [join,cut]
end PEqualNP.Outside.L_lib_2654

namespace PEqualNP.Outside.L_lib_2654
noncomputable def pairFiber {V : Type} [Fintype V] [DecidableEq V] {n : Nat}
    {rel : V → V → Prop} (diag : ∀ i,rel i i) (w : V → Nat) (pos : ∀ i,0<w i)
    (p : Fin n → V) (X : Mask n) :
    {T // fiber (doubleGraph rel) (pairPrice w) (fun i => Sum.inl (p i)) X T} ≃
    {Z // closedBits rel Z ∧ ∀ i,p i∈Z ↔ i∈X} := by
  classical
  have masks (Z : Finset V) : maskOf (fun i => Sum.inl (p i)) (paired Z)=X ↔ ∀ i,p i∈Z ↔ i∈X := by
    rw [Finset.ext_iff]
    simp [maskOf,paired]
  have read {T} (h : fiber (doubleGraph rel) (pairPrice w) (fun i => Sum.inl (p i)) X T) :
      (closedBits rel (rightBits T) ∧ ∀ i,p i∈rightBits T ↔ i∈X) ∧ T=paired (rightBits T) := by
    obtain ⟨Z,hZ,hT⟩ := (bestPair diag w pos T).mp h.1
    have m := h.2
    rw [hT,readPair]
    exact ⟨⟨hZ,(masks Z).mp (hT ▸ m)⟩,rfl⟩
  refine ⟨fun T => ⟨rightBits T.val,(read T.property).1⟩,
    fun Z => ⟨paired Z.val,(bestPair diag w pos _).mpr ⟨Z.val,Z.property.1,rfl⟩,(masks _).mpr Z.property.2⟩,
    fun T => Subtype.ext (read T.property).2.symm,fun Z => Subtype.ext (readPair Z.val)⟩
theorem blockFiberCount {n : Nat} {G : Type} [Fintype G] [DecidableEq G]
    {V : G → Type} [∀ g,Fintype (V g)] [∀ g,DecidableEq (V g)]
    (R : ∀ g,V g → V g → Prop) (hr : ∀ g x,R g x x) (up : G → Bool) (A : G → Mask n)
    (w : (Fin n ⊕ Sigma V) → Nat) (pos : ∀ i,0<w i) (X : Mask n) :
    Nat.card {T // fiber (doubleGraph (blockRel R up A)) (pairPrice w) (fun i => Sum.inl (Sum.inl i)) X T} =
      ∏ g, (if @decide (blockEnabled (up g) (A g) X) (Classical.propDecidable _) then
        (idealList (R g)).card else 1) := by
  rw [Nat.card_congr (pairFiber (blockDiag R hr up A) w pos Sum.inl X),
    Nat.card_congr (blockSplit R up A X),Nat.card_pi]
  exact Finset.prod_congr rfl (fun g _ => blockChoiceCount (R g) (up g) (A g) X)
end PEqualNP.Outside.L_lib_2654

namespace PEqualNP.Outside.L_lib_2654
theorem transportCount {D H : Type} [DecidableEq D] [DecidableEq H] {n : Nat} (e : D ≃ H)
    (G : SimpleGraph D) (w : D → Nat) (port : Fin n → D) (X : Mask n) :
    Nat.card {T // fiber G w port X T} =
    Nat.card {T // fiber (G.comap e.symm) (fun h => w (e.symm h)) (fun i => e (port i)) X T} := by
  classical
  let f := e.finsetCongr
  have mem (x : D) (T : Finset D) : e x∈f T ↔ x∈T := by simp [f,Equiv.finsetCongr_apply,Finset.mem_map_equiv]
  have legal (T : Finset D) : cover (G.comap e.symm) (f T) ↔ cover G T := by
    constructor
    · intro ok x y xy
      have ed : (G.comap e.symm).Adj (e x) (e y) := by simpa using xy
      exact (or_congr (mem _ _) (mem _ _)).mp (ok _ _ ed)
    · intro ok x y xy
      obtain ⟨a,rfl⟩ := e.surjective x
      obtain ⟨b,rfl⟩ := e.surjective y
      have ed : G.Adj a b := by simpa using xy
      exact (or_congr (mem _ _) (mem _ _)).mpr (ok _ _ ed)
  have cost (T : Finset D) : (f T).sum (fun h => w (e.symm h)) = T.sum w := by simp [f,Equiv.finsetCongr_apply]
  have fi (X : Mask n) (T : Finset D) :
      fiber (G.comap e.symm) (fun h => w (e.symm h)) (fun i => e (port i)) X (f T) ↔ fiber G w port X T := by
    have mt : maskOf (fun i => e (port i)) (f T) = maskOf port T := by ext i; simp only [maskOf,Finset.mem_filter,mem]
    unfold fiber best
    rw [mt,legal,cost]
    constructor
    · rintro ⟨⟨ok,opt⟩,mask⟩
      exact ⟨⟨ok,fun V cv => (cost V) ▸ opt _ ((legal _).mpr cv)⟩,mask⟩
    · rintro ⟨⟨ok,opt⟩,mask⟩
      refine ⟨⟨ok,?_⟩,mask⟩
      intro V cv
      obtain ⟨W,rfl⟩ := f.surjective V
      rw [cost]
      exact opt _ ((legal _).mp cv)
  apply Nat.card_congr
  exact ⟨fun t => ⟨f t.val,(fi X _).mpr t.property⟩,
    fun t => ⟨f.symm t.val,(fi X _).mp (by simpa using t.property)⟩,
    fun t => Subtype.ext (f.symm_apply_apply _),fun t => Subtype.ext (f.apply_symm_apply _)⟩
theorem rawFiberCount {D : Type} [Fintype D] [DecidableEq D] {n : Nat}
    (G : SimpleGraph D) (w : D → Nat) (port : Fin n → D) (X : Mask n) :
    (letI : ∀ q : Prop, Decidable q := Classical.propDecidable
     (Finset.univ.filter (fun T : Finset D => cover G T ∧ publicMask port T=X ∧ ∀ V,cover G V → T.sum w ≤ V.sum w)).card)
     = Nat.card {T // fiber G w port X T} := by
  classical
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  congr 1
  ext T
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  rw [publicMaskEq]
  unfold fiber best
  tauto
end PEqualNP.Outside.L_lib_2654

namespace PEqualNP.Outside.L_lib_2654
def mass {n : Nat} (U L : Finset (Mask n)) (m : Mask n → Nat) (X : Mask n) :=
  (U.filter (fun A => A⊆X)).prod m * (L.filter (fun B => X⊆B)).prod m
theorem massPositive {n : Nat} (U L : Finset (Mask n)) (m : Mask n → Nat)
    (pos : ∀ A∈U∪L,0 < m A) (X : Mask n) : 0 < mass U L m X := by
  apply Nat.mul_pos <;> apply Finset.prod_pos
  · intro A ha
    exact pos _ (Finset.mem_union_left _ (Finset.mem_filter.mp ha).1)
  · intro A ha
    exact pos _ (Finset.mem_union_right _ (Finset.mem_filter.mp ha).1)
theorem massRanks {n r : Nat} (U L : Finset (Mask n)) (m : Mask n → Nat)
    (upper : ∀ A∈U,A.card=r+1) (lower : ∀ A∈L,A.card+1=r) (X : Mask n) :
    (X.card=r → mass U L m X=1) ∧ (X∈U∪L → mass U L m X=m X) := by
  classical
  have noU (small : X.card≤r) : U.filter (fun A => A⊆X)=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro A ha
    obtain ⟨ha,sub⟩ := Finset.mem_filter.mp ha
    have := Finset.card_le_card sub
    have := upper _ ha
    omega
  have noL (large : r≤X.card) : L.filter (fun A => X⊆A)=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro A ha
    obtain ⟨ha,sub⟩ := Finset.mem_filter.mp ha
    have := Finset.card_le_card sub
    have := lower _ ha
    omega
  constructor
  · intro h
    simp [mass,noU h.le,noL h.ge]
  · intro h
    rcases Finset.mem_union.mp h with hu|hl
    · have sz := upper X hu
      have eq : U.filter (fun A => A⊆X)={X} := by
        ext A
        simp only [Finset.mem_filter,Finset.mem_singleton]
        exact ⟨fun ⟨ha,sub⟩ => Finset.eq_of_subset_of_card_le sub (by rw [sz,upper A ha]),
          fun e => by subst A; exact ⟨hu,Finset.Subset.rfl⟩⟩
      simp [mass,eq,noL (by omega)]
    · have sz := lower X hl
      have eq : L.filter (fun A => X⊆A)={X} := by
        ext A
        simp only [Finset.mem_filter,Finset.mem_singleton]
        exact ⟨fun ⟨ha,sub⟩ => (Finset.eq_of_subset_of_card_le sub (by have := lower A ha; omega)).symm,
          fun e => by subst A; exact ⟨hl,Finset.Subset.rfl⟩⟩
      simp [mass,eq,noU (by omega)]
theorem boundaryFactors {n : Nat} (U L : Finset (Mask n)) (d : Disjoint U L)
    (m : Mask n → Nat) (X : Mask n) :
    (∏ g : ↥(U∪L), if @decide (blockEnabled (decide (g.val∈U)) g.val X) (Classical.propDecidable _) then m g.val else 1) =
      mass U L m X := by
  classical
  let f (A : Mask n) := if A∈U then (if A⊆X then m A else 1) else (if X⊆A then m A else 1)
  have first : (∏ g : ↥(U∪L), if @decide (blockEnabled (decide (g.val∈U)) g.val X) (Classical.propDecidable _) then m g.val else 1) =
      ∏ A∈U∪L, f A := by
    rw [← Finset.prod_attach (U∪L) f]
    apply Finset.prod_congr rfl
    intro a _
    by_cases hu : a.val∈U <;> simp [blockEnabled,hu,f]
  rw [first,Finset.prod_union d]
  unfold mass
  rw [Finset.prod_filter,Finset.prod_filter]
  congr 1
  · apply Finset.prod_congr rfl
    intro A ha
    simp [f,ha]
  · apply Finset.prod_congr rfl
    intro A ha
    simp [f,Finset.disjoint_right.mp d ha]
end PEqualNP.Outside.L_lib_2654

namespace PEqualNP.Outside.L_lib_2654
theorem constructBoundary {n : Nat} (a : Fin n → Nat) (ha : ∀ i,0<a i)
    (U L : Finset (Mask n)) (dis : Disjoint U L) (m : Mask n → Nat) (pos : ∀ A∈U∪L,0 < m A) :
    ∃ (d : Nat) (G : SimpleGraph (Fin d)) (left : Finset (Fin d)) (port : Fin n → Fin d) (w : Fin d → Nat),
      d=2*(n+(U∪L).sum (fun A => posetCost (m A))) ∧ Function.Injective port ∧
      (∀ v,0<w v) ∧ (∀ i,w (port i)=a i) ∧ (∀ u v,G.Adj u v → (u∈left ↔ v∉left)) ∧
      ∀ X, Nat.card {T // fiber G w port X T}=mass U L m X := by
  classical
  let B := ↥(U∪L)
  let V (b : B) := Fin (posetCost (m b.val))
  let N := Fin n ⊕ Sigma V
  let H := N ⊕ N
  have avail (b : B) := realizeCost (pos b.val b.property)
  let R (b : B) := Classical.choose (avail b)
  have req (b : B) : relationOrder (R b) ∧ (idealList (R b)).card=m b.val := Classical.choose_spec (avail b)
  let up (b : B) := decide (b.val∈U)
  let face (b : B) := b.val
  let G := doubleGraph (blockRel (V:=V) R up face)
  let p (i : Fin n) : H := Sum.inl (Sum.inl i)
  let t : N → Nat := Sum.elim a (fun _ => 1)
  let w := pairPrice t
  let side : Finset H := Finset.univ.filter (fun z => z.isLeft)
  let e := Fintype.equivFin H
  have tpos (x : N) : 0<t x := by rcases x with i|z; exact ha i; exact Nat.zero_lt_one
  refine ⟨_,G.comap e.symm,side.map e.toEmbedding,fun i => e (p i),fun h => w (e.symm h),?_,?_,?_,?_,?_,?_⟩
  · have sz : Fintype.card (Sigma V)=(U∪L).sum (fun A => posetCost (m A)) := by
      rw [Fintype.card_sigma,← Finset.sum_attach (U∪L) (fun A => posetCost (m A))]
      apply Finset.sum_congr rfl
      intro b _
      exact Fintype.card_fin _
    simp [H,N,Fintype.card_sum,sz,Nat.two_mul]
  · intro i j eq
    exact Sum.inl.inj (Sum.inl.inj (e.injective eq))
  · intro v
    change 0 < w (e.symm v)
    rcases e.symm v with x|x <;> exact tpos x
  · intro i
    simp [p,w,t,pairPrice]
  · intro i j adj
    obtain ⟨x,rfl⟩ := e.surjective i
    obtain ⟨y,rfl⟩ := e.surjective j
    have raw : G.Adj x y := by simpa using adj
    simp only [Finset.mem_map_equiv,Equiv.symm_apply_apply,side,Finset.mem_filter,Finset.mem_univ,true_and]
    rcases x with x|x <;> rcases y with y|y <;> simp_all [G,doubleGraph]
  · intro X
    rw [← transportCount e G w p X]
    have h := blockFiberCount (V:=V) R (fun g => (req g).1.1) up face t tpos X
    change Nat.card {T // fiber (doubleGraph (blockRel R up face)) (pairPrice t) (fun i => Sum.inl (Sum.inl i)) X T}=_
    rw [h,← boundaryFactors U L dis m X]
    apply Finset.prod_congr rfl
    intro b _
    rw [(req b).2]
end PEqualNP.Outside.L_lib_2654

namespace PEqualNP.Outside.L_lib_2654
theorem costFromProjection {D : Type} [Fintype D] [DecidableEq D] {k : Nat}
    (R : Finset D → Prop) (some : ∃ Z,R Z) (both : ∀ Z W,R Z → R W → R (Z∪W) ∧ R (Z∩W))
    (q : Fin k → D) (var : ∀ i,varies R (q i)) (sep : ∀ i j,twins R (q i) (q j) → i=j)
    (detect : ∀ Z W,R Z → R W → (∀ i,q i∈Z ↔ q i∈W) → Z=W) :
    posetCost (Nat.card {Z // R Z}) ≤ k := by
  classical
  let proj (Z : Finset D) := Finset.univ.filter (fun i => q i∈Z)
  have mem (Z) (i) : i∈proj Z ↔ q i∈Z := by simp [proj]
  let S (Y : Finset (Fin k)) := ∃ Z,R Z ∧ proj Z=Y
  have sSome : ∃ Y,S Y := by obtain ⟨Z,h⟩ := some; exact ⟨_,Z,h,rfl⟩
  have sBoth Y Y' (a : S Y) (b : S Y') : S (Y∪Y') ∧ S (Y∩Y') := by
    obtain ⟨Z,hZ,rfl⟩ := a
    obtain ⟨W,hW,rfl⟩ := b
    exact ⟨⟨_,(both _ _ hZ hW).1,by ext i; simp [proj]⟩,⟨_,(both _ _ hZ hW).2,by ext i; simp [proj]⟩⟩
  have empty : S ∅ := by
    obtain ⟨Y,hy,low⟩ := leastMember S sSome (fun a b h g => (sBoth _ _ h g).2)
    have eq : Y=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨W,hw,miss⟩ := (var i).2
      exact miss ((mem _ _).mp (low _ ⟨W,hw,rfl⟩ hi))
    exact eq ▸ hy
  let O (i j : Fin k) := rowImplies R (q j) (q i)
  have ord : relationOrder O := by
    refine ⟨fun _ _ _ => id,fun i j l a b Z h hz => a Z h (b Z h hz),
      fun i j a b => sep i j (fun Z h => ⟨b Z h,a Z h⟩)⟩
  have valid (Y) : S Y ↔ downset O Y := by
    constructor
    · rintro ⟨Z,hZ,rfl⟩ i j h hj
      exact (mem _ _).mpr (h _ hZ ((mem _ _).mp hj))
    · intro hy
      apply closureTest S sBoth Y ⟨∅,empty,Finset.empty_subset _⟩
      · intro i _
        obtain ⟨Z,hz,hi⟩ := (var i).1
        exact ⟨_,⟨Z,hz,rfl⟩,(mem _ _).mpr hi⟩
      · intro i j impl hi
        apply hy j i _ hi
        intro Z hz h
        exact (mem _ _).mp (impl _ ⟨Z,hz,rfl⟩ ((mem _ _).mpr h))
  let f (Z : {Z // R Z}) : {Y // downset O Y} := ⟨proj Z.val,(valid _).mp ⟨Z.val,Z.property,rfl⟩⟩
  have inj : Function.Injective f := by
    intro Z W h
    apply Subtype.ext
    apply detect _ _ Z.property W.property
    intro i
    have e : proj Z.val=proj W.val := congrArg Subtype.val h
    exact (mem _ _).symm.trans (e ▸ (mem W.val i))
  have onto : Function.Surjective f := by
    intro Y
    obtain ⟨Z,h,e⟩ := (valid _).mpr Y.property
    exact ⟨⟨Z,h⟩,Subtype.ext e⟩
  apply budgetOfOrder O ord
  rw [← idealSize]
  exact (Nat.card_congr (Equiv.ofBijective f ⟨inj,onto⟩)).symm
end PEqualNP.Outside.L_lib_2654

namespace PEqualNP.Outside.L_lib_2654
noncomputable def variableSet {D : Type} [Fintype D] (R : Finset D → Prop) : Finset D := by
  classical
  exact Finset.univ.filter (varies R)
theorem memVariable {D : Type} [Fintype D] (R : Finset D → Prop) (x : D) :
    x∈variableSet R ↔ varies R x := by classical simp [variableSet]
theorem costByShore {D : Type} [Fintype D] [DecidableEq D]
    (R : Finset D → Prop) (some : ∃ Z,R Z) (both : ∀ Z W,R Z → R W → R (Z∪W) ∧ R (Z∩W))
    (shore : Finset D) (rich : ∀ x,varies R x → ∃ y,y∈shore ∧ twins R x y) :
    posetCost (Nat.card {Z // R Z}) ≤ (shore∩variableSet R).card := by
  classical
  let col (x : D) := Finset.univ.filter (fun Z : Finset D => R Z ∧ x∈Z)
  have same (x y) : col x=col y ↔ twins R x y := by
    constructor
    · intro e Z hz
      have h : Z∈col x ↔ Z∈col y := e ▸ Iff.rfl
      simpa [col,hz] using h
    · intro tw
      ext Z
      by_cases h : R Z <;> simp [col,h,tw Z]
  let S := shore∩variableSet R
  let C := S.image col
  have rep (c : ↥C) : ∃ x,x∈S ∧ col x=c.val := Finset.mem_image.mp c.property
  choose q spec using rep
  let e := Fintype.equivFin ↥C
  let s (i : Fin (Fintype.card ↥C)) := q (e.symm i)
  have pr (i) : s i∈S ∧ col (s i)=(e.symm i).val := spec _
  have twinVar {x y} (v : varies R x) (t : twins R x y) : varies R y := by
    obtain ⟨⟨Z,hz,on⟩,W,hw,off⟩ := v
    exact ⟨⟨Z,hz,(t _ hz).mp on⟩,W,hw,fun hit => off ((t _ hw).mpr hit)⟩
  have encoded (x) (v : varies R x) : ∃ i,twins R x (s i) := by
    obtain ⟨y,hy,tw⟩ := rich x v
    have ys : y∈S := Finset.mem_inter.mpr ⟨hy,(memVariable _ _).mpr (twinVar v tw)⟩
    let c : ↥C := ⟨col y,Finset.mem_image_of_mem _ ys⟩
    refine ⟨e c,(same _ _).mp ?_⟩
    rw [(pr _).2,e.symm_apply_apply]
    exact (same _ _).mpr tw
  have cost := costFromProjection R some both s (fun i => (memVariable _ _).mp (Finset.mem_inter.mp (pr i).1).2)
    (fun i j h => e.symm.injective (Subtype.ext (((pr i).2.symm.trans ((same _ _).mpr h)).trans (pr j).2)))
    (by
      intro Z W hz hw agree
      ext x
      by_cases v : varies R x
      · obtain ⟨i,t⟩ := encoded x v
        exact (t Z hz).trans ((agree i).trans (t W hw).symm)
      · constructor
        · intro hit
          by_contra miss
          exact v ⟨⟨Z,hz,hit⟩,W,hw,miss⟩
        · intro hit
          by_contra miss
          exact v ⟨⟨W,hw,hit⟩,Z,hz,miss⟩)
  rw [Fintype.card_coe] at cost
  exact cost.trans (Finset.card_image_le (s:=S) (f:=col))
end PEqualNP.Outside.L_lib_2654

namespace PEqualNP.Outside.L_lib_2654
def slice {D : Type} {n : Nat} (R : Finset D → Prop) (p : Fin n → D) (A : Mask n) (Z : Finset D) :=
  R Z ∧ agrees p A Z
theorem sliceUnion {D : Type} [DecidableEq D] {n : Nat} {p : Fin n → D} {A B : Mask n} {Z W : Finset D}
    (a : agrees p A Z) (b : agrees p B W) : agrees p (A∪B) (Z∪W) := by
  intro i
  simp only [Finset.mem_union,a i,b i]
theorem sliceInter {D : Type} [DecidableEq D] {n : Nat} {p : Fin n → D} {A B : Mask n} {Z W : Finset D}
    (a : agrees p A Z) (b : agrees p B W) : agrees p (A∩B) (Z∩W) := by
  intro i
  simp only [Finset.mem_inter,a i,b i]
theorem sliceBoth {D : Type} [DecidableEq D] {n : Nat} {R : Finset D → Prop} {p : Fin n → D}
    (both : ∀ Z W,R Z → R W → R (Z∪W) ∧ R (Z∩W)) (A : Mask n) (Z W : Finset D)
    (z : slice R p A Z) (w : slice R p A W) : slice R p A (Z∪W) ∧ slice R p A (Z∩W) := by
  exact ⟨⟨(both _ _ z.1 w.1).1,by simpa using sliceUnion z.2 w.2⟩,⟨(both _ _ z.1 w.1).2,by simpa using sliceInter z.2 w.2⟩⟩
theorem upperPins {D : Type} [DecidableEq D] {n r : Nat} (R : Finset D → Prop) (p : Fin n → D)
    (both : ∀ Z W,R Z → R W → R (Z∪W) ∧ R (Z∩W)) (full : ∀ A,∃ Z,slice R p A Z)
    (mid : ∀ A : Mask n,A.card=r → ∀ Z W,slice R p A Z → slice R p A W → Z=W)
    {A : Mask n} (sz : A.card=r+1) {x} (var : varies (slice R p A) x) :
    ∀ i∈A,rowImplies R x (p i) := by
  classical
  intro i hi Z hz hx
  by_contra miss
  obtain ⟨⟨P,hp,pon⟩,Q,hq,qoff⟩ := var
  obtain ⟨B,hb⟩ := full (A.erase i)
  let W := Z∪B
  have hw : R W := (both _ _ hz hb.1).1
  have wi : p i∉W := by simp [W,miss,(hb.2 i)]
  have inc {j} (hj : j∈A.erase i) : p j∈W := Finset.mem_union_right _ ((hb.2 j).mpr hj)
  have pin (T) (t : slice R p A T) : slice R p (A.erase i) (T∩W) := by
    refine ⟨(both _ _ t.1 hw).2,fun j => ?_⟩
    rw [Finset.mem_inter,Finset.mem_erase,t.2 j]
    exact ⟨fun h => ⟨fun e => wi (e ▸ h.2),h.1⟩,fun h => ⟨h.2,inc (Finset.mem_erase.mpr h)⟩⟩
  have eq := mid (A.erase i) (by rw [Finset.card_erase_of_mem hi,sz]; omega) _ _ (pin P hp) (pin Q hq)
  have on : x∈P∩W := Finset.mem_inter.mpr ⟨pon,Finset.mem_union_left _ hx⟩
  exact qoff (Finset.mem_inter.mp (eq ▸ on)).1
theorem lowerPins {D : Type} [DecidableEq D] {n r : Nat} (R : Finset D → Prop) (p : Fin n → D)
    (both : ∀ Z W,R Z → R W → R (Z∪W) ∧ R (Z∩W)) (full : ∀ A,∃ Z,slice R p A Z)
    (mid : ∀ A : Mask n,A.card=r → ∀ Z W,slice R p A Z → slice R p A W → Z=W)
    {A : Mask n} (sz : A.card+1=r) {x} (var : varies (slice R p A) x) :
    ∀ i : Fin n,i∉A → rowImplies R (p i) x := by
  classical
  intro i hi Z hz pi
  by_contra miss
  obtain ⟨⟨P,hp,pon⟩,Q,hq,qoff⟩ := var
  obtain ⟨B,hb⟩ := full (insert i A)
  let W := Z∩B
  have hw : R W := (both _ _ hz hb.1).2
  have wi : p i∈W := Finset.mem_inter.mpr ⟨pi,(hb.2 i).mpr (Finset.mem_insert_self _ _)⟩
  have sub {j} (hj : p j∈W) : j∈insert i A := (hb.2 j).mp (Finset.mem_inter.mp hj).2
  have pin (T) (t : slice R p A T) : slice R p (insert i A) (T∪W) := by
    refine ⟨(both _ _ t.1 hw).1,fun j => ?_⟩
    rw [Finset.mem_union,t.2 j]
    exact ⟨fun h => h.elim (Finset.mem_insert_of_mem) sub,fun h => (Finset.mem_insert.mp h).elim (fun e => Or.inr (e ▸ wi)) Or.inl⟩
  have eq := mid (insert i A) (by rw [Finset.card_insert_of_notMem hi,sz]) _ _ (pin P hp) (pin Q hq)
  have on : x∈P∪W := Finset.mem_union_left _ pon
  exact (Finset.mem_union.mp (eq ▸ on)).elim qoff (fun h => miss (Finset.mem_inter.mp h).1)
end PEqualNP.Outside.L_lib_2654

namespace PEqualNP.Outside.L_lib_2654
theorem variableDisjoint {D : Type} [DecidableEq D] [Fintype D] {n r : Nat} (R : Finset D → Prop) (p : Fin n → D)
    (both : ∀ Z W,R Z → R W → R (Z∪W) ∧ R (Z∩W)) (full : ∀ A,∃ Z,slice R p A Z)
    (mid : ∀ A : Mask n,A.card=r → ∀ Z W,slice R p A Z → slice R p A W → Z=W)
    {A B : Mask n} (a : A.card=r+1 ∨ A.card+1=r) (b : B.card=r+1 ∨ B.card+1=r) (ab : A≠B) :
    Disjoint (variableSet (slice R p A)) (variableSet (slice R p B)) := by
  classical
  apply Finset.disjoint_left.mpr
  intro x xA xB
  have av := (memVariable _ _).mp xA
  have bv := (memVariable _ _).mp xB
  rcases a with ua|la
  · obtain ⟨Z,hz,hx⟩ := bv.1
    have sub : A⊆B := fun i hi => (hz.2 i).mp (upperPins R p both full mid ua av i hi Z hz.1 hx)
    have c := Finset.card_le_card sub
    exact ab (Finset.eq_of_subset_of_card_le sub (by omega))
  · obtain ⟨Z,hz,off⟩ := bv.2
    have sub : B⊆A := by
      intro i hi
      by_contra no
      exact off (lowerPins R p both full mid la av i no Z hz.1 ((hz.2 i).mpr hi))
    have c := Finset.card_le_card sub
    exact ab (Finset.eq_of_subset_of_card_le sub (by omega)).symm
theorem shoreBudget {D : Type} [Fintype D] [DecidableEq D] {n r : Nat} (R : Finset D → Prop) (p : Fin n → D)
    (both : ∀ Z W,R Z → R W → R (Z∪W) ∧ R (Z∩W)) (full : ∀ A,∃ Z,slice R p A Z)
    (mid : ∀ A : Mask n,A.card=r → ∀ Z W,slice R p A Z → slice R p A W → Z=W)
    (B : Finset (Mask n)) (boundary : ∀ A∈B,A.card=r+1 ∨ A.card+1=r)
    (side : Finset D) (rich : ∀ x,varies R x → ∃ y,y∈side ∧ twins R x y) :
    n+B.sum (fun A => posetCost (Nat.card {Z // slice R p A Z})) ≤ side.card := by
  classical
  let s A := side∩variableSet (slice R p A)
  have bound A : posetCost (Nat.card {Z // slice R p A Z}) ≤ (s A).card := by
    apply costByShore _ (full A) (sliceBoth both A) side
    intro x v
    obtain ⟨⟨Z,hz,hx⟩,W,hw,off⟩ := v
    obtain ⟨y,hy,t⟩ := rich x ⟨⟨Z,hz.1,hx⟩,W,hw.1,off⟩
    exact ⟨y,hy,fun T ht => t T ht.1⟩
  have pd : (B : Set (Mask n)).PairwiseDisjoint s := by
    intro A a C c ne
    exact (variableDisjoint R p both full mid (boundary A a) (boundary C c) ne).mono Finset.inter_subset_right Finset.inter_subset_right
  choose t ht using fun i => rich (p i) (portVaries R p full i)
  have inj : Function.Injective t := by
    intro i j e
    apply portSeparate R p full
    intro Z hz hit
    exact ((ht j).2 Z hz).mpr (e ▸ ((ht i).2 Z hz).mp hit)
  let P := Finset.univ.image t
  have ports : P.card=n := by simp [P,Finset.card_image_of_injective _ inj]
  have dis : Disjoint P (B.biUnion s) := by
    apply Finset.disjoint_left.mpr
    intro x hx h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨A,_,hs⟩ := Finset.mem_biUnion.mp h
    obtain ⟨⟨Z,hz,on⟩,W,hw,off⟩ := (memVariable _ _).mp (Finset.mem_inter.mp hs).2
    have bit := (hz.2 i).mp (((ht i).2 Z hz.1).mpr on)
    exact off (((ht i).2 W hw.1).mp ((hw.2 i).mpr bit))
  have sub : P ∪ B.biUnion s ⊆ side := by
    apply Finset.union_subset
    · intro x hx
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      exact (ht i).1
    · intro x hx
      obtain ⟨A,_,h⟩ := Finset.mem_biUnion.mp hx
      exact (Finset.mem_inter.mp h).1
  have bound' := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint dis,ports,Finset.card_biUnion pd] at bound'
  exact (Nat.add_le_add_left (Finset.sum_le_sum (fun A _ => bound A)) n).trans bound'
end PEqualNP.Outside.L_lib_2654

namespace PEqualNP.Outside.L_lib_2654
theorem packUpper {D : Type} [Fintype D] [DecidableEq D] {n r : Nat} (R : Finset D → Prop) (p : Fin n → D)
    (both : ∀ Z W,R Z → R W → R (Z∪W) ∧ R (Z∩W)) (full : ∀ A,∃ Z,slice R p A Z)
    (mid : ∀ A : Mask n,A.card=r → ∀ Z W,slice R p A Z → slice R p A W → Z=W) (hr : 0<r)
    {I : Type} [Fintype I] (face : I → Mask n) (inj : Function.Injective face) (sz : ∀ i,(face i).card=r+1)
    (X : Mask n) (inside : ∀ i,face i⊆X) :
    (∏ i,Nat.card {Z // slice R p (face i) Z}) ≤ Nat.card {Z // slice R p X Z} := by
  classical
  have support {i : I} {x : D} (v : varies (slice R p (face i)) x) {Y Z}
      (z : slice R p Y Z) (hit : x∈Z) : face i⊆Y := fun j hj =>
    (z.2 j).mp (upperPins R p both full mid (sz i) v j hj Z z.1 hit)
  have small (Y : Mask n) (h : Y.card≤1) : ∃ Z,slice R p Y Z ∧ ∀ i x,varies (slice R p (face i)) x → x∉Z := by
    obtain ⟨Z,hz⟩ := full Y
    refine ⟨Z,hz,fun i x v hit => ?_⟩
    have b := Finset.card_le_card (support v hz hit)
    have := sz i
    omega
  have base (Y : Mask n) : ∃ Z,slice R p Y Z ∧ ∀ i x,varies (slice R p (face i)) x → x∉Z := by
    induction Y using Finset.induction_on with
    | empty => exact small _ (by simp)
    | @insert a Y ha ih =>
      obtain ⟨Z,hz,off⟩ := ih
      obtain ⟨W,hw,no⟩ := small {a} (by simp)
      exact ⟨W∪Z,⟨(both _ _ hw.1 hz.1).1,by simpa using sliceUnion hw.2 hz.2⟩,
        fun i x v h => (Finset.mem_union.mp h).elim (no i x v) (off i x v)⟩
  obtain ⟨B,hb,bOff⟩ := base X
  let choices := (i : I) → {Z // slice R p (face i) Z}
  let join (c : choices) (s : Finset I) := B∪s.biUnion (fun i => (c i).val)
  have valid (c : choices) (s : Finset I) : slice R p X (join c s) := by
    induction s using Finset.induction_on with
    | empty => simpa [join] using hb
    | @insert i s hi ih =>
      have eq : join c (insert i s)=(c i).val∪join c s := by
        simp [join,Finset.union_assoc,Finset.union_left_comm]
      rw [eq]
      refine ⟨(both _ _ (c i).property.1 ih.1).1,?_⟩
      have eqm := Finset.union_eq_right.mpr (inside i)
      simpa only [eqm] using sliceUnion (c i).property.2 ih.2
  let f (c : choices) : {Z // slice R p X Z} := ⟨join c Finset.univ,valid _ _⟩
  have recover (c : choices) (i : I) (x) (v : varies (slice R p (face i)) x) :
      x∈(f c).val ↔ x∈(c i).val := by
    change x∈B∪Finset.univ.biUnion _ ↔ _
    constructor
    · intro hit
      rcases Finset.mem_union.mp hit with hb|hs
      · exact (bOff i x v hb).elim
      · obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hs
        have sub := support v (c j).property hj
        have eq := inj (Finset.eq_of_subset_of_card_le sub (by rw [sz i,sz j]))
        exact eq ▸ hj
    · intro h
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,h⟩)
  have injf : Function.Injective f := by
    intro c d eq
    funext i
    apply Subtype.ext
    ext x
    have one (l h : choices) (e : f l=f h) (hit : x∈(l i).val) : x∈(h i).val := by
      by_contra miss
      have v : varies (slice R p (face i)) x := ⟨⟨_,(l i).property,hit⟩,_,(h i).property,miss⟩
      exact miss ((recover h i x v).mp (e ▸ (recover l i x v).mpr hit))
    exact ⟨one _ _ eq,one _ _ eq.symm⟩
  rw [← Nat.card_pi]
  exact Nat.card_le_card_of_injective f injf
end PEqualNP.Outside.L_lib_2654

namespace PEqualNP.Outside.L_lib_2654
theorem reverseSlice {D : Type} [Fintype D] [DecidableEq D] {n : Nat} (R : Finset D → Prop)
    (p : Fin n → D) (Y : Mask n) (Z : Finset D) :
    slice (fun W => R Wᶜ) p Y Z ↔ slice R p Yᶜ Zᶜ := by
  unfold slice agrees
  apply and_congr_right
  intro _
  simp only [Finset.mem_compl]
  constructor
  · intro h i; exact not_congr (h i)
  · intro h i; simpa using not_congr (h i)
theorem reverseCount {D : Type} [Fintype D] [DecidableEq D] {n : Nat} (R : Finset D → Prop)
    (p : Fin n → D) (Y : Mask n) :
    Nat.card {Z // slice (fun W => R Wᶜ) p Y Z}=Nat.card {Z // slice R p Yᶜ Z} := by
  apply Nat.card_congr
  exact ⟨fun z => ⟨z.valᶜ,(reverseSlice _ _ _ _).mp z.property⟩,
    fun z => ⟨z.valᶜ,(reverseSlice _ _ _ _).mpr (by simpa using z.property)⟩,
    fun z => Subtype.ext (compl_compl _),fun z => Subtype.ext (compl_compl _)⟩
theorem massBound {D : Type} [Fintype D] [DecidableEq D] {n r : Nat} (R : Finset D → Prop) (p : Fin n → D)
    (both : ∀ Z W,R Z → R W → R (Z∪W) ∧ R (Z∩W)) (full : ∀ A,∃ Z,slice R p A Z)
    (mid : ∀ A : Mask n,A.card=r → ∀ Z W,slice R p A Z → slice R p A W → Z=W)
    (hr : 0<r) (rn : r<n) (U L : Finset (Mask n)) (hi : ∀ A∈U,A.card=r+1)
    (lo : ∀ A∈L,A.card+1=r) (X : Mask n) :
    mass U L (fun A => Nat.card {Z // slice R p A Z}) X ≤ Nat.card {Z // slice R p X Z} := by
  classical
  let count A := Nat.card {Z // slice R p A Z}
  by_cases large : r≤X.card
  · let K := U.filter (fun A => A⊆X)
    have empty : L.filter (fun A => X⊆A)=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro A h
      obtain ⟨a,s⟩ := Finset.mem_filter.mp h
      have := lo A a
      have := Finset.card_le_card s
      omega
    have h := packUpper R p both full mid hr (fun i : ↥K => i.val) Subtype.val_injective
      (fun i => hi _ (Finset.mem_filter.mp i.property).1) X (fun i => (Finset.mem_filter.mp i.property).2)
    change (∏ i : ↥K,count i.val) ≤ count X at h
    unfold mass
    rw [empty,Finset.prod_empty,mul_one]
    exact (Finset.prod_attach K count) ▸ h
  · let K := L.filter (fun A => X⊆A)
    let Q (Z : Finset D) := R Zᶜ
    have qBoth (Z W) (z : Q Z) (w : Q W) : Q (Z∪W) ∧ Q (Z∩W) := by
      simpa [Q,Finset.compl_union,Finset.compl_inter] using And.intro (both _ _ z w).2 (both _ _ z w).1
    have qFull (A) : ∃ Z,slice Q p A Z := by
      obtain ⟨Z,hz⟩ := full Aᶜ
      exact ⟨Zᶜ,(reverseSlice _ _ _ _).mpr (by simpa using hz)⟩
    have qMid (A : Mask n) (sz : A.card=n-r) (Z W) (z : slice Q p A Z) (w : slice Q p A W) : Z=W := by
      have size : Aᶜ.card=r := by rw [Finset.card_compl,Fintype.card_fin,sz]; omega
      exact compl_injective (mid Aᶜ size _ _ ((reverseSlice _ _ _ _).mp z) ((reverseSlice _ _ _ _).mp w))
    have h := packUpper Q p qBoth qFull qMid (by omega) (fun i : ↥K => i.valᶜ)
      (fun _ _ e => Subtype.ext (compl_injective e))
      (fun i => by have hv := lo _ (Finset.mem_filter.mp i.property).1; rw [Finset.card_compl,Fintype.card_fin]; omega)
      Xᶜ (fun i => Finset.compl_subset_compl.mpr (Finset.mem_filter.mp i.property).2)
    have eq (A : Mask n) : Nat.card {Z // slice Q p Aᶜ Z}=count A := by
      simpa [Q,count] using reverseCount R p Aᶜ
    simp only [eq] at h
    have empty : U.filter (fun A => A⊆X)=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro A h
      obtain ⟨a,s⟩ := Finset.mem_filter.mp h
      have := hi A a
      have := Finset.card_le_card s
      omega
    unfold mass
    rw [empty,Finset.prod_empty,one_mul]
    exact (Finset.prod_attach K count) ▸ h
end PEqualNP.Outside.L_lib_2654

namespace PEqualNP.Outside.L_lib_2654
theorem actualFaces {D : Type} [Fintype D] [DecidableEq D] {n : Nat} (G : SimpleGraph D) (p : Fin n → D) (L : Finset D)
    (w : D → Nat) (pos : ∀ x,0<w x) (side : ∀ u v,G.Adj u v → (u∈L ↔ v∉L)) (S : Finset (Mask n))
    (real : realizes G w p S) :
    ∃ U H, ∀ X, X∈S ↔ optional U H (flipMask X (flipPorts p L)) := by
  classical
  let R := fun Z => best G w (orient L Z)
  let F := flipPorts p L
  have both (Z W) (a : R Z) (b : R W) : R (Z∪W) ∧ R (Z∩W) := rowsLattice G L w side a b
  have transfer (X T) : fiber G w p X T ↔ R (orient L T) ∧ agrees p (flipMask X F) (orient L T) := by
    unfold fiber R
    rw [orientInv,← projectedEq]
    have h := inputMask p L (orient L T)
    rw [orientInv] at h
    rw [h]
    constructor
    · rintro ⟨b,e⟩
      rw [← e,flipCancel]
      exact ⟨b,rfl⟩
    · rintro ⟨b,e⟩
      exact ⟨b,by rw [e,flipCancel]⟩
  have full (Y : Mask n) : ∃ Z,R Z ∧ agrees p Y Z := by
    obtain ⟨T,fib⟩ := (real (flipMask Y F)).1
    have rt := (transfer _ _).mp fib
    rw [flipCancel] at rt
    exact ⟨_,rt⟩
  refine ⟨upperFaces R p,lowerFaces R p,fun X => ?_⟩
  rw [← rowFaces R both p full,(real X).2]
  constructor
  · rintro ⟨T,ft,W,fw,ne⟩
    refine ⟨_,(transfer _ _).mp ft,_,(transfer _ _).mp fw,fun h => ne ?_⟩
    simpa only [orientInv] using congrArg (orient L) h
  · rintro ⟨Z,rz,W,rw,ne⟩
    have flip (T : Finset D) (rt : R T ∧ agrees p (flipMask X F) T) : fiber G w p X (orient L T) :=
      (transfer _ _).mpr (by simpa only [orientInv] using rt)
    refine ⟨_,flip _ rz,_,flip _ rw,fun h => ne ?_⟩
    simpa only [orientInv] using congrArg (orient L) h
theorem alignPorts {D : Type} [Fintype D] [DecidableEq D] {n r : Nat} (G : SimpleGraph D) (p : Fin n → D)
    (L : Finset D) (w : D → Nat) (pos : ∀ x,0<w x) (side : ∀ u v,G.Adj u v → (u∈L ↔ v∉L))
    (hr : 0<r) (rn : r<n) (hit : ∀ X,0<Nat.card {T // fiber G w p X T})
    (mid : ∀ X : Mask n,X.card=r → Nat.card {T // fiber G w p X T}=1)
    (low : ∀ X : Mask n,X.card+1=r → 1<Nat.card {T // fiber G w p X T}) :
    ∃ shore : Finset D,(∀ u v,G.Adj u v → (u∈shore ↔ v∉shore)) ∧ ∀ i,p i∈shore := by
  classical
  let S := Finset.univ.filter (fun X : Mask n => 1<Nat.card {T // fiber G w p X T})
  have mem (X : Mask n) : X∈S ↔ 1<Nat.card {T // fiber G w p X T} := by simp [S]
  have real : realizes G w p S := by
    intro X
    obtain ⟨⟨T,ht⟩⟩ := (Nat.card_pos_iff.mp (hit X)).1
    refine ⟨⟨T,ht⟩,?_⟩
    rw [mem,Nat.card_eq_fintype_card,Fintype.one_lt_card_iff]
    constructor
    · rintro ⟨⟨a,ha⟩,⟨b,hb⟩,ne⟩
      exact ⟨a,ha,b,hb,fun eq => ne (Subtype.ext eq)⟩
    · rintro ⟨a,ha,b,hb,ne⟩
      exact ⟨⟨a,ha⟩,⟨b,hb⟩,fun eq => ne (congrArg Subtype.val eq)⟩
  obtain ⟨U,H,rep⟩ := actualFaces G p L w pos side S real
  have uniform := uniformFlip hr rn (flipPorts p L) U H
    (fun X sz opt => by have h := (mem X).mp ((rep X).mpr opt); rw [mid _ sz] at h; omega)
    (fun X sz => (rep X).mp ((mem X).mpr (low _ sz)))
  rcases uniform with emp|all
  · refine ⟨L,side,fun i => ?_⟩
    by_contra miss
    have hi : i∈flipPorts p L := by simp [flipPorts,miss]
    simp [emp] at hi
  · refine ⟨Lᶜ,fun u v h => ?_,fun i => ?_⟩
    · simpa using (not_congr (side u v h))
    · have h : i∈flipPorts p L := by rw [all]; exact Finset.mem_univ _
      exact Finset.mem_compl.mpr (Finset.mem_filter.mp h).2
theorem alignedCount {D : Type} [Fintype D] [DecidableEq D] {n : Nat} (G : SimpleGraph D) (p : Fin n → D)
    (L : Finset D) (w : D → Nat) (ports : ∀ i,p i∈L) (X : Mask n) :
    Nat.card {T // fiber G w p X T}=Nat.card {Z // slice (fun Z => best G w (orient L Z)) p X Z} := by
  classical
  have ag (Z : Finset D) : maskOf p (orient L Z)=X ↔ agrees p X Z := by
    rw [Finset.ext_iff]
    simp [maskOf,memOrient,ports,agrees]
  have conv (Z) : fiber G w p X (orient L Z) ↔ slice (fun Z => best G w (orient L Z)) p X Z := by
    unfold fiber slice
    rw [ag]
  apply Nat.card_congr
  exact ⟨fun t => ⟨orient L t.val,(conv _).mp (by simpa only [orientInv] using t.property)⟩,
    fun z => ⟨orient L z.val,(conv _).mpr z.property⟩,
    fun t => Subtype.ext (orientInv _ _),fun z => Subtype.ext (orientInv _ _)⟩
end PEqualNP.Outside.L_lib_2654

namespace PEqualNP.Outside.L_lib_2654
theorem physicalLower {D : Type} [Fintype D] [DecidableEq D] {n r : Nat} (G : SimpleGraph D) (p : Fin n → D)
    (L : Finset D) (w : D → Nat) (pos : ∀ x,0<w x) (side : ∀ u v,G.Adj u v → (u∈L ↔ v∉L))
    (hr : 0<r) (rn : r<n) (U H : Finset (Mask n)) (m cap : Mask n → Nat)
    (upper : ∀ A,A∈U ↔ A.card=r+1) (lower : ∀ A,A∈H ↔ A.card+1=r)
    (many : ∀ A∈U∪H,2 ≤ m A)
    (spec : ∀ X, let c := Nat.card {T // fiber G w p X T}
      0<c ∧ c≤cap X ∧ (X.card=r → c=1) ∧ (X∈U∪H → c=m X)) :
    2*(n+(U∪H).sum (fun A => posetCost (m A))) ≤ Fintype.card D ∧ ∀ X,mass U H m X≤cap X := by
  classical
  obtain ⟨S,bip,ports⟩ := alignPorts G p L w pos side hr rn (fun X => (spec X).1)
    (fun X => (spec X).2.2.1) (fun X size => by
      have hx := Finset.mem_union_right U ((lower _).mpr size)
      rw [(spec X).2.2.2 hx]
      exact many X hx)
  let R := fun Z => best G w (orient S Z)
  let c (X : Mask n) := Nat.card {T // slice R p X T}
  have h (X : Mask n) : 0<c X ∧ c X≤cap X ∧ (X.card=r → c X=1) ∧ (X∈U∪H → c X=m X) := by
    simpa only [alignedCount G p S w ports X] using spec X
  have full (X) : ∃ Z,slice R p X Z := by
    obtain ⟨⟨Z,hz⟩⟩ := (Nat.card_pos_iff.mp (h X).1).1
    exact ⟨Z,hz⟩
  have both (Z W) (z : R Z) (w' : R W) : R (Z∪W) ∧ R (Z∩W) := rowsLattice G S w bip z w'
  have mid (X : Mask n) (sz : X.card=r) (Z W) (hz : slice R p X Z) (hw : slice R p X W) : Z=W := by
    have one : Subsingleton {T // slice R p X T} := (Nat.card_eq_one_iff_unique.mp ((h X).2.2.1 sz)).1
    exact congrArg Subtype.val (one.elim (⟨Z,hz⟩ : {T // slice R p X T}) ⟨W,hw⟩)
  have bd (A) (ha : A∈U∪H) : A.card=r+1 ∨ A.card+1=r :=
    (Finset.mem_union.mp ha).imp ((upper _).mp) ((lower _).mp)
  have rich (x) (v : varies R x) := shoresPerClass G S w pos bip x v.1 v.2
  have left := shoreBudget R p both full mid _ bd S (fun x v => (rich x v).1)
  have right := shoreBudget R p both full mid _ bd Sᶜ (fun x v => by
    obtain ⟨b,hb,t⟩ := (rich x v).2
    exact ⟨b,Finset.mem_compl.mpr hb,t⟩)
  have eq : (U∪H).sum (fun A => posetCost (c A))=(U∪H).sum (fun A => posetCost (m A)) :=
    Finset.sum_congr rfl (fun A ha => congrArg posetCost ((h A).2.2.2 ha))
  constructor
  · change n+(U∪H).sum (fun A => posetCost (c A)) ≤ S.card at left
    change n+(U∪H).sum (fun A => posetCost (c A)) ≤ Sᶜ.card at right
    rw [eq] at left right
    have tot := Finset.card_compl_add_card S
    omega
  · intro X
    have bound := massBound R p both full mid hr rn U H (fun A => (upper A).mp) (fun A => (lower A).mp) X
    have same : mass U H m X=mass U H c X := by
      unfold mass
      congr 1
      · exact Finset.prod_congr rfl (fun A ha => ((h A).2.2.2 (Finset.mem_union_left _ (Finset.mem_filter.mp ha).1)).symm)
      · exact Finset.prod_congr rfl (fun A ha => ((h A).2.2.2 (Finset.mem_union_right _ (Finset.mem_filter.mp ha).1)).symm)
    exact same ▸ bound.trans (h X).2.1
end PEqualNP.Outside.L_lib_2654

open PEqualNP.Outside.L_lib_2654 in
theorem PEqualNP.Outside.L_lib_2654 : (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  let order := fun (d : Nat) (R : Fin d → Fin d → Prop) =>
    (∀ i, R i i) ∧ (∀ i j k, R i j → R j k → R i k) ∧
    (∀ i j, R i j → R j i → i = j)
  let ideals := fun (d : Nat) (R : Fin d → Fin d → Prop) =>
    (Finset.univ : Finset (Finset (Fin d))).filter
      (fun T => ∀ i j, R i j → j ∈ T → i ∈ T)
  let cost := fun (m : Nat) => sInf {d : Nat | ∃ R : Fin d → Fin d → Prop,
    order d R ∧ (ideals d R).card = m}
  ∀ (n r k : Nat) (a : Fin n → Nat), 0 < r → r < n → (∀ i, 0 < a i) →
    let Mask := Finset (Fin n)
    let all := (Finset.univ : Finset Mask)
    let upper := all.filter (fun A => A.card = r + 1)
    let lower := all.filter (fun A => A.card + 1 = r)
    ∀ (m cap : Mask → Nat), (∀ A ∈ upper ∪ lower, 2 ≤ m A) →
      ((∃ (d : Nat) (G : SimpleGraph (Fin d)) (left : Finset (Fin d))
          (port : Fin n → Fin d) (w : Fin d → Nat),
        d ≤ k ∧ Function.Injective port ∧ (∀ v, 0 < w v) ∧
        (∀ i, w (port i) = a i) ∧
        (∀ u v, G.Adj u v → (u ∈ left ↔ v ∉ left)) ∧
        ∀ X : Mask,
          let cover := fun (T : Finset (Fin d)) =>
            ∀ u v, G.Adj u v → u ∈ T ∨ v ∈ T
          let N := ((Finset.univ : Finset (Finset (Fin d))).filter (fun T =>
            cover T ∧ (Finset.univ.filter (fun i => port i ∉ T)) = X ∧
            ∀ V, cover V → T.sum w ≤ V.sum w)).card
          0 < N ∧ N ≤ cap X ∧ (X.card = r → N = 1) ∧
            (X ∈ upper ∪ lower → N = m X)) ↔
        2 * (n + (upper ∪ lower).sum (fun A => cost (m A))) ≤ k ∧
        ∀ X : Mask, (upper.filter (fun A => A ⊆ X)).prod m *
          (lower.filter (fun B => X ⊆ B)).prod m ≤ cap X)) := by
  classical
  intro order ideals cost n r k a hr rn ha M all U L m cap hm
  let B := U∪L
  have bcanon : (letI : ∀ q : Prop,Decidable q := Classical.propDecidable; U∪L)=B := by
    ext A
    simp [B]
  have hcost (x) : cost x=posetCost x := by rfl
  have hi (A) (h : A∈U) : A.card=r+1 := by
    letI : ∀ q : Prop, Decidable q := Classical.propDecidable
    exact (Finset.mem_filter.mp h).2
  have lo (A) (h : A∈L) : A.card+1=r := by
    letI : ∀ q : Prop, Decidable q := Classical.propDecidable
    exact (Finset.mem_filter.mp h).2
  rw [bcanon] at hm
  have dis : Disjoint U L := Finset.disjoint_left.mpr (by intro A u l; have := hi A u; have := lo A l; omega)
  have pos : ∀ A∈U∪L,0 < m A := by intro A h; have := hm A h; omega
  constructor
  · rintro ⟨d,G,side,p,w,dk,_,wp,_,bip,spec⟩
    have upper (A) : A∈U ↔ A.card=r+1 := by
      letI : ∀ q : Prop,Decidable q := Classical.propDecidable
      exact ⟨hi A,fun sz => Finset.mem_filter.mpr ⟨Finset.mem_univ _,sz⟩⟩
    have lower (A) : A∈L ↔ A.card+1=r := by
      letI : ∀ q : Prop,Decidable q := Classical.propDecidable
      exact ⟨lo A,fun sz => Finset.mem_filter.mpr ⟨Finset.mem_univ _,sz⟩⟩
    have core (X) : let c := Nat.card {T // fiber G w p X T}
        0<c ∧ c≤cap X ∧ (X.card=r → c=1) ∧ (X∈U∪L → c=m X) := by
      have q := spec X
      letI : ∀ q : Prop,Decidable q := Classical.propDecidable
      let raw := (Finset.univ.filter (fun T : Finset (Fin d) => cover G T ∧ publicMask p T=X ∧ ∀ V,cover G V → T.sum w≤V.sum w)).card
      change 0<raw ∧ raw≤cap X ∧ (X.card=r → raw=1) ∧ (X∈U∪L → raw=m X) at q
      have rc : raw=Nat.card {T // @fiber (Fin d) (instDecidableEqFin d) n G w p X T} :=
        @rawFiberCount (Fin d) _ (instDecidableEqFin d) n G w p X
      rw [rc,bcanon] at q
      exact q
    obtain ⟨bud,bounds⟩ := physicalLower G p side w wp bip hr rn U L m cap upper lower hm core
    constructor
    · rw [bcanon]
      exact bud.trans (by simpa using dk)
    · intro X
      letI : ∀ q : Prop,Decidable q := Classical.propDecidable
      have ml : mass U L m X=(U.filter (fun A => A⊆X)).prod m*(L.filter (fun A => X⊆A)).prod m := by
        unfold mass
        congr 2 <;> congr 1
      exact ml ▸ bounds X
  · rintro ⟨bud,limit⟩
    obtain ⟨d,G,side,p,w,eq,inj,wp,price,bip,count⟩ := constructBoundary a ha U L dis m pos
    refine ⟨d,G,side,p,w,?_,inj,wp,price,bip,?_⟩
    · rw [bcanon] at bud
      rw [eq]
      exact bud
    · intro X
      letI : ∀ q : Prop, Decidable q := Classical.propDecidable
      let raw := (Finset.univ.filter (fun T : Finset (Fin d) => cover G T ∧ publicMask p T=X ∧ ∀ V,cover G V → T.sum w≤V.sum w)).card
      change 0<raw ∧ raw≤cap X ∧ (X.card=r → raw=1) ∧ (X∈U∪L → raw=m X)
      have cnt : raw=mass U L m X := (@rawFiberCount (Fin d) _ (instDecidableEqFin d) n G w p X).trans (count X)
      rw [cnt,bcanon]
      have ml : mass U L m X=(U.filter (fun A => A⊆X)).prod m*(L.filter (fun A => X⊆A)).prod m := by
        unfold mass
        congr 2 <;> congr 1
      exact ⟨massPositive U L m pos X,ml ▸ limit X,massRanks U L m hi lo X⟩

import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2628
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
end PEqualNP.Outside.L_lib_2628

namespace PEqualNP.Outside.L_lib_2628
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
end PEqualNP.Outside.L_lib_2628

namespace PEqualNP.Outside.L_lib_2628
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
end PEqualNP.Outside.L_lib_2628

namespace PEqualNP.Outside.L_lib_2628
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
end PEqualNP.Outside.L_lib_2628

namespace PEqualNP.Outside.L_lib_2628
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
end PEqualNP.Outside.L_lib_2628

namespace PEqualNP.Outside.L_lib_2628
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
end PEqualNP.Outside.L_lib_2628

namespace PEqualNP.Outside.L_lib_2628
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
end PEqualNP.Outside.L_lib_2628

namespace PEqualNP.Outside.L_lib_2628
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
end PEqualNP.Outside.L_lib_2628

namespace PEqualNP.Outside.L_lib_2628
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
end PEqualNP.Outside.L_lib_2628

namespace PEqualNP.Outside.L_lib_2628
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
end PEqualNP.Outside.L_lib_2628

namespace PEqualNP.Outside.L_lib_2628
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
end PEqualNP.Outside.L_lib_2628

namespace PEqualNP.Outside.L_lib_2628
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
end PEqualNP.Outside.L_lib_2628

namespace PEqualNP.Outside.L_lib_2628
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
end PEqualNP.Outside.L_lib_2628

namespace PEqualNP.Outside.L_lib_2628
theorem physicalCriterion : (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  ∀ (n k : Nat) (a : Fin n → Nat), (∀ i, 0 < a i) →
    let Mask := Finset (Fin n)
    ∀ S : Finset Mask,
      (∃ (d : Nat) (G : SimpleGraph (Fin d)) (left : Finset (Fin d))
          (port : Fin n → Fin d) (w : Fin d → Nat),
        d ≤ k ∧ Function.Injective port ∧ (∀ v, 0 < w v) ∧
        (∀ i, w (port i) = a i) ∧
        (∀ u v, G.Adj u v → (u ∈ left ↔ v ∉ left)) ∧
        ∀ X : Mask,
          let cover := fun (T : Finset (Fin d)) =>
            ∀ u v, G.Adj u v → u ∈ T ∨ v ∈ T
          let count := ((Finset.univ : Finset (Finset (Fin d))).filter (fun T =>
            cover T ∧ (Finset.univ.filter (fun i => port i ∉ T)) = X ∧
            ∀ V, cover V → T.sum w ≤ V.sum w)).card
          0 < count ∧ (X ∈ S ↔ 1 < count)) ↔
      ∃ (flip : Mask) (upper lower : Finset Mask),
        2 * (n + upper.card + lower.card) ≤ k ∧
        ∀ X : Mask,
          let Y := (X \ flip) ∪ (flip \ X)
          X ∈ S ↔ (∃ A ∈ upper, A ⊆ Y) ∨ (∃ B ∈ lower, Disjoint B Y)) := by
  classical
  intro n k a pos Mask S
  constructor
  · rintro ⟨d,G,L,p,w,dk,_,wp,_,side,h⟩
    have real : realizes G w p S := by
      intro X
      exact (fiberCounts G w p S X).mp (h X)
    obtain ⟨F,U,H,bd,faces⟩ := necessity G p L w wp side S real
    refine ⟨F,U,H,(by simpa using bd.trans (show Fintype.card (Fin d) ≤ k by simpa using dk)),?_⟩
    intro X
    letI : ∀ q : Prop, Decidable q := Classical.propDecidable
    let alt := (X \ F) ∪ (F \ X)
    have eq : alt=flipMask X F := by
      have proc : (fun a b : Fin n => this (a=b)) = instDecidableEqFin n := Subsingleton.elim _ _
      unfold alt flipMask
      rw [proc]
    change X∈S ↔ (∃ A∈U, A ⊆ alt) ∨ ∃ B∈H, Disjoint B alt
    rw [eq]
    exact faces X
  · rintro ⟨F,U,L,budget,spec⟩
    let V := Nodes U L
    let H := V ⊕ V
    let d := Fintype.card H
    let e := Fintype.equivFin H
    let G := doubleGraph (@impliesEdge n U L)
    let port := physicalPort U L F
    let w := pairPrice (nodePrice U L a)
    let shore : Finset H := Finset.univ.filter (fun v => v.isLeft)
    have real := physicalReal U L F a pos S (by
      intro X
      letI : ∀ q : Prop, Decidable q := Classical.propDecidable
      let alt := (X \ F) ∪ (F \ X)
      have eq : alt=flipMask X F := by ext i; simp [alt,flipMask]
      have h := spec X
      change X∈S ↔ (∃ A∈U, A ⊆ alt) ∨ ∃ B∈L, Disjoint B alt at h
      rw [eq] at h
      exact h)
    refine ⟨d,G.comap e.symm,shore.map e.toEmbedding,fun i => e (port i),fun j => w (e.symm j),?_,e.injective.comp (physicalInj U L F),?_,?_,?_,?_⟩
    · simpa [d,H,V,Nodes,Fintype.card_sum,Nat.mul_add,Nat.two_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using budget
    · intro j
      obtain ⟨v,rfl⟩ := e.surjective j
      simp only [Equiv.symm_apply_apply]
      rcases v with (i|z)|(i|z) <;> first | exact pos i | exact Nat.zero_lt_one
    · intro i
      simp only [Equiv.symm_apply_apply]
      by_cases h : i∈F <;> simp [port,physicalPort,h,w,pairPrice,nodePrice]
    · intro i j adj
      obtain ⟨x,rfl⟩ := e.surjective i
      obtain ⟨y,rfl⟩ := e.surjective j
      have raw : G.Adj x y := by simpa using adj
      simp only [Finset.mem_map_equiv,Equiv.symm_apply_apply,shore,Finset.mem_filter,Finset.mem_univ,true_and]
      rcases x with x|x <;> rcases y with y|y <;> simp_all [G,doubleGraph]
    · intro X
      have rt := transportReal e G w port S real X
      exact (fiberCounts _ _ _ S X).mpr rt

end PEqualNP.Outside.L_lib_2628

namespace PEqualNP.Outside.L_lib_2628
noncomputable def circuits {n : Nat} (M : Matroid (Fin n)) : Finset (Mask n) := by
  classical
  exact Finset.univ.filter (fun X => M.IsCircuit (X : Set (Fin n)))
def base {n : Nat} (M : Matroid (Fin n)) (X : Mask n) := M.IsBase (X : Set (Fin n))
abbrev Obstruction {n : Nat} (M : Matroid (Fin n)) := {C // C∈circuits M} ⊕ {C // C∈circuits M.dual}
def rulesOut {n : Nat} {M : Matroid (Fin n)} (o : Obstruction M) (X : Mask n) : Prop :=
  o.elim (fun C => C.val ⊆ X) (fun C => C.val ⊆ Xᶜ)
theorem isCirc {n : Nat} (M : Matroid (Fin n)) (C : Mask n) : C∈circuits M ↔ M.IsCircuit (C : Set (Fin n)) := by
  classical
  simp [circuits]
theorem extractCircuit {n : Nat} (M : Matroid (Fin n)) (ground : M.E=Set.univ) (P : Mask n) (bad : ¬M.Indep (P : Set (Fin n))) :
    ∃ C∈circuits M,C ⊆ P := by
  classical
  obtain ⟨C,sub,circ⟩ := ((Matroid.not_indep_iff (by rw [ground]; exact Set.subset_univ _)).mp bad).exists_isCircuit_subset
  exact ⟨C.toFinset,(isCirc _ _).mpr (by simpa using circ),by simpa using sub⟩
theorem intervalObstruction {n : Nat} (M : Matroid (Fin n)) (gr : M.E=Set.univ) (P Q : Mask n) (pq : P ⊆ Q)
    (no : ∀ X : Mask n,P ⊆ X → X ⊆ Q → ¬base M X) :
    ∃ o : Obstruction M, ∀ X,P ⊆ X → X ⊆ Q → rulesOut o X := by
  classical
  by_cases hind : M.Indep (P : Set (Fin n))
  · by_cases hco : M.dual.Indep ((Qᶜ : Mask n) : Set (Fin n))
    · obtain ⟨B,hB,sub⟩ := Matroid.Coindep.exists_isBase_subset_compl hco
      obtain ⟨A,hA,pa,ab⟩ := hind.exists_isBase_subset_union_isBase hB
      have bq : B ⊆ (Q : Set (Fin n)) := by simpa [gr] using sub
      have aq : A ⊆ (Q : Set (Fin n)) := ab.trans (Set.union_subset pq bq)
      exact False.elim (no A.toFinset (by simpa using pa) (by simpa using aq) (by simpa [base] using hA))
    · obtain ⟨D,hd,dq⟩ := extractCircuit M.dual (by simpa using gr) Qᶜ hco
      exact ⟨Sum.inr ⟨D,hd⟩,fun _ _ xq => dq.trans (Finset.compl_subset_compl.mpr xq)⟩
  · obtain ⟨C,hc,cp⟩ := extractCircuit M gr P hind
    exact ⟨Sum.inl ⟨C,hc⟩,fun _ px _ => cp.trans px⟩
theorem forbidBase {n : Nat} (M : Matroid (Fin n)) (gr : M.E=Set.univ) (o : Obstruction M) (X : Mask n)
    (hit : rulesOut o X) : ¬base M X := by
  classical
  intro bx
  change M.IsBase (X:Set (Fin n)) at bx
  cases o with
  | inl C => exact ((isCirc _ _).mp C.property).not_indep (bx.indep.subset hit)
  | inr C =>
    have co : M.dual.IsBase ((Xᶜ : Mask n) : Set (Fin n)) := by simpa [gr] using bx.compl_isBase_dual
    exact ((isCirc _ _).mp C.property).not_indep (co.indep.subset hit)
theorem circuitProbe {n : Nat} (M : Matroid (Fin n)) (gr : M.E=Set.univ) (C : Mask n) (hc : C∈circuits M) :
    ∃ X : Mask n,C ⊆ X ∧ (∀ D∈circuits M,D ⊆ X → D=C) ∧ M.dual.Indep ((Xᶜ : Mask n):Set (Fin n)) := by
  classical
  have circ := (isCirc M C).mp hc
  obtain ⟨e,he⟩ := circ.nonempty
  obtain ⟨B,hB,sub⟩ := (circ.sdiff_singleton_indep he).exists_isBase_superset
  have incl : (C:Set (Fin n)) ⊆ insert e B := by
    intro y hy
    by_cases ye : y=e
    · exact Or.inl ye
    · exact Or.inr (sub ⟨hy,ye⟩)
  let X := (insert e B).toFinset
  refine ⟨X,fun x hx => Set.mem_toFinset.mpr (incl hx),?_,?_⟩
  · intro D hd dx
    have dsub : (D:Set (Fin n)) ⊆ insert e B := fun x hx => Set.mem_toFinset.mp (dx hx)
    exact Finset.coe_injective ((((isCirc _ _).mp hd).eq_fundCircuit_of_subset hB.indep dsub).trans
      (circ.eq_fundCircuit_of_subset hB.indep incl).symm)
  · apply hB.compl_isBase_dual.indep.subset
    rw [gr]
    intro x hx
    exact ⟨Set.mem_univ _,fun h => (Finset.mem_compl.mp hx) (by simpa [X] using (Set.mem_insert_of_mem e h))⟩
theorem isolatedProbe {n : Nat} (M : Matroid (Fin n)) (gr : M.E=Set.univ) (o : Obstruction M) :
    ∃ X : Mask n,rulesOut o X ∧ ∀ q : Obstruction M,rulesOut q X → q=o := by
  classical
  cases o with
  | inl C =>
    obtain ⟨X,hit,one,co⟩ := circuitProbe _ gr _ C.property
    refine ⟨X,hit,?_⟩
    rintro (D|D) hd
    · exact congrArg Sum.inl (Subtype.ext (one _ D.property hd))
    · exact False.elim (((isCirc _ _).mp D.property).not_indep (co.subset hd))
  | inr C =>
    obtain ⟨X,hit,one,co⟩ := circuitProbe M.dual (by simpa using gr) _ C.property
    refine ⟨Xᶜ,(show C.val ⊆ Xᶜᶜ by simpa using hit),?_⟩
    rintro (D|D) hd
    · have ind : M.Indep ((Xᶜ : Mask n):Set (Fin n)) := by simpa using co
      exact False.elim (((isCirc _ _).mp D.property).not_indep (ind.subset hd))
    · exact congrArg Sum.inr (Subtype.ext (one _ D.property (by simpa [rulesOut] using hd)))
end PEqualNP.Outside.L_lib_2628

namespace PEqualNP.Outside.L_lib_2628
def switchMask {n : Nat} (X F : Mask n) := (X \ F) ∪ (F \ X)
def intervalOf {n : Nat} (F : Mask n) (f : Mask n ⊕ Mask n) : Mask n × Mask n :=
  f.elim (fun A => (A \ F,(A∩F)ᶜ)) (fun B => (B∩F,(B \ F)ᶜ))
def fires {n : Nat} (f : Mask n ⊕ Mask n) (Y : Mask n) : Prop := f.elim (fun A => A⊆Y) (fun B => Disjoint B Y)
theorem nonVoid {n : Nat} (F : Mask n) (f : Mask n ⊕ Mask n) : (intervalOf F f).1 ⊆ (intervalOf F f).2 := by
  cases f with
  | inl A =>
    intro x hx
    exact Finset.mem_compl.mpr (fun h => (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mp h).2)
  | inr B =>
    intro x hx
    exact Finset.mem_compl.mpr (fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp hx).2)
theorem intervalTest {n : Nat} (F X : Mask n) (f : Mask n ⊕ Mask n) :
    fires f (switchMask X F) ↔ (intervalOf F f).1 ⊆ X ∧ X ⊆ (intervalOf F f).2 := by
  classical
  cases f with
  | inl A =>
    change A ⊆ switchMask X F ↔ A \ F ⊆ X ∧ X ⊆ (A∩F)ᶜ
    simp only [switchMask,Finset.subset_iff,Finset.mem_union,Finset.mem_sdiff,Finset.mem_compl,Finset.mem_inter]
    grind
  | inr B =>
    change Disjoint B (switchMask X F) ↔ B∩F ⊆ X ∧ X ⊆ (B \ F)ᶜ
    simp only [Finset.disjoint_left,switchMask,Finset.subset_iff,Finset.mem_union,Finset.mem_sdiff,Finset.mem_compl,Finset.mem_inter]
    grind
abbrev Face {n : Nat} (U L : Finset (Mask n)) := {A // A∈U} ⊕ {B // B∈L}
def rawFace {n : Nat} {U L : Finset (Mask n)} (f : Face U L) : Mask n ⊕ Mask n :=
  f.elim (fun A => .inl A.val) (fun B => .inr B.val)
def maskedBad {n : Nat} (F : Mask n) (U L : Finset (Mask n)) (X : Mask n) :=
  (∃ A∈U,A ⊆ switchMask X F) ∨ ∃ B∈L,Disjoint B (switchMask X F)
theorem firesIff {n : Nat} (F X : Mask n) (U L : Finset (Mask n)) :
    maskedBad F U L X ↔ ∃ f : Face U L, fires (rawFace f) (switchMask X F) := by
  constructor
  · rintro (⟨A,a,h⟩|⟨B,b,h⟩)
    · exact ⟨.inl ⟨A,a⟩,h⟩
    · exact ⟨.inr ⟨B,b⟩,h⟩
  · rintro ⟨a|b,h⟩
    · exact Or.inl ⟨_,a.property,h⟩
    · exact Or.inr ⟨_,b.property,h⟩
theorem faceBound {n : Nat} (M : Matroid (Fin n)) (gr : M.E=Set.univ) (F : Mask n) (U L : Finset (Mask n))
    (criterion : ∀ X, ¬base M X ↔ maskedBad F U L X) :
    (circuits M).card+(circuits M.dual).card ≤ U.card+L.card := by
  classical
  have assign (f : Face U L) : ∃ o : Obstruction M, ∀ X, fires (rawFace f) (switchMask X F) → rulesOut o X := by
    let I := intervalOf F (rawFace f)
    have no (X : Mask n) (lower : I.1 ⊆ X) (upper : X ⊆ I.2) : ¬base M X :=
      (criterion X).mpr ((firesIff _ _ _ _).mpr ⟨f,(intervalTest _ _ _).mpr ⟨lower,upper⟩⟩)
    obtain ⟨o,good⟩ := intervalObstruction M gr I.1 I.2 (nonVoid _ _) no
    exact ⟨o,fun X hit => good X ((intervalTest _ _ _).mp hit).1 ((intervalTest _ _ _).mp hit).2⟩
  choose map good using assign
  have onto : Function.Surjective map := by
    intro o
    obtain ⟨X,hit,only⟩ := isolatedProbe M gr o
    have bad := forbidBase M gr o X hit
    obtain ⟨f,h⟩ := (firesIff _ _ _ _).mp ((criterion X).mp bad)
    exact ⟨f,only _ (good _ _ h)⟩
  simpa [Face,Obstruction,Fintype.card_sum] using Fintype.card_le_of_surjective _ onto
theorem unflipped {n : Nat} (M : Matroid (Fin n)) (gr : M.E=Set.univ) (X : Mask n) :
    ¬base M X ↔ maskedBad ∅ (circuits M) (circuits M.dual) X := by
  classical
  have identity : switchMask X ∅=X := by simp [switchMask]
  rw [firesIff,identity]
  constructor
  · intro bad
    obtain ⟨o,hit⟩ := intervalObstruction M gr X X (fun _ h => h) (fun Z xz zx => by
      have eq := Finset.Subset.antisymm xz zx
      exact eq ▸ bad)
    cases o with
    | inl C => exact ⟨.inl C,hit X (fun _ h => h) (fun _ h => h)⟩
    | inr D =>
      have sub := hit X (fun _ h => h) (fun _ h => h)
      exact ⟨.inr D,Finset.disjoint_left.mpr (fun i hi => Finset.mem_compl.mp (sub hi))⟩
  · rintro ⟨C|D,h⟩
    · exact forbidBase M gr (.inl C) X h
    · exact forbidBase M gr (.inr D) X (fun i hi => Finset.mem_compl.mpr (Finset.disjoint_left.mp h hi))
end PEqualNP.Outside.L_lib_2628

open PEqualNP.Outside.L_lib_2628 in
theorem PEqualNP.Outside.L_lib_2628 : (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  ∀ (n k : Nat) (a : Fin n → Nat), (∀ i, 0 < a i) →
    let Mask := Finset (Fin n)
    ∀ M : Matroid (Fin n), M.E = Set.univ →
      ((∃ (d : Nat) (G : SimpleGraph (Fin d)) (left : Finset (Fin d))
          (port : Fin n → Fin d) (w : Fin d → Nat),
        d ≤ k ∧ Function.Injective port ∧ (∀ v, 0 < w v) ∧
        (∀ i, w (port i) = a i) ∧
        (∀ u v, G.Adj u v → (u ∈ left ↔ v ∉ left)) ∧
        ∀ X : Mask,
          let cover := fun (T : Finset (Fin d)) =>
            ∀ u v, G.Adj u v → u ∈ T ∨ v ∈ T
          let count := ((Finset.univ : Finset (Finset (Fin d))).filter (fun T =>
            cover T ∧ (Finset.univ.filter (fun i => port i ∉ T)) = X ∧
            ∀ V, cover V → T.sum w ≤ V.sum w)).card
          0 < count ∧ (count = 1 ↔ M.IsBase (X : Set (Fin n)))) ↔
      2 * (n + ((Finset.univ : Finset Mask).filter
        (fun X => M.IsCircuit (X : Set (Fin n)))).card +
        ((Finset.univ : Finset Mask).filter
        (fun X => M.IsCocircuit (X : Set (Fin n)))).card) ≤ k)) := by
  classical
  intro n k a pos Mask M gr
  let S : Finset (Finset (Fin n)) := Finset.univ.filter (fun X => ¬base M X)
  have sm (X) : X∈S ↔ ¬base M X := by simp [S]
  have crit := physicalCriterion n k a pos S
  have mapFaces (F X : Finset (Fin n)) (U L : Finset (Finset (Fin n))) :
      (letI : ∀ q : Prop, Decidable q := Classical.propDecidable
       let Y := (X \ F) ∪ (F \ X)
       (∃ A∈U,A⊆Y) ∨ ∃ B∈L,Disjoint B Y) ↔ maskedBad F U L X := by
    letI : ∀ q : Prop, Decidable q := Classical.propDecidable
    have proc : (fun a b : Fin n => this (a=b)) = instDecidableEqFin n := Subsingleton.elim _ _
    unfold maskedBad switchMask
    dsimp only
    rw [proc]
  have cEq (N : Matroid (Fin n)) :
      (letI : ∀ q : Prop, Decidable q := Classical.propDecidable
       ((Finset.univ : Finset (Finset (Fin n))).filter (fun X => N.IsCircuit (X : Set (Fin n)))).card) = (circuits N).card := by
    letI : ∀ q : Prop, Decidable q := Classical.propDecidable
    let f := fun X : Finset (Fin n) => (X : Set (Fin n))
    have eq : ((Finset.univ : Finset (Finset (Fin n))).image f).filter N.IsCircuit = (circuits N).image f := by
      apply Finset.ext
      intro X
      constructor
      · intro hx
        obtain ⟨im,circ⟩ := Finset.mem_filter.mp hx
        obtain ⟨A,_,rfl⟩ := Finset.mem_image.mp im
        exact Finset.mem_image.mpr ⟨A,(isCirc _ _).mpr circ,rfl⟩
      · intro hx
        obtain ⟨A,ha,rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),(isCirc _ _).mp ha⟩
    simp only [Finset.bind_def,Finset.pure_def,Finset.sup_singleton_apply]
    exact (congrArg Finset.card eq).trans (Finset.card_image_of_injective _ Finset.coe_injective)
  rw [cEq M,show ((Finset.univ : Finset Mask).filter (fun X => M.IsCocircuit (X:Set (Fin n)))).card = (circuits M.dual).card from by
    convert cEq M.dual using 1]
  constructor
  · rintro ⟨d,G,L,p,w,bd,inj,wp,ap,sh,h⟩
    have build := crit.mp ⟨d,G,L,p,w,bd,inj,wp,ap,sh,fun X => by
      obtain ⟨hp,eq⟩ := h X
      refine ⟨hp,?_⟩
      rw [sm]
      change (¬M.IsBase (X:Set (Fin n))) ↔ _
      rw [← eq]
      omega⟩
    obtain ⟨F,U,H,size,spec⟩ := build
    have num := faceBound M gr F U H (fun X => (sm X).symm.trans ((spec X).trans (mapFaces F X U H)))
    omega
  · intro bound
    have presentation := crit.mpr ⟨∅,circuits M,circuits M.dual,bound,fun X =>
      (sm X).trans ((unflipped M gr X).trans (mapFaces ∅ X _ _).symm)⟩
    obtain ⟨d,G,L,p,w,bd,inj,wp,ap,sh,h⟩ := presentation
    refine ⟨d,G,L,p,w,bd,inj,wp,ap,sh,fun X => ?_⟩
    obtain ⟨hp,bad⟩ := h X
    refine ⟨hp,?_⟩
    rw [sm] at bad
    change (¬M.IsBase (X:Set (Fin n))) ↔ _ at bad
    have logic (v : Nat) (P : Prop) (p : 0<v) (eq : ¬P ↔ 1<v) : v=1 ↔ P := by
      by_cases h : P
      · have e : ¬1<v := fun o => eq.mpr o h
        exact ⟨fun _ => h,fun _ => by omega⟩
      · have e := eq.mp h
        exact ⟨fun h => by omega,fun p => False.elim (h p)⟩
    exact logic _ _ hp bad

import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2910_aux
variable {I : Type*} [Fintype I] [DecidableEq I]
def triple (x y z : I → Bool) := fun i => (x i ^^ y i) ^^ z i
def shatters (S : Finset (I → Bool)) (K : Finset I) :=
  ∀ w : I → Bool, ∃ x ∈ S, ∀ i ∈ K, x i=w i
lemma affineInfo (S : Finset (I → Bool)) (ne : S.Nonempty)
    (closed : ∀ x∈S, ∀ y∈S, ∀ z∈S, triple x y z ∈ S) :
    ∃ K : Finset I, shatters S K ∧ S.card ≤ 2^K.card := by
  classical
  let candidates := (Finset.univ : Finset (Finset I)).filter (shatters S)
  have bot : ∅∈candidates := Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun _ => by
    obtain ⟨z,hz⟩ := ne
    exact ⟨z,hz,by simp⟩⟩
  obtain ⟨K,mem,big⟩ := Finset.exists_max_image candidates Finset.card ⟨_,bot⟩
  have full := (Finset.mem_filter.mp mem).2
  have injective : Function.Injective (fun x : S => (fun i : K => x.val i.val)) := by
    intro x y h
    by_contra diff
    have neq : x.val ≠ y.val := fun e => diff (Subtype.ext e)
    obtain ⟨j,opposite⟩ : ∃ j, x.val j ≠ y.val j := Function.ne_iff.mp neq
    have agree (i : I) (hi : i∈K) : x.val i = y.val i := congrFun h ⟨i,hi⟩
    have outside : j∉K := fun hj => opposite (agree j hj)
    have more : shatters S (insert j K) := by
      intro w
      obtain ⟨z,hz,ok⟩ := full w
      by_cases matchJ : z j=w j
      · exact ⟨z,hz,fun i hi => by rcases Finset.mem_insert.mp hi with rfl|old;exact matchJ;exact ok i old⟩
      · refine ⟨triple x.val y.val z,closed _ x.property _ y.property _ hz,?_⟩
        intro i hi
        rcases Finset.mem_insert.mp hi with rfl|old
        · unfold triple
          cases hx : x.val i <;> cases hy : y.val i <;> cases hzz : z i <;> cases hw : w i <;> simp_all
        · unfold triple
          rw [agree i old,ok i old]
          cases y.val i <;> cases w i <;> rfl
    have le := big (insert j K) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,more⟩)
    rw [Finset.card_insert_of_notMem outside] at le
    omega
  refine ⟨K,full,?_⟩
  simpa only [Fintype.card_coe,Fintype.card_fun,Fintype.card_bool] using Fintype.card_le_of_injective _ injective
end PEqualNP.Outside.L_lib_2910_aux

namespace PEqualNP.Outside.L_lib_2910_aux
inductive Label (I : Type*)
  | fixed (bit : Bool)
  | input (i : I)
def Label.read {I : Type*} (l : Label I) (x : I → Bool) : Bool := match l with
  | .fixed b => b
  | .input i => x i
variable {I V J : Type*}
def permits (u v : J → V) (R : J → Bool → Bool → Prop) (w : V → Bool) :=
  ∀ j, R j (w (u j)) (w (v j))
def entails (good : (V → Bool) → Prop) (a b : V) :=
  ∀ w, good w → w a=true → w b=true
lemma entailsRefl (good : (V → Bool) → Prop) (a : V) : entails good a a := fun _ _ h => h
lemma entailsTrans {good : (V → Bool) → Prop} {a b c : V} (h : entails good a b) (k : entails good b c) :
    entails good a c := fun w hw ha => k w hw (h w hw ha)
lemma chooseSection [DecidableEq I] (vis : I → V) (u v : J → V) (R : J → Bool → Bool → Prop)
    (z : ∀ j,R j false false) (o : ∀ j,R j true true)
    (onto : ∀ x : I → Bool, ∃ w, permits u v R w ∧ ∀ i,w (vis i)=x i) :
    ∃ L : V → Label I, (∀ i,L (vis i) = Label.input i) ∧
      ∀ x : I → Bool, permits u v R (fun t => (L t).read x) := by
  classical
  let imp := entails (permits u v R)
  have unique (i j : I) (h : imp (vis i) (vis j)) : i=j := by
    obtain ⟨w,good,ext⟩ := onto (fun k => decide (k=i))
    have eq := h w good (by simp [ext])
    simpa [ext,eq_comm] using eq
  let lo (t : V) := ∃ i, imp (vis i) t
  let hi (t : V) := ∃ i, imp t (vis i)
  let L (t : V) : Label I := if hi t then if ld : lo t then .input (Classical.choose ld) else .fixed false else .fixed true
  have locked (t : V) (ld : lo t) (up : hi t) (i : I) (edge : imp (vis i) t) :
      L t = Label.input i := by
    obtain ⟨j,hj⟩ := up
    have a := unique i j (entailsTrans edge hj)
    have b := unique (Classical.choose ld) j (entailsTrans (Classical.choose_spec ld) hj)
    have eq : Classical.choose ld=i := b.trans a.symm
    simp only [L,if_pos (show hi t from ⟨j,hj⟩),dif_pos ld,eq]
  have monotone (a b : V) (e : imp a b) (x : I → Bool) :
      (L a).read x = true → (L b).read x = true := by
    intro l
    by_cases bh : hi b
    · have ah : hi a := by obtain ⟨i,h⟩ := bh; exact ⟨i,entailsTrans e h⟩
      by_cases al : lo a
      · obtain ⟨i,h⟩ := al
        have k := entailsTrans h e
        rw [locked a ⟨i,h⟩ ah i h] at l
        rw [locked b ⟨i,k⟩ bh i k]
        exact l
      · simp [L,ah,al,Label.read] at l
    · simp [L,bh,Label.read]
  refine ⟨L,?_,?_⟩
  · intro i
    have r := entailsRefl (permits u v R) (vis i)
    exact locked _ ⟨i,r⟩ ⟨i,r⟩ i r
  · intro x j
    change R j ((L (u j)).read x) ((L (v j)).read x)
    cases a : (L (u j)).read x <;> cases b : (L (v j)).read x
    · exact z j
    · by_contra deny
      have e : imp (v j) (u j) := by
        intro w ok value
        cases h : w (u j) with
        | false => exact (deny (by simpa only [h,value] using ok j)).elim
        | true => rfl
      have := monotone _ _ e x b
      simp [a] at this
    · by_contra deny
      have e : imp (u j) (v j) := by
        intro w ok value
        cases h : w (v j) with
        | false => exact (deny (by simpa only [h,value] using ok j)).elim
        | true => rfl
      have := monotone _ _ e x a
      simp [b] at this
    · exact o j
end PEqualNP.Outside.L_lib_2910_aux

namespace PEqualNP.Outside.L_lib_2910_aux
abbrev Edge (n : ℕ) := {ij : Fin n × Fin n // ij.1 < ij.2}
abbrev Word (n : ℕ) := Fin n → Bool
def ind {n : ℕ} (A : Finset (Edge n)) (x : Word n) := ∀ e ∈ A, x e.val.1=false ∨ x e.val.2=false
def bitHeight (b : Bool) : Fin 3 := if b then 1 else 0
def blend (a b : Fin 3) (x : Bool) := if x then b else a
def delta (a b : Fin 3) : Int := (b.val : Int)-a.val
def pairOK {E : Type*} [DecidableEq E] (base : Finset Int) (tag : Option E) (A : Finset E) (a b : Fin 3) :=
  delta a b ∈ base ∨ (b=a ∧ ∃ e,tag=some e ∧ e∉A)
structure Layout (n p q : ℕ) where
  levels : (Fin n ⊕ Fin p) → Finset (Fin 3)
  u : Fin q → (Fin n ⊕ Fin p)
  v : Fin q → (Fin n ⊕ Fin p)
  base : Fin q → Finset Int
  tag : Fin q → Option (Edge n)
def fits {n p q} (D : Layout n p q) (A : Finset (Edge n)) (x : Word n) (h : (Fin n ⊕ Fin p) → Fin 3) :=
  (∀ i,h i ∈ D.levels i) ∧ (∀ i,h (.inl i)=bitHeight (x i)) ∧
  ∀ j, pairOK (D.base j) (D.tag j) A (h (D.u j)) (h (D.v j))
noncomputable def fiber {n p q} (D : Layout n p q) (A : Finset (Edge n)) (x : Word n) :=
  (Finset.univ : Finset ((Fin n ⊕ Fin p) → Fin 3)).filter (fun h => @decide (fits D A x h) (Classical.propDecidable _))
lemma memFiber {n p q} (D : Layout n p q) (A : Finset (Edge n)) (x : Word n) (h) :
    h∈fiber D A x ↔ fits D A x h := by simp [fiber]
lemma shrink {n p q} (D : Layout n p q) (A : Finset (Edge n)) (x : Word n) : fiber D A x ⊆ fiber D ∅ x := by
  intro h mem
  obtain ⟨l,visible,ok⟩ := (memFiber ..).mp mem
  apply (memFiber ..).mpr
  refine ⟨l,visible,?_⟩
  intro j
  rcases ok j with d|⟨eq,e,t,_⟩
  · exact Or.inl d
  · exact Or.inr ⟨eq,e,t,Finset.notMem_empty _⟩
lemma twoValues (K : Finset (Fin 3)) (card : K.card ≤ 2) {a b c : Fin 3} (ha : a∈K) (hb : b∈K) (hc : c∈K)
    (diff : a ≠ b) : c=a ∨ c=b := by
  by_contra! no
  have sub : ({a,b,c} : Finset (Fin 3)) ⊆ K := by
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl|rfl <;> assumption
  have lo := Finset.card_le_card sub
  simp [diff,no.1.symm,no.2.symm] at lo
  omega
lemma openSection {n p q} (D : Layout n p q) (two : ∀ i,(D.levels i).card ≤ 2)
    (onto : ∀ x : Word n, (fiber D ∅ x).Nonempty) :
    ∃ (a b : (Fin n ⊕ Fin p) → Fin 3) (L : (Fin n ⊕ Fin p) → Label (Fin n)), ∀ x : Word n,
      (fun i => blend (a i) (b i) ((L i).read x)) ∈ fiber D ∅ x := by
  classical
  obtain ⟨a,ma⟩ := onto (fun _ => false)
  obtain ⟨b,mb⟩ := onto (fun _ => true)
  obtain ⟨al,av,ar⟩ := (memFiber ..).mp ma
  obtain ⟨bl,bv,br⟩ := (memFiber ..).mp mb
  let R (j : Fin q) (x y : Bool) := pairOK (D.base j) (D.tag j) ∅
    (blend (a (D.u j)) (b (D.u j)) x) (blend (a (D.v j)) (b (D.v j)) y)
  have ax : ∀ i, a (.inl i)=0 := av
  have bx : ∀ i, b (.inl i)=1 := bv
  have sur (x : Word n) : ∃ w, permits D.u D.v R w ∧ ∀ i,w (.inl i)=x i := by
    obtain ⟨h,mem⟩ := onto x
    obtain ⟨hl,hv,hr⟩ := (memFiber ..).mp mem
    let w (t : Fin n ⊕ Fin p) := decide (h t ≠ a t)
    have actual (i) (diff : a i ≠ b i) : blend (a i) (b i) (w i) = h i := by
      rcases twoValues (D.levels i) (two i) (al i) (bl i) (hl i) diff with eq|eq
      · simp [w,blend,eq]
      · simp [w,blend,eq,diff.symm]
    refine ⟨w,?_,?_⟩
    · intro j
      change pairOK _ _ _ (blend _ _ _) (blend _ _ _)
      by_cases aa : a (D.u j)=b (D.u j)
      · by_cases bb : w (D.v j)=true
        · simpa [blend,aa,bb] using br j
        · simpa [blend,←aa,Bool.eq_false_iff.mpr bb] using ar j
      · by_cases bb : a (D.v j)=b (D.v j)
        · by_cases zz : w (D.u j)=true
          · simpa [blend,bb,zz] using br j
          · simpa [blend,←bb,Bool.eq_false_iff.mpr zz] using ar j
        · rw [actual _ aa,actual _ bb]
          exact hr j
    · intro i
      change decide (h (.inl i) ≠ a (.inl i))=x i
      rw [ax,hv]
      cases x i <;> decide
  obtain ⟨L,labels,good⟩ := chooseSection (Sum.inl : Fin n → Fin n ⊕ Fin p) D.u D.v R ar br sur
  refine ⟨a,b,L,?_⟩
  intro x
  apply (memFiber ..).mpr
  refine ⟨?_,?_,good x⟩
  · intro i
    change blend (a i) (b i) _ ∈ D.levels i
    unfold blend
    split
    · exact bl i
    · exact al i
  · intro i
    change blend _ _ ((L (.inl i)).read x) = bitHeight (x i)
    rw [labels,ax,bx]
    rfl
end PEqualNP.Outside.L_lib_2910_aux

namespace PEqualNP.Outside.L_lib_2910_aux
def far (a b : Fin 3) := (delta a b).natAbs
def xor3 (a b c : Bool) := (a ^^ b) ^^ c
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma squareAffine : ∀ a b c d : Fin 3,
    (∀ i j, far (blend a b i) (blend c d j) ≤ 1) →
    ∀ i j k l u v : Bool, far (blend a b i) (blend c d j)=1 →
      far (blend a b k) (blend c d l)=1 → far (blend a b u) (blend c d v)=1 →
      far (blend a b (xor3 i k u)) (blend c d (xor3 j l v))=1 := by decide +kernel
lemma unaryAffine (P : Bool → Prop) (i j k : Bool) (a : P i) (b : P j) (c : P k) : P (xor3 i j k) := by
  cases i <;> cases j <;> cases k <;> assumption
lemma labelAffine {I : Type*} [DecidableEq I] (P Q : Label I) (a b c d : Fin 3)
    (bounded : ∀ x, far (blend a b (P.read x)) (blend c d (Q.read x)) ≤ 1)
    (x y z : I → Bool) (hx : far (blend a b (P.read x)) (blend c d (Q.read x))=1)
    (hy : far (blend a b (P.read y)) (blend c d (Q.read y))=1)
    (hz : far (blend a b (P.read z)) (blend c d (Q.read z))=1) :
    far (blend a b (P.read (triple x y z))) (blend c d (Q.read (triple x y z)))=1 := by
  cases P with
  | fixed e =>
    cases Q with
    | fixed f => exact hx
    | input j => exact unaryAffine (fun t => far (blend a b e) (blend c d t)=1) _ _ _ hx hy hz
  | input i =>
    cases Q with
    | fixed e => exact unaryAffine (fun t => far (blend a b t) (blend c d e)=1) _ _ _ hx hy hz
    | input j =>
      by_cases same : i=j
      · subst j
        exact unaryAffine (fun t => far (blend a b t) (blend c d t)=1) _ _ _ hx hy hz
      · apply squareAffine a b c d _ _ _ _ _ _ _ hx hy hz
        intro u v
        simpa only [Label.read,if_pos rfl,if_true,if_neg (Ne.symm same)] using bounded (fun k => if k=i then u else v)
lemma pairBound {E : Type*} [DecidableEq E] (base : Finset Int) (tag : Option E) (A : Finset E)
    (bound : ∀ d∈base,d.natAbs ≤ 1) {a b : Fin 3} (ok : pairOK base tag A a b) : far a b ≤ 1 := by
  rcases ok with l|⟨rfl,_⟩
  · exact bound _ l
  · simp [far,delta]
lemma shutter {E : Type*} [DecidableEq E] (base : Finset Int) (tag : Option E) (A : Finset E)
    (spec : ∀ e, tag=some e → ∀ d, d∈base ↔ d.natAbs=1) {a b : Fin 3} (openWall : pairOK base tag ∅ a b) :
    pairOK base tag A a b ↔ ∀ e∈A, tag=some e → far a b=1 := by
  constructor
  · intro l e he hit
    rcases l with v|⟨_,f,orig,no⟩
    · exact (spec e hit _).mp v
    · exact (no ((Option.some.inj (orig.symm.trans hit)).symm ▸ he)).elim
  · intro force
    rcases openWall with yes|⟨eq,e,hit,_⟩
    · exact Or.inl yes
    · by_cases he : e∈A
      · exact Or.inl ((spec e hit _).mpr (force e he hit))
      · exact Or.inr ⟨eq,e,hit,he⟩
end PEqualNP.Outside.L_lib_2910_aux

namespace PEqualNP.Outside.L_lib_2910_aux
noncomputable def alpha {n} (A : Finset (Edge n)) :=
  ((Finset.univ : Finset (Finset (Fin n))).filter (fun S => ∀ e∈A,e.val.1 ∉ S ∨ e.val.2 ∉ S)).sup Finset.card
noncomputable def retained {n} (N : Finset (Edge n) → Word n → ℕ) (A : Finset (Edge n)) :=
  (Finset.univ : Finset (Word n)).filter (fun x => N A x=N ∅ x)
lemma upper {n p q} (D : Layout n p q) (A : Finset (Edge n))
    (two : ∀ i,(D.levels i).card ≤ 2) (cap : ∀ j d,d∈D.base j → d.natAbs ≤ 1)
    (tag : ∀ j e,D.tag j=some e → ∀ d,d∈D.base j ↔ d.natAbs=1)
    (onto : ∀ x,(fiber D ∅ x).Nonempty)
    (indep : ∀ x,(fiber D A x).Nonempty → ind A x) :
    (retained (fun B x => (fiber D B x).card) A).card ≤ 2^(alpha A) := by
  classical
  obtain ⟨a,b,L,sectionGood⟩ := openSection D two onto
  let lift (x : Word n) (j : Fin n ⊕ Fin p) := blend (a j) (b j) ((L j).read x)
  have before (x : Word n) : fits D ∅ x (lift x) := (memFiber ..).mp (sectionGood x)
  let S := (Finset.univ : Finset (Word n)).filter (fun x => lift x ∈ fiber D A x)
  have sub : retained (fun B x => (fiber D B x).card) A ⊆ S := by
    intro x hx
    have equal := (Finset.mem_filter.mp hx).2
    have eq := Finset.eq_of_subset_of_card_le (shrink D A x) equal.ge
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq.symm ▸ sectionGood x⟩
  have stable : ∀ x∈S, ∀ y∈S, ∀ z∈S, triple x y z ∈ S := by
    intro x hx y hy z hz
    have checked {w : Word n} (hw : w∈S) :=
      (memFiber D A w _).mp (Finset.mem_filter.mp hw).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,(memFiber ..).mpr ?_⟩
    let t := triple x y z
    refine ⟨(before t).1,(before t).2.1,?_⟩
    intro j
    apply (shutter _ _ _ (tag j) ((before t).2.2 j)).mpr
    intro e he hit
    have dist {w : Word n} (hw : w∈S) :=
      ((shutter _ _ _ (tag j) ((before w).2.2 j)).mp ((checked hw).2.2 j)) e he hit
    exact labelAffine (L (D.u j)) (L (D.v j)) _ _ _ _ (fun w => pairBound _ _ _ (cap j) ((before w).2.2 j))
      x y z (dist hx) (dist hy) (dist hz)
  apply (Finset.card_le_card sub).trans
  by_cases existsWord : S.Nonempty
  · obtain ⟨K,full,count⟩ := affineInfo S existsWord stable
    obtain ⟨w,hw,ones⟩ := full (fun _ => true)
    have ok := indep w ⟨_,(Finset.mem_filter.mp hw).2⟩
    have independent : ∀ e∈A,e.val.1 ∉ K ∨ e.val.2 ∉ K := by
      intro e he
      rcases ok e he with left|right
      · exact Or.inl (fun mem => Bool.noConfusion (left.symm.trans (ones _ mem)))
      · exact Or.inr (fun mem => Bool.noConfusion (right.symm.trans (ones _ mem)))
    have small : K.card ≤ alpha A := Finset.le_sup (f:=Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,independent⟩)
    exact count.trans (Nat.pow_le_pow_right (by decide) small)
  · simp [Finset.not_nonempty_iff_eq_empty.mp existsWord]
end PEqualNP.Outside.L_lib_2910_aux

namespace PEqualNP.Outside.L_lib_2910_aux
def ideals {k : ℕ} (R : Fin k → Fin k → Prop) (x : Fin k → Bool) := ∀ i j, R i j → x i=true → x j=true
abbrev Ideal {k : ℕ} (R : Fin k → Fin k → Prop) := {x : Fin k → Bool // ideals R x}
def grow {k : ℕ} (flag : Bool) (R : Fin k → Fin k → Prop) (i j : Fin (k+1)) : Prop :=
  Fin.cases (Fin.cases False (fun _ => flag=true) j) (fun a => Fin.cases False (R a) j) i
lemma growIff {k : ℕ} (flag : Bool) (R : Fin k → Fin k → Prop) (x : Fin (k+1) → Bool) :
    ideals (grow flag R) x ↔ ideals R (Fin.tail x) ∧ (flag=true → x 0=true → ∀ i : Fin k, x i.succ=true) := by
  constructor
  · intro h
    exact ⟨fun i j hij => h i.succ j.succ (by simpa [grow] using hij),
      fun yes zero i => h 0 i.succ (by simpa [grow] using yes) zero⟩
  · rintro ⟨old,special⟩ i j
    refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
    · simp [grow]
    · simpa [grow] using (fun h hx => special h hx b)
    · simp [grow]
    · simpa [grow,Fin.tail] using old a b
def doubleEquiv {k : ℕ} (R : Fin k → Fin k → Prop) : Ideal (grow false R) ≃ Bool × Ideal R where
  toFun x := (x.val 0,⟨Fin.tail x.val,((growIff ..).mp x.property).1⟩)
  invFun y := ⟨Fin.cons y.1 y.2.val,(growIff ..).mpr ⟨by simpa using y.2.property,by simp⟩⟩
  left_inv x := by apply Subtype.ext;funext i;refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  right_inv y := by rcases y with ⟨b,x⟩;rfl
def addEquiv {k : ℕ} (R : Fin k → Fin k → Prop) : Ideal (grow true R) ≃ Option (Ideal R) where
  toFun x := if x.val 0 then none else some ⟨Fin.tail x.val,((growIff ..).mp x.property).1⟩
  invFun
    | none => ⟨fun _ => true,fun _ _ _ _ => rfl⟩
    | some x => ⟨Fin.cons false x.val,(growIff ..).mpr ⟨by simpa using x.property,by simp⟩⟩
  left_inv x := by
    apply Subtype.ext
    cases b : x.val 0
    · simp only [b,Bool.false_eq_true,if_false]
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact b.symm
      · rfl
    · simp only [b,if_true]
      funext i
      refine Fin.cases b.symm (fun j => ?_) i
      exact (((growIff ..).mp x.property).2 rfl b j).symm
  right_inv y := by cases y with
    | none => rfl
    | some a => rfl
lemma posetCount (m : ℕ) (pos : 0 < m) :
    ∃ k ≤ 2*Nat.log2 m, ∃ R : Fin k → Fin k → Prop, Nat.card (Ideal R)=m := by
  classical
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases one : m=1
    · subst m
      let R := fun (_ _ : Fin 0) => False
      let eqv : Ideal R ≃ Unit := {
        toFun := fun _ => ()
        invFun := fun _ => ⟨fun i => i.elim0,fun i => i.elim0⟩
        left_inv := fun x => Subtype.ext (funext (fun i => i.elim0))
        right_inv := fun _ => rfl }
      exact ⟨0,by decide,R,by simpa using Nat.card_congr eqv⟩
    have gt : 1 < m := by omega
    obtain ⟨k,bound,R,count⟩ := ih (m/2) (by omega) (by omega)
    have lg : Nat.log2 m=Nat.log2 (m/2)+1 := by rw [Nat.log2_def m,if_pos (by omega)]
    have twice : Nat.card (Ideal (grow false R))=2*(m/2) := by
      rw [Nat.card_congr (doubleEquiv R),Nat.card_prod,count]
      simp
    by_cases even : m % 2=0
    · exact ⟨k+1,by omega, grow false R,by omega⟩
    · refine ⟨k+2,by omega,grow true (grow false R),?_⟩
      rw [Nat.card_congr (addEquiv _),Nat.card_eq_fintype_card,Fintype.card_option,←Nat.card_eq_fintype_card,twice]
      omega
end PEqualNP.Outside.L_lib_2910_aux

namespace PEqualNP.Outside.L_lib_2910_aux
def zeroIdeal {k : ℕ} (R : Fin k → Fin k → Prop) : Ideal R := ⟨fun _ => false,by simp [ideals]⟩
noncomputable def states {k : ℕ} (R : Fin k → Fin k → Prop) (tail head shut : Bool) :
    Finset (Bool × Ideal R) := by
  classical
  exact (if head && !tail then {(true,zeroIdeal R)} else ∅) ∪
    (if head && shut then ∅ else (if head && !tail then Finset.univ else {zeroIdeal R}).image (Prod.mk false))
def stateNum (m : ℕ) (tail head shut : Bool) :=
  if head then (if tail then (if shut then 0 else 1) else if shut then 1 else m+1) else 1
def compatible (tail head shut s : Bool) :=
  (s=true → tail=false ∧ head=true) ∧ (head=true → shut=true → s=true)
def controlOK {k : ℕ} (tail head s : Bool) (x : Fin k → Bool) :=
  ∀ i, x i=true → tail=false ∧ head=true ∧ s=false
lemma memStates {k} (R : Fin k → Fin k → Prop) (t h a b : Bool) (y : Ideal R) :
    (b,y)∈states R t h a ↔ compatible t h a b ∧ controlOK t h b y.val := by
  classical
  have trivial : y=zeroIdeal R ↔ ∀ i, y.val i ≠ true := by
    constructor
    · rintro rfl
      simp [zeroIdeal]
    · intro z
      apply Subtype.ext
      funext i
      exact Bool.eq_false_iff.mpr (z i)
  cases t <;> cases h <;> cases a <;> cases b <;>
    simp [states,compatible,controlOK,Prod.ext_iff,trivial] <;> tauto
lemma stateSize {k} (R : Fin k → Fin k → Prop) (t h a : Bool) :
    (states R t h a).card=stateNum (Nat.card (Ideal R)) t h a := by
  classical
  have inj : Function.Injective (Prod.mk false : Ideal R → Bool × Ideal R) := fun _ _ eq => congrArg Prod.snd eq
  have no : (true,zeroIdeal R) ∉ (Finset.univ : Finset (Ideal R)).image (Prod.mk false) := by simp
  cases t <;> cases h <;> cases a <;>
    simp [states,stateNum,no,Finset.card_image_of_injective _ inj,Nat.card_eq_fintype_card,Nat.add_comm]
abbrev Node (k : ℕ) := Fin 4 ⊕ Fin k
abbrev Instruction (k : ℕ) := Fin 5 ⊕ ((Fin 3 × Fin k) ⊕ (Fin k × Fin k))
abbrev Slot (k : ℕ) := Bool ⊕ Node k
def node {k : ℕ} (i : Fin 4) : Slot k := .inr (.inl i)
def ctrl {k : ℕ} (i : Fin k) : Slot k := .inr (.inr i)
def readSlot {k : ℕ} (t h : Bool) (z : Node k → Fin 3) : Slot k → Fin 3
  | .inl false => bitHeight t
  | .inl true => bitHeight h
  | .inr v => z v
def palette {k : ℕ} (i : Node k) : Finset (Fin 3) := if i = .inl 3 then {1,2} else {0,1}
def valueNode {k : ℕ} (t s : Bool) (b : Fin k → Bool) : Node k → Fin 3
  | .inl j => ![bitHeight (!t),bitHeight s,bitHeight (!s),if s then 2 else 1] j
  | .inr i => bitHeight (b i)
def pairSign : Finset Int := {-1,1}
def pairMono : Finset Int := {0,1}
def pairPlus : Finset Int := {1}
structure Line (k : ℕ) where
  src : Slot k
  dst : Slot k
  dif : Finset Int
  release : Bool
noncomputable def line {k : ℕ} (R : Fin k → Fin k → Prop) (j : Instruction k) : Line k := by
  classical
  exact match j with
  | .inl i => ![⟨.inl false,node 0,pairSign,false⟩,⟨node 1,node 2,pairSign,false⟩,
      ⟨node 1,node 3,pairPlus,false⟩,⟨node 1,node 0,pairMono,false⟩,
      ⟨.inl true,node 3,pairSign,true⟩] i
  | .inr (.inl (g,i)) => ⟨ctrl i,![node 0,.inl true,node 2] g,pairMono,false⟩
  | .inr (.inr (i,j)) => ⟨ctrl i,if R i j then ctrl j else ctrl i,pairMono,false⟩
def lineOK {k} (L : Line k) (t h shut : Bool) (z : Node k → Fin 3) :=
  let a := readSlot t h z L.src
  let b := readSlot t h z L.dst
  delta a b ∈ L.dif ∨ (b=a ∧ L.release=true ∧ shut=false)
def locally {k} (R : Fin k → Fin k → Prop) (t h shut : Bool) (z : Node k → Fin 3) :=
  (∀ i,z i ∈ palette i) ∧ ∀ j,lineOK (line R j) t h shut z
lemma signSpec (d : Int) : d∈pairSign ↔ d.natAbs=1 := by
  simp only [pairSign,Finset.mem_insert,Finset.mem_singleton]
  omega
end PEqualNP.Outside.L_lib_2910_aux

namespace PEqualNP.Outside.L_lib_2910_aux
def lowSet : Finset (Fin 3) := {0,1}
def highSet : Finset (Fin 3) := {1,2}
def basic (t h a : Bool) (w x y z : Fin 3) :=
  w ∈ lowSet ∧ x ∈ lowSet ∧ y ∈ lowSet ∧ z ∈ highSet ∧
  delta (bitHeight t) w ∈ pairSign ∧ delta x y ∈ pairSign ∧
  delta x z ∈ pairPlus ∧ delta x w ∈ pairMono ∧
  (delta (bitHeight h) z ∈ pairSign ∨ z=bitHeight h ∧ a=false)
lemma basicIff : ∀ (t h a : Bool) (w x y z : Fin 3), basic t h a w x y z ↔
    let s := decide (x=1)
    compatible t h a s ∧ w=bitHeight (!t) ∧ x=bitHeight s ∧ y=bitHeight (!s) ∧ z=(if s then 2 else 1) := by
  intro t h a w
  unfold basic compatible
  dsimp only
  cases t <;> cases h <;> cases a <;> fin_cases w <;> decide +kernel
lemma bitLaw : ∀ (x : Fin 3), x∈lowSet ↔ x=bitHeight (decide (x=1)) := by decide
lemma monoLaw : ∀ a b : Bool, delta (bitHeight a) (bitHeight b) ∈ pairMono ↔ (a=true → b=true) := by decide
lemma bitRead (a : Bool) : decide (bitHeight a = 1)=a := by cases a <;> decide
lemma coreIff {k} (R : Fin k → Fin k → Prop) (t h a : Bool) (z : Node k → Fin 3) :
    basic t h a (z (.inl 0)) (z (.inl 1)) (z (.inl 2)) (z (.inl 3)) ↔
    (∀ i : Fin 4, z (.inl i) ∈ palette (k:=k) (.inl i)) ∧ ∀ j : Fin 5, lineOK (line R (.inl j)) t h a z := by
  simp only [Fin.forall_fin_succ]
  simp [basic,lowSet,highSet,lineOK,line,readSlot,node,palette,Fin.succ]
  tauto
lemma guardIff {k} (R : Fin k → Fin k → Prop) (t h a s : Bool) (b : Fin k → Bool) (i : Fin k) :
    (∀ j : Fin 3,lineOK (line R (.inr (.inl (j,i)))) t h a (valueNode t s b)) ↔
    (b i=true → t=false ∧ h=true ∧ s=false) := by
  simp only [Fin.forall_fin_succ]
  simp [lineOK,line,readSlot,node,ctrl,valueNode,Fin.succ,monoLaw]
  tauto
lemma orderIff {k} (R : Fin k → Fin k → Prop) (t h a s : Bool) (b : Fin k → Bool) (i j : Fin k) :
  lineOK (line R (.inr (.inr (i,j)))) t h a (valueNode t s b) ↔ (R i j → b i=true → b j=true) := by
  classical
  by_cases hit : R i j <;> simp [lineOK,line,readSlot,ctrl,valueNode,hit,monoLaw]
lemma localForm {k} (R : Fin k → Fin k → Prop) (t h a : Bool) (z : Node k → Fin 3) :
    locally R t h a z ↔ ∃ (s : Bool) (y : Ideal R), (s,y) ∈ states R t h a ∧ z=valueNode t s y.val := by
  constructor
  · rintro ⟨lev,rows⟩
    let s := decide (z (.inl 1)=1)
    let b (i : Fin k) := decide (z (.inr i)=1)
    obtain ⟨comp,w,x,y,z3⟩ := (basicIff ..).mp ((coreIff ..).mpr ⟨fun i => lev (.inl i),fun j => rows (.inl j)⟩)
    have enc : z=valueNode t s b := by
      funext i
      rcases i with j|j
      · fin_cases j
        exacts [w,x,y,z3]
      · exact (bitLaw _).mp (by simpa [palette,lowSet] using lev (.inr j))
    rw [enc] at rows
    have ord : ideals R b := fun i j => (orderIff ..).mp (rows (.inr (.inr (i,j))))
    exact ⟨s,⟨b,ord⟩,(memStates ..).mpr ⟨comp,fun i => (guardIff ..).mp (fun j => rows (.inr (.inl (j,i))))⟩,enc⟩
  · rintro ⟨s,y,mem,rfl⟩
    obtain ⟨comp,guards⟩ := (memStates ..).mp mem
    have base := (coreIff R t h a (valueNode t s y.val)).mp ((basicIff ..).mpr (by
      dsimp only
      rw [show decide (valueNode t s y.val (.inl 1)=1)=s from bitRead s]
      exact ⟨comp,rfl,rfl,rfl,rfl⟩))
    constructor
    · rintro (i|i)
      · exact base.1 i
      · change bitHeight (y.val i) ∈ palette (.inr i)
        simpa [palette,lowSet,bitRead] using (bitLaw (bitHeight (y.val i))).mpr (by rw [bitRead])
    · rintro (j|⟨j,i⟩|⟨i,j⟩)
      · exact base.2 j
      · exact (guardIff ..).mpr (guards i) j
      · exact (orderIff ..).mpr (y.property i j)
lemma localCard {k} (R : Fin k → Fin k → Prop) (t h a : Bool) :
    Nat.card {z // locally R t h a z}=stateNum (Nat.card (Ideal R)) t h a := by
  classical
  let F (r : ↥(states R t h a)) : {z // locally R t h a z} :=
    ⟨valueNode t r.val.1 r.val.2.val,(localForm ..).mpr ⟨_,_,r.property,rfl⟩⟩
  have bij : Function.Bijective F := by
    constructor
    · intro x y eq
      have he := congrArg Subtype.val eq
      apply Subtype.ext
      apply Prod.ext
      · exact (bitRead x.val.1).symm.trans ((congrArg (fun v : Node k → Fin 3 => decide (v (.inl 1)=1)) he).trans (bitRead y.val.1))
      · apply Subtype.ext
        funext i
        exact (bitRead (x.val.2.val i)).symm.trans ((congrArg (fun v : Node k → Fin 3 => decide (v (.inr i)=1)) he).trans (bitRead (y.val.2.val i)))
    · intro z
      obtain ⟨s,y,mem,eq⟩ := (localForm ..).mp z.property
      exact ⟨⟨(s,y),mem⟩,Subtype.ext eq.symm⟩
  rw [←Nat.card_congr (Equiv.ofBijective F bij),Nat.card_eq_fintype_card,Fintype.card_coe,stateSize]
end PEqualNP.Outside.L_lib_2910_aux

namespace PEqualNP.Outside.L_lib_2910_aux
noncomputable def tailV {n} (K : Finset (Fin n)) (e : Edge n) := if e.val.2∈K then e.val.2 else e.val.1
noncomputable def headV {n} (K : Finset (Fin n)) (e : Edge n) := if e.val.2∈K then e.val.1 else e.val.2
abbrev numH {n} (G : Finset (Edge n)) (k : ℕ) := Fintype.card (↥G × Node k)
abbrev numJ {n} (G : Finset (Edge n)) (k : ℕ) := Fintype.card (↥G × Instruction k)
noncomputable def hid {n} {G : Finset (Edge n)} {k} := Fintype.equivFin (↥G × Node k)
noncomputable def ins {n} {G : Finset (Edge n)} {k} := Fintype.equivFin (↥G × Instruction k)
noncomputable def place {n k} {G : Finset (Edge n)} (K : Finset (Fin n)) (e : ↥G) : Slot k → Fin n ⊕ Fin (numH G k)
  | .inl false => .inl (tailV K e.val)
  | .inl true => .inl (headV K e.val)
  | .inr i => .inr (hid (e,i))
noncomputable def machine {n k} (G : Finset (Edge n)) (K : Finset (Fin n)) (R : Fin k → Fin k → Prop) :
    Layout n (numH G k) (numJ G k) where
  levels := Sum.elim (fun _ => {0,1}) (fun i => palette (hid.symm i).2)
  u j := place K (ins.symm j).1 (line R (ins.symm j).2).src
  v j := place K (ins.symm j).1 (line R (ins.symm j).2).dst
  base j := (line R (ins.symm j).2).dif
  tag j := if (line R (ins.symm j).2).release then some (ins.symm j).1.val else none
noncomputable def localize {n k} {G : Finset (Edge n)} (f : (Fin n ⊕ Fin (numH G k)) → Fin 3) (e : ↥G)
    (i : Node k) := f (.inr (hid (e,i)))
noncomputable def combine {n k} {G : Finset (Edge n)} (x : Word n) (f : ↥G → Node k → Fin 3) :
    (Fin n ⊕ Fin (numH G k)) → Fin 3 := Sum.elim (fun i => bitHeight (x i)) (fun j => f (hid.symm j).1 (hid.symm j).2)
lemma localCombine {n k} {G : Finset (Edge n)} (x : Word n) (f : ↥G → Node k → Fin 3) :
    localize (combine x f)=f := by
  funext e i
  simp [localize,combine]
lemma globalCombine {n k} {G : Finset (Edge n)} (x : Word n) (f : (Fin n ⊕ Fin (numH G k)) → Fin 3)
    (visible : ∀ i, f (.inl i)=bitHeight (x i)) : combine x (localize f)=f := by
  funext i
  rcases i with i|i
  · exact (visible i).symm
  · simp [combine,localize]
lemma evalPlace {n k} {G : Finset (Edge n)} (K : Finset (Fin n)) (x : Word n) (f : (Fin n ⊕ Fin (numH G k)) → Fin 3)
    (visible : ∀ i, f (.inl i)=bitHeight (x i)) (e : ↥G) (j : Slot k) :
    f (place K e j)=readSlot (x (tailV K e.val)) (x (headV K e.val)) (localize f e) j := by
  rcases j with b|i
  · cases b <;> apply visible
  · rfl
lemma wallLogic {E : Type*} [DecidableEq E] (S : Finset Int) (r : Bool) (e : E) (A : Finset E) (a b : Fin 3) :
    pairOK S (if r then some e else none) A a b ↔ delta a b ∈ S ∨ (b=a ∧ r=true ∧ decide (e∈A)=false) := by
  cases r <;> simp [pairOK]
lemma globalFit {n k} (G : Finset (Edge n)) (K : Finset (Fin n)) (R : Fin k → Fin k → Prop)
    (x : Word n) (A : Finset (Edge n)) (f : (Fin n ⊕ Fin (numH G k)) → Fin 3) :
    fits (machine G K R) A x f ↔
    (∀ i, f (.inl i)=bitHeight (x i)) ∧
    ∀ e : ↥G, locally R (x (tailV K e.val)) (x (headV K e.val)) (decide (e.val∈A)) (localize f e) := by
  have wire (vis : ∀ i, f (.inl i)=bitHeight (x i)) (e : ↥G) (j : Instruction k) :
      let D := machine G K R
      let u := ins (e,j)
      pairOK (D.base u) (D.tag u) A (f (D.u u)) (f (D.v u)) ↔
        lineOK (line R j) (x (tailV K e.val)) (x (headV K e.val)) (decide (e.val∈A)) (localize f e) := by
    simp [machine,wallLogic,evalPlace K x f vis,lineOK]
  constructor
  · rintro ⟨lev,vis,row⟩
    refine ⟨vis,fun e => ⟨fun i => ?_,fun j => (wire vis e j).mp (row _)⟩⟩
    simpa [machine,localize] using lev (.inr (hid (e,i)))
  · rintro ⟨vis,loc⟩
    refine ⟨?_,vis,?_⟩
    · rintro (i|i)
      · rw [vis]
        change bitHeight (x i) ∈ ({0,1} : Finset (Fin 3))
        cases x i <;> decide
      · obtain ⟨⟨e,j⟩,rfl⟩ := hid.surjective i
        simpa [localize,machine] using (loc e).1 j
    · intro i
      obtain ⟨⟨e,j⟩,rfl⟩ := ins.surjective i
      exact (wire vis e j).mpr ((loc e).2 j)
noncomputable def allEquiv {n k} (G : Finset (Edge n)) (K : Finset (Fin n)) (R : Fin k → Fin k → Prop)
    (A : Finset (Edge n)) (x : Word n) : ↥(fiber (machine G K R) A x) ≃
    (∀ e : ↥G, {z // locally R (x (tailV K e.val)) (x (headV K e.val)) (decide (e.val∈A)) z}) where
  toFun w e := ⟨localize w.val e,((globalFit ..).mp ((memFiber ..).mp w.property)).2 e⟩
  invFun w := ⟨combine x (fun e => (w e).val),(memFiber ..).mpr ((globalFit ..).mpr ⟨fun _ => rfl, by
    rw [localCombine]
    exact fun e => (w e).property⟩)⟩
  left_inv w := Subtype.ext (globalCombine x w.val ((memFiber ..).mp w.property).2.1)
  right_inv w := by
    funext e
    apply Subtype.ext
    exact congrFun (localCombine x (fun e => (w e).val)) e
end PEqualNP.Outside.L_lib_2910_aux

namespace PEqualNP.Outside.L_lib_2910_aux
lemma lineShape {k} (R : Fin k → Fin k → Prop) (j : Instruction k) :
    ((line R j).dif=pairSign ∨ (line R j).dif=pairMono ∨ (line R j).dif=pairPlus) ∧
    ((line R j).release=true ↔ j=.inl 4) ∧ ((line R j).release=true → (line R j).dif=pairSign) := by
  classical
  rcases j with i|⟨i,j⟩|⟨i,j⟩
  · fin_cases i <;> simp [line]
  · simp [line]
  · simp [line]
lemma validMachine {n k} (G : Finset (Edge n)) (K : Finset (Fin n)) (R : Fin k → Fin k → Prop) :
    let D := machine G K R
    (∀ i,(D.levels i).card ≤ 2) ∧ (∀ j d,d∈D.base j → d.natAbs ≤ 1) ∧
    (∀ j e,D.tag j=some e → e∈G ∧ ∀ d,d∈D.base j ↔ d.natAbs=1) ∧
    (∀ e∈G,∃! j,D.tag j=some e) := by
  classical
  have via (e : ↥G) (j : Instruction k) (e' : Edge n) :
      (machine G K R).tag (ins (e,j))=some e' ↔ j=.inl 4 ∧ e.val=e' := by
    simp only [machine,Equiv.symm_apply_apply]
    cases eq : (line R j).release <;> simp_all [(lineShape R j).2.1.symm]
  refine ⟨?_,?_,?_,?_⟩
  · rintro (i|i)
    · change ({0,1} : Finset (Fin 3)).card ≤ 2
      decide
    · change (palette _).card ≤ 2
      unfold palette
      split <;> decide
  · intro x d hm
    obtain ⟨⟨e,j⟩,rfl⟩ := ins.surjective x
    simp only [machine,Equiv.symm_apply_apply] at hm
    rcases (lineShape R j).1 with s|s|s <;> simp [s,pairSign,pairMono,pairPlus] at hm <;> omega
  · intro x f eq
    obtain ⟨⟨e,j⟩,rfl⟩ := ins.surjective x
    obtain ⟨rfl,rfl⟩ := (via e j f).mp eq
    refine ⟨e.property,fun d => ?_⟩
    simpa [machine,line] using signSpec d
  · intro e he
    refine ⟨ins (⟨e,he⟩,.inl 4),(via _ _ _).mpr ⟨rfl,rfl⟩,?_⟩
    intro x hx
    obtain ⟨⟨f,j⟩,rfl⟩ := ins.surjective x
    obtain ⟨rfl,eq⟩ := (via f j e).mp hx
    congr 2
    exact Subtype.ext eq
lemma sizeMachine {n} (G : Finset (Edge n)) (k l : ℕ) (hk : k ≤ 2*l) :
    numH G k ≤ 64*(G.card+1)*(l+1)^2 ∧ numJ G k ≤ 64*(G.card+1)*(l+1)^2 := by
  simp only [numH,numJ,Node,Instruction,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,Fintype.card_coe]
  have s : k*k ≤ (2*l)*(2*l) := Nat.mul_le_mul hk hk
  constructor <;> apply Nat.le_trans (Nat.mul_le_mul_left G.card (show _ ≤ 64*(l+1)^2 by nlinarith)) <;> nlinarith
end PEqualNP.Outside.L_lib_2910_aux

namespace PEqualNP.Outside.L_lib_2910_aux
noncomputable def productCount {n} (G : Finset (Edge n)) (K : Finset (Fin n)) (m : ℕ) (A : Finset (Edge n)) (x : Word n) :=
  ∏ e : ↥G, stateNum m (x (tailV K e.val)) (x (headV K e.val)) (decide (e.val∈A))
lemma bestSet {n} (A : Finset (Edge n)) : ∃ K : Finset (Fin n),
    (∀ e∈A,e.val.1∉K ∨ e.val.2∉K) ∧ K.card=alpha A := by
  classical
  let family := (Finset.univ : Finset (Finset (Fin n))).filter (fun S => ∀ e∈A,e.val.1∉S ∨ e.val.2∉S)
  have empty : (∅ : Finset (Fin n))∈family := by simp [family]
  obtain ⟨K,mem,large⟩ := family.exists_max_image Finset.card ⟨_,empty⟩
  exact ⟨K,(Finset.mem_filter.mp mem).2,le_antisymm (Finset.le_sup (f:=Finset.card) mem) (Finset.sup_le large)⟩
lemma goodFactor (m : ℕ) (a b q : Bool) :
    (0 < stateNum m a b q ↔ (q=true → a=false ∨ b=false)) ∧
    ((q=true → a=false ∨ b=false) → stateNum m a b q ≡ 1 [MOD m]) := by
  cases a <;> cases b <;> cases q <;> simp [stateNum,Nat.ModEq]
lemma oriented {n} (K : Finset (Fin n)) (x : Word n) (e : Edge n) :
    x (tailV K e)=false ∨ x (headV K e)=false ↔ x e.val.1=false ∨ x e.val.2=false := by
  by_cases h : e.val.2∈K <;> simp [tailV,headV,h,or_comm]
lemma productProps {n} (G : Finset (Edge n)) (K : Finset (Fin n)) (m : ℕ) (hm : 2 ≤ m)
    (A : Finset (Edge n)) (sub : A ⊆ G) (x : Word n) :
    (0 < productCount G K m A x ↔ ind A x) ∧ (ind A x → productCount G K m A x % m=1) := by
  classical
  let ok (e : ↥G) := decide (e.val∈A)=true → x (tailV K e.val)=false ∨ x (headV K e.val)=false
  have bridge : (∀ e,ok e) ↔ ind A x := by
    constructor
    · intro h e hm
      exact (oriented ..).mp (h ⟨e,sub hm⟩ (by simp [hm]))
    · intro h e hclosed
      exact (oriented ..).mpr (h e.val (of_decide_eq_true hclosed))
  constructor
  · rw [←bridge]
    unfold productCount
    simp only [Nat.pos_iff_ne_zero,Finset.prod_ne_zero_iff,Finset.mem_univ,true_implies]
    exact forall_congr' (fun e => (Nat.pos_iff_ne_zero.symm.trans (goodFactor ..).1))
  · intro h
    have congr : productCount G K m A x ≡ 1 [MOD m] :=
      Nat.ModEq.prod_one (fun e _ => (goodFactor ..).2 (bridge.mpr h e))
    simpa only [Nat.ModEq,Nat.mod_eq_of_lt (show 1 < m by omega)] using congr
lemma wordLower {n} (G : Finset (Edge n)) (K : Finset (Fin n)) (m : ℕ) (A : Finset (Edge n))
    (indK : ∀ e∈A,e.val.1∉K ∨ e.val.2∉K) :
    2^K.card ≤ (retained (productCount G K m) A).card := by
  classical
  let ext (f : ↥K → Bool) (i : Fin n) := if hi : i∈K then f ⟨i,hi⟩ else false
  have inSet (f : ↥K → Bool) : ext f ∈ retained (productCount G K m) A := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,Finset.prod_congr rfl ?_⟩
    intro e _
    by_cases hit : e.val∈A
    · have out : headV K e.val ∉ K := by
        rcases indK e.val hit with l|r
        · by_cases z : e.val.val.2∈K <;> simp [headV,z,l]
        · simp [headV,r]
      simp [ext,out,stateNum]
    · simp [hit]
  let F (f : ↥K → Bool) : ↥(retained (productCount G K m) A) := ⟨_,inSet f⟩
  have inj : Function.Injective F := by
    intro f g h
    funext i
    have eq := congrArg (fun s : ↥(retained (productCount G K m) A) => s.val i.val) h
    simpa [F,ext,i.property] using eq
  simpa using Fintype.card_le_of_injective F inj
end PEqualNP.Outside.L_lib_2910_aux

namespace PEqualNP.Outside.L_lib_2910_aux
lemma fiberProduct {n k} (G : Finset (Edge n)) (K : Finset (Fin n)) (R : Fin k → Fin k → Prop)
    (A : Finset (Edge n)) (x : Word n) :
    (fiber (machine G K R) A x).card=productCount G K (Nat.card (Ideal R)) A x := by
  rw [←Fintype.card_coe,←Nat.card_eq_fintype_card,Nat.card_congr (allEquiv ..),Nat.card_pi]
  exact Finset.prod_congr rfl (fun e _ => localCard ..)
lemma upperFrom {n p q} (D : Layout n p q) (G A : Finset (Edge n)) (hA : A ⊆ G) (N : Finset (Edge n) → Word n → ℕ)
    (pos : ∀ B,B ⊆ G → ∀ x,0 < N B x ↔ ind B x)
    (two : ∀ i,(D.levels i).card ≤ 2) (cap : ∀ j d,d∈D.base j → d.natAbs ≤ 1)
    (tag : ∀ j e,D.tag j=some e → e∈G ∧ ∀ d,d∈D.base j ↔ d.natAbs=1)
    (size : ∀ B,B ⊆ G → ∀ x,N B x=(fiber D B x).card) :
    (retained N A).card ≤ 2^(alpha A) := by
  classical
  have empty : (∅ : Finset (Edge n)) ⊆ G := Finset.empty_subset _
  have equal : retained N A=retained (fun B x => (fiber D B x).card) A := by
    ext x
    simp [retained,size A hA,size ∅ empty]
  rw [equal]
  apply upper D A two cap (fun j e h => (tag j e h).2)
  · intro x
    apply Finset.card_pos.mp
    rw [←size ∅ empty]
    exact (pos _ empty x).mpr (by simp [ind])
  · intro x nonempty
    apply (pos A hA x).mp
    rw [size A hA]
    exact Finset.card_pos.mpr nonempty
end PEqualNP.Outside.L_lib_2910_aux

namespace PEqualNP.Outside.L_lib_2910_aux
noncomputable def publicFiber {n p q} (D : Layout n p q) (A : Finset (Edge n)) (x : Word n) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (Finset.univ.filter (fun h : (Fin n ⊕ Fin p) → Fin 3 =>
    (∀ j,h j∈D.levels j) ∧ (∀ i,h (.inl i)=(if x i then 1 else 0)) ∧
    ∀ j, ((h (D.v j)).val : Int)-(h (D.u j)).val ∈ D.base j ∨
      (h (D.v j)=h (D.u j) ∧ ∃ e,D.tag j=some e ∧ e∉A)))
lemma publicEq {n p q} (D : Layout n p q) (A : Finset (Edge n)) (x : Word n) : publicFiber D A x=fiber D A x := by
  ext h
  simp [publicFiber,memFiber,fits,bitHeight,pairOK,delta]
  intro _ _ _
  apply forall_congr'
  intro i
  cases eq : x i <;> simp [eq]
end PEqualNP.Outside.L_lib_2910_aux

open PEqualNP.Outside.L_lib_2910_aux

theorem PEqualNP.Outside.L_lib_2910 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n m : Nat, 2 ≤ m →
  let T := Fin n
  let X := T → Bool
  let Edge := {ij : T × T // ij.1 < ij.2}
  ∀ G : Finset Edge,
    let ind := fun (A : Finset Edge) (x : X) =>
      ∀ e ∈ A, x e.val.1 = false ∨ x e.val.2 = false
    let alpha := fun (A : Finset Edge) =>
      ((Finset.univ : Finset (Finset T)).filter (fun S =>
        ∀ e ∈ A, e.val.1 ∉ S ∨ e.val.2 ∉ S)).sup Finset.card
    let stay := fun (N : Finset Edge → X → Nat) (A : Finset Edge) =>
      ((Finset.univ : Finset X).filter (fun x => N A x = N ∅ x)).card
    let modular := fun (N : Finset Edge → X → Nat) =>
      ∀ A, A ⊆ G → ∀ x, ind A x → N A x % m = 1
    let host := fun (small : Bool) (N : Finset Edge → X → Nat) =>
      (∀ A, A ⊆ G → ∀ x, (0 < N A x ↔ ind A x)) ∧
      ∃ p q : Nat,
        let V := T ⊕ Fin p
        let cap := 64*(G.card+1)*(Nat.log2 m+1)^2
        ∃ (levels : V → Finset (Fin 3)) (u v : Fin q → V)
          (base : Fin q → Finset Int) (tag : Fin q → Option Edge),
          (∀ j, (levels j).card ≤ 2) ∧ (∀ j d, d ∈ base j → d.natAbs ≤ 1) ∧
          (∀ j e, tag j = some e → e ∈ G ∧ ∀ d, d ∈ base j ↔ d.natAbs = 1) ∧
          (small = true → p ≤ cap ∧ q ≤ cap ∧ ∀ e ∈ G, ∃! j, tag j = some e) ∧
          ∀ A, A ⊆ G → ∀ x, N A x =
            (Finset.univ.filter (fun h : V → Fin 3 =>
              (∀ j, h j ∈ levels j) ∧ (∀ i, h (.inl i) = (if x i then 1 else 0)) ∧
              ∀ j, ((h (v j)).val : Int)-(h (u j)).val ∈ base j ∨
                (h (v j) = h (u j) ∧ ∃ e, tag j = some e ∧ e ∉ A))).card
    ∀ A : Finset Edge, A ⊆ G →
      (∀ N, host false N → stay N A ≤ 2^(alpha A)) ∧
      ∃ N, host true N ∧ modular N ∧ stay N A = 2^(alpha A)) := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  intro n m hm
  dsimp only
  intro G A ha
  have af : (Finset.univ.filter (fun S : Finset (Fin n) => ∀ e∈A,e.val.1∉S ∨ e.val.2∉S)).sup Finset.card=alpha A := by
    unfold alpha
    congr 1
    ext S
    simp
  have sf (N : Finset (Edge n) → Word n → ℕ) :
      (Finset.univ.filter (fun x : Word n => N A x=N ∅ x))=retained N A := by
    ext x
    simp [retained]
  rw [af]
  constructor
  · rintro N ⟨positive,p,q,levels,u,v,base,tag,two,cap,tags,_,size⟩
    let D : Layout n p q := ⟨levels,u,v,base,tag⟩
    rw [sf]
    apply upperFrom D G A ha N positive two cap tags
    intro B sub x
    rw [← publicEq]
    exact size B sub x
  · obtain ⟨K,good,maximal⟩ := bestSet A
    obtain ⟨k,small,R,count⟩ := posetCount m (lt_of_lt_of_le Nat.zero_lt_two hm)
    let D := machine G K R
    let N := productCount G K m
    have size (B : Finset (Edge n)) (x : Word n) : N B x=(fiber D B x).card := by
      simpa only [N,D,count] using (fiberProduct G K R B x).symm
    obtain ⟨two,cap,tags,uniq⟩ := validMachine G K R
    have pos := fun B sub x => (productProps G K m hm B sub x).1
    refine ⟨N,⟨pos,numH G k,numJ G k,D.levels,D.u,D.v,D.base,D.tag,two,cap,tags,?_,?_⟩,?_,?_⟩
    · exact fun _ => ⟨(sizeMachine G k _ small).1,(sizeMachine G k _ small).2,uniq⟩
    · intro B _ x
      exact (size B x).trans (congrArg Finset.card (publicEq D B x).symm)
    · exact fun B sub x => (productProps G K m hm B sub x).2
    · rw [sf]
      apply le_antisymm (upperFrom D G A ha N pos two cap tags (fun B _ x => size B x))
      rw [← maximal]
      exact wordLower G K m A good

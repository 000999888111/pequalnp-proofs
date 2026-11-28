import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1748
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover

abbrev Fn (X : Type) := X → Bool

def wires (g : List Gate) (r : List Bool) : List Bool := (Circuit.mk g 0).wires r

def valid (n : ℕ) (g : List Gate) : Prop :=
  FanInTwo ⟨g,0⟩ ∧ ReadsBack n ⟨g,0⟩

def holds {X : Type} (n : ℕ) (raw : X → List Bool) (g : List Gate) (f : Fn X) : Prop :=
  ∃ i < n + g.length, ∀ z, (wires g (raw z)).getD i false = f z

def Build {X : Type} (S : Set (Fn X)) (c : ℕ) (T : Set (Fn X)) : Prop :=
  ∀ n (raw : X → List Bool), (∀ z, (raw z).length = n) →
  ∀ g, valid n g → (∀ f ∈ S, holds n raw g f) →
  ∃ v : List Gate, valid n (g ++ v) ∧ v.length ≤ c ∧ ∀ f ∈ T, holds n raw (g ++ v) f

lemma wires_add (g l : List Gate) (r : List Bool) :
    wires (g ++ l) r = wires l (wires g r) := List.foldl_append

lemma wires_step (g : Gate) (r : List Bool) :
    wires [g] r = r ++ [g.op.eval (g.inputs.map (fun i => r.getD i false))] := rfl

lemma wires_grow (l : List Gate) (r : List Bool) : ∃ w, wires l r = r ++ w ∧ w.length = l.length := by
  induction l generalizing r with
  | nil => exact ⟨[], by simp [wires,Circuit.wires], rfl⟩
  | cons h t ih =>
    change ∃ w, wires t (wires [h] r) = r ++ w ∧ w.length = (h::t).length
    obtain ⟨tail,ht,hs⟩ := ih (wires [h] r)
    refine ⟨h.op.eval (h.inputs.map (fun i => r.getD i false)) :: tail, ?_, ?_⟩
    · rw [ht,wires_step,List.append_assoc]; rfl
    · simp [hs]

lemma wires_len (g : List Gate) (r : List Bool) : (wires g r).length = r.length+g.length := by
  obtain ⟨a,h,e⟩ := wires_grow g r
  simp [h,e]

lemma holds_keep {X n r g f} (hr : ∀ z : X, (r z).length=n) (h : holds n r g f) (v : List Gate) :
    holds n r (g++v) f := by
  obtain ⟨i,hi,eval⟩ := h
  refine ⟨i,by simp only [List.length_append]; omega,?_⟩
  intro z
  obtain ⟨tail,ht,_⟩ := wires_grow v (wires g (r z))
  rw [wires_add,ht,List.getD_append _ _ _ _ (by simpa [wires_len, hr] using hi)]
  exact eval z

lemma existing {X} {S T : Set (Fn X)} (h : T ⊆ S) : Build S 0 T := by
  intro n r hr g vg hg
  exact ⟨[],by simpa using vg,by simp,fun f hf => by simpa using hg f (h hf)⟩

lemma Build.adapt {X} {S T S' T' : Set (Fn X)} {c e} (p : Build S c T)
    (src : S ⊆ S') (bound : c ≤ e) (dst : T' ⊆ T) : Build S' e T' := by
  intro n r hr g vg hg
  obtain ⟨v,hv,hc,ht⟩ := p n r hr g vg (fun f hf => hg f (src hf))
  exact ⟨v,hv,hc.trans bound,fun f hf => ht f (dst hf)⟩

lemma Build.keep {X} {S T : Set (Fn X)} {c} (p : Build S c T) : Build S c (S ∪ T) := by
  intro n r hr g vg hg
  obtain ⟨v,hv,hc,ht⟩ := p n r hr g vg hg
  refine ⟨v,hv,hc,?_⟩
  rintro f (h | h)
  · exact holds_keep hr (hg f h) v
  · exact ht f h

lemma Build.seq {X} {S A B : Set (Fn X)} {c e} (p : Build S c A) (q : Build A e B) : Build S (c+e) B := by
  intro n r hr g vg hg
  obtain ⟨v,hv,hc,ht⟩ := p n r hr g vg hg
  obtain ⟨w,hw,he,hb⟩ := q n r hr (g++v) hv ht
  refine ⟨v++w, by simpa [List.append_assoc] using hw, by simp only [List.length_append]; omega, ?_⟩
  exact fun f hf => by simpa [List.append_assoc] using hb f hf

lemma Build.together {X} {S A B : Set (Fn X)} {c e} (p : Build S c A) (q : Build S e B) :
    Build S (c+e) (A∪B) := by
  intro n r hr g vg hg
  obtain ⟨v,hv,hc,ht⟩ := p.keep n r hr g vg hg
  obtain ⟨w,hw,he,hb⟩ := q n r hr (g++v) hv (fun f h => ht f (Or.inl h))
  refine ⟨v++w, by simpa [List.append_assoc] using hw, by simp only [List.length_append]; omega, ?_⟩
  rintro f (h | h)
  · simpa [List.append_assoc] using holds_keep hr (ht f (Or.inr h)) w
  · simpa [List.append_assoc] using hb f h

lemma oneGate {X n r g} (hr : ∀ z : X, (r z).length=n) (vg : valid n g) (h : Gate)
    (allowed : h.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ h.inputs.length≤2)
    (back : ∀ i ∈ h.inputs, i < n+g.length) :
    valid n (g++[h]) ∧ holds n r (g++[h]) (fun z => h.op.eval (h.inputs.map (fun i => (wires g (r z)).getD i false))) := by
  constructor
  · constructor
    · intro x hx
      change x ∈ g++[h] at hx
      rcases List.mem_append.1 hx with hx | hx
      · exact vg.1 x hx
      · simp only [List.mem_singleton] at hx
        subst x; exact allowed
    · intro j hj i hi
      change j < (g++[h]).length at hj
      change i ∈ ((g++[h]).getD j ⟨.or,[]⟩).inputs at hi
      by_cases hlt : j < g.length
      · rw [List.getD_append _ _ _ _ hlt] at hi
        exact vg.2 j hlt i hi
      · have eq : j = g.length := by simp only [List.length_append,List.length_singleton] at hj; omega
        subst j
        rw [List.getD_append_right _ _ _ _ le_rfl,Nat.sub_self] at hi
        exact back i hi
  · refine ⟨n+g.length, by simp,?_⟩
    intro z
    rw [wires_add,wires_step,List.getD_append_right _ _ _ _ (by simp [wires_len,hr]),wires_len,hr]
    simp

lemma binary {X} {S : Set (Fn X)} (d : Bool) {a b : Fn X} (ha : a∈S) (hb : b∈S) :
    Build S 1 {fun z => bif d then (a z || b z) else (a z && b z)} := by
  intro n r hr g vg hg
  obtain ⟨i,hi,ei⟩ := hg a ha
  obtain ⟨j,hj,ej⟩ := hg b hb
  let op : GateOp := bif d then .or else .and
  let q : Gate := ⟨op,[i,j]⟩
  have good := oneGate hr vg q (by cases d <;> simp [q,op]) (by
    intro k hk; change k ∈ [i,j] at hk; simp at hk; rcases hk with rfl | rfl <;> assumption)
  refine ⟨[q],good.1,le_rfl,?_⟩
  rintro f (rfl : f = _)
  convert good.2 using 2
  simp only [List.getD_eq_getElem?_getD] at ei ej
  cases d <;> simp [q,op,GateOp.eval,ei,ej]

lemma invert {X} {S : Set (Fn X)} {a : Fn X} (ha : a∈S) : Build S 1 {fun z => !(a z)} := by
  intro n r hr g vg hg
  obtain ⟨i,hi,ei⟩ := hg a ha
  let q : Gate := ⟨.not,[i]⟩
  have good := oneGate hr vg q (by simp [q]) (by intro k hk; have e : k=i := List.mem_singleton.mp hk; omega)
  refine ⟨[q],good.1,le_rfl,?_⟩
  rintro f (rfl : f = _)
  convert good.2 using 2
  simp only [List.getD_eq_getElem?_getD] at ei
  simp [q,GateOp.eval,ei]

def allMade {X I : Type} (s : Finset I) (P : I → Set (Fn X)) : Set (Fn X) :=
  {f | ∃ i∈s, f∈P i}

lemma buildMany {X I : Type} {S : Set (Fn X)} (s : Finset I) (P : I → Set (Fn X)) (c : ℕ)
    (each : ∀ i ∈ s, Build S c (P i)) : Build S (s.card*c) (allMade s P) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [allMade] using (existing (S := S) (T := ∅) (Set.empty_subset _))
  | @insert i u hi ih =>
    have a := each i (Finset.mem_insert_self i u)
    have b := ih (fun j hj => each j (Finset.mem_insert_of_mem hj))
    apply (a.together b).adapt (Set.Subset.rfl) (by rw [Finset.card_insert_of_notMem hi,Nat.succ_mul]; omega)
    rintro f ⟨j,hj,hf⟩
    rcases Finset.mem_insert.1 hj with rfl | h
    · exact Or.inl hf
    · exact Or.inr ⟨j,h,hf⟩


lemma ceil_index {v d w : ℕ} (hv : v<w) (hd : 0<d) : v/d < (w+d-1)/d := by
  have hs : v+d ≤ w+d-1 := by omega
  have h : (v+d)/d ≤ (w+d-1)/d := Nat.div_le_div_right hs
  rw [Nat.add_div_right _ hd] at h
  omega

lemma cut_address (z off len i : ℕ) :
    (decide (z / 2^off % 2^(len+1) = i)) =
      ((decide (z / 2^(off+1) % 2^len = i/2)) &&
        (if i%2=1 then z.testBit off else !(z.testBit off))) := by
  have hb := Nat.mod_lt (z/2^off) (by decide : 0<2)
  have hc := Nat.mod_lt i (by decide : 0<2)
  have hi' := Nat.mod_add_div i 2
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.pow_succ 2 off, ← Nat.div_div_eq_div_mul]
  rw [show 2^(len+1) = 2*2^len by rw [Nat.pow_succ,Nat.mul_comm], Nat.mod_mul]
  split <;> rename_i e <;> apply Bool.eq_iff_iff.mpr <;> simp <;> omega

def family {X} (n : ℕ) (f : ℕ → Fn X) : Set (Fn X) := {y | ∃ i<n, y=f i}

lemma family_mem {X n} (f : ℕ → Fn X) {i : ℕ} (hi : i<n) : f i ∈ family n f := ⟨i,hi,rfl⟩

lemma buildRange {X} {S : Set (Fn X)} (n c : ℕ) (f : ℕ → Fn X)
    (one : ∀ i<n, Build S c {f i}) : Build S (n*c) (family n f) := by
  apply (buildMany (Finset.range n) (fun i => {f i}) c (fun i hi => one i (Finset.mem_range.mp hi))).adapt
    (Set.Subset.rfl) (by simp)
  rintro y ⟨i,hi,rfl⟩
  exact ⟨i,Finset.mem_range.mpr hi,rfl⟩

def addr {X} (z : X → ℕ) (off len i : ℕ) : Fn X := fun x => decide (z x / 2^off % 2^len = i)

lemma addresses {X} (z : X → ℕ) (t : ℕ) {S : Set (Fn X)} (tt : (fun _ => true) ∈ S)
    (pos : ∀ i<t, (fun x => (z x).testBit i) ∈ S)
    (neg : ∀ i<t, (fun x => !((z x).testBit i)) ∈ S)
    (len off : ℕ) (fits : off+len ≤ t) : Build S (2*2^len) (family (2^len) (addr z off len)) := by
  induction len generalizing off with
  | zero =>
    apply (existing (S := S) (T := family (2^0) (addr z off 0)) ?_).adapt (Set.Subset.rfl) (by decide) (Set.Subset.rfl)
    rintro f ⟨i,hi,rfl⟩
    have e : i=0 := by simpa using hi
    subst i
    have ht : addr z off 0 0 = fun _ => true := by funext x; simp [addr, Nat.mod_one]
    rw [ht]; exact tt
  | succ len ih =>
    let A := family (2^len) (addr z (off+1) len)
    have saved := (ih (off+1) (by omega)).keep
    have all : Build (S∪A) (2^(len+1)*1) (family (2^(len+1)) (addr z off (len+1))) := by
      apply buildRange
      intro i hi
      have hind : i/2 < 2^len := (Nat.div_lt_iff_lt_mul (by decide : 0<2)).2 (by simpa [Nat.pow_succ] using hi)
      have a : addr z (off+1) len (i/2) ∈ S∪A := Or.inr (family_mem _ hind)
      let v : Fn X := if i%2=1 then fun x => (z x).testBit off else fun x => !((z x).testBit off)
      have b : v ∈ S∪A := by
        left; unfold v; split <;> first | exact pos off (by omega) | exact neg off (by omega)
      have eq : addr z off (len+1) i = fun x => addr z (off+1) len (i/2) x && v x := by
        funext x
        unfold addr v
        rw [cut_address _ _ _ _]
        split <;> rfl
      rw [eq]
      exact binary false a b
    apply (saved.seq all).adapt (Set.Subset.rfl) ?_ (Set.Subset.rfl)
    simp [Nat.pow_succ]; omega

def atom {X} (index : X → ℕ) (v : ℕ) : Fn X := fun x => decide (index x = v)
def hit {X} (index : X → ℕ) (s : Finset ℕ) : Fn X := fun x => decide (index x ∈ s)
def subsets {X} (index : X → ℕ) (s : Finset ℕ) : Set (Fn X) :=
  {f | ∃ q : Finset ℕ, q ⊆ s ∧ f = hit index q}

lemma allSubsets {X} (index : X → ℕ) {S : Set (Fn X)} (ff : (fun _ => false) ∈ S)
    (s : Finset ℕ) (atoms : ∀ i∈s, atom index i ∈ S) : Build S (2^s.card) (subsets index s) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    apply (existing (S := S) (T := subsets index ∅) ?_).adapt (Set.Subset.rfl) (Nat.zero_le _) (Set.Subset.rfl)
    rintro f ⟨q,hq,rfl⟩
    have e : q=∅ := Finset.subset_empty.mp hq
    subst q
    have ht : hit index ∅ = fun _ => false := by funext x; simp [hit]
    rw [ht]; exact ff
  | @insert i u hi ih =>
    let A := subsets index u
    have pre := (ih (fun a ha => atoms a (Finset.mem_insert_of_mem ha))).keep
    have add : ∀ q ∈ u.powerset, Build (S∪A) 1 {hit index (insert i q)} := by
      intro q hq
      have av : atom index i ∈ S∪A := Or.inl (atoms i (Finset.mem_insert_self _ _))
      have bv : hit index q ∈ S∪A := Or.inr ⟨q,Finset.mem_powerset.mp hq,rfl⟩
      have eq : hit index (insert i q) = fun x => atom index i x || hit index q x := by
        funext x; simp [atom,hit,Finset.mem_insert]
      rw [eq]
      exact binary true av bv
    have ext := (buildMany u.powerset (fun q => {hit index (insert i q)}) 1 add).keep
    apply (pre.seq ext).adapt (Set.Subset.rfl) (by simp [Finset.card_insert_of_notMem hi,Nat.pow_succ]; omega) ?_
    rintro f ⟨q,hq,rfl⟩
    by_cases hiq : i∈q
    · right
      refine ⟨q.erase i, Finset.mem_powerset.mpr ?_, ?_⟩
      · intro j hj
        rcases Finset.mem_erase.mp hj with ⟨hji,hj⟩
        exact (Finset.mem_insert.mp (hq hj)).resolve_left hji
      · simp [Finset.insert_erase hiq]
    · left; right
      refine ⟨q,fun j hj => ?_,rfl⟩
      exact (Finset.mem_insert.mp (hq hj)).resolve_left (fun h => hiq (h ▸ hj))

def block (b d : ℕ) : Finset ℕ := (Finset.range d).image (fun i => b*d+i)
def bank {X} (index : X → ℕ) (g d : ℕ) : Set (Fn X) :=
  allMade (Finset.range g) (fun b => subsets index (block b d))

lemma cached {X} (index : X → ℕ) (width g d : ℕ) {S : Set (Fn X)}
    (bounded : ∀ x, index x < width) (ff : (fun _ => false)∈S)
    (known : ∀ i<width, atom index i ∈ S) : Build S (g*2^d) (bank index g d) := by
  apply (buildMany (Finset.range g) (fun b => subsets index (block b d)) (2^d) ?_).adapt
    (Set.Subset.rfl) (by simp) (Set.Subset.rfl)
  intro b hb
  apply (allSubsets index ff (block b d) ?_).adapt (Set.Subset.rfl) ?_ (Set.Subset.rfl)
  · intro i _
    by_cases hi : i<width
    · exact known i hi
    · have e : atom index i = fun _ => false := by
        funext x; simp [atom, show index x ≠ i by have := bounded x; omega]
      rw [e]; exact ff
  · have h : (block b d).card ≤ d := (Finset.card_image_le).trans_eq (Finset.card_range d)
    exact Nat.pow_le_pow_right (by decide) h



def foldOr {X} (f : ℕ → Fn X) (n : ℕ) : Fn X := fun z => (List.range n).any (fun i => f i z)

lemma foldOr_spec {X} (f : ℕ → Fn X) (n : ℕ) (z : X) :
    foldOr f n z = true ↔ ∃ i<n, f i z = true := by
  simp [foldOr,List.any_eq_true]

lemma foldOr_next {X} (f : ℕ → Fn X) (n : ℕ) :
    foldOr f (n+1) = fun z => foldOr f n z || f n z := by
  funext x; simp [foldOr,List.range_succ,List.any_append]

lemma foldBuild {X} {S : Set (Fn X)} (f : ℕ→Fn X) (n : ℕ) (hn : 0<n)
    (known : ∀ i<n, f i ∈ S) : Build S (n-1) {foldOr f n} := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      apply existing
      rintro f' (rfl : f'= _)
      have eq : foldOr f 1 = f 0 := by funext z; simp [foldOr,List.range_succ]
      rw [eq]; exact known 0 (by decide)
    | succ k =>
      have first := (ih (by omega) (fun i hi => known i (by omega))).keep
      have h1 : foldOr f (k+1) ∈ S ∪ {foldOr f (k+1)} := Or.inr rfl
      have h2 : f (k+1) ∈ S ∪ {foldOr f (k+1)} := Or.inl (known _ (by omega))
      rw [foldOr_next f (k+1)]
      exact (first.seq (binary true h1 h2)).adapt (Set.Subset.rfl) (by omega) (Set.Subset.rfl)

lemma lowTable {X} {S : Set (Fn X)} (index : X → ℕ) (g d : ℕ)
    (hd : 0<d) (hg : 0<g) (indexGroup : ∀ z, index z / d < g)
    (haveBank : bank index g d ⊆ S) (F : ℕ → Bool) :
    Build S (g-1) {fun z => F (index z)} := by
  classical
  let choice := fun b => (block b d).filter (fun j => F j = true)
  let terms := fun b => hit index (choice b)
  have hterms : ∀ b<g, terms b ∈ S := by
    intro b hb
    exact haveBank ⟨b,Finset.mem_range.mpr hb,choice b,Finset.filter_subset _ _,rfl⟩
  have e : foldOr terms g = fun z => F (index z) := by
    funext z; apply Bool.eq_iff_iff.mpr
    rw [foldOr_spec]
    constructor
    · rintro ⟨b,_,hz⟩
      have hb : index z ∈ choice b := of_decide_eq_true hz
      exact (Finset.mem_filter.mp hb).2
    · intro hz
      refine ⟨index z/d,indexGroup z,?_⟩
      change decide (index z ∈ choice (index z/d)) = true
      apply decide_eq_true
      refine Finset.mem_filter.mpr ⟨?_,hz⟩
      refine Finset.mem_image.mpr ⟨index z %d,Finset.mem_range.mpr (Nat.mod_lt _ hd),?_⟩
      rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
  rw [← e]
  exact foldBuild terms g hg hterms

def term {X} (high low : X → ℕ) (F : ℕ → ℕ → Bool) (h : ℕ) : Fn X :=
  fun z => decide (high z=h) && F h (low z)

lemma tableBuild {X} {S : Set (Fn X)} (high low : X → ℕ) (g d : ℕ) (hd : 0<d)
    (hg : 0<g) (group : ∀ z, low z/d<g) (banks : bank low g d ⊆ S)
    (ff : (fun _ => false)∈S) (F : ℕ→ℕ→Bool) (H : ℕ)
    (address : ∀ i<H, atom high i ∈ S) :
    Build S (H*(g+1)) {foldOr (term high low F) H} := by
  induction H with
  | zero =>
    simp only [Nat.zero_mul]
    apply existing
    rintro f (rfl : f = _)
    have eq : foldOr (term high low F) 0 = fun _ => false := by funext z; rfl
    rw [eq]; exact ff
  | succ h ih =>
    have head := ih (fun i hi => address i (by omega))
    let a : Fn X := fun z => F h (low z)
    have selected : Build S (g-1) {a} := lowTable low g d hd hg group banks (F h)
    have left : atom high h ∈ S∪{a} := Or.inl (address h (by omega))
    have right : a ∈ S∪{a} := Or.inr rfl
    have made : Build S (g-1+1) {term high low F h} := selected.keep.seq (binary false left right)
    have both := head.together made
    let A := foldOr (term high low F) h
    let B := term high low F h
    have pr : A ∈ ({A}∪{B} : Set (Fn X)) := Or.inl rfl
    have nx : B ∈ ({A}∪{B} : Set (Fn X)) := Or.inr rfl
    rw [foldOr_next]
    exact (both.seq (binary true pr nx)).adapt (Set.Subset.rfl) (by rw [Nat.succ_mul]; omega) (Set.Subset.rfl)

lemma tableValue {X} (high low : X → ℕ) (F : ℕ→ℕ→Bool) (z : X) {H} (h : high z<H) :
    foldOr (term high low F) H z = F (high z) (low z) := by
  apply Bool.eq_iff_iff.mpr; rw [foldOr_spec]
  constructor
  · rintro ⟨i,_,eq⟩
    have both : high z=i ∧ F i (low z) = true := by simpa [term] using eq
    obtain ⟨he,v⟩ := both
    simpa only [he] using v
  · intro yes
    exact ⟨high z,h,by simp [term,yes]⟩


open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

def starts {X} (z : X→ℕ) (t : ℕ) : Set (Fn X) :=
  family t (fun i x => (z x).testBit i) ∪ ({fun _ => false} ∪ {fun _ => true})

def rawBits {X} (z : X→ℕ) (t : ℕ) (x : X) : List Bool :=
  List.ofFn (fun i : Fin t => (z x).testBit i.val) ++ [false,true]

lemma rawLength {X} (z : X→ℕ) (t : ℕ) (x : X) : (rawBits z t x).length = t+2 := by simp [rawBits]

lemma sourceBits {X} (z : X→ℕ) (t : ℕ) :
    ∀ f∈starts z t, holds (t+2) (rawBits z t) [] f := by
  rintro f (h | h)
  · obtain ⟨i,hi,rfl⟩ := h
    refine ⟨i,by simp; omega,?_⟩
    intro x
    let ls := List.ofFn (fun j : Fin t => (z x).testBit j.val)
    change (ls++[false,true]).getD i false = _
    have hh : i<ls.length := by simpa [ls] using hi
    rw [List.getD_append _ _ _ _ hh,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hh]
    simp [ls]
  · rcases h with (rfl : f = _) | (rfl : f = _)
    · refine ⟨t,by simp,?_⟩
      intro x
      change ((List.ofFn (fun i : Fin t => (z x).testBit i.val))++[false,true]).getD t false = false
      rw [List.getD_append_right _ _ _ _ (by simp)]
      simp
    · refine ⟨t+1,by simp,?_⟩
      intro x
      change ((List.ofFn (fun i : Fin t => (z x).testBit i.val))++[false,true]).getD (t+1) false = true
      rw [List.getD_append_right _ _ _ _ (by simp)]
      simp

lemma emptyValid (n : ℕ) : valid n [] := by
  constructor
  · intro g h; simp at h
  · intro j hj; simp at hj



def price (t u a d k q : ℕ) : ℕ :=
  let W := 2^u
  let V := 2^(u-a)
  let H := (k+W-1)/W
  let g := (W+d-1)/d
  let j := (V+d-1)/d
  t+2*(W+V+2^(t-u))+(g+j)*2^d+H*(g+q*j+q+1)

def tap {k q} (a : ℕ) (tags : Fin q → ℕ→Bool) (i : Fin q) : Set (Fn (Fin k)) :=
  {fun z => tags i (z.val / 2^a)}

set_option maxHeartbeats 800000 in
lemma construct (t u a d k q : ℕ) (ha : a≤u) (hu : u≤t) (hd : 0<d) (hk : k≤2^t)
    (f : Fin k → Bool) (tags : Fin q → ℕ → Bool) :
    Build (starts (fun x : Fin k => x.val) t) (price t u a d k q)
      ({f} ∪ allMade Finset.univ (tap (k := k) a tags)) := by
  classical
  let z : Fin k → ℕ := fun x => x.val
  let W := 2^u
  let V := 2^(u-a)
  let A := 2^a
  let H := (k+W-1)/W
  let g := (W+d-1)/d
  let j := (V+d-1)/d
  let low : Fin k → ℕ := fun x => z x % W
  let mid : Fin k → ℕ := fun x => (z x/A) % V
  let high : Fin k → ℕ := fun x => z x/W
  have pw : 0<W := pow_pos (by decide) _
  have pv : 0<V := pow_pos (by decide) _
  have wl (x) : low x < W := Nat.mod_lt _ pw
  have ml (x) : mid x < V := Nat.mod_lt _ pv
  have hh (x : Fin k) : high x < H := ceil_index x.isLt pw
  have bound (x : Fin k) : high x < 2^(t-u) := by
    apply (Nat.div_lt_iff_lt_mul pw).2
    have ee : 2^(t-u)*W = 2^t := by dsimp [W]; rw [← pow_add]; congr 1; omega
    rw [ee]; exact x.isLt.trans_le hk
  have wprod : A * V = W := by dsimp [A,V,W]; rw [← pow_add]; congr 1; omega
  have pg : 0<g := by simpa [g] using ceil_index (v:=0) pw hd
  have pj : 0<j := by simpa [j] using ceil_index (v:=0) pv hd
  let S := starts z t
  let negs := family t (fun i x => !((z x).testBit i))
  have flips : Build S t negs := by
    have h := buildRange (S:=S) t 1 (fun i x => !((z x).testBit i)) (fun i hi =>
      invert (Or.inl (family_mem (fun i x => (z x).testBit i) hi) : (fun x => (z x).testBit i) ∈ S))
    simpa [negs] using h
  let L := S ∪ negs
  have tru : (fun _ => true)∈ L := Or.inl (Or.inr (Or.inr rfl))
  have fal : (fun _ => false)∈ L := Or.inl (Or.inr (Or.inl rfl))
  have pos : ∀ i<t, (fun x => (z x).testBit i)∈L := fun i hi => Or.inl (Or.inl (family_mem _ hi))
  have neg : ∀ i<t, (fun x => !((z x).testBit i))∈L := fun i hi => Or.inr (family_mem _ hi)
  let U := family W (addr z 0 u)
  let M := family V (addr z a (u-a))
  let T := family (2^(t-u)) (addr z u (t-u))
  let S₁ := L ∪ ((U∪M)∪T)
  have us : Build L (2*W) U := addresses z t tru pos neg u 0 (by omega)
  have ms : Build L (2*V) M := addresses z t tru pos neg (u-a) a (by omega)
  have ts : Build L (2*2^(t-u)) T := addresses z t tru pos neg (t-u) u (by omega)
  have ab : Build S (t+2*(W+V+2^(t-u))) S₁ := by
    exact (flips.keep.seq ((us.together ms).together ts).keep).adapt
      (Set.Subset.rfl) (by omega) (Set.Subset.rfl)
  have ff₁ : (fun _ => false) ∈ S₁ := Or.inl fal
  have lowWire : ∀ i<W, atom low i ∈ S₁ := by
    intro i hi
    have eq : atom low i = addr z 0 u i := by funext x; simp [low,atom,addr,W]
    rw [eq]; exact Or.inr (Or.inl (Or.inl (family_mem _ hi)))
  have midWire : ∀ i<V, atom mid i ∈ S₁ := by
    intro i hi
    exact Or.inr (Or.inl (Or.inr (family_mem (addr z a (u-a)) hi)))
  have highWire (i : ℕ) : atom high i ∈ S₁ := by
    by_cases good : i<2^(t-u)
    · have eq : atom high i = addr z u (t-u) i := by
        funext x; simp only [atom,addr,high,W,Nat.mod_eq_of_lt (bound x)]
      rw [eq]; exact Or.inr (Or.inr (family_mem _ good))
    · have eq : atom high i = fun _ => false := by
        funext x; simp [atom,show high x≠i by have := bound x; omega]
      rw [eq]; exact ff₁
  let S₂ := S₁ ∪ (bank low g d ∪ bank mid j d)
  have bl := cached low W g d wl ff₁ lowWire
  have bm := cached mid V j d ml ff₁ midWire
  have shared : Build S (t+2*(W+V+2^(t-u))+(g+j)*2^d) S₂ := by
    apply (ab.seq (bl.together bm).keep).adapt (Set.Subset.rfl) ?_ (Set.Subset.rfl)
    rw [Nat.add_mul]
  have ff₂ : (fun _ => false) ∈ S₂ := Or.inl ff₁
  have highs : ∀ i<H, atom high i ∈ S₂ := fun i _ => Or.inl (highWire i)
  let F := fun h i => if e : h*W+i<k then f ⟨h*W+i,e⟩ else false
  have lp : Build S₂ (H*(g+1)) {foldOr (term high low F) H} := tableBuild high low g d hd pg
    (fun x => ceil_index (wl x) hd) (fun _ h => Or.inr (Or.inl h)) ff₂ F H highs
  have peq : foldOr (term high low F) H = f := by
    funext x; rw [tableValue _ _ _ _ (hh x)]
    have e : high x*W+low x = x.val := by
      dsimp [high,low,z]; rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
    simp [F,e,x.isLt]
  rw [peq] at lp
  have tg : ∀ i : Fin q, i ∈ (Finset.univ : Finset (Fin q)) → Build S₂ (H*(j+1)) (tap (k:=k) a tags i) := by
    intro i _
    let F' := fun h m => tags i (h*V+m)
    have bt : Build S₂ (H*(j+1)) {foldOr (term high mid F') H} := tableBuild high mid j d hd pj
      (fun x => ceil_index (ml x) hd) (fun _ h => Or.inr (Or.inr h)) ff₂ F' H highs
    have eq : foldOr (term high mid F') H = fun x => tags i (x.val/A) := by
      funext x; rw [tableValue _ _ _ _ (hh x)]
      change tags i (x.val/W*V+x.val/A%V) = tags i (x.val/A)
      have dh : x.val/A/V = x.val/W := by rw [Nat.div_div_eq_div_mul,wprod]
      rw [← dh]; congr 1; rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
    rw [eq] at bt
    exact bt
  have taps := buildMany Finset.univ (tap (k:=k) a tags) (H*(j+1)) tg
  apply (shared.seq (lp.together taps)).adapt (Set.Subset.rfl) ?_ (Set.Subset.rfl)
  change t+2*(W+V+2^(t-u))+(g+j)*2^d+(H*(g+1)+(Finset.univ : Finset (Fin q)).card*(H*(j+1))) ≤
    t+2*(W+V+2^(t-u))+(g+j)*2^d+H*(g+q*j+q+1)
  simp only [Finset.card_univ,Fintype.card_fin]
  exact le_of_eq (by ring)


end PEqualNP.Outside.L_lib_1748

open PEqualNP.Outside.L_lib_1748 in
theorem PEqualNP.Outside.L_lib_1748 : (∀ (t u a d k q : Nat), a ≤ u → u ≤ t → 0 < d → k ≤ 2^t →
  let W := 2^u
  let V := 2^(u-a)
  let A := 2^a
  let H := (k+W-1)/W
  let g := (W+d-1)/d
  let j := (V+d-1)/d
  let price := t + 2*(W+V+2^(t-u)) + (g+j)*2^d + H*(g+q*j+q+1)
  ∀ (f : Fin k → Bool) (tags : Fin q → Nat → Bool),
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.FanInTwo C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack (t+2) C ∧ C.size ≤ price ∧
      ∃ (payload : Fin (t+2+C.size)) (out : Fin q → Fin (t+2+C.size)),
        ∀ z : Fin k,
          let raw := List.ofFn (fun i : Fin t => z.val.testBit i.val) ++ [false,true]
          (C.wires raw).getD payload.val false = f z ∧
          ∀ i, (C.wires raw).getD (out i).val false = tags i (z.val/A)) := by
  classical
  intro t u a d k q ha hu hd hk
  dsimp only
  intro f tags
  let z : Fin k → ℕ := fun x => x.val
  let raw := rawBits z t
  have builder := construct t u a d k q ha hu hd hk f tags
  obtain ⟨g,vg,hsize,all⟩ := builder (t+2) raw (rawLength z t) [] (emptyValid _) (sourceBits z t)
  simp only [List.nil_append] at vg all
  obtain ⟨w,hw,eval⟩ := all f (Or.inl rfl)
  have outs (i : Fin q) : ∃ v : Fin (t+2+g.length),
      ∀ x : Fin k, (wires g (raw x)).getD v.val false = tags i (x.val/2^a) := by
    obtain ⟨v,hv,ev⟩ := all (fun x => tags i (x.val/2^a)) (Or.inr ⟨i,Finset.mem_univ i,rfl⟩)
    exact ⟨⟨v,hv⟩,ev⟩
  choose out correct using outs
  exact ⟨⟨g,w⟩,vg.1,vg.2,hsize,⟨w,hw⟩,out,fun x => ⟨eval x,fun i => correct i x⟩⟩

import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3077_aux

open Finset

abbrev Word (p : ℕ) := Fin p → Fin p

def parent (v : ℕ) := (v-1)/3

def edge (N : ℕ) {p : ℕ} (a b : Fin p) :=
  a.val<N ∧ b.val<N ∧ ((0<b.val ∧ parent b.val=a.val) ∨ (0<a.val ∧ parent a.val=b.val))

theorem edgeSymm {N p : ℕ} {a b : Fin p} (h : edge N a b) : edge N b a :=
  ⟨h.2.1,h.1,h.2.2.symm⟩

theorem edgeDistinct {N p : ℕ} {a b : Fin p} (h : edge N a b) : a≠b := by
  intro e
  subst b
  have f := h.2.2
  unfold parent at f
  omega

def target {p : ℕ} (E : Fin p → Fin p → Prop) (x : Word p) :=
  ∀ i, x (x i)=i ∧ (x i=i ∨ E i (x i))

def reader {p : ℕ} [NeZero p] (q : ℕ) (pos : Fin p → Fin p) (out : Word p → Prop) :=
  ∃ (start : Fin q) (stepAt : ℕ → Fin q → Fin p → Fin q) (reject : Fin q → Prop),
    ∀ x : Word p, out x ↔ reject ((List.range p).foldl
      (fun state i => stepAt i state (x (pos (Fin.ofNat p i)))) start)

def treeReads {p : ℕ} (q : ℕ) (out : Word p→Prop) :=
  ∃ (cuts : Finset (Finset (Fin p))) (tab : Finset (Fin p) → Word p → Fin q) (final : Fin q → Prop),
    (univ : Finset (Fin p))∈cuts ∧ (∀ i : Fin p,{i}∈cuts) ∧ (∀ S∈cuts,S.Nonempty) ∧
    (∀ S∈cuts,∀ T∈cuts,S⊆T ∨ T⊆S ∨ Disjoint S T) ∧
    (∀ i : Fin p,∃ f : Fin p→Fin q,∀ x, tab {i} x=f (x i)) ∧
    (∀ S∈cuts,2≤S.card → ∃ L∈cuts,∃ R∈cuts,Disjoint L R ∧ L∪R=S ∧
      ∃ combine : Fin q→Fin q→Fin q,∀ x,tab S x=combine (tab L x) (tab R x)) ∧
    ∀ x, out x ↔ final (tab univ x)

def edit {p : ℕ} (v : Fin p) (a : Fin p) (x : Word p) : Word p :=
  fun i => if i=v then a else x i

theorem tabLeafCongruence {p q : ℕ} (cuts : Finset (Finset (Fin p))) (tab : Finset (Fin p) → Word p → Fin q)
    (nonempty : ∀ S∈cuts,S.Nonempty)
    (leaves : ∀ i : Fin p,∃ f : Fin p→Fin q,∀ x, tab {i} x=f (x i))
    (joins : ∀ S∈cuts,2≤S.card → ∃ L∈cuts,∃ R∈cuts,Disjoint L R ∧ L∪R=S ∧
      ∃ combine : Fin q→Fin q→Fin q,∀ x,tab S x=combine (tab L x) (tab R x)) :
    ∀ S∈cuts,∀ x y, (∀ i∈S,x i=y i) → tab S x=tab S y := by
  intro S s x y eq
  generalize hs : S.card=k
  induction k using Nat.strong_induction_on generalizing S with
  | ind k ih =>
    have pos := card_pos.mpr (nonempty S s)
    by_cases h : k=1
    · obtain ⟨i,rfl⟩ := card_eq_one.mp (hs.trans h)
      obtain ⟨f,hf⟩ := leaves i
      rw [hf,hf,eq i (mem_singleton_self _)]
    · obtain ⟨L,l,R,r,dis,cover,f,hf⟩ := joins S s (by omega)
      have cd : L.card+R.card=S.card := by rw [←card_union_of_disjoint dis,cover]
      have lp := card_pos.mpr (nonempty L l)
      have rp := card_pos.mpr (nonempty R r)
      have lne : L.card<k := by omega
      have rne : R.card<k := by omega
      have el : ∀ i∈L,x i=y i := fun i h => eq i (cover ▸ mem_union_left _ h)
      have er : ∀ i∈R,x i=y i := fun i h => eq i (cover ▸ mem_union_right _ h)
      rw [hf,hf,ih L.card lne L l el rfl,ih R.card rne R r er rfl]

theorem treeLeafLower {p q r : ℕ} {out : Word p→Prop} (read : treeReads q out)
    (v : Fin p) (values : Fin r → Fin p)
    (distinguish : ∀ a b, a≠b → ∃ x : Word p, ¬(out (edit v (values a) x) ↔ out (edit v (values b) x))) :
    r≤q := by
  classical
  obtain ⟨cuts,tab,fin,full,leaf,ne,nest,leaves,joins,done⟩ := read
  obtain ⟨f,hf⟩ := leaves v
  have isInj : Function.Injective (fun i : Fin r => f (values i)) := by
    intro a b eq
    by_contra no
    obtain ⟨x,nox⟩ := distinguish a b no
    let X := edit v (values a) x
    let Y := edit v (values b) x
    have half (S : Finset (Fin p)) (vs : v∉S) (hs : S∈cuts) : tab S X=tab S Y := by
      apply tabLeafCongruence cuts tab ne leaves joins S hs
      intro i hi
      have e : i≠v := fun e => vs (e ▸ hi)
      simp [X,Y,edit,e]
    have eqTab : ∀ S∈cuts,tab S X=tab S Y := by
      intro S h
      generalize hs : S.card=k
      induction k using Nat.strong_induction_on generalizing S with
      | ind k ih =>
        by_cases vs : v∈S
        · by_cases s : k=1
          · obtain ⟨i,rfl⟩ := card_eq_one.mp (hs.trans s)
            have ev : v=i := mem_singleton.mp vs
            subst i
            rw [hf,hf]
            simpa [X,Y,edit] using eq
          · obtain ⟨L,l,R,r,dis,cover,g,hg⟩ := joins S h
              (by have := card_pos.mpr (ne S h); omega)
            have cd : L.card+R.card=S.card := by rw [←card_union_of_disjoint dis,cover]
            have lp := card_pos.mpr (ne L l)
            have rp := card_pos.mpr (ne R r)
            have lne : L.card<k := by omega
            have rne : R.card<k := by omega
            rw [hg,hg,ih L.card lne L l rfl,ih R.card rne R r rfl]
        · exact half S vs h
    apply nox
    change out X ↔ out Y
    rw [done X,done Y,eqTab univ full]
  simpa using Fintype.card_le_of_injective _ isInj

theorem atEdit {p : ℕ} (v a : Fin p) (x : Word p) : edit v a x v=a := by simp [edit]

theorem awayEdit {p : ℕ} {u v a : Fin p} (h : u≠v) (x : Word p) : edit v a x u=x u := by simp [edit,h]

def twoCycle {p : ℕ} (u v : Fin p) : Word p := fun i =>
  if i=u then v else if i=v then u else i

theorem twoCycleInv {p : ℕ} (u v : Fin p) : Function.Involutive (twoCycle u v) := by
  intro i
  by_cases same : u=v
  · subst v
    have h (i : Fin p) : twoCycle u u i=i := by unfold twoCycle; split <;> simp_all
    rw [h,h]
  · by_cases re : i=u
    · subst i; simp [twoCycle,Ne.symm same]
    · by_cases ee : i=v
      · subst i; simp [twoCycle,Ne.symm same]
      · simp [twoCycle,re,ee]

theorem twoCycleBij {p : ℕ} (u v : Fin p) : Function.Bijective (twoCycle u v) :=
  (twoCycleInv u v).bijective

theorem twoCycleTarget {p : ℕ} {E : Fin p→Fin p→Prop} {u v : Fin p}
    (a : E u v) (b : E v u) :
    target E (twoCycle u v) := by
  intro i
  refine ⟨twoCycleInv u v i,?_⟩
  · by_cases h : i=u
    · subst i
      exact .inr (by simpa [twoCycle] using a)
    · by_cases k : i=v
      · subst i
        exact .inr (by simpa [twoCycle,h] using b)
      · exact .inl (by simp [twoCycle,h,k])

theorem changedNotInj {p : ℕ} {x : Word p} (bij : Function.Bijective x)
    {v a : Fin p} (h : a≠x v) : ¬ Function.Injective (edit v a x) := by
  obtain ⟨w,hw⟩ := bij.2 a
  have ne : w≠v := fun e => h (e ▸ hw.symm)
  intro I
  exact ne (I (by rw [atEdit,awayEdit ne,hw]))

theorem editSame {p : ℕ} (x : Word p) (v : Fin p) : edit v (x v) x=x := by
  funext i
  by_cases h : i=v <;> simp [edit,h]

theorem targetInj {p : ℕ} {E : Fin p→Fin p→Prop} {x : Word p} (h : target E x) :
    Function.Injective x := fun a b eq => ((h a).1).symm.trans ((congrArg x eq).trans (h b).1)

theorem treeAlphabetLower {p q r : ℕ} {out F : Word p→Prop} (rd : treeReads q out)
    (v : Fin p) (values : Fin r→Fin p) (vinj : Function.Injective values)
    (targ : ∀ a b, a≠b →
      (∃ x : Word p, Function.Bijective x ∧ x v=values a ∧ out x) ∨
      ∃ x : Word p, Function.Bijective x ∧ x v=values b ∧ out x)
    (all : ∀ x, ¬ Function.Injective x → F x)
    (excluded : ∀ x,out x → ¬ F x) : r≤q := by
  apply treeLeafLower rd v values
  intro a b neq
  have forward (i j : Fin r) (ij : i≠j) {x : Word p} (bij : Function.Bijective x)
      (eq : x v=values i) (yes : out x) :
      ¬(out (edit v (values i) x) ↔ out (edit v (values j) x)) := by
    intro eqv
    have A : out (edit v (values i) x) := by rw [←eq,editSame]; exact yes
    exact excluded _ (eqv.mp A)
      (all _ (changedNotInj bij (fun e => ij (vinj (eq.symm.trans e.symm)))))
  rcases targ a b neq with ⟨x,bij,e,yes⟩ | ⟨x,bij,e,yes⟩
  · exact ⟨x,forward a b neq bij e yes⟩
  · exact ⟨x,fun h => forward b a neq.symm bij e yes h.symm⟩

theorem treeSixLower {p q N : ℕ} (size : 7≤N) (within : N≤p)
    {out F : Word p→Prop} (rd : treeReads q out)
    (covers : ∀ x, target (edge N) x → out x)
    (bad : ∀ x,¬Function.Injective x→F x)
    (excluded : ∀ x,out x→¬F x) : 6≤q := by
  let v : Fin p := ⟨1,by omega⟩
  let values : Fin 6→Fin p := fun i =>
    ⟨if i.val≤1 then i.val else if i.val=5 then 2 else i.val+2,by have := i.isLt; split <;> (try split) <;> omega⟩
  have inj : Function.Injective values := by
    intro a b e
    have av := a.isLt
    have bv := b.isLt
    have e' := congrArg Fin.val e
    change (ite (a.val≤1) a.val (ite (a.val=5) 2 (a.val+2))) =
      ite (b.val≤1) b.val (ite (b.val=5) 2 (b.val+2)) at e'
    apply Fin.ext
    split at e' <;> split at e' <;> (try split at e') <;> (try split at e') <;> omega
  apply treeAlphabetLower rd v values inj _ bad excluded
  have realize (a : Fin 6) (h : a.val≠5) :
      ∃ x : Word p, Function.Bijective x ∧ x v=values a ∧ out x := by
    refine ⟨twoCycle v (values a),twoCycleBij _ _,by simp [twoCycle],covers _ ?_⟩
    have hh := a.isLt
    have val : (values a).val = (if a.val≤1 then a.val else a.val+2) := by simp [values,h]
    by_cases c : a.val=1
    · have eq : values a=v := Fin.ext (by rw [val,c]; rfl)
      rw [eq]
      intro i
      have ii : twoCycle v v i=i := by unfold twoCycle; split <;> simp_all
      rw [ii,ii]
      exact ⟨rfl,.inl rfl⟩
    · have ee : edge N v (values a) := by
        unfold edge parent
        change 1<N ∧ (values a).val<N ∧
          ((0<(values a).val ∧ ((values a).val-1)/3=1) ∨
            (0<1 ∧ (1-1)/3=(values a).val))
        rw [val]
        split <;> omega
      exact twoCycleTarget ee (edgeSymm ee)
  intro a b neq
  by_cases ha : a.val=5
  · exact .inr (realize b (fun hb => neq (Fin.ext (ha.trans hb.symm))))
  · exact .inl (realize a ha)

def mix {p : ℕ} (S : Finset (Fin p)) (a b : Word p) : Word p :=
  fun i => if i∈S then a i else b i

theorem mixedNotInj {p : ℕ} (S : Finset (Fin p)) {a b : Word p}
    (aB : Function.Bijective a) (bB : Function.Bijective b)
    (diff : S.image a ≠ S.image b) : ¬ Function.Injective (mix S a b) := by
  intro inj
  have ha : (S.image a).card=S.card := card_image_of_injective _ aB.1
  have hb : (S.image b).card=S.card := card_image_of_injective _ bB.1
  have sub : S.image a ⊆ S.image b := by
    intro x h
    obtain ⟨i,hi,eq⟩ := mem_image.mp h
    obtain ⟨j,hj⟩ := bB.2 x
    by_cases h : j∈S
    · exact mem_image.mpr ⟨j,h,hj⟩
    · have h' : mix S a b i=mix S a b j := by simp [mix,hi,h,eq,hj]
      exact (h (inj h' ▸ hi)).elim
  exact diff (eq_of_subset_of_card_le sub (by omega))

def scan {p q : ℕ} [NeZero p] (stepAt : ℕ→Fin q→Fin p→Fin q) (pos : Fin p→Fin p)
    (xs : List ℕ) (st : Fin q) (x : Word p) : Fin q :=
  xs.foldl (fun state i => stepAt i state (x (pos (Fin.ofNat p i)))) st

theorem scanSame {p q : ℕ} [NeZero p] (f : ℕ→Fin q→Fin p→Fin q) (pos : Fin p→Fin p)
    (xs : List ℕ) (st : Fin q) (x y : Word p)
    (eq : ∀ i∈xs,x (pos (Fin.ofNat p i))=y (pos (Fin.ofNat p i))) :
    scan f pos xs st x=scan f pos xs st y := by
  induction xs generalizing st with
  | nil => rfl
  | cons i l ih =>
    have a := eq i (List.mem_cons_self ..)
    change scan f pos l (f i st (x (pos (Fin.ofNat p i)))) x =
      scan f pos l (f i st (y (pos (Fin.ofNat p i)))) y
    rw [a]
    exact ih _ (fun j hj => eq j (List.mem_cons_of_mem _ hj))

theorem scanAppend {p q : ℕ} [NeZero p] (f : ℕ→Fin q→Fin p→Fin q) (pos : Fin p→Fin p)
    (l r : List ℕ) (st : Fin q) (x : Word p) :
    scan f pos (l++r) st x=scan f pos r (scan f pos l st x) x := by simp [scan]

def positions {p : ℕ} [NeZero p] (pos : Fin p→Fin p) (xs : List ℕ) : Finset (Fin p) :=
  (xs.map (fun i => pos (Fin.ofNat p i))).toFinset

theorem positionMem {p : ℕ} [NeZero p] {pos : Fin p→Fin p} {xs : List ℕ} {i : ℕ} (h : i∈xs) :
    pos (Fin.ofNat p i)∈positions pos xs := by
  unfold positions
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨i,h,rfl⟩)

theorem rangePositionsDisjoint {p : ℕ} [NeZero p] {pos : Fin p→Fin p}
    (inj : Function.Injective pos) {l r : List ℕ} (e : l++r=List.range p) :
    Disjoint (positions pos l) (positions pos r) := by
  apply Finset.disjoint_left.mpr
  intro v hv hw
  simp only [positions,List.mem_toFinset,List.mem_map] at hv hw
  obtain ⟨a,ha,ea⟩ := hv
  obtain ⟨b,hb,eb⟩ := hw
  have ap : a<p := List.mem_range.mp (e ▸ List.mem_append_left r ha)
  have bp : b<p := List.mem_range.mp (e ▸ List.mem_append_right l hb)
  have eq := congrArg Fin.val (inj (ea.trans eb.symm))
  change a%p=b%p at eq
  rw [Nat.mod_eq_of_lt ap,Nat.mod_eq_of_lt bp] at eq
  subst b
  have nd : (l++r).Nodup := by rw [e]; exact List.nodup_range
  have dc := (List.nodup_append.mp nd).2.2
  exact dc _ ha _ hb rfl

theorem readerDisagreements {p q : ℕ} [NeZero p] {ι : Type} [Fintype ι]
    {out F : Word p→Prop} (pos : Fin p→Fin p)
    (bij : Function.Bijective pos) (rd : reader q pos out)
    (bad : ∀ x, ¬ Function.Injective x → F x) (no : ∀ x,out x→¬ F x)
    (l t : List ℕ) (e : l++t=List.range p)
    (x : ι → Word p) (xb : ∀ i,Function.Bijective (x i)) (yes : ∀ i,out (x i))
    (noTwo : ∀ a b, a≠b → (positions pos l).image (x a) ≠ (positions pos l).image (x b))
    (w : Word p) (can : ∀ a : Word p, (∀ i∈positions pos l,a i=w i) → F a) :
    Fintype.card ι+1≤q := by
  classical
  obtain ⟨start,f,reject,accept⟩ := rd
  let S := positions pos l
  let M := scan f pos l start
  have ds := rangePositionsDisjoint bij.1 e
  have agree (a b : Word p) : scan f pos l start (mix S a b)=M a := by
    apply scanSame
    intro i hi
    have p := positionMem (pos := pos) hi
    exact ite_eq_left p
  have rest (a b : Word p) (st : Fin q) : scan f pos t st (mix S a b)=scan f pos t st b := by
    apply scanSame
    intro i hi
    have h : pos (Fin.ofNat p i)∉S := fun hv => (Finset.disjoint_left.mp ds) hv (positionMem hi)
    exact ite_eq_right h
  have final (z : Word p) : out z ↔ reject (scan f pos t (M z) z) := by
    have h := accept z
    change out z ↔ reject (scan f pos (List.range p) start z) at h
    rw [←e,scanAppend] at h
    exact h
  have inj : Function.Injective (fun i : ι => M (x i)) := by
    intro a b eq
    change M (x a)=M (x b) at eq
    by_contra hab
    let c := mix S (x a) (x b)
    have h : out c := by
      apply (final c).mpr
      change reject (scan f pos t (scan f pos l start c) c)
      rw [agree,eq,rest]
      exact (final (x b)).mp (yes b)
    exact no c h (bad c (mixedNotInj S (xb a) (xb b) (noTwo a b hab)))
  have extra (a : ι) : M (x a)≠M w := by
    intro he
    let z := mix S w (x a)
    have h : out z := by
      apply (final z).mpr
      change reject (scan f pos t (scan f pos l start z) z)
      rw [agree,←he,rest]
      exact (final (x a)).mp (yes a)
    have hc : F z := can z (fun i hi => ite_eq_left hi)
    exact no z h hc
  let enc : Option ι→Fin q := fun i => i.elim (M w) (fun j => M (x j))
  have encInj : Function.Injective enc := by
    rintro (a|a) (b|b) h
    · rfl
    · exact (extra b h.symm).elim
    · exact (extra a h).elim
    · exact congrArg some (inj h)
  simpa [Nat.add_comm] using Fintype.card_le_of_injective _ encInj

def crossPairs {p : ℕ} (E : Fin p→Fin p→Prop) (S : Finset (Fin p)) (M : Finset (Fin p×Fin p)) :=
  (∀ a∈M,a.1∈S ∧ a.2∉S ∧ E a.1 a.2) ∧
  ∀ a∈M,∀ b∈M,(a.1=b.1 ∨ a.2=b.2)→a=b

noncomputable def swapPairs {p : ℕ} (M : Finset (Fin p×Fin p)) : Word p :=
  fun i => if h : ∃ a∈M,a.1=i ∨ a.2=i then
    let a := Classical.choose h
    if a.1=i then a.2 else a.1
  else i

theorem crossUnique {p : ℕ} {E : Fin p→Fin p→Prop} {S : Finset (Fin p)} {M : Finset (Fin p×Fin p)}
    (h : crossPairs E S M) {a b : Fin p×Fin p} (ha : a∈M) (hb : b∈M)
    {i : Fin p} (hi : a.1=i ∨ a.2=i) (hj : b.1=i ∨ b.2=i) : a=b := by
  rcases hi with e|e <;> rcases hj with f|f
  · exact h.2 a ha b hb (.inl (e.trans f.symm))
  · have m := (h.1 a ha).1
    rw [e,←f] at m
    exact ((h.1 b hb).2.1 m).elim
  · have m := (h.1 b hb).1
    rw [f,←e] at m
    exact ((h.1 a ha).2.1 m).elim
  · exact h.2 a ha b hb (.inr (e.trans f.symm))

theorem swapAction {p : ℕ} {E : Fin p→Fin p→Prop} {S : Finset (Fin p)} {M : Finset (Fin p×Fin p)}
    (h : crossPairs E S M) {a : Fin p×Fin p} (ha : a∈M) :
    swapPairs M a.1=a.2 ∧ swapPairs M a.2=a.1 := by
  have e₁ : ∃ z∈M,z.1=a.1 ∨ z.2=a.1 := ⟨a,ha,.inl rfl⟩
  have e₂ : ∃ z∈M,z.1=a.2 ∨ z.2=a.2 := ⟨a,ha,.inr rfl⟩
  have ne : a.1≠a.2 := fun e => (h.1 a ha).2.1 (e ▸ (h.1 a ha).1)
  have p := Classical.choose_spec e₁
  have q := Classical.choose_spec e₂
  have a₁ := crossUnique h p.1 ha p.2 (.inl rfl)
  have a₂ := crossUnique h q.1 ha q.2 (.inr rfl)
  exact ⟨by simp only [swapPairs,dite_eq_left e₁,a₁,ite_true],
    by simp only [swapPairs,dite_eq_left e₂,a₂,ite_eq_right ne]⟩

theorem swapMatching {p : ℕ} {E : Fin p→Fin p→Prop} {S : Finset (Fin p)} {M : Finset (Fin p×Fin p)}
    (h : crossPairs E S M) (sym : ∀ a b,E a b→E b a) :
    target E (swapPairs M) := by
  intro i
  by_cases b : ∃ a∈M,a.1=i ∨ a.2=i
  · obtain ⟨a,ha,eq⟩ := b
    have u := swapAction h ha
    rcases eq with e|e
    · subst i
      rw [u.1,u.2]
      exact ⟨rfl,.inr (h.1 a ha).2.2⟩
    · subst i
      rw [u.2,u.1]
      exact ⟨rfl,.inr (sym _ _ (h.1 a ha).2.2)⟩
  · have c : swapPairs M i=i := by simp [swapPairs,b]
    rw [c]
    exact ⟨c,.inl rfl⟩

theorem swapImage {p : ℕ} {E : Fin p→Fin p→Prop} {S : Finset (Fin p)} {M : Finset (Fin p×Fin p)}
    (h : crossPairs E S M) : S.image (swapPairs M) \ S = M.image Prod.snd := by
  classical
  ext i
  constructor
  · intro hi
    obtain ⟨j,hj,e⟩ := mem_image.mp (mem_sdiff.mp hi).1
    have ni := (mem_sdiff.mp hi).2
    by_cases covered : ∃ a∈M,a.1=j ∨ a.2=j
    · obtain ⟨a,ha,eq⟩ := covered
      rcases eq with q|q
      · exact mem_image.mpr ⟨a,ha,(swapAction h ha).1.symm.trans (q ▸ e)⟩
      · exact ((h.1 a ha).2.1 (q ▸ hj)).elim
    · have eq : j=i := by simpa [swapPairs,covered] using e
      exact (ni (eq ▸ hj)).elim
  · intro hi
    obtain ⟨a,ha,eq⟩ := mem_image.mp hi
    subst i
    exact mem_sdiff.mpr ⟨mem_image.mpr ⟨a.1,(h.1 a ha).1,(swapAction h ha).1⟩,(h.1 a ha).2.1⟩

theorem crossSubset {p : ℕ} {E : Fin p→Fin p→Prop} {S : Finset (Fin p)}
    {A B : Finset (Fin p×Fin p)} (h : crossPairs E S B) (sub : A⊆B) :
    crossPairs E S A :=
  ⟨fun a ha => h.1 a (sub ha),fun a ha b hb => h.2 a (sub ha) b (sub hb)⟩

theorem crossImageInj {p : ℕ} {E : Fin p→Fin p→Prop} {S : Finset (Fin p)}
    {A B U : Finset (Fin p×Fin p)} (h : crossPairs E S U) (ha : A⊆U) (hb : B⊆U)
    (eq : A.image Prod.snd=B.image Prod.snd) : A=B := by
  apply le_antisymm
  · intro a aM
    have p : a.2∈B.image Prod.snd := eq ▸ mem_image_of_mem _ aM
    obtain ⟨b,bM,be⟩ := mem_image.mp p
    exact h.2 b (hb bM) a (ha aM) (.inr be) ▸ bM
  · intro b bM
    have p : b.2∈A.image Prod.snd := eq.symm ▸ mem_image_of_mem _ bM
    obtain ⟨a,aM,ae⟩ := mem_image.mp p
    exact h.2 a (ha aM) b (hb bM) (.inr ae) ▸ aM

theorem readerCrossLower {p q : ℕ} [NeZero p] {out F : Word p→Prop} {E : Fin p→Fin p→Prop}
    (pos : Fin p→Fin p) (bij : Function.Bijective pos) (rd : reader q pos out)
    (sym : ∀ a b,E a b→E b a) (covers : ∀ x, target E x → out x)
    (bad : ∀ x,¬Function.Injective x→F x) (no : ∀ x,out x→¬ F x)
    (l t : List ℕ) (e : l++t=List.range p)
    (S : Finset (Fin p)) (hs : S=positions pos l) (nontrivial : 2≤S.card)
    {ι : Type} [Fintype ι] (M : ι→Finset (Fin p×Fin p)) (cross : ∀ i,crossPairs E S (M i))
    (distinct : Function.Injective (fun i => (M i).image Prod.snd)) :
    Fintype.card ι+1≤q := by
  obtain ⟨u,hu,v,hv,neq⟩ := Finset.one_lt_card.mp nontrivial
  let x (i : ι) := swapPairs (M i)
  have good (i : ι) := swapMatching (cross i) sym
  refine readerDisagreements pos bij rd bad no l t e x
    (fun i => (show Function.Involutive (x i) from fun v => (good i v).1).bijective)
    (fun i => covers _ (good i)) ?_ (fun _ => u) ?_
  · intro a b ne eq
    rw [←hs] at eq
    apply ne
    apply distinct
    change (M a).image Prod.snd=(M b).image Prod.snd
    rw [←swapImage (cross a),←swapImage (cross b),eq]
  · intro a same
    rw [←hs] at same
    exact bad _ (fun inj => neq (inj ((same u hu).trans (same v hv).symm)))

theorem readerPowersetLower {p q : ℕ} [NeZero p] {out F : Word p→Prop} {E : Fin p→Fin p→Prop}
    (pos : Fin p→Fin p) (bij : Function.Bijective pos) (rd : reader q pos out)
    (sym : ∀ a b,E a b→E b a) (covers : ∀ x, target E x → out x)
    (bad : ∀ x,¬Function.Injective x→F x) (no : ∀ x,out x→¬ F x)
    (l t : List ℕ) (e : l++t=List.range p)
    (S : Finset (Fin p)) (hs : S=positions pos l) (nontrivial : 2≤S.card)
    (M : Finset (Fin p×Fin p)) (cross : crossPairs E S M) :
    2^M.card+1≤q := by
  classical
  let A (i : ↥(M.powerset)) := i.val
  have lower := readerCrossLower pos bij rd sym covers bad no l t e S hs nontrivial A
    (fun i => crossSubset cross (mem_powerset.mp i.property))
    (fun a b eq => Subtype.ext (crossImageInj cross
      (mem_powerset.mp a.property) (mem_powerset.mp b.property) eq))
  simpa only [Fintype.card_coe,card_powerset] using lower

def legalCut {p : ℕ} (E : Fin p → Fin p → Prop) (S : Finset (Fin p)) (x : Word p) :=
  (∀ i∈S, (x i=i ∨ E i (x i)) ∧ (x i∈S → x (x i)=i)) ∧
  Set.InjOn x (↑S : Set (Fin p))

noncomputable def pending {p : ℕ} (S : Finset (Fin p)) (x : Word p) : Finset (Fin p×Fin p) := by
  classical
  exact (S.filter fun i => x i∉S).image fun i => (i,x i)

theorem memPending {p : ℕ} {S : Finset (Fin p)} {x : Word p} {a : Fin p×Fin p} :
    a∈pending S x ↔ a.1∈S ∧ a.2∉S ∧ x a.1=a.2 := by
  classical
  unfold pending
  constructor
  · intro h
    obtain ⟨i,hi,e⟩ := mem_image.mp h
    rw [←e]
    exact ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2,rfl⟩
  · intro h
    exact mem_image.mpr ⟨a.1,mem_filter.mpr ⟨h.1,h.2.2.symm ▸ h.2.1⟩,Prod.ext rfl h.2.2⟩

theorem legalMono {p : ℕ} {E : Fin p → Fin p → Prop} {S T : Finset (Fin p)} {x : Word p}
    (h : legalCut E T x) (le : S⊆T) : legalCut E S x :=
  ⟨fun i hi => ⟨(h.1 i (le hi)).1,fun j => (h.1 i (le hi)).2 (le j)⟩,
    fun _ hi _ hj => h.2 (le hi) (le hj)⟩

theorem pendingCross {p : ℕ} {E : Fin p → Fin p → Prop} {S : Finset (Fin p)} {x : Word p}
    (h : legalCut E S x) : crossPairs E S (pending S x) := by
  constructor
  · intro a ha
    obtain ⟨i,o,e⟩ := memPending.mp ha
    refine ⟨i,o,?_⟩
    rcases (h.1 a.1 i).1 with eq|ed
    · exact (o (e ▸ (eq.symm ▸ i))).elim
    · exact e ▸ ed
  · intro a ha b hb eq
    have a' := memPending.mp ha
    have b' := memPending.mp hb
    rcases eq with eq|eq
    · exact Prod.ext eq (a'.2.2.symm.trans (eq ▸ b'.2.2))
    · exact Prod.ext (h.2 a'.1 b'.1 (a'.2.2.trans (eq.trans b'.2.2.symm))) eq

def compatible {p : ℕ} (L R : Finset (Fin p)) (A B : Finset (Fin p×Fin p)) :=
  (∀ a∈A,a.2∈R → a.swap∈B) ∧ (∀ b∈B,b.2∈L → b.swap∈A) ∧
    Disjoint (A.image Prod.snd) (B.image Prod.snd)

theorem legalUnion {p : ℕ} {E : Fin p → Fin p → Prop} {L R : Finset (Fin p)} {x : Word p}
    (dis : Disjoint L R) :
    legalCut E (L∪R) x ↔ legalCut E L x ∧ legalCut E R x ∧ compatible L R (pending L x) (pending R x) := by
  have dd := Finset.disjoint_left.mp dis
  constructor
  · intro h
    refine ⟨legalMono h subset_union_left,legalMono h subset_union_right,?_,?_,?_⟩
    · intro a ha r
      obtain ⟨l,_,e⟩ := memPending.mp ha
      have h₂ : x a.2=a.1 := e ▸ (h.1 a.1 (mem_union_left _ l)).2 (e.symm ▸ mem_union_right _ r)
      exact memPending.mpr ⟨r,dd l,h₂⟩
    · intro a ha l
      obtain ⟨r,_,e⟩ := memPending.mp ha
      have h₂ : x a.2=a.1 := e ▸ (h.1 a.1 (mem_union_right _ r)).2 (e.symm ▸ mem_union_left _ l)
      exact memPending.mpr ⟨l,fun k => dd k r,h₂⟩
    · apply Finset.disjoint_left.mpr
      intro z a b
      obtain ⟨A,hA,eA⟩ := mem_image.mp a
      obtain ⟨B,hB,eB⟩ := mem_image.mp b
      have xA := memPending.mp hA
      have xB := memPending.mp hB
      have e : x A.1=x B.1 := (xA.2.2.trans eA).trans (xB.2.2.trans eB).symm
      have ab := h.2 (mem_union_left _ xA.1) (mem_union_right _ xB.1) e
      exact dd (ab ▸ xA.1) xB.1
  · rintro ⟨hL,hR,cL,cR,dc⟩
    have h (i : Fin p) (hi : i∈L∪R) : (x i=i ∨ E i (x i)) ∧
        (x i∈L∪R → x (x i)=i) := by
      rcases mem_union.mp hi with hl|hr
      · refine ⟨(hL.1 i hl).1,fun j => ?_⟩
        rcases mem_union.mp j with l|r
        · exact (hL.1 i hl).2 l
        · have e : (i,x i)∈pending L x := memPending.mpr ⟨hl,fun k => dd k r,rfl⟩
          exact (memPending.mp (cL _ e r)).2.2
      · refine ⟨(hR.1 i hr).1,fun j => ?_⟩
        rcases mem_union.mp j with l|r
        · have e : (i,x i)∈pending R x := memPending.mpr ⟨hr,dd l,rfl⟩
          exact (memPending.mp (cR _ e l)).2.2
        · exact (hR.1 i hr).2 r
    refine ⟨h,?_⟩
    intro i hi j hj eq
    by_cases c : x i∈L∪R
    · exact ((h i hi).2 c).symm.trans (eq.symm ▸ (h j hj).2 (eq ▸ c))
    · have hLeft (u : Fin p) (hu : u∈L) (nu : x u∉L∪R) :
          x u∈(pending L x).image Prod.snd :=
        mem_image.mpr ⟨(u,x u),memPending.mpr ⟨hu,fun h => nu (mem_union_left _ h),rfl⟩,rfl⟩
      have hRight (u : Fin p) (hu : u∈R) (nu : x u∉L∪R) :
          x u∈(pending R x).image Prod.snd :=
        mem_image.mpr ⟨(u,x u),memPending.mpr ⟨hu,fun h => nu (mem_union_right _ h),rfl⟩,rfl⟩
      have c' : x j∉L∪R := eq ▸ c
      rcases mem_union.mp hi with l|r <;> rcases mem_union.mp hj with l'|r'
      · exact hL.2 l l' eq
      · exact ((Finset.disjoint_left.mp dc) (eq ▸ hLeft _ l c) (hRight _ r' c')).elim
      · exact ((Finset.disjoint_left.mp dc) (eq.symm ▸ hLeft _ l' c') (hRight _ r c)).elim
      · exact hR.2 r r' eq

theorem pendingUnion {p : ℕ} {L R : Finset (Fin p)} {x : Word p} :
    pending (L∪R) x = ((pending L x)∪(pending R x)).filter (fun a => a.2∉L∪R) := by
  ext a
  simp only [memPending,mem_filter,mem_union]
  tauto

abbrev CutState {p : ℕ} (E : Fin p → Fin p → Prop) (S : Finset (Fin p)) :=
  Option {M : Finset (Fin p×Fin p) // crossPairs E S M}

noncomputable def classify {p : ℕ} (E : Fin p → Fin p → Prop) (S : Finset (Fin p)) (x : Word p) :
    CutState E S := by
  classical
  exact if h : legalCut E S x then some ⟨pending S x,pendingCross h⟩ else none

theorem classifyCongr {p : ℕ} {E : Fin p → Fin p → Prop} {S : Finset (Fin p)} {x y : Word p} :
    classify E S x=classify E S y ↔
      ((legalCut E S x ↔ legalCut E S y) ∧ (legalCut E S x → pending S x=pending S y)) := by
  classical
  by_cases hx : legalCut E S x <;> by_cases hy : legalCut E S y <;> simp [classify,hx,hy,Subtype.ext_iff]

theorem oneLocal {p : ℕ} {E : Fin p → Fin p → Prop} {i : Fin p} {x y : Word p} (eq : x i=y i) :
    classify E {i} x=classify E {i} y := by
  apply classifyCongr.mpr
  have test (u : Word p) : legalCut E {i} u ↔ (u i=i ∨ E i (u i)) := by
    constructor
    · exact fun h => (h.1 i (mem_singleton_self _)).1
    · intro a
      refine ⟨?_,?_⟩
      · intro j hj
        obtain rfl := mem_singleton.mp hj
        refine ⟨a,fun e => ?_⟩
        have z := mem_singleton.mp e
        rw [z,z]
      · intro a ha b hb _
        exact (mem_singleton.mp ha).trans (mem_singleton.mp hb).symm
  refine ⟨by rw [test,test,eq],fun _ => ?_⟩
  ext a
  simp only [memPending,mem_singleton]
  by_cases h : a.1=i
  · rw [h,eq]
  · simp [h]

theorem unionLocal {p : ℕ} {E : Fin p → Fin p → Prop} {L R : Finset (Fin p)} {x y : Word p}
    (dis : Disjoint L R) (l : classify E L x=classify E L y) (r : classify E R x=classify E R y) :
    classify E (L∪R) x=classify E (L∪R) y := by
  obtain ⟨ll,lp⟩ := classifyCongr.mp l
  obtain ⟨rr,rp⟩ := classifyCongr.mp r
  refine classifyCongr.mpr ⟨?_,?_⟩
  · rw [legalUnion dis,legalUnion dis]
    constructor
    · rintro ⟨a,b,c⟩
      exact ⟨ll.mp a,rr.mp b,lp a ▸ rp b ▸ c⟩
    · rintro ⟨a,b,c⟩
      exact ⟨ll.mpr a,rr.mpr b,(lp (ll.mpr a)).symm ▸ (rp (rr.mpr b)).symm ▸ c⟩
  · intro h
    have j := (legalUnion dis).mp h
    rw [pendingUnion,pendingUnion,lp j.1,rp j.2.1]

theorem legalFull {p : ℕ} {E : Fin p → Fin p → Prop} (x : Word p) :
    legalCut E univ x ↔ target E x := by
  constructor
  · intro h i
    exact ⟨(h.1 i (mem_univ i)).2 (mem_univ _),(h.1 i (mem_univ i)).1⟩
  · intro h
    exact ⟨fun i _ => ⟨(h i).2,fun _ => (h i).1⟩,fun _ _ _ _ e => targetInj h e⟩

theorem factorTwo {α β γ ζ : Type} (f : α → β) (g : α → γ) (h : α → ζ)
    (d : ζ) (s : ∀ x y, f x=f y → g x=g y → h x=h y) :
    ∃ k : β → γ → ζ, ∀ x, h x=k (f x) (g x) := by
  classical
  let k (a : β) (b : γ) :=
    if w : ∃ x, f x=a ∧ g x=b then h (Classical.choose w) else d
  refine ⟨k,fun x => ?_⟩
  have wit : ∃ y, f y=f x ∧ g y=g x := ⟨x,rfl,rfl⟩
  have e := Classical.choose_spec wit
  simp only [k,dite_eq_left wit]
  exact s _ _ e.1.symm e.2.symm

theorem treeEncoder {p q : ℕ} (E : Fin p → Fin p → Prop)
    (cuts : Finset (Finset (Fin p))) (full : (univ : Finset (Fin p))∈cuts)
    (leaf : ∀ i : Fin p, {i}∈cuts) (ne : ∀ S∈cuts,S.Nonempty)
    (nest : ∀ S∈cuts,∀ T∈cuts,S⊆T ∨ T⊆S ∨ Disjoint S T)
    (joins : ∀ S∈cuts, 2≤S.card → ∃ L∈cuts,∃ R∈cuts,Disjoint L R ∧ L∪R=S)
    (enc : ∀ S∈cuts, CutState E S ↪ Fin q) : treeReads q (target E) := by
  classical
  let d : Fin q := enc univ full none
  let tab (S : Finset (Fin p)) (x : Word p) :=
    if h : S∈cuts then enc S h (classify E S x) else d
  have code {S : Finset (Fin p)} (h : S∈cuts) (x : Word p) :
      tab S x=enc S h (classify E S x) := by simp [tab,h]
  refine ⟨cuts,tab,(· ≠ d),full,leaf,ne,nest,?_,?_,?_⟩
  · intro i
    refine ⟨fun a => tab {i} (fun _ => a),fun x => ?_⟩
    change tab {i} x=tab {i} (fun _ => x i)
    rw [code (leaf i),code (leaf i)]
    exact congrArg (enc {i} (leaf i)) (oneLocal rfl)
  · intro S h hc
    obtain ⟨L,l,R,r,dis,cover⟩ := joins S h hc
    refine ⟨L,l,R,r,dis,cover,?_⟩
    apply factorTwo _ _ _ d
    intro x y lh rh
    rw [code l,code l] at lh
    rw [code r,code r] at rh
    rw [code h,code h]
    exact congrArg (enc S h) (cover ▸ unionLocal dis ((enc L l).inj' lh) ((enc R r).inj' rh))
  · intro x
    rw [←legalFull x,code full]
    by_cases h : legalCut E univ x
    · refine ⟨fun _ e => ?_,fun _ => h⟩
      have he := (enc univ full).inj' e
      simp [classify,h] at he
    · simp [classify,h,d]

def prefixCut {p : ℕ} [NeZero p] (pos : Fin p → Fin p) (j : ℕ) :=
  positions pos ((List.range p).take j)

theorem prefixRange {p i : ℕ} (hi : i<p) :
    (List.range p).take (i+1)=(List.range p).take i++[i] := by
  have h : i<(List.range p).length := by simpa
  rw [List.take_succ_eq_append_getElem h,List.getElem_range]

theorem prefixInsert {p : ℕ} [NeZero p] (pos : Fin p → Fin p) {i : ℕ} (hi : i<p) :
    prefixCut pos (i+1)=prefixCut pos i ∪ {pos (Fin.ofNat p i)} := by
  simp only [prefixCut,positions,prefixRange hi,List.map_append,List.map_cons,List.map_nil,
    List.toFinset_append,List.toFinset_cons,List.toFinset_nil]
  simp

theorem prefixNew {p : ℕ} [NeZero p] (pos : Fin p → Fin p)
    (inj : Function.Injective pos) {i : ℕ} (hi : i<p) :
    Disjoint (prefixCut pos i) {pos (Fin.ofNat p i)} := by
  have both := rangePositionsDisjoint inj (List.take_append_drop i (List.range p))
  have iMem : i∈(List.range p).drop i := by
    have h : 0<((List.range p).drop i).length := by simp; omega
    have e := List.getElem_mem (l := (List.range p).drop i) (n := 0) h
    simpa using e
  apply Finset.disjoint_left.mpr
  intro v hv h
  obtain rfl := mem_singleton.mp h
  exact (Finset.disjoint_left.mp both) hv (positionMem iMem)

theorem prefixFull {p : ℕ} [NeZero p] (pos : Fin p → Fin p) (sur : Function.Surjective pos) :
    prefixCut pos p=univ := by
  ext i
  simp only [mem_univ,iff_true]
  obtain ⟨j,rfl⟩ := sur i
  have jm : j.val∈(List.range p).take p := by simp
  have eq : Fin.ofNat p j.val=j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
  change pos j∈positions pos ((List.range p).take p)
  simpa only [eq] using positionMem (pos := pos) jm

theorem readerEncoder {p q : ℕ} [NeZero p] (E : Fin p → Fin p → Prop) (pos : Fin p → Fin p)
    (bij : Function.Bijective pos) (enc : ∀ i : ℕ,CutState E (prefixCut pos i) ↪ Fin q) :
    reader q pos (target E) := by
  classical
  let st (i : ℕ) (x : Word p) := enc i (classify E (prefixCut pos i) x)
  let d : Fin q := enc p none
  have stepEx (i : ℕ) (hi : i<p) :
      ∃ k : Fin q → Fin p → Fin q,
        ∀ x : Word p, st (i+1) x=k (st i x) (x (pos (Fin.ofNat p i))) := by
    apply factorTwo _ _ _ d
    intro x y he eq
    have l := (enc i).inj' he
    have r := oneLocal (E := E) eq
    have uni := unionLocal (prefixNew pos bij.1 hi) l r
    apply congrArg (enc (i+1))
    rw [prefixInsert pos hi]
    exact uni
  let f (i : ℕ) : Fin q → Fin p → Fin q :=
    if h : i<p then Classical.choose (stepEx i h) else fun _ _ => d
  have changeAt (i : ℕ) (hi : i<p) (x : Word p) :
      st (i+1) x=f i (st i x) (x (pos (Fin.ofNat p i))) := by
    simpa only [f,dite_eq_left hi] using (Classical.choose_spec (stepEx i hi)) x
  let init : Fin q := st 0 id
  refine ⟨init,f,(· ≠ d),fun x => ?_⟩
  have scanCorrect (i : ℕ) (hi : i≤p) :
      scan f pos ((List.range p).take i) init x=st i x := by
    induction i with
    | zero =>
      change st 0 id=st 0 x
      apply congrArg (enc 0)
      apply classifyCongr.mpr
      simp [prefixCut,positions,legalCut,pending]
    | succ i ih =>
      have h : i<p := by omega
      rw [prefixRange h,scanAppend,ih (by omega),changeAt i h x]
      rfl
  have e := scanCorrect p le_rfl
  rw [List.take_of_length_le (by simp)] at e
  change target E x ↔ scan f pos (List.range p) init x≠d
  rw [e]
  have last : legalCut E (prefixCut pos p) x ↔ target E x := by
    rw [prefixFull pos bij.2,legalFull]
  by_cases h : legalCut E (prefixCut pos p) x
  · refine ⟨fun _ e => ?_,fun _ => last.mp h⟩
    have he := (enc p).inj' e
    simp [classify,h] at he
  · have eq : st p x=d := by simp [st,classify,h,d]
    simp [eq,←last,h]

def levelLo : ℕ → ℕ
  | 0 => 0
  | d+1 => 3*levelLo d+1

theorem levelPower (d : ℕ) : 2*levelLo d+1=3^d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [levelLo,pow_succ,←ih]
    omega

theorem levelSize (d : ℕ) : levelLo d=(3^d-1)/2 := by have p := levelPower d; omega

theorem levelStrict : StrictMono levelLo :=
  strictMono_nat_of_lt_succ fun d => by rw [levelLo]; omega

def band (d v : ℕ) := levelLo d≤v ∧ v<levelLo (d+1)

theorem bandUnique {d e v : ℕ} (a : band d v) (b : band e v) : d=e := by
  rcases lt_trichotomy d e with h|h|h
  · have l := levelStrict.monotone (show d+1≤e by omega)
    exact (Nat.not_le_of_lt a.2 (l.trans b.1)).elim
  · exact h
  · have l := levelStrict.monotone (show e+1≤d by omega)
    exact (Nat.not_le_of_lt b.2 (l.trans a.1)).elim

theorem childBand {d v r : ℕ} (b : band d v) (lo : 1≤r) (hi : r≤3) :
    band (d+1) (3*v+r) := by
  refine ⟨?_,?_⟩
  · rw [levelLo]; have := b.1; omega
  · rw [levelLo]; have := b.2; omega

def walk : ℕ → ℕ → List ℕ
  | 0,v => [v]
  | h+1,v => v :: (walk h (3*v+1) ++ walk h (3*v+2) ++ walk h (3*v+3))

theorem walkLen (h v : ℕ) : (walk h v).length=levelLo (h+1) := by
  induction h generalizing v with
  | zero => rfl
  | succ h ih =>
    simp only [walk,List.length_cons,List.length_append,ih]
    rw [show levelLo (h+1+1)=3*levelLo (h+1)+1 from rfl]
    omega

def spanLo (d v : ℕ) := 3^d*v+levelLo d

theorem spanMono (d : ℕ) : Monotone (spanLo d) :=
  fun _ _ h => Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _

theorem spanStep (d v : ℕ) : spanLo (d+1) v=3*spanLo d v+1 := by
  simp only [spanLo,pow_succ,levelLo]
  ring

theorem spanNext (d v : ℕ) : spanLo d (v+1)=spanLo d v+3^d := by unfold spanLo; ring

theorem spanLevel (d j : ℕ) : spanLo j (levelLo d)=levelLo (d+j) := by
  induction j with
  | zero => simp [spanLo,levelLo]
  | succ j ih => rw [spanStep,ih,←levelLo]; rfl

theorem spanChild (j v : ℕ) : spanLo j (3*v+1)=spanLo (j+1) v := by
  have h := levelPower j
  rw [spanStep]
  simp only [spanLo,Nat.mul_add,Nat.mul_one]
  rw [show 3^j*(3*v)=3*(3^j*v) by ring]
  omega

theorem inWalk (h v u : ℕ) :
    u∈walk h v ↔ ∃ j≤h,spanLo j v≤u ∧ u<spanLo j v+3^j := by
  induction h generalizing v u with
  | zero => simp [walk,spanLo,levelLo,eq_comm]; omega
  | succ h ih =>
    have ch (j : ℕ) : spanLo j (3*v+2)=spanLo (j+1) v+3^j := by
      rw [show 3*v+2=(3*v+1)+1 by omega,spanNext,spanChild]
    have ch' (j : ℕ) : spanLo j (3*v+3)=spanLo (j+1) v+2*3^j := by
      rw [show 3*v+3=(3*v+2)+1 by omega,spanNext,ch]
      omega
    simp only [walk,List.mem_cons,List.mem_append,ih]
    constructor
    · rintro (rfl|((⟨j,hj,lo,hi⟩|⟨j,hj,lo,hi⟩)|⟨j,hj,lo,hi⟩))
      · exact ⟨0,by omega,by simp [spanLo,levelLo],by simp [spanLo,levelLo]⟩
      · rw [spanChild] at lo hi
        exact ⟨j+1,by omega,lo,by rw [pow_succ]; omega⟩
      · rw [ch] at lo hi
        exact ⟨j+1,by omega,by omega,by rw [pow_succ]; omega⟩
      · rw [ch'] at lo hi
        exact ⟨j+1,by omega,by omega,by rw [pow_succ]; omega⟩
    · rintro ⟨j,hj,lo,hi⟩
      cases j with
      | zero => left; simp [spanLo,levelLo] at lo hi; omega
      | succ j =>
        right
        rw [pow_succ] at hi
        by_cases f : u<spanLo (j+1) v+3^j
        · exact .inl (.inl ⟨j,by omega,by rwa [spanChild],by rwa [spanChild]⟩)
        · by_cases s : u<spanLo (j+1) v+2*3^j
          · exact .inl (.inr ⟨j,by omega,by rw [ch]; omega,by rw [ch]; omega⟩)
          · exact .inr ⟨j,by omega,by rw [ch']; omega,by rw [ch']; omega⟩

theorem spanBand {d j v u : ℕ} (b : band d v)
    (lo : spanLo j v≤u) (hi : u<spanLo j v+3^j) : band (d+j) u := by
  have low := (spanMono j) b.1
  have high := (spanMono j) (show v+1≤levelLo (d+1) from b.2)
  rw [spanLevel] at low
  rw [spanNext,spanLevel,show (d+1)+j=(d+j)+1 by omega] at high
  exact ⟨low.trans lo,hi.trans_le high⟩

theorem walkBound {d h v u : ℕ} (b : band d v) (m : u∈walk h v) :
    u<levelLo (d+h+1) := by
  obtain ⟨j,hj,lo,hi⟩ := (inWalk h v u).mp m
  exact (spanBand b lo hi).2.trans_le (levelStrict.monotone (by omega))

theorem walkDisjoint {d h k v w : ℕ} (bv : band d v) (bw : band d w)
    (ne : v≠w) : ∀ u∈walk h v, u∉walk k w := by
  intro u a b
  obtain ⟨j,_,jlo,jhi⟩ := (inWalk h v u).mp a
  obtain ⟨i,_,ilo,ihi⟩ := (inWalk k w u).mp b
  have e := bandUnique (spanBand bv jlo jhi) (spanBand bw ilo ihi)
  have eq : i=j := by omega
  subst i
  rcases lt_or_gt_of_ne ne with lt|lt
  · have le := spanMono j (show v+1≤w from lt)
    rw [spanNext] at le
    omega
  · have le := spanMono j (show w+1≤v from lt)
    rw [spanNext] at le
    omega

theorem walkRoot {h v : ℕ} : v∈walk h v := by cases h <;> simp [walk]

theorem walkNodup {d h v : ℕ} (b : band d v) : (walk h v).Nodup := by
  induction h generalizing d v with
  | zero => simp [walk]
  | succ h ih =>
    have a := childBand b (r := 1) (by omega) (by omega)
    have b₂ := childBand b (r := 2) (by omega) (by omega)
    have c := childBand b (r := 3) (by omega) (by omega)
    have missing (w : ℕ) (bw : band (d+1) w) : v∉walk h w := by
      intro m
      obtain ⟨j,_,lo,hi⟩ := (inWalk h w v).mp m
      have e := bandUnique b (spanBand bw lo hi)
      omega
    simp only [walk,List.nodup_cons,List.nodup_append,List.mem_append]
    refine ⟨by tauto,⟨⟨ih a,ih b₂,?_⟩,ih c,?_⟩⟩
    · intro u hu y hy e
      subst y
      exact walkDisjoint a b₂ (by omega) u hu hy
    · intro u hu y hy e
      subst y
      rcases hu with x|x
      · exact walkDisjoint a c (by omega) u x hy
      · exact walkDisjoint b₂ c (by omega) u x hy

theorem walkParent {h v u : ℕ} (m : u∈walk h v) (ne : u≠v) :
    0<u ∧ parent u∈walk h v := by
  obtain ⟨j,jh,lo,hi⟩ := (inWalk h v u).mp m
  cases j with
  | zero => simp [spanLo,levelLo] at lo hi; omega
  | succ j =>
    rw [spanStep] at lo hi
    rw [pow_succ] at hi
    exact ⟨by omega,(inWalk h v (parent u)).mpr ⟨j,by omega,by unfold parent; omega⟩⟩

theorem walkChild {d h v u r : ℕ} (b : band d v) (m : u∈walk h v)
    (r₁ : 1≤r) (r₃ : r≤3) (within : 3*u+r<levelLo (d+h+1)) :
    3*u+r∈walk h v := by
  obtain ⟨j,jh,lo,hi⟩ := (inWalk h v u).mp m
  have jt : j<h := by
    by_contra hn
    have eq : j=h := by omega
    subst j
    have ba := childBand (spanBand b lo hi) r₁ r₃
    exact (Nat.not_le_of_lt within ba.1)
  apply (inWalk h v _).mpr
  refine ⟨j+1,by omega,?_⟩
  rw [spanStep,pow_succ]
  omega

theorem rootBand : band 0 0 := by unfold band; decide

theorem rootLabels (h : ℕ) : (walk h 0).toFinset=range (levelLo (h+1)) := by
  apply eq_of_subset_of_card_le
  · intro a ha
    exact mem_range.mpr (by simpa using walkBound rootBand (List.mem_toFinset.mp ha))
  · rw [List.toFinset_card_of_nodup (walkNodup rootBand),walkLen,card_range]

def dfsSeq (p h : ℕ) := walk h 0 ++ (List.range p).drop (levelLo (h+1))

theorem suffixRange {p i a : ℕ} (hm : a∈(List.range p).drop i) : i≤a ∧ a<p := by
  obtain ⟨j,hj,e⟩ := List.mem_drop_iff_getElem.mp hm
  rw [List.getElem_range] at e
  simp at hj
  omega

theorem dfsData {p h : ℕ} (fit : levelLo (h+1)≤p) :
    (dfsSeq p h).length=p ∧ (dfsSeq p h).Nodup ∧ ∀ a∈dfsSeq p h,a<p := by
  have rootLt (a : ℕ) (ha : a∈walk h 0) : a<levelLo (h+1) := by
    simpa using walkBound rootBand ha
  refine ⟨?_,?_,?_⟩
  · simp [dfsSeq,walkLen,Nat.add_sub_of_le fit]
  · apply List.nodup_append.mpr
    refine ⟨walkNodup rootBand,(List.drop_sublist _ _).nodup List.nodup_range,?_⟩
    intro a ha b hb e
    subst b
    exact (Nat.not_le_of_lt (rootLt a ha)) (suffixRange hb).1
  · intro a ha
    rcases List.mem_append.mp ha with e|e
    · exact (rootLt a e).trans_le fit
    · exact (suffixRange e).2

def listPos {p : ℕ} [NeZero p] (seq : List ℕ) (i : Fin p) :=
  Fin.ofNat p (seq[i.val]?.getD 0)

theorem listPosValue {p : ℕ} [NeZero p] {xs : List ℕ}
    (len : xs.length=p) (bounded : ∀ a∈xs,a<p) (i : Fin p) :
    (listPos xs i).val = xs[i.val]'(by rw [len]; exact i.isLt) := by
  have hi : i.val<xs.length := by simp [len]
  simpa [listPos,List.getElem?_eq_getElem hi] using
    (Nat.mod_eq_of_lt (bounded _ (List.getElem_mem hi)))

theorem listPosBij {p : ℕ} [NeZero p] {xs : List ℕ}
    (len : xs.length=p) (nd : xs.Nodup) (bounded : ∀ a∈xs,a<p) : Function.Bijective (listPos (p := p) xs) := by
  have i : Function.Injective (listPos (p := p) xs) := by
    intro a b eq
    apply Fin.ext
    have v := congrArg Fin.val eq
    rw [listPosValue len bounded,listPosValue len bounded] at v
    exact nd.getElem_inj_iff.mp v
  exact ⟨i,Finite.injective_iff_surjective.mp i⟩

def labelSet {p : ℕ} [NeZero p] (xs : List ℕ) : Finset (Fin p) :=
  (xs.map (Fin.ofNat p)).toFinset

theorem labelSetAppend {p : ℕ} [NeZero p] (xs ys : List ℕ) :
    labelSet (p := p) (xs++ys)=labelSet xs∪labelSet ys := by
  simp [labelSet]

theorem labelSetCons {p : ℕ} [NeZero p] (a : ℕ) (xs : List ℕ) :
    labelSet (p := p) (a::xs)=insert (Fin.ofNat p a) (labelSet xs) := by simp [labelSet]

theorem labelMembership {p : ℕ} [NeZero p] {xs : List ℕ} (bounded : ∀ a∈xs,a<p)
    {i : Fin p} : i∈labelSet xs ↔ i.val∈xs := by
  simp only [labelSet,List.mem_toFinset,List.mem_map]
  constructor
  · rintro ⟨a,ha,eq⟩
    have e := congrArg Fin.val eq
    change a%p=i.val at e
    rw [Nat.mod_eq_of_lt (bounded _ ha)] at e
    exact e ▸ ha
  · intro h
    exact ⟨i.val,h,Fin.ext (Nat.mod_eq_of_lt i.isLt)⟩

theorem prefixLabels {p : ℕ} [NeZero p] {xs : List ℕ} (len : xs.length=p)
    (bound : ∀ a∈xs,a<p) (i : ℕ) :
    prefixCut (listPos (p := p) xs) i=labelSet (xs.take i) := by
  have e : ∀ j≤p,prefixCut (listPos (p := p) xs) j=labelSet (xs.take j) := by
    intro j hj
    induction j with
    | zero => rfl
    | succ k ih =>
      have kp : k<p := by omega
      have kl : k<xs.length := by omega
      rw [List.take_succ_eq_append_getElem kl,prefixInsert _ kp,ih (by omega),labelSetAppend]
      have ek : (listPos xs (Fin.ofNat p k)).val=xs[k] := by
        have he : Fin.ofNat p k=(⟨k,kp⟩ : Fin p) := Fin.ext (Nat.mod_eq_of_lt kp)
        rw [he]
        exact listPosValue len bound _
      have bk := bound _ (List.getElem_mem kl)
      have he : listPos xs (Fin.ofNat p k)=Fin.ofNat p xs[k] := Fin.ext
        (ek.trans (Nat.mod_eq_of_lt bk).symm)
      rw [he,labelSetCons]
      rfl
  by_cases h : i≤p
  · exact e i h
  · have hh : p ≤ i := by omega
    have e₀ := e p le_rfl
    rw [List.take_of_length_le len.le,prefixCut,List.take_of_length_le (by simp)] at e₀
    rw [List.take_of_length_le (len.le.trans hh),prefixCut,List.take_of_length_le (by simpa)]
    exact e₀

def vertices {p : ℕ} [NeZero p] (h v : ℕ) : Finset (Fin p) := labelSet (walk h v)

theorem subtreeMem {p d h v : ℕ} [NeZero p] (b : band d v) (fit : levelLo (d+h+1)≤p)
    {i : Fin p} : i∈vertices h v ↔ i.val∈walk h v :=
  labelMembership (fun _ hm => (walkBound b hm).trans_le fit)

theorem rootFit {p d h v : ℕ} (b : band d v) (fit : levelLo (d+h+1)≤p) :
    v<p := (walkBound b (walkRoot (h := h))).trans_le fit

theorem rootVertex {p d h v : ℕ} [NeZero p] (b : band d v) (fit : levelLo (d+h+1)≤p) :
    Fin.ofNat p v∈vertices h v := by
  apply (subtreeMem b fit).mpr
  change v%p∈walk h v
  rw [Nat.mod_eq_of_lt (rootFit b fit)]
  exact walkRoot

theorem subtreeDisjoint {p d h v w : ℕ} [NeZero p] (b : band d v) (c : band d w)
    (fit : levelLo (d+h+1)≤p) (ne : v≠w) :
    Disjoint (vertices (p := p) h v) (vertices h w) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  exact walkDisjoint b c ne _ ((subtreeMem b fit).mp hi) ((subtreeMem c fit).mp hj)

theorem childFit {d h p : ℕ} (fit : levelLo (d+(h+1)+1)≤p) :
    levelLo ((d+1)+h+1)≤p := by
  rwa [show (d+1)+h+1=d+(h+1)+1 by omega]

theorem childNoRoot {p d h v r : ℕ} [NeZero p] (b : band d v) (fit : levelLo (d+(h+1)+1)≤p)
    (lo : 1≤r) (hi : r≤3) :
    Fin.ofNat p v∉vertices h (3*v+r) := by
  intro hMem
  have he := (subtreeMem (childBand b lo hi) (childFit fit)).mp hMem
  change v%p∈walk h (3*v+r) at he
  rw [Nat.mod_eq_of_lt (rootFit b fit)] at he
  obtain ⟨j,_,jlo,jhi⟩ := (inWalk _ _ _).mp he
  have a := bandUnique b (spanBand (childBand b lo hi) jlo jhi)
  omega

theorem childLink {p d h v r : ℕ} [NeZero p] (b : band d v) (fit : levelLo (d+(h+1)+1)≤p)
    (lo : 1≤r) (hi : r≤3) :
    edge (levelLo (d+(h+1)+1)) (Fin.ofNat p v) (Fin.ofNat p (3*v+r)) := by
  have a := rootFit b fit
  have cb := childBand b lo hi
  have c := rootFit cb (childFit fit)
  unfold edge parent
  change v%p<levelLo (d+(h+1)+1) ∧ (3*v+r)%p<levelLo (d+(h+1)+1) ∧ _
  simp only [Fin.val_ofNat,Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt c]
  have x := b.2.trans_le (levelStrict.monotone (show d+1≤d+(h+1)+1 by omega))
  have y := cb.2.trans_le (levelStrict.monotone (show d+1+1≤d+(h+1)+1 by omega))
  exact ⟨x,y,.inl ⟨by omega,by omega⟩⟩

theorem subtreeExterior {p d h v : ℕ} [NeZero p] (b : band d v)
    (fit : levelLo (d+h+1)≤p) {a z : Fin p} (aMem : a∈vertices h v)
    (zMem : z∉vertices h v) (e : edge (levelLo (d+h+1)) a z) :
    a.val=v ∧ 0<v ∧ z.val=parent v := by
  have ha := (subtreeMem b fit).mp aMem
  have na := fun m => zMem ((subtreeMem b fit).mpr m)
  rcases e.2.2 with ⟨pos,enc⟩|⟨pos,enc⟩
  · let r := z.val-3*a.val
    have r₁ : 1≤r := by unfold parent at enc; omega
    have r₃ : r≤3 := by unfold parent at enc; omega
    have eq : z.val=3*a.val+r := by unfold r parent at *; omega
    exact (na (eq ▸ walkChild b ha r₁ r₃ (eq ▸ e.2.1))).elim
  · by_cases av : a.val=v
    · exact ⟨av,av ▸ pos,av ▸ enc.symm⟩
    · exact (na (enc ▸ (walkParent ha av).2)).elim

theorem prefixTime {p : ℕ} [NeZero p] (pos : Equiv.Perm (Fin p)) {k : ℕ} (kp : k≤p) (a : Fin p) :
    a∈prefixCut (fun i => pos i) k ↔ (pos.symm a).val<k := by
  simp only [prefixCut,positions,List.take_range,Nat.min_eq_left kp,List.mem_toFinset,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨i,hi,e⟩
    have eq : Fin.ofNat p i=pos.symm a := by simpa only [Equiv.symm_apply_apply] using congrArg pos.symm e
    have lt : (Fin.ofNat p i).val<k := by
      change i%p<k
      rw [Nat.mod_eq_of_lt (hi.trans_le kp)]
      exact hi
    exact eq ▸ lt
  · intro lt
    let b := pos.symm a
    refine ⟨b.val,lt,?_⟩
    rw [show Fin.ofNat p b.val=b from Fin.ext (Nat.mod_eq_of_lt b.isLt)]
    exact pos.apply_symm_apply a

theorem sameTreeColor {p d h v : ℕ} [NeZero p] (b : band d v) (fit : levelLo (d+h+1)≤p)
    {S : Finset (Fin p)} (same : ∀ a∈vertices h v,∀ z∈vertices h v,
      edge (levelLo (d+h+1)) a z → (a∈S ↔ z∈S)) :
    ∀ a∈vertices h v, (a∈S ↔ Fin.ofNat p v∈S) := by
  have go : ∀ k (a : Fin p), a.val=k → a∈vertices h v → (a∈S ↔ Fin.ofNat p v∈S) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro a eq hm
      by_cases rs : a.val=v
      · have e : Fin.ofNat p v=a := Fin.ext (by
          change v%p=a.val
          rw [Nat.mod_eq_of_lt (rootFit b fit),rs])
        rw [e]
      · have m := (subtreeMem b fit).mp hm
        have w := walkParent m rs
        have aa := walkBound b m
        have pa := walkBound b w.2
        let z : Fin p := ⟨parent a.val,pa.trans_le fit⟩
        have hz : z∈vertices h v := (subtreeMem b fit).mpr w.2
        have e : edge (levelLo (d+h+1)) a z := ⟨aa,pa,.inr ⟨w.1,rfl⟩⟩
        have small : z.val<k := by change parent a.val<k; unfold parent; omega
        exact (same a hm z hz e).trans (ih _ small z rfl hz)
  exact fun a ha => go a.val a rfl ha

theorem triMedian (f : Fin 3 → ℕ) :
    ∃ a b c : Fin 3, a≠b ∧ b≠c ∧ a≠c ∧ f a≤f b ∧ f b≤f c := by
  let x := f 0
  let y := f 1
  let z := f 2
  rcases Nat.le_total x y with xy|yx
  · rcases Nat.le_total y z with yz|zy
    · exact ⟨0,1,2,by decide,by decide,by decide,xy,yz⟩
    · rcases Nat.le_total x z with xz|zx
      · exact ⟨0,2,1,by decide,by decide,by decide,xz,zy⟩
      · exact ⟨2,0,1,by decide,by decide,by decide,zx,xy⟩
  · rcases Nat.le_total x z with xz|zx
    · exact ⟨1,0,2,by decide,by decide,by decide,yx,xz⟩
    · rcases Nat.le_total y z with yz|zy
      · exact ⟨1,2,0,by decide,by decide,by decide,yz,zx⟩
      · exact ⟨2,1,0,by decide,by decide,by decide,zy,yx⟩

theorem oppositeEdge {p N : ℕ} {S T : Finset (Fin p)} {x y : Fin p}
    (opp : ¬(x∈S ↔ y∈S))
    (mono : (∀ a∈T,∀ b∈T,edge N a b → (a∈S ↔ b∈S)) → (x∈S ↔ y∈S)) :
    ∃ a b, a∈T ∧ b∈T ∧ a∈S ∧ b∉S ∧ edge N a b := by
  classical
  by_contra hn
  apply opp
  apply mono
  intro a ha b hb ed
  constructor
  · intro aS
    by_contra bS
    exact hn ⟨a,b,ha,hb,aS,bS,ed⟩
  · intro bS
    by_contra aS
    exact hn ⟨b,a,hb,ha,bS,aS,edgeSymm ed⟩

theorem branchBridge {p d h v r : ℕ} [NeZero p] (b : band d v)
    (fit : levelLo (d+(h+1)+1)≤p) (lo : 1≤r) (hi : r≤3)
    {S : Finset (Fin p)} {z : Fin p} (hz : z∈vertices h (3*v+r))
    (opp : ¬(z∈S ↔ Fin.ofNat p v∈S)) :
    let T := insert (Fin.ofNat p v) (vertices h (3*v+r))
    ∃ a c, a∈T ∧ c∈T ∧ a∈S ∧ c∉S ∧ edge (levelLo (d+(h+1)+1)) a c := by
  dsimp only
  have cb := childBand b lo hi
  apply oppositeEdge opp
  intro same
  have inside : ∀ a∈vertices h (3*v+r),∀ c∈vertices h (3*v+r),
      edge (levelLo ((d+1)+h+1)) a c → (a∈S ↔ c∈S) := by
    intro a ha c hc e
    have ed : edge (levelLo (d+(h+1)+1)) a c := by
      convert e using 2; omega
    exact same a (mem_insert_of_mem ha) c (mem_insert_of_mem hc) ed
  have eq := sameTreeColor cb (childFit fit) inside z hz
  have rt := rootVertex cb (childFit fit)
  exact eq.trans ((same _ (mem_insert_self _ _) _ (mem_insert_of_mem rt) (childLink b fit lo hi)).symm)

theorem branchMatching {p d h v : ℕ} [NeZero p] (b : band d v) (fit : levelLo (d+h+1)≤p)
    (hp : 1≤h) (pos : Equiv.Perm (Fin p)) :
    ∃ k≤p,∃ M : Finset (Fin p×Fin p),M.card=h ∧
      crossPairs (edge (levelLo (d+h+1))) (prefixCut (fun i => pos i) k) M ∧
      ∀ a∈M, a.1∈vertices h v ∧ a.2∈vertices h v := by
  induction h generalizing d v with
  | zero => omega
  | succ h ih =>
    let w : Fin p := Fin.ofNat p v
    let child (i : Fin 3) := 3*v+(i.val+1)
    have lo (i : Fin 3) : 1 ≤ i.val+1 := by omega
    have hi (i : Fin 3) : i.val+1 ≤ 3 := by have := i.isLt; omega
    have cb (i : Fin 3) : band (d+1) (child i) := childBand b (lo i) (hi i)
    have cf := childFit fit
    let root (i : Fin 3) : Fin p := Fin.ofNat p (child i)
    have chLink (i : Fin 3) : edge (levelLo (d+(h+1)+1)) w (root i) :=
      childLink b fit (lo i) (hi i)
    have wMem : w∈vertices (h+1) v := rootVertex b fit
    have sub (i : Fin 3) : vertices (p := p) h (child i)⊆vertices (h+1) v := by
      intro x hx
      apply (subtreeMem b fit).mpr
      have h' := (subtreeMem (cb i) cf).mp hx
      have aa := i.isLt
      have cases : i.val=0 ∨ i.val=1 ∨ i.val=2 := by omega
      rcases cases with eq|eq|eq
      · simp only [child,eq] at h'
        exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ h'))
      · simp only [child,eq] at h'
        exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ h'))
      · simp only [child,eq] at h'
        exact List.mem_cons_of_mem _ (List.mem_append_right _ h')
    by_cases hz : h=0
    · let u := root 0
      have ed := chLink 0
      have uMem : u∈vertices (h+1) v := sub 0 (rootVertex (cb 0) cf)
      have ne : (pos.symm w).val≠(pos.symm u).val :=
        fun e => edgeDistinct ed (pos.symm.injective (Fin.ext e))
      rcases lt_or_gt_of_ne ne with a|a
      · let k := (pos.symm w).val+1
        have kp : k≤p := Nat.succ_le_of_lt (pos.symm w).isLt
        have r₁ := (prefixTime pos kp w).mpr (by dsimp [k]; omega)
        have r₂ : u∉prefixCut (fun i => pos i) k :=
          fun c => Nat.not_lt_of_ge a ((prefixTime pos kp u).mp c)
        refine ⟨k,kp,{(w,u)},by simp [hz],?_,?_⟩
        · refine ⟨?_,?_⟩
          · intro a ha; rw [mem_singleton.mp ha]; exact ⟨r₁,r₂,ed⟩
          · intro a ha b hb _; exact (mem_singleton.mp ha).trans (mem_singleton.mp hb).symm
        · intro a ha; rw [mem_singleton.mp ha]; exact ⟨wMem,uMem⟩
      · let k := (pos.symm u).val+1
        have kp : k≤p := Nat.succ_le_of_lt (pos.symm u).isLt
        have r₁ := (prefixTime pos kp u).mpr (by dsimp [k]; omega)
        have r₂ : w∉prefixCut (fun i => pos i) k :=
          fun c => Nat.not_lt_of_ge a ((prefixTime pos kp w).mp c)
        refine ⟨k,kp,{(u,w)},by simp [hz],?_,?_⟩
        · refine ⟨?_,?_⟩
          · intro a ha; rw [mem_singleton.mp ha]; exact ⟨r₁,r₂,edgeSymm ed⟩
          · intro a ha b hb _; exact (mem_singleton.mp ha).trans (mem_singleton.mp hb).symm
        · intro a ha; rw [mem_singleton.mp ha]; exact ⟨uMem,wMem⟩
    · classical
      have ex (i : Fin 3) := ih (cb i) cf (by omega)
      choose K bk M mc ok both using ex
      obtain ⟨o,j,t,oj,jt,ot,ojK,jtK⟩ := triMedian K
      let S := prefixCut (fun i => pos i) (K j)
      have separate (i : Fin 3) (ij : i≠j) :
          Disjoint (insert w (vertices h (child i))) (vertices h (child j)) := by
        apply Finset.disjoint_left.mpr
        intro x hx hx'
        rcases mem_insert.mp hx with e|e
        · subst x
          exact childNoRoot b fit (lo j) (hi j) hx'
        · have ne : child i≠child j := by
            intro eq
            apply ij
            apply Fin.ext
            dsimp [child] at eq
            omega
          exact (Finset.disjoint_left.mp (subtreeDisjoint (cb i) (cb j) cf ne)) e hx'
      have nonempty (i : Fin 3) : (M i).Nonempty := card_pos.mp (by rw [mc i]; omega)
      have extEdge : ∃ a c, a∈S ∧ c∉S ∧ edge (levelLo (d+(h+1)+1)) a c ∧
          a∈vertices (h+1) v ∧ c∈vertices (h+1) v ∧
          a∉vertices h (child j) ∧ c∉vertices h (child j) := by
        have fromBranch (i : Fin 3) (ij : i≠j) (y : Fin p) (hy : y∈vertices h (child i))
            (opp : ¬(y∈S ↔ w∈S)) :
            ∃ a c, a∈S ∧ c∉S ∧ edge (levelLo (d+(h+1)+1)) a c ∧
              a∈vertices (h+1) v ∧ c∈vertices (h+1) v ∧
              a∉vertices h (child j) ∧ c∉vertices h (child j) := by
          obtain ⟨a,c,ha,hc,enter,leave,ed⟩ := branchBridge b fit (lo i) (hi i) hy opp
          have sub' : insert w (vertices h (child i))⊆vertices (h+1) v := by
            intro x hx
            rcases mem_insert.mp hx with e|e
            · exact e.symm ▸ wMem
            · exact sub i e
          exact ⟨a,c,enter,leave,ed,sub' ha,sub' hc,Finset.disjoint_left.mp (separate i ij) ha,
            Finset.disjoint_left.mp (separate i ij) hc⟩
        by_cases rootIn : w∈S
        · obtain ⟨a,ma⟩ := nonempty t
          have hr := (ok t).1 a ma
          apply fromBranch t jt.symm a.2 (both t a ma).2
          intro e
          have vS := (prefixTime pos (bk j) a.2).mp (e.mpr rootIn)
          exact hr.2.1 ((prefixTime pos (bk t) a.2).mpr (vS.trans_le jtK))
        · obtain ⟨a,ma⟩ := nonempty o
          have hr := (prefixTime pos (bk o) a.1).mp ((ok o).1 a ma).1
          apply fromBranch o oj a.1 (both o a ma).1
          intro e
          exact rootIn (e.mp ((prefixTime pos (bk j) a.1).mpr (hr.trans_le ojK)))
      obtain ⟨a,c,ain,cout,ed,ap,cp,an,cn⟩ := extEdge
      have fresh : (a,c)∉M j := fun ha => an (both j (a,c) ha).1
      refine ⟨K j,bk j,insert (a,c) (M j),by rw [card_insert_of_notMem fresh,mc j],?_,?_⟩
      · have okJ := ok j
        change crossPairs (edge (levelLo (d+1+h+1))) S (M j) at okJ
        rw [show d+1+h+1=d+(h+1)+1 by omega] at okJ
        constructor
        · intro z hz
          rcases mem_insert.mp hz with rfl|hz
          · exact ⟨ain,cout,ed⟩
          · exact okJ.1 z hz
        · intro z zm z' zm' meet
          rcases mem_insert.mp zm with rfl|zm <;> rcases mem_insert.mp zm' with rfl|zm'
          · rfl
          · exfalso
            rcases meet with e|e
            · apply an; change a=z'.1 at e; rw [e]; exact (both j _ zm').1
            · apply cn; change c=z'.2 at e; rw [e]; exact (both j _ zm').2
          · exfalso
            rcases meet with e|e
            · apply an; change z.1=a at e; rw [←e]; exact (both j _ zm).1
            · apply cn; change z.2=c at e; rw [←e]; exact (both j _ zm).2
          · exact okJ.2 _ zm _ zm' meet
      · intro z hm
        rcases mem_insert.mp hm with rfl|hm
        · exact ⟨ap,cp⟩
        · exact ⟨sub j (both j z hm).1,sub j (both j z hm).2⟩

abbrev Matching {p : ℕ} (E : Fin p → Fin p → Prop) (S : Finset (Fin p)) :=
  {M : Finset (Fin p × Fin p) // crossPairs E S M}

noncomputable def matchCount {p : ℕ} (E : Fin p → Fin p → Prop) (S : Finset (Fin p)) : ℕ := by
  classical
  exact Fintype.card (Matching E S)

theorem matchEnc {p q : ℕ} {E : Fin p → Fin p → Prop} {S : Finset (Fin p)}
    (h : matchCount E S+1≤q) : Nonempty (CutState E S ↪ Fin q) := by
  classical
  have w : Fintype.card (CutState E S)≤q := by
    simpa [CutState,matchCount,Fintype.card_option,Nat.add_comm] using h
  exact ⟨(Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb w)⟩

theorem matchTrivial {p : ℕ} {E : Fin p → Fin p → Prop} {S : Finset (Fin p)}
    (no : ∀ a b, a∈S → b∉S → ¬E a b) : matchCount E S≤1 := by
  classical
  let f : Matching E S → Fin 1 := fun _ => 0
  have empty (M : Matching E S) : M.val=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a ha
    obtain ⟨l,r,ed⟩ := M.property.1 a ha
    exact no _ _ l r ed
  have inj : Function.Injective f := fun a b _ => Subtype.ext ((empty a).trans (empty b).symm)
  simpa [matchCount] using Fintype.card_le_of_injective _ inj

theorem matchSplit {p : ℕ} {E R : Fin p → Fin p → Prop} {S T : Finset (Fin p)}
    (A : Finset (Fin p×Fin p)) (star : ∀ a∈A,∀ b∈A,a.1=b.1 ∨ a.2=b.2)
    (main : ∀ a : Fin p×Fin p,a.1∈S → a.2∉S → E a.1 a.2 →
      a∈A ∨ (a.1∈T ∧ a.2∉T ∧ R a.1 a.2)) :
    matchCount E S≤(A.card+1)*matchCount R T := by
  classical
  let pick (M : Matching E S) : Option ↥A :=
    if h : ∃ a : ↥A, a.val∈M.val then some (Classical.choose h) else none
  have chooseMem (M : Matching E S) (a : ↥A) :
      a.val∈M.val ↔ pick M=some a := by
    by_cases h : ∃ b : ↥A,b.val∈M.val
    · have h' := Classical.choose_spec h
      simp only [pick,dite_eq_left h,Option.some.injEq]
      constructor
      · intro aM
        apply Subtype.ext
        exact M.property.2 _ h' _ aM (star _ (Classical.choose h).property _ a.property)
      · intro r; exact r ▸ h'
    · rw [show pick M=none from dite_eq_right h]
      exact ⟨fun he => (h ⟨a,he⟩).elim,fun he => by cases he⟩
  let rest (M : Matching E S) : Matching R T := ⟨M.val\A,by
    constructor
    · intro a ha
      obtain ⟨m,n⟩ := mem_sdiff.mp ha
      obtain ⟨l,r,e⟩ := M.property.1 a m
      exact (main a l r e).resolve_left n
    · intro a ha b hb eq
      exact M.property.2 a (mem_sdiff.mp ha).1 b (mem_sdiff.mp hb).1 eq⟩
  let f (M : Matching E S) := (pick M,rest M)
  have inj : Function.Injective f := by
    intro M M' eq
    have a₁ := congrArg Prod.fst eq
    have a₂ := congrArg (fun x => x.2.val) eq
    have h₁ : pick M=pick M' := a₁
    have h₂ : M.val\A=M'.val\A := a₂
    apply Subtype.ext
    ext a
    by_cases t : a∈A
    · rw [chooseMem M ⟨a,t⟩,chooseMem M' ⟨a,t⟩,h₁]
    · have e := Iff.of_eq (congrArg (fun B : Finset _ => a∈B) h₂)
      simpa only [mem_sdiff,t,not_false_eq_true,and_true] using e
  simpa [matchCount,Fintype.card_prod,Fintype.card_option,Nat.add_comm] using
    Fintype.card_le_of_injective _ inj

theorem matchStar {p : ℕ} {E : Fin p → Fin p → Prop} {S : Finset (Fin p)}
    (A : Finset (Fin p×Fin p)) (star : ∀ a∈A,∀ b∈A,a.1=b.1 ∨ a.2=b.2)
    (main : ∀ a : Fin p×Fin p,a.1∈S → a.2∉S → E a.1 a.2 → a∈A) :
    matchCount E S≤A.card+1 := by
  have h := matchSplit (R := E) (T := ∅) A star (fun a l r e => .inl (main a l r e))
  have t := matchTrivial (E := E) (S := ∅) (fun _ _ l => (notMem_empty _ l).elim)
  exact h.trans (by simpa using Nat.mul_le_mul_left (A.card+1) t)

def rays {p : ℕ} (w : Fin p) (L : Finset (Fin p)) : Finset (Fin p×Fin p) :=
  L.image (fun i => (w,i))

theorem raysStar {p : ℕ} (w : Fin p) (L : Finset (Fin p)) :
    ∀ a∈rays w L,∀ b∈rays w L,a.1=b.1 ∨ a.2=b.2 := by
  intro a ha b hb
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha
  obtain ⟨j,_,rfl⟩ := mem_image.mp hb
  exact .inl rfl

theorem raysCard {p : ℕ} (w : Fin p) (L : Finset (Fin p)) : (rays w L).card=L.card :=
  card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)

def neighbors {p : ℕ} [NeZero p] (v : ℕ) : Finset (Fin p) :=
  {Fin.ofNat p (parent v),Fin.ofNat p (3*v+1),Fin.ofNat p (3*v+2),Fin.ofNat p (3*v+3)}

theorem edgeNeighbor {p N v : ℕ} [NeZero p] (vp : v<p) {x : Fin p}
    (h : edge N (Fin.ofNat p v) x) : x∈neighbors v := by
  have hv : (Fin.ofNat p v).val=v := Nat.mod_eq_of_lt vp
  rcases h.2.2 with ⟨pos,eq⟩|⟨pos,eq⟩
  · rw [hv] at eq
    have values : x.val=3*v+1 ∨ x.val=3*v+2 ∨ x.val=3*v+3 := by unfold parent at eq; omega
    have he (j : ℕ) (e : x.val=j) : x=Fin.ofNat p j := Fin.ext
      (by change x.val=j%p; rw [←e,Nat.mod_eq_of_lt x.isLt])
    rcases values with e|e|e
    · simp [neighbors,he _ e]
    · simp [neighbors,he _ e]
    · simp [neighbors,he _ e]
  · rw [hv] at eq
    exact mem_insert.mpr (.inl (Fin.ext
      (by change x.val=parent v%p; rw [eq,Nat.mod_eq_of_lt x.isLt])))

theorem neighborsCard {p : ℕ} [NeZero p] (v : ℕ) : (neighbors (p := p) v).card≤4 := by
  unfold neighbors
  exact (card_insert_le _ _).trans (Nat.succ_le_succ
    ((card_insert_le _ _).trans (Nat.succ_le_succ
      ((card_insert_le _ _).trans (Nat.succ_le_succ (by simp))))))

theorem singleBoundary {p N v : ℕ} [NeZero p] (vp : v<p) {S : Finset (Fin p)}
    (star : ∀ a b : Fin p, a∈S → b∉S → edge N a b → a=Fin.ofNat p v) :
    matchCount (edge N) S≤5 := by
  have m := matchStar (S := S) (rays (Fin.ofNat p v) (neighbors v)) (raysStar _ _)
    (fun a h h' e => mem_image.mpr
      ⟨a.2,edgeNeighbor vp (star _ _ h h' e ▸ e),Prod.ext (star _ _ h h' e).symm rfl⟩)
  rw [raysCard] at m
  exact m.trans (Nat.succ_le_succ (neighborsCard v))

structure CutPlan {p : ℕ} (E : Fin p → Fin p → Prop) (U : Finset (Fin p)) where
  cuts : Finset (Finset (Fin p))
  whole : U∈cuts
  inside : ∀ S∈cuts,S⊆U
  leaves : ∀ i∈U,{i}∈cuts
  nonempty : ∀ S∈cuts,S.Nonempty
  laminar : ∀ S∈cuts,∀ T∈cuts,S⊆T ∨ T⊆S ∨ Disjoint S T
  split : ∀ S∈cuts,2≤S.card → ∃ A∈cuts,∃ B∈cuts,Disjoint A B ∧ A∪B=S
  width : ∀ S∈cuts,matchCount E S≤5

def planLeaf {p : ℕ} (E : Fin p → Fin p → Prop) (i : Fin p)
    (width : matchCount E {i}≤5) : CutPlan E {i} := by
  refine ⟨{{i}},mem_singleton_self _,?_,?_,?_,?_,?_,?_⟩
  · intro S h
    rw [mem_singleton.mp h]
  · intro z hz
    rw [mem_singleton.mp hz]
    exact mem_singleton_self _
  · intro S h
    rw [mem_singleton.mp h]
    exact singleton_nonempty _
  · intro S hs T ht
    rw [mem_singleton.mp hs,mem_singleton.mp ht]
    exact .inl le_rfl
  · intro S hs h
    rw [mem_singleton.mp hs,card_singleton] at h
    omega
  · intro S h
    rw [mem_singleton.mp h]
    exact width

def planJoin {p : ℕ} {E : Fin p → Fin p → Prop} {U V : Finset (Fin p)}
    (u : CutPlan E U) (v : CutPlan E V) (dis : Disjoint U V)
    (nw : matchCount E (U∪V)≤5) : CutPlan E (U∪V) := by
  let C := insert (U∪V) (u.cuts∪v.cuts)
  have choices (S : Finset (Fin p)) : S∈C ↔ S=U∪V ∨ S∈u.cuts ∨ S∈v.cuts := by
    simp only [C,mem_insert,mem_union]
  have sub (S : Finset (Fin p)) (m : S∈C) : S⊆U∪V := by
    rcases (choices S).mp m with rfl|a|b
    · rfl
    · exact (u.inside S a).trans subset_union_left
    · exact (v.inside S b).trans subset_union_right
  have ul (S : Finset (Fin p)) (m : S∈u.cuts) : S∈C := (choices S).mpr (.inr (.inl m))
  have vr (S : Finset (Fin p)) (m : S∈v.cuts) : S∈C := (choices S).mpr (.inr (.inr m))
  refine ⟨C,(choices _).mpr (.inl rfl),sub,?_,?_,?_,?_,?_⟩
  · intro i hm
    rcases mem_union.mp hm with a|b
    · exact ul _ (u.leaves i a)
    · exact vr _ (v.leaves i b)
  · intro S hm
    rcases (choices S).mp hm with rfl|a|b
    · exact (u.nonempty U u.whole).mono subset_union_left
    · exact u.nonempty S a
    · exact v.nonempty S b
  · intro S s T t
    rcases (choices S).mp s with rfl|a|b
    · exact .inr (.inl (sub T t))
    · rcases (choices T).mp t with rfl|c|c
      · exact .inl (sub S s)
      · exact u.laminar S a T c
      · exact .inr (.inr (dis.mono (u.inside S a) (v.inside T c)))
    · rcases (choices T).mp t with rfl|c|c
      · exact .inl (sub S s)
      · exact .inr (.inr (dis.symm.mono (v.inside S b) (u.inside T c)))
      · exact v.laminar S b T c
  · intro S s h
    rcases (choices S).mp s with rfl|a|b
    · exact ⟨U,ul _ u.whole,V,vr _ v.whole,dis,rfl⟩
    · obtain ⟨A,aa,B,bb,dd,rr⟩ := u.split S a h
      exact ⟨A,ul _ aa,B,ul _ bb,dd,rr⟩
    · obtain ⟨A,aa,B,bb,dd,rr⟩ := v.split S b h
      exact ⟨A,vr _ aa,B,vr _ bb,dd,rr⟩
  · intro S s
    rcases (choices S).mp s with rfl|a|b
    · exact nw
    · exact u.width S a
    · exact v.width S b

theorem verticesStep {p : ℕ} [NeZero p] (h v : ℕ) :
    vertices (p := p) (h+1) v =
      ((({Fin.ofNat p v}∪vertices h (3*v+1))∪vertices h (3*v+2))∪vertices h (3*v+3)) := by
  simp only [vertices,walk,labelSetCons,labelSetAppend,union_assoc,singleton_union]
  ext i
  simp only [mem_insert,mem_union]
  tauto

theorem branchSetsWidth {p d h v : ℕ} [NeZero p] (b : band d v) (fit : levelLo (d+(h+1)+1)≤p)
    (S : Finset (Fin p)) (has : Fin.ofNat p v∈S)
    (cover : ∀ a∈S, a=Fin.ofNat p v ∨ ∃ r : ℕ,1≤r ∧ r≤3 ∧
      a∈vertices h (3*v+r) ∧ vertices h (3*v+r)⊆S) :
    matchCount (edge (levelLo (d+(h+1)+1))) S≤5 := by
  apply singleBoundary (rootFit b fit)
  intro a z aS zS ed
  rcases cover a aS with eq | ⟨r,lo,hi,rM,sub⟩
  · exact eq
  · have e : edge (levelLo (d+1+h+1)) a z := by
      rwa [show d+1+h+1=d+(h+1)+1 by omega]
    have a' := subtreeExterior (childBand b lo hi) (childFit fit) rM
      (fun zM => zS (sub zM)) e
    have zz : z=Fin.ofNat p v := Fin.ext (by
      change z.val=v%p
      rw [Nat.mod_eq_of_lt (rootFit b fit),a'.2.2]
      unfold parent
      omega)
    exact (zS (zz.symm ▸ has)).elim

theorem treePlan {p d h v : ℕ} [NeZero p] (b : band d v) (fit : levelLo (d+h+1)≤p) :
    Nonempty (CutPlan (edge (levelLo (d+h+1))) (vertices (p := p) h v)) := by
  induction h generalizing d v with
  | zero =>
    change Nonempty (CutPlan (edge (levelLo (d+0+1))) {Fin.ofNat p v})
    exact ⟨planLeaf _ _ (singleBoundary (rootFit (h := 0) b fit) (fun _ _ h _ _ => mem_singleton.mp h))⟩
  | succ h ih =>
    let N := levelLo (d+(h+1)+1)
    let w : Fin p := Fin.ofNat p v
    let T (r : ℕ) := vertices (p := p) h (3*v+r)
    have cp (r : ℕ) (h₁ : 1≤r) (h₃ : r≤3) :
        Nonempty (CutPlan (edge N) (T r)) := by
      have ha := ih (childBand b h₁ h₃) (childFit fit)
      convert ha using 4; omega
    obtain ⟨e₁⟩ := cp 1 (by omega) (by omega)
    obtain ⟨e₂⟩ := cp 2 (by omega) (by omega)
    obtain ⟨e₃⟩ := cp 3 (by omega) (by omega)
    let S₁ := {w}∪T 1
    let S₂ := S₁∪T 2
    let S₃ := S₂∪T 3
    have sub (r : ℕ) (h₁ : 1≤r) (h₃ : r≤3) : Disjoint {w} (T r) :=
      disjoint_singleton_left.mpr (childNoRoot b fit h₁ h₃)
    have ds (r s : ℕ) (h₁ : 1≤r) (h₃ : r≤3) (k₁ : 1≤s) (k₃ : s≤3) (e : r≠s) :
        Disjoint (T r) (T s) :=
      subtreeDisjoint (childBand b h₁ h₃) (childBand b k₁ k₃) (childFit fit) (by omega)
    have w₁ : matchCount (edge N) S₁≤5 := by
      apply branchSetsWidth b fit S₁ (mem_union_left _ (mem_singleton_self _))
      intro a ha
      rcases mem_union.mp ha with e|e
      · exact .inl (mem_singleton.mp e)
      · exact .inr ⟨1,by omega,by omega,e,subset_union_right⟩
    have w₂ : matchCount (edge N) S₂≤5 := by
      apply branchSetsWidth b fit S₂ (mem_union_left _ (mem_union_left _ (mem_singleton_self _)))
      intro a ha
      rcases mem_union.mp ha with c|c
      · rcases mem_union.mp c with e|e
        · exact .inl (mem_singleton.mp e)
        · exact .inr ⟨1,by omega,by omega,e,subset_union_right.trans subset_union_left⟩
      · exact .inr ⟨2,by omega,by omega,c,subset_union_right⟩
    have w₃ : matchCount (edge N) S₃≤5 := by
      apply branchSetsWidth b fit S₃
        (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_singleton_self _))))
      intro a ha
      rcases mem_union.mp ha with c|c
      · rcases mem_union.mp c with d|d
        · rcases mem_union.mp d with e|e
          · exact .inl (mem_singleton.mp e)
          · exact .inr ⟨1,by omega,by omega,e,subset_union_right.trans
              (subset_union_left.trans subset_union_left)⟩
        · exact .inr ⟨2,by omega,by omega,d,subset_union_right.trans subset_union_left⟩
      · exact .inr ⟨3,by omega,by omega,c,subset_union_right⟩
    have base := planLeaf (edge N) w
      (singleBoundary (rootFit b fit) (fun _ _ m _ _ => mem_singleton.mp m))
    have e₀ := planJoin base e₁ (sub 1 (by omega) (by omega)) w₁
    have d₂ : Disjoint S₁ (T 2) := disjoint_union_left.mpr
      ⟨sub 2 (by omega) (by omega),ds 1 2 (by omega) (by omega) (by omega) (by omega) (by omega)⟩
    have d₃ : Disjoint S₂ (T 3) := disjoint_union_left.mpr
      ⟨disjoint_union_left.mpr
        ⟨sub 3 (by omega) (by omega),ds 1 3 (by omega) (by omega) (by omega) (by omega) (by omega)⟩,
        ds 2 3 (by omega) (by omega) (by omega) (by omega) (by omega)⟩
    rw [verticesStep]
    exact ⟨planJoin (planJoin e₀ e₂ d₂ w₂) e₃ d₃ w₃⟩

theorem rootSubset {p h : ℕ} [NeZero p] (fit : levelLo (h+1)≤p) (i : Fin p) :
    i∈vertices h 0 ↔ i.val<levelLo (h+1) := by
  have a : levelLo (0+h+1)≤p := by simpa using fit
  rw [subtreeMem rootBand a,←List.mem_toFinset,rootLabels,mem_range]

theorem addIsolatedPlan {p : ℕ} {E : Fin p → Fin p → Prop} {H : Finset (Fin p)}
    (b : CutPlan E H) (outside : ∀ a z, E a z → a∈H ∧ z∈H) :
    ∀ T : Finset (Fin p), Disjoint H T → Nonempty (CutPlan E (H∪T)) := by
  classical
  intro T
  induction T using Finset.induction_on with
  | empty => intro _; simpa using (show Nonempty (CutPlan E H) from ⟨b⟩)
  | @insert a T an ih =>
    intro dis
    have dh := Finset.disjoint_left.mp dis
    have na : a∉H := fun aH => dh aH (mem_insert_self _ _)
    have disT : Disjoint H T := Finset.disjoint_left.mpr (fun x m h => dh m (mem_insert_of_mem h))
    obtain ⟨part⟩ := ih disT
    have width (U : Finset (Fin p)) (ins : H⊆U) : matchCount E U≤5 := by
      have h := matchTrivial (E := E) (S := U) (fun a z _ no e => no (ins (outside a z e).2))
      exact h.trans (by omega)
    have singleWidth : matchCount E {a}≤5 := by
      have h := matchTrivial (E := E) (S := {a}) (fun x z m _ e => na (mem_singleton.mp m ▸ (outside x z e).1))
      exact h.trans (by omega)
    have dn : Disjoint (H∪T) {a} := disjoint_singleton_right.mpr (by simp [na,an])
    have ji := planJoin part (planLeaf _ a singleWidth) dn (width _ (subset_union_left.trans subset_union_left))
    have eq : H∪insert a T=H∪T∪{a} := by
      ext i
      simp only [mem_union,mem_insert,mem_singleton]
      tauto
    exact ⟨eq.symm ▸ ji⟩

theorem treeUpper {p q h : ℕ} [NeZero p] (fit : levelLo (h+1)≤p) (q₆ : 6≤q) :
    treeReads q (target (edge (p := p) (levelLo (h+1)))) := by
  classical
  let N := levelLo (h+1)
  let H := vertices (p := p) h 0
  have f : levelLo (0+h+1)≤p := by simpa using fit
  obtain ⟨b⟩ := treePlan rootBand f
  have b' : CutPlan (edge N) H := by simpa [N,H] using b
  have bound : ∀ a z : Fin p, edge N a z → a∈H ∧ z∈H :=
    fun a z w => ⟨(rootSubset fit a).mpr w.1,(rootSubset fit z).mpr w.2.1⟩
  have dis : Disjoint H (univ\H) := Finset.disjoint_left.mpr (fun _ m j => (mem_sdiff.mp j).2 m)
  have eq : H∪(univ\H)=univ := by simp
  have ex := addIsolatedPlan b' bound (univ\H) dis
  rw [eq] at ex
  obtain ⟨J⟩ := ex
  apply treeEncoder (edge N) J.cuts J.whole (fun i => J.leaves i (mem_univ i))
    J.nonempty J.laminar J.split
  intro S hs
  exact Classical.choice (matchEnc (by have a := J.width S hs; omega))

def treeChild (v : ℕ) (i : Fin 3) : ℕ := 3*v+(i.val+1)

theorem childIndexLo (i : Fin 3) : 1 ≤ i.val+1 := by omega

theorem childIndexHi (i : Fin 3) : i.val+1≤3 := by have := i.isLt; omega

theorem childIndexNe {v : ℕ} {a b : Fin 3} (ne : a≠b) : treeChild v a≠treeChild v b :=
  fun e => ne (Fin.ext (by unfold treeChild at e; omega))

theorem childIndexBand {d v : ℕ} (b : band d v) (i : Fin 3) : band (d+1) (treeChild v i) :=
  childBand b (childIndexLo i) (childIndexHi i)

def smallCut {p : ℕ} [NeZero p] (h v k : ℕ) : Finset (Fin p) :=
  labelSet ((walk h v).take k)

theorem labelSetMono {p : ℕ} [NeZero p] {l r : List ℕ}
    (h : ∀ a∈l,a∈r) : labelSet (p := p) l⊆labelSet r := by
  intro i hi
  simp only [labelSet,List.mem_toFinset,List.mem_map] at hi ⊢
  obtain ⟨a,ha,eq⟩ := hi
  exact ⟨a,h _ ha,eq⟩

theorem smallSub {p : ℕ} [NeZero p] (h v k : ℕ) :
    smallCut (p := p) h v k⊆vertices h v :=
  labelSetMono fun _ a => List.mem_of_mem_take a

theorem smallZero {p : ℕ} [NeZero p] (h v : ℕ) : smallCut (p := p) h v 0=∅ := rfl

theorem smallFull {p : ℕ} [NeZero p] {h v k : ℕ} (hh : levelLo (h+1)≤k) :
    smallCut (p := p) h v k=vertices h v := by
  unfold smallCut vertices
  rw [List.take_of_length_le (by rwa [walkLen])]

theorem subtreeParts {p h v : ℕ} [NeZero p]
    {a : Fin p} (mem : a∈vertices (h+1) v) :
    a=Fin.ofNat p v ∨ ∃ i : Fin 3,a∈vertices h (treeChild v i) := by
  rw [verticesStep] at mem
  rcases mem_union.mp mem with e|e
  · rcases mem_union.mp e with f|f
    · rcases mem_union.mp f with g|g
      · exact .inl (mem_singleton.mp g)
      · exact .inr ⟨0,g⟩
    · exact .inr ⟨1,f⟩
  · exact .inr ⟨2,e⟩

theorem childSubtree {p : ℕ} [NeZero p] (h v : ℕ) (i : Fin 3) :
    vertices (p := p) h (treeChild v i)⊆vertices (h+1) v := by
  rw [verticesStep]
  fin_cases i
  · exact subset_union_right.trans (subset_union_left.trans subset_union_left)
  · exact subset_union_right.trans subset_union_left
  · exact subset_union_right

theorem smallParts {p : ℕ} [NeZero p] (h v k : ℕ) :
    smallCut (p := p) (h+1) v (k+1) =
      insert (Fin.ofNat p v) (smallCut h (treeChild v 0) k ∪
        smallCut h (treeChild v 1) (k-levelLo (h+1)) ∪
        smallCut h (treeChild v 2) (k-2*levelLo (h+1))) := by
  simp only [smallCut,walk,List.take_succ_cons,List.take_append,List.length_append,walkLen,
    labelSetCons,labelSetAppend]
  rw [show levelLo (h+1)+levelLo (h+1)=2*levelLo (h+1) by omega]
  rfl

theorem cutAtRoot {p : ℕ} [NeZero p] (h v : ℕ) : smallCut (p := p) h v 1={Fin.ofNat p v} := by
  cases h <;> rfl

theorem smallRoot {p : ℕ} [NeZero p] (h v k : ℕ) :
    Fin.ofNat p v∈smallCut (h+1) v (k+1) := by
  rw [smallParts]
  exact mem_insert_self _ _

theorem childAtSmallCut {p d h v k : ℕ} [NeZero p] (b : band d v) (fit : levelLo (d+(h+1)+1)≤p)
    {x : Fin p} (i : Fin 3) (xM : x∈vertices h (treeChild v i)) :
    x∈smallCut (h+1) v (k+1) ↔ x∈smallCut h (treeChild v i) (k-i.val*levelLo (h+1)) := by
  have dn (j : Fin 3) (ij : i≠j) : x∉smallCut h (treeChild v j) (k-j.val*levelLo (h+1)) :=
    fun m => (Finset.disjoint_left.mp (subtreeDisjoint (childIndexBand b i) (childIndexBand b j)
      (childFit fit) (childIndexNe ij))) xM (smallSub _ _ _ m)
  have nr : x≠Fin.ofNat p v := fun e => childNoRoot b fit (childIndexLo i) (childIndexHi i) (e ▸ xM)
  rw [smallParts]
  simp only [mem_insert,mem_union,nr,false_or]
  fin_cases i
  · have a : x∉smallCut h (treeChild v 1) (k-levelLo (h+1)) := by simpa using dn 1 (by decide)
    have c : x∉smallCut h (treeChild v 2) (k-2*levelLo (h+1)) := dn 2 (by decide)
    simp [a,c]
  · have a : x∉smallCut h (treeChild v 0) k := by simpa using dn 0 (by decide)
    have c : x∉smallCut h (treeChild v 2) (k-2*levelLo (h+1)) := dn 2 (by decide)
    simp [a,c]
  · have a : x∉smallCut h (treeChild v 0) k := by simpa using dn 0 (by decide)
    have c : x∉smallCut h (treeChild v 1) (k-levelLo (h+1)) := by simpa using dn 1 (by decide)
    simp [a,c]

theorem walkMin {h v u : ℕ} (m : u∈walk h v) : v≤u := by
  obtain ⟨j,_,lo,_⟩ := (inWalk h v u).mp m
  have pos : 0<(3:ℕ)^j := by positivity
  have z : 1*v≤3^j*v := Nat.mul_le_mul_right v pos
  unfold spanLo at lo
  rw [one_mul] at z
  omega

def internal {p : ℕ} (U : Finset (Fin p)) (E : Fin p → Fin p → Prop) (a z : Fin p) :=
  E a z ∧ a∈U ∧ z∈U

theorem matchRelLe {p : ℕ} {E R : Fin p → Fin p → Prop} {S : Finset (Fin p)}
    (inc : ∀ a z,E a z → R a z) : matchCount E S≤matchCount R S := by
  classical
  let f (M : Matching E S) : Matching R S :=
    ⟨M.val,⟨fun a m => let h := M.property.1 a m; ⟨h.1,h.2.1,inc _ _ h.2.2⟩,M.property.2⟩⟩
  exact Fintype.card_le_of_injective f (fun a z e => Subtype.ext
    (congrArg (fun m : Matching R S => m.val) e))

def childList {p : ℕ} [NeZero p] (v : ℕ) : Finset (Fin p) :=
  {Fin.ofNat p (treeChild v 0),Fin.ofNat p (treeChild v 1),Fin.ofNat p (treeChild v 2)}

theorem childListCard {p : ℕ} [NeZero p] (v : ℕ) : (childList (p := p) v).card≤3 := by
  unfold childList
  exact (card_insert_le _ _).trans (Nat.succ_le_succ
    ((card_insert_le _ _).trans (Nat.succ_le_succ (by simp))))

theorem childListMem {p : ℕ} [NeZero p] (v : ℕ) (i : Fin 3) :
    Fin.ofNat p (treeChild v i)∈childList v := by fin_cases i <;> simp [childList]

theorem internalChild {p d h v : ℕ} [NeZero p] (b : band d v) (fit : levelLo (d+h+1)≤p)
    {z : Fin p} (e : internal (vertices h v) (edge (levelLo (d+h+1))) (Fin.ofNat p v) z) :
    z∈childList v := by
  have vv : (Fin.ofNat p v).val=v := Nat.mod_eq_of_lt (rootFit b fit)
  rcases e.1.2.2 with ⟨a,c⟩|⟨a,c⟩
  · rw [vv] at c
    have zV : z.val=3*v+1 ∨ z.val=3*v+2 ∨ z.val=3*v+3 := by unfold parent at c; omega
    have of (i : Fin 3) (h : z.val=treeChild v i) : z∈childList v := by
      have eq : z=Fin.ofNat p (treeChild v i) := Fin.ext
        (by change z.val=treeChild v i%p; rw [←h,Nat.mod_eq_of_lt z.isLt])
      exact eq.symm ▸ childListMem v i
    exact zV.elim (of 0) (fun h => h.elim (of 1) (of 2))
  · rw [vv] at a c
    have m := walkMin ((subtreeMem b fit).mp e.2.2)
    unfold parent at c
    omega

theorem smallHead {p : ℕ} [NeZero p] (h v k : ℕ) :
    Fin.ofNat p v∈smallCut h v (k+1) := by
  cases h with
  | zero => simp [smallCut,walk,labelSet]
  | succ h => exact smallRoot h v k

theorem activeBranch (k L : ℕ) :
    ∃ i : Fin 3,∀ j : Fin 3,0<k-j.val*L → k-j.val*L<L → j=i := by
  let i : Fin 3 := if k<L then 0 else if k<2*L then 1 else 2
  refine ⟨i,fun j lo hi => ?_⟩
  have jn := j.isLt
  apply Fin.ext
  have jv : j.val=0 ∨ j.val=1 ∨ j.val=2 := by omega
  unfold i
  split <;> (try split) <;> rcases jv with e|e|e <;> simp [e] at lo hi ⊢ <;> omega

def depthCap : ℕ → ℕ
  | 0 => 1
  | h+1 => 4*3^h

theorem depthCapPos (h : ℕ) : 1≤depthCap h := by
  cases h with
  | zero => rfl
  | succ h =>
    have x : 0<(3:ℕ)^h := by positivity
    change 1≤4*3^h
    omega

theorem depthCapStep (h : ℕ) : 3*depthCap h≤depthCap (h+1) := by
  cases h with
  | zero => decide
  | succ h => simp [depthCap,pow_succ]; omega

theorem depthCapFour (h : ℕ) : 4≤depthCap (h+1) := by
  have x : 0<(3:ℕ)^h := by positivity
  change 4≤4*3^h
  omega

theorem otherChildEndpoint {p d h v : ℕ} [NeZero p] (b : band d v) (fit : levelLo (d+(h+1)+1)≤p)
    (i : Fin 3) {a z : Fin p} (aI : a∈vertices h (treeChild v i))
    (e : edge (levelLo (d+(h+1)+1)) a z) (ne : z≠Fin.ofNat p v) :
    z∈vertices h (treeChild v i) := by
  by_contra nn
  have ed : edge (levelLo (d+1+h+1)) a z := by
    rwa [show d+1+h+1=d+(h+1)+1 by omega]
  have pb := subtreeExterior (childIndexBand b i) (childFit fit) aI nn ed
  apply ne
  apply Fin.ext
  change z.val=v%p
  rw [Nat.mod_eq_of_lt (rootFit b fit),pb.2.2]
  have a := childIndexLo i
  have c := childIndexHi i
  unfold treeChild parent
  omega

theorem dfsCutWidth {p d h v : ℕ} [NeZero p] (b : band d v) (fit : levelLo (d+h+1)≤p)
    (k : ℕ) :
    matchCount (internal (vertices h v) (edge (levelLo (d+h+1)))) (smallCut (p := p) h v k)
      ≤ depthCap h := by
  classical
  induction h generalizing d v k with
  | zero =>
    apply matchTrivial
    intro a z _ _ e
    have u : vertices (p := p) 0 v={Fin.ofNat p v} := rfl
    have az := (mem_singleton.mp (u ▸ e.2.1)).trans (mem_singleton.mp (u ▸ e.2.2)).symm
    exact edgeDistinct e.1 az
  | succ h ih =>
    let w : Fin p := Fin.ofNat p v
    let E := internal (vertices (p := p) (h+1) v) (edge (levelLo (d+(h+1)+1)))
    cases k with
    | zero =>
      rw [smallZero]
      exact (matchTrivial (fun _ _ l => (notMem_empty _ l).elim)).trans (depthCapPos _)
    | succ k =>
      let S : Finset (Fin p) := smallCut (h+1) v (k+1)
      have wS : w∈S := smallRoot h v k
      let A := rays w ((childList v).filter (· ∉ S))
      have ac (a : Fin p×Fin p) (e : E a.1 a.2) (aR : a.1=w) (zS : a.2∉S) : a∈A := by
        have he : E w a.2 := aR ▸ e
        exact mem_image.mpr ⟨a.2,mem_filter.mpr ⟨internalChild b fit he,zS⟩,Prod.ext aR.symm rfl⟩
      by_cases kr : k=0
      · have so : S={w} := by
          change smallCut (h+1) v (k+1)={Fin.ofNat p v}
          rw [kr]
          exact cutAtRoot (h+1) v
        have st := matchStar (S := S) A (raysStar _ _)
          (fun a l r e => ac a e (mem_singleton.mp (so ▸ l)) r)
        have ca : A.card≤3 := by
          change (rays w ((childList v).filter (· ∉ S))).card≤3
          rw [raysCard]
          exact (card_filter_le _ _).trans (childListCard v)
        exact st.trans ((Nat.succ_le_succ ca).trans (depthCapFour h))
      · let u : Fin p := Fin.ofNat p (treeChild v 0)
        have uS : u∈S := by
          obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero kr
          have he : u∈smallCut h (treeChild v 0) (j+1) := smallHead h (treeChild v 0) j
          change u∈smallCut (h+1) v (j+1+1)
          rw [smallParts]
          exact mem_insert_of_mem (mem_union_left _ (mem_union_left _ he))
        have ca : A.card≤2 := by
          change (rays w ((childList v).filter (· ∉ S))).card≤2
          rw [raysCard]
          have sub : (childList v).filter (· ∉ S)⊆(childList v).erase u := by
            intro a ha
            have z := mem_filter.mp ha
            exact mem_erase.mpr ⟨fun eq => z.2 (eq.symm ▸ uS),z.1⟩
          have c := card_le_card sub
          rw [card_erase_of_mem (childListMem v 0)] at c
          have s := childListCard (p := p) v
          omega
        obtain ⟨i,which⟩ := activeBranch k (levelLo (h+1))
        let U : Finset (Fin p) := vertices h (treeChild v i)
        let T : Finset (Fin p) := smallCut h (treeChild v i) (k-i.val*levelLo (h+1))
        let R := internal U (edge (levelLo (d+1+h+1)))
        have cover (a : Fin p×Fin p) (l : a.1∈S) (r : a.2∉S) (e : E a.1 a.2) :
            a∈A ∨ (a.1∈T ∧ a.2∉T ∧ R a.1 a.2) := by
          rcases subtreeParts e.2.1 with root | ⟨j,ju⟩
          · exact .inl (ac a e root r)
          · have jz := otherChildEndpoint b fit j ju e.1 (fun e => r (e.symm ▸ wS))
            have t₁ := (childAtSmallCut b fit j ju).mp l
            have t₂ := fun m => r ((childAtSmallCut b fit j jz).mpr m)
            have tz : 0<k-j.val*levelLo (h+1) := by
              by_contra f
              have zz : k-j.val*levelLo (h+1)=0 := by omega
              rw [zz,smallZero] at t₁
              exact (notMem_empty _ t₁).elim
            have tl : k-j.val*levelLo (h+1)<levelLo (h+1) := by
              by_contra f
              have ge : levelLo (h+1)≤k-j.val*levelLo (h+1) := by omega
              exact t₂ ((smallFull (p := p) (v := treeChild v j) ge).symm ▸ jz)
            have ji := which j tz tl
            subst j
            have ed : edge (levelLo (d+1+h+1)) a.1 a.2 := by
              rw [show d+1+h+1=d+(h+1)+1 by omega]
              exact e.1
            exact .inr ⟨t₁,t₂,ed,ju,jz⟩
        have hh := matchSplit (E := E) (R := R) (S := S) (T := T) A (raysStar _ _) cover
        have loc : matchCount R T≤depthCap h :=
          ih (childIndexBand b i) (childFit fit) _
        exact hh.trans ((Nat.mul_le_mul (Nat.succ_le_succ ca) loc).trans (depthCapStep _))

theorem dfsGlobalWidth {p h : ℕ} [NeZero p] (fit : levelLo (h+1)≤p) (k : ℕ) :
    matchCount (edge (levelLo (h+1))) (prefixCut (listPos (p := p) (dfsSeq p h)) k)≤depthCap h := by
  have data := dfsData fit
  rw [prefixLabels data.1 data.2.2]
  by_cases hk : k≤levelLo (h+1)
  · unfold dfsSeq
    rw [List.take_append_of_le_length (by rwa [walkLen])]
    change matchCount (edge (levelLo (h+1))) (smallCut (p := p) h 0 k)≤depthCap h
    have le := matchRelLe (S := smallCut (p := p) h 0 k)
      (R := internal (vertices h 0) (edge (levelLo (h+1))))
      (fun a z (e : edge (levelLo (h+1)) a z) =>
        ⟨e,(rootSubset fit a).mpr e.1,(rootSubset fit z).mpr e.2.1⟩)
    exact le.trans (by simpa using dfsCutWidth rootBand (by simpa using fit) k)
  · apply (matchTrivial ?_).trans (depthCapPos h)
    intro a z ha hn e
    apply hn
    have zV := (rootSubset fit z).mpr e.2.1
    unfold dfsSeq
    rw [List.take_append,labelSetAppend]
    rw [List.take_of_length_le (by rw [walkLen]; omega)]
    exact mem_union_left _ zV

theorem dfsUpper {p q h : ℕ} [NeZero p] (fit : levelLo (h+1)≤p) (width : depthCap h+1≤q) :
    reader q (listPos (p := p) (dfsSeq p h)) (target (edge (levelLo (h+1)))) := by
  classical
  have d := dfsData fit
  apply readerEncoder _ _ (listPosBij d.1 d.2.1 d.2.2)
  intro i
  exact Classical.choice (matchEnc ((Nat.succ_le_succ (dfsGlobalWidth fit i)).trans width))

def step (a b : Fin 3) : ℤ := if (a.val+1)%3=b.val then 1 else -1

theorem stepCong {a b : Fin 3} (ne : a≠b) :
    step a b ≡ (b.val:ℤ)-(a.val:ℤ) [ZMOD 3] := by
  fin_cases a <;> fin_cases b <;> revert ne <;> decide

theorem stepBound (a b : Fin 3) : -1≤step a b ∧ step a b≤1 := by unfold step; split <;> omega

theorem stepParity (a b : Fin 3) : step a b ≡ 1 [ZMOD 2] := by unfold step; split <;> decide

theorem stepReverse {a b : Fin 3} (h : a≠b) : step b a= -step a b := by
  fin_cases a <;> fin_cases b <;> revert h <;> decide

abbrev Rail := {ab : Fin 3 × Fin 3 // ab.1 ≠ ab.2}

def inner (s : Rail) := s.val.1
def outer (s : Rail) := s.val.2
def baseRail : Rail := ⟨(0,1),by decide⟩
def topRail : Rail := ⟨(1,0),by decide⟩

def bothLegal (a b : Rail) := inner a≠inner b ∧ outer a≠outer b

theorem railEq {a b : Rail} (x : inner a=inner b) (y : outer a=outer b) : a=b :=
  Subtype.ext (Prod.ext x y)

def bottom (h i : ℕ) := 1+i*(h+1)
abbrev C (m h : ℕ) := Fin 5 → Fin (bottom h m+1) → Fin 3

def col {m h : ℕ} (c : C m h) (x y : ℕ) := c (Fin.ofNat 5 x) (Fin.ofNat (bottom h m+1) y)
def live (m h x y : ℕ) := ∀ i<m, ¬(x=2 ∧ bottom h i<y ∧ y<bottom h i+h)

def validPaint {m h : ℕ} (c : C m h) :=
  ∀ x ≤ 4, ∀ y ≤ bottom h m,
    (¬live m h x y → col c x y=0) ∧
    (live m h x y → (x<4 → live m h (x+1) y → col c x y≠col c (x+1) y) ∧
      (y<bottom h m → live m h x (y+1) → col c x y≠col c x (y+1)))

def border {m h : ℕ} (c : C m h) :=
  ∀ x≤4, x≠2 →
    let b : Fin 3 := if x=0 ∨ x=4 then 1 else 0
    let u : Fin 3 := if x=0 ∨ x=4 then 0 else 1
    col c x 0=u ∧ col c x (bottom h m)=b ∧
      ∀ i<m, col c x (bottom h i)=b ∧ col c x (bottom h i+h)=u

def rise {m h : ℕ} (c : C m h) (y : ℕ) :=
  (∑ x ∈ range 2, (step (col c (1+x) y) (col c (2+x) y) -
    step (col c (1+x) (y+h)) (col c (2+x) (y+h)))) +
  (∑ j ∈ range h, (step (col c 3 (y+j)) (col c 3 (y+j+1)) -
    step (col c 1 (y+j)) (col c 1 (y+j+1))))

def admissibleBoard {m n : ℕ} [NeZero m] (w : Fin m → Fin (2*n)) (t : Fin (2*n)) (c : C m (3*n)) :=
  validPaint c ∧ border c ∧ ∀ i<m,
    rise c (bottom (3*n) i) % (6*((2*n:ℕ):ℤ)) =
      (6*((n:ℤ)-(w (Fin.ofNat m i)).val+(t.val:ℤ))) % (6*((2*n:ℕ):ℤ))

def physical {m n : ℕ} [NeZero m] (w : Fin m → Fin (2*n)) :=
  ∃ (c : C m (3*n)) (t : Fin (2*n)),admissibleBoard w t c

theorem bottomStep (h i : ℕ) : bottom h (i+1)=bottom h i+h+1 := by unfold bottom; ring

theorem bottomMono (h : ℕ) : Monotone (bottom h) := by
  intro i j le
  unfold bottom
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _

theorem bottomLt {h i j : ℕ} (ij : i<j) : bottom h i+h<bottom h j := by
  have e := bottomMono h (show i+1≤j by omega)
  rw [bottomStep] at e
  omega

theorem bottomBound {m h i : ℕ} (hi : i<m) (j : ℕ) (hj : j≤h) :
    bottom h i+j<bottom h m := by have := bottomLt (h := h) hi; omega

theorem everyRow {m h y : ℕ} (hy : y≤bottom h m) :
    y=0 ∨ y=bottom h m ∨ ∃ (i : Fin m) (j : Fin (h+1)), y=bottom h i.val+j.val := by
  by_cases z : y=0
  · exact .inl z
  by_cases t : y=bottom h m
  · exact .inr (.inl t)
  right
  right
  let a := (y-1)/(h+1)
  let b := (y-1)%(h+1)
  have hb : b<h+1 := Nat.mod_lt _ (by omega)
  have e := Nat.mod_add_div (y-1) (h+1)
  change b+(h+1)*a=y-1 at e
  rw [Nat.mul_comm (h+1) a] at e
  have ha : a<m := by
    by_contra hn
    have a' : m≤a := by omega
    have g := Nat.mul_le_mul_right (h+1) a'
    unfold bottom at hy t
    omega
  exact ⟨⟨a,ha⟩,⟨b,hb⟩,by change y=bottom h a+b; unfold bottom; omega⟩

theorem rowUnique {m h : ℕ} (i k : Fin m) (j l : Fin (h+1))
    (eq : bottom h i.val+j.val=bottom h k.val+l.val) : i=k ∧ j=l := by
  have ji := j.isLt
  have li := l.isLt
  by_cases s : i=k
  · subst k
    exact ⟨rfl,Fin.ext (by omega)⟩
  · rcases lt_or_gt_of_ne s with q|q
    · have h := bottomLt (h := h) (show i.val < k.val from q)
      omega
    · have h := bottomLt (h := h) (show k.val < i.val from q)
      omega

theorem noHoleColumn {m h x y : ℕ} (nx : x≠2) : live m h x y :=
  fun _ _ z => nx z.1

theorem holeRow {m h : ℕ} (i : Fin m) (j : Fin (h+1)) :
    live m h 2 (bottom h i.val+j.val) ↔ j.val=0 ∨ j.val=h := by
  have ih := i.isLt
  have jh := j.isLt
  constructor
  · intro l
    have z := l i.val ih
    omega
  · intro j' k hk ba
    rcases lt_trichotomy k i.val with ko|ko|ko
    · have v := bottomLt (h := h) ko
      omega
    · subst k
      omega
    · have v := bottomLt (h := h) ko
      omega

theorem outsideHoles {m h : ℕ} : live m h 2 0 ∧ live m h 2 (bottom h m) := by
  constructor
  · intro i hi q
    have := q.2.1
    omega
  · intro i hi q
    have n := bottomLt (h := h) hi
    omega

theorem borderInner {m h : ℕ} {c : C m h} (hc : border c) (i : ℕ) (hi : i<m) :
    col c 1 (bottom h i)=0 ∧ col c 3 (bottom h i)=0 ∧
      col c 1 (bottom h i+h)=1 ∧ col c 3 (bottom h i+h)=1 := by
  have a := (hc 1 (by decide) (by decide)).2.2 i hi
  have b := (hc 3 (by decide) (by decide)).2.2 i hi
  exact ⟨a.1,b.1,a.2,b.2⟩

theorem bareRise {m h : ℕ} {c : C m h} (hc : border c) (hl : validPaint c)
    (i : ℕ) (hi : i<m) :
    rise c (bottom h i) =
      (∑ j ∈ range h, step (col c 3 (bottom h i+j)) (col c 3 (bottom h i+j+1))) -
      (∑ j ∈ range h, step (col c 1 (bottom h i+j)) (col c 1 (bottom h i+j+1))) := by
  obtain ⟨l,r,lt,rt⟩ := borderInner hc i hi
  let a (j : ℕ) := col c 2 (bottom h i+j)
  have z (j : ℕ) (hj : j≤h) (ep : j=0 ∨ j=h) :
      col c 1 (bottom h i+j)≠a j := by
    have ev := bottomBound hi j hj
    have h2 := (holeRow (⟨i,hi⟩ : Fin m) (⟨j,by omega⟩ : Fin (h+1))).mpr ep
    exact ((hl 1 (by decide) (bottom h i+j) ev.le).2 (noHoleColumn (by decide))).1 (by decide) h2
  have nb := z 0 (Nat.zero_le _) (.inl rfl)
  have nt := z h le_rfl (.inr rfl)
  have qb : step (col c 2 (bottom h i)) (col c 1 (bottom h i)) =
      -step (col c 1 (bottom h i)) (col c 2 (bottom h i)) := stepReverse (by simpa [a] using nb)
  have qt : step (col c 2 (bottom h i+h)) (col c 1 (bottom h i+h)) =
      -step (col c 1 (bottom h i+h)) (col c 2 (bottom h i+h)) := stepReverse nt
  have r₀ := r.trans l.symm
  have r₁ := rt.trans lt.symm
  unfold rise
  rw [show (2:ℕ)=Nat.succ 1 by rfl,sum_range_succ]
  simp only [sum_range_one,Nat.add_zero,show (1:ℕ)+1=2 by rfl,show (2:ℕ)+1=3 by rfl,
    r₀,r₁,qb,qt,sum_sub_distrib]
  ring

def laneSum (c : ℕ → Fin 3) (k : ℕ) := ∑ j∈range k,step (c j) (c (j+1))

theorem laneFacts (c : ℕ → Fin 3) (k : ℕ) (proper : ∀ i<k,c i≠c (i+1)) :
    -(k:ℤ)≤laneSum c k ∧ laneSum c k≤(k:ℤ) ∧
    (laneSum c k ≡ (k:ℤ) [ZMOD 2]) ∧ (laneSum c k ≡ ((c k).val:ℤ)-((c 0).val:ℤ) [ZMOD 3]) := by
  induction k with
  | zero => simp [laneSum,Int.ModEq]
  | succ k ih =>
    obtain ⟨low,high,two,three⟩ := ih (fun i hi => proper i (by omega))
    have sd := stepBound (c k) (c (k+1))
    have a := two.add (stepParity (c k) (c (k+1)))
    have b := three.add (stepCong (proper k (by omega)))
    change -(↑(k+1):ℤ) ≤ laneSum c (k+1) ∧ _
    have eq : laneSum c (k+1)=laneSum c k+step (c k) (c (k+1)) := sum_range_succ ..
    rw [eq]
    refine ⟨by omega,by omega,by simpa using a,?_⟩
    convert b using 1
    ring

theorem laneIndex {n : ℕ} (c : ℕ → Fin 3) (proper : ∀ i<3*n,c i≠c (i+1))
    (lo : c 0=0) (hi : c (3*n)=1) :
    ∃ j : Fin n,laneSum c (3*n)=6*(j.val:ℤ)-3*(n:ℤ)+4 := by
  obtain ⟨l,u,two,three⟩ := laneFacts c (3*n) proper
  rw [hi,lo] at three
  change laneSum c (3*n) % 3=1 at three
  unfold Int.ModEq at two
  push_cast at l u two
  let z := (laneSum c (3*n)+3*(n:ℤ)-4)/6
  have z₁ : 0≤z := by dsimp [z]; omega
  have z₂ : z<(n:ℤ) := by dsimp [z]; omega
  exact ⟨⟨z.toNat,by omega⟩,by dsimp [z] at *; omega⟩

theorem scaleSix (a b p : ℤ) :
    (6*a≡6*b [ZMOD 6*p]) ↔ (a≡b [ZMOD p]) := by
  constructor
  · intro h
    obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp h
    apply Int.modEq_iff_dvd.mpr
    refine ⟨k,?_⟩
    have eq : 6*(b-a)=6*(p*k) := by linear_combination hk
    omega
  · intro h
    exact h.mul_left'

def residue {n : ℕ} (k : ℕ) [NeZero n] : Fin n := Fin.ofNat n k

theorem residueEq {n k : ℕ} [NeZero n] (h : k<n) : residue k = (⟨k,h⟩ : Fin n) :=
  Fin.ext (Nat.mod_eq_of_lt h)

def streetOk (h : ℕ) (f : Fin (h+1) → Rail) :=
  f 0=baseRail ∧ f (Fin.last h)=topRail ∧
    ∀ j<h, bothLegal (f (residue j)) (f (residue (j+1)))

abbrev Street (h : ℕ) := {f : Fin (h+1) → Rail // streetOk h f}

def streetWind {h : ℕ} (s : Street h) :=
  laneSum (fun j => inner (s.val (residue j))) h

def hue (a : ℕ) : Fin 3 := Fin.ofNat 3 a

theorem hueNePlus {a r : ℕ} (r₁ : 1≤r) (r₂ : r≤2) : hue a≠hue (a+r) := by
  intro e
  have eq := congrArg Fin.val e
  change a%3=(a+r)%3 at eq
  omega

theorem hueStep (a : ℕ) (r : Fin 2) :
    step (hue a) (hue (a+(r.val+1))) = (if r.val=0 then 1 else -1) := by
  have rl := r.isLt
  unfold step
  change (if (a%3+1)%3=(a+(r.val+1))%3 then (1:ℤ) else -1) = _
  split <;> split <;> omega

def hueRail (a : ℕ) : Rail := ⟨(hue a,hue (a+1)),hueNePlus (by omega) (by omega)⟩

theorem hueBase (a : ℕ) (z : a%3=0) : hueRail a=baseRail := by
  apply railEq <;> apply Fin.ext
  · exact z
  · change (a+1)%3=1; omega

theorem hueRailNePlus (a r : ℕ) (lo : 1≤r) (hi : r≤2) :
    bothLegal (hueRail a) (hueRail (a+r)) := by
  refine ⟨hueNePlus lo hi,?_⟩
  change hue (a+1)≠hue (a+r+1)
  rw [show a+r+1=(a+1)+r by omega]
  exact hueNePlus lo hi

def railTrace (n a t : ℕ) :=
  if t<3*n then hueRail (t+(t-a)) else topRail

theorem traceEnds {n : ℕ} (j : Fin n) :
    railTrace n (3*j.val+1) 0=baseRail ∧
      railTrace n (3*j.val+1) (3*n-1)=baseRail ∧
      railTrace n (3*j.val+1) (3*n)=topRail := by
  have h := j.isLt
  have hi : 0<3*n := by omega
  refine ⟨?_,?_,?_⟩
  · rw [railTrace,ite_eq_left hi]
    simpa only [Nat.zero_sub,Nat.add_zero] using hueBase 0 rfl
  · rw [railTrace,ite_eq_left (by omega)]
    apply hueBase
    omega
  · rw [railTrace,ite_eq_right (by omega)]

theorem traceStep {n a t : ℕ} (h : t+1<3*n) :
    bothLegal (railTrace n a t) (railTrace n a (t+1)) ∧
      step (inner (railTrace n a t)) (inner (railTrace n a (t+1))) =
        (if t<a then 1 else -1) := by
  rw [railTrace,railTrace,ite_eq_left (by omega : t<3*n),ite_eq_left h]
  by_cases ha : t<a
  · have eq : t+1+(t+1-a)=(t+(t-a))+1 := by omega
    rw [eq,ite_eq_left ha]
    exact ⟨hueRailNePlus _ 1 (by omega) (by omega),hueStep _ 0⟩
  · have eq : t+1+(t+1-a)=(t+(t-a))+2 := by omega
    rw [eq,ite_eq_right ha]
    exact ⟨hueRailNePlus _ 2 (by omega) (by omega),hueStep _ 1⟩

theorem traceLast {n : ℕ} (j : Fin n) :
    bothLegal (railTrace n (3*j.val+1) (3*n-1)) (railTrace n (3*j.val+1) (3*n)) ∧
      step (inner (railTrace n (3*j.val+1) (3*n-1))) (inner (railTrace n (3*j.val+1) (3*n)))=1 := by
  rw [(traceEnds j).2.1,(traceEnds j).2.2]
  exact ⟨⟨by decide,by decide⟩,by decide⟩

theorem traceWind {n : ℕ} (j : Fin n) :
    laneSum (fun t => inner (railTrace n (3*j.val+1) t)) (3*n)=6*(j.val:ℤ)-3*(n:ℤ)+4 := by
  let a := 3*j.val+1
  let c (t : ℕ) := inner (railTrace n a t)
  have hub := j.isLt
  have front (k : ℕ) (hk : k<3*n) :
      laneSum c k = if k≤a then (k:ℤ) else 2*(a:ℤ)-(k:ℤ) := by
    induction k with
    | zero => simp [laneSum]
    | succ k ih =>
      have ei : laneSum c (k+1)=laneSum c k+step (c k) (c (k+1)) := sum_range_succ ..
      have ste := (traceStep (a := a) hk).2
      change step (c k) (c (k+1))=(if k<a then 1 else -1) at ste
      rw [ei,ih (by omega),ste]
      split <;> split <;> split <;> omega
  have last : (3*n-1)+1=3*n := by omega
  have ei : laneSum c ((3*n-1)+1)=laneSum c (3*n-1)+step (c (3*n-1)) (c ((3*n-1)+1)) :=
    sum_range_succ ..
  have se : step (c (3*n-1)) (c (3*n))=1 := (traceLast j).2
  have f := front (3*n-1) (by omega)
  rw [last,f,ite_eq_right (by dsimp [a]; omega),se] at ei
  change laneSum c (3*n)=_
  have Z : ((3*n-1:ℕ):ℤ)=3*(n:ℤ)-1 := by omega
  have ac : (a:ℤ)=3*(j.val:ℤ)+1 := by dsimp [a]
  rw [Z,ac] at ei
  omega

def chargeStreet {n : ℕ} (j : Fin n) : Street (3*n) :=
  ⟨fun i => railTrace n (3*j.val+1) i.val,by
    refine ⟨(traceEnds j).1,(traceEnds j).2.2,fun t ht => ?_⟩
    rw [residueEq (show t<3*n+1 by omega),residueEq (show t+1<3*n+1 by omega)]
    change bothLegal (railTrace n (3*j.val+1) t) (railTrace n (3*j.val+1) (t+1))
    by_cases h : t+1<3*n
    · exact (traceStep h).1
    · have eq : t=3*n-1 := by omega
      rw [eq,show (3*n-1)+1=3*n by omega]
      exact (traceLast j).1⟩

theorem chargeWind {n : ℕ} (j : Fin n) :
    streetWind (chargeStreet j)=6*(j.val:ℤ)-3*(n:ℤ)+4 := by
  rw [←traceWind j]
  unfold streetWind laneSum
  apply sum_congr rfl
  intro i hi
  have lt := mem_range.mp hi
  dsimp only
  rw [residueEq (show i<3*n+1 by omega),residueEq (show i+1<3*n+1 by omega)]
  rfl

abbrev Row (m h : ℕ) := Bool ⊕ (Fin m × Fin (h+1))

def rowVal {m h : ℕ} (a : Row m h) : Fin (bottom h m+1) := match a with
  | Sum.inl false => ⟨0,by unfold bottom; omega⟩
  | Sum.inl true => Fin.last (bottom h m)
  | Sum.inr (i,j) => ⟨bottom h i.val + j.val,
    Nat.lt_succ_of_lt (bottomBound i.isLt j.val (Nat.le_of_lt_succ j.isLt))⟩

theorem rowValInj {m h : ℕ} : Function.Injective (rowVal (m := m) (h := h)) := by
  intro a b eq
  have ep := congrArg Fin.val eq
  rcases a with a|⟨a,j⟩ <;> rcases b with b|⟨b,k⟩
  · cases a <;> cases b <;> try rfl
    · change 0=bottom h m at ep
      unfold bottom at ep
      omega
    · change bottom h m=0 at ep
      unfold bottom at ep
      omega
  · have hy := bottomBound b.isLt k.val (Nat.le_of_lt_succ k.isLt)
    cases a
    · change 0=bottom h b.val+k.val at ep
      unfold bottom at ep
      omega
    · change bottom h m=bottom h b.val+k.val at ep
      omega
  · have hy := bottomBound a.isLt j.val (Nat.le_of_lt_succ j.isLt)
    cases b
    · change bottom h a.val+j.val=0 at ep
      unfold bottom at ep
      omega
    · change bottom h a.val+j.val=bottom h m at ep
      omega
  · have he := rowUnique a b j k ep
    exact congrArg Sum.inr (Prod.ext he.1 he.2)

theorem rowValOnto {m h : ℕ} : Function.Surjective (rowVal (m := m) (h := h)) := by
  intro a
  rcases everyRow (Nat.le_of_lt_succ a.isLt) with h0|h1|⟨i,j,hj⟩
  · exact ⟨Sum.inl false,Fin.ext h0.symm⟩
  · exact ⟨Sum.inl true,Fin.ext h1.symm⟩
  · exact ⟨Sum.inr (i,j),Fin.ext hj.symm⟩

noncomputable def rowMap (m h : ℕ) : Row m h ≃ Fin (bottom h m+1) :=
  Equiv.ofBijective rowVal ⟨rowValInj,rowValOnto⟩

theorem rowInverse {m h : ℕ} (a : Row m h) : (rowMap m h).symm (rowVal a)=a :=
  (rowMap m h).symm_apply_apply a

def rowRail {m h : ℕ} (S : Fin m → Street h) : Row m h → Rail
  | Sum.inl false => topRail
  | Sum.inl true => baseRail
  | Sum.inr (i,j) => (S i).val j

def rowMiddle {m h : ℕ} : Row m h → Fin 3
  | Sum.inl false => 0
  | Sum.inl true => 1
  | Sum.inr (_,j) => if j.val=0 then 1 else 0

def rowHue (l r : Rail) (c : Fin 3) (x : Fin 5) : Fin 3 :=
  if x.val=0 then outer l else if x.val=1 then inner l else if x.val=2 then c
  else if x.val=3 then inner r else outer r

noncomputable def fillBoard {m h : ℕ} (L R : Fin m → Street h) : C m h :=
  fun x y => let a := (rowMap m h).symm y; rowHue (rowRail L a) (rowRail R a) (rowMiddle a) x

theorem fillAt {m h : ℕ} (L R : Fin m → Street h) (r : Row m h) (x : ℕ) (hx : x<5) :
    col (fillBoard L R) x (rowVal r).val= rowHue (rowRail L r) (rowRail R r) (rowMiddle r) ⟨x,hx⟩ := by
  have eqFin : Fin.ofNat (bottom h m+1) (rowVal r).val=rowVal r :=
    Fin.ext (Nat.mod_eq_of_lt (rowVal r).isLt)
  have eqx : Fin.ofNat 5 x=(⟨x,hx⟩ : Fin 5) := Fin.ext (Nat.mod_eq_of_lt hx)
  simp only [col,fillBoard,eqFin,eqx,rowInverse]

theorem fillL0 {m h : ℕ} (L R : Fin m → Street h) (r : Row m h) :
    col (fillBoard L R) 0 (rowVal r).val=outer (rowRail L r) := fillAt L R r 0 (by decide)

theorem fillL1 {m h : ℕ} (L R : Fin m → Street h) (r : Row m h) :
    col (fillBoard L R) 1 (rowVal r).val=inner (rowRail L r) := fillAt L R r 1 (by decide)

theorem fillMid {m h : ℕ} (L R : Fin m → Street h) (r : Row m h) :
    col (fillBoard L R) 2 (rowVal r).val=rowMiddle r := fillAt L R r 2 (by decide)

theorem fillR3 {m h : ℕ} (L R : Fin m → Street h) (r : Row m h) :
    col (fillBoard L R) 3 (rowVal r).val=inner (rowRail R r) := fillAt L R r 3 (by decide)

theorem fillR4 {m h : ℕ} (L R : Fin m → Street h) (r : Row m h) :
    col (fillBoard L R) 4 (rowVal r).val=outer (rowRail R r) := fillAt L R r 4 (by decide)

theorem atFirst {m h : ℕ} (i : Fin m) : (rowVal (Sum.inr (i,(0:Fin (h+1))))).val=bottom h i.val := by
  change bottom h i.val+0=_
  omega

theorem atLast {m h : ℕ} (i : Fin m) : (rowVal (Sum.inr (i,Fin.last h))).val=bottom h i.val+h := rfl

theorem railFirst {m h : ℕ} (L : Fin m → Street h) (i : Fin m) :
    rowRail L (Sum.inr (i,(0:Fin (h+1))))=baseRail := (L i).property.1

theorem railLast {m h : ℕ} (L : Fin m → Street h) (i : Fin m) :
    rowRail L (Sum.inr (i,Fin.last h))=topRail := (L i).property.2.1

theorem centerFirst {m h : ℕ} (i : Fin m) :
    rowMiddle (Sum.inr (i,(0:Fin (h+1))))=1 := by simp [rowMiddle]

theorem centerLast {m h : ℕ} (hh : 0<h) (i : Fin m) :
    rowMiddle (Sum.inr (i,Fin.last h))=0 := by simp [rowMiddle,hh.ne']

theorem rowCase {m h : ℕ} (y : ℕ) (hy : y≤bottom h m) :
    ∃ r : Row m h, (rowVal r).val=y := by
  obtain ⟨r,rr⟩ := rowValOnto (⟨y,by omega⟩ : Fin (bottom h m+1))
  exact ⟨r,congrArg Fin.val rr⟩

theorem rowLiveZero {m h : ℕ} (a : Row m h)
    (no : ¬live m h 2 (rowVal a).val) : rowMiddle a=0 := by
  rcases a with b|⟨i,j⟩
  · cases b
    · exact (no outsideHoles.1).elim
    · exact (no outsideHoles.2).elim
  · have ne : j.val≠0 := fun h => no ((holeRow i j).mpr (.inl h))
    simp [rowMiddle,ne]

theorem middleDiff {m h : ℕ} (hh : 0<h) (T : Fin m → Street h) (a : Row m h)
    (ok : live m h 2 (rowVal a).val) : rowMiddle a≠inner (rowRail T a) := by
  rcases a with b|⟨i,j⟩
  · cases b
    · change (0:Fin 3)≠1; decide
    · change (1:Fin 3)≠0; decide
  · rcases (holeRow i j).mp ok with h₀|hj
    · have eq : j=0 := Fin.ext h₀
      subst j
      rw [centerFirst,railFirst]
      decide
    · have eq : j=Fin.last h := Fin.ext hj
      subst j
      rw [centerLast hh,railLast]
      decide

theorem fillBorder {m h : ℕ} (L R : Fin m → Street h) : border (fillBoard L R) := by
  intro x hx nx
  have dis : x=0 ∨ x=1 ∨ x=3 ∨ x=4 := by omega
  have q (r : Row m h) (a : Rail) (hl : rowRail L r=a) (hr : rowRail R r=a) :
      col (fillBoard L R) x (rowVal r).val=if x=0 ∨ x=4 then outer a else inner a := by
    rcases dis with rfl|rfl|rfl|rfl
    · exact (fillL0 L R r).trans (congrArg outer hl)
    · exact (fillL1 L R r).trans (congrArg inner hl)
    · exact (fillR3 L R r).trans (congrArg inner hr)
    · exact (fillR4 L R r).trans (congrArg outer hr)
  refine ⟨q (Sum.inl false) topRail rfl rfl,q (Sum.inl true) baseRail rfl rfl,fun i hi => ?_⟩
  let j : Fin m := ⟨i,hi⟩
  have p := q (Sum.inr (j,0)) baseRail (railFirst L j) (railFirst R j)
  have s := q (Sum.inr (j,Fin.last h)) topRail (railLast L j) (railLast R j)
  rw [atFirst] at p
  rw [atLast] at s
  exact ⟨p,s⟩

theorem stepRows {m h y : ℕ} (hy : y<bottom h m) :
    (∃ k≤m,y=k*(h+1)) ∨ ∃ (i : Fin m) (j : Fin (h+1)),
      j.val<h ∧ y=(rowVal (Sum.inr (i,j))).val := by
  rcases everyRow hy.le with h0|h1|⟨i,j,e⟩
  · exact .inl ⟨0,by omega,by simpa using h0⟩
  · omega
  · by_cases d : j.val<h
    · exact .inr ⟨i,j,d,e⟩
    · have q : y=bottom h i.val+h := by have := j.isLt; omega
      left
      refine ⟨i.val+1,i.isLt,?_⟩
      rw [q]
      unfold bottom
      ring

theorem seamEndRows {m h k : ℕ} (km : k≤m) :
    (k*(h+1)=0 ∨ ∃ i<m, k*(h+1)=bottom h i+h) ∧
      (bottom h k=bottom h m ∨ ∃ i<m, bottom h k=bottom h i) := by
  constructor
  · by_cases s : k=0
    · exact .inl (by simp [s])
    · refine .inr ⟨k-1,by omega,?_⟩
      have e : k-1+1=k := by omega
      have q := bottomStep h (k-1)
      rw [e] at q
      unfold bottom at q ⊢
      omega
  · by_cases s : k=m
    · exact .inl (by rw [s])
    · exact .inr ⟨k,by omega,rfl⟩

theorem fillSeam {m h k x : ℕ} (hh : 0<h) (L R : Fin m → Street h) (km : k≤m) (hx : x≤4) :
    col (fillBoard L R) x (k*(h+1))≠col (fillBoard L R) x (bottom h k) := by
  obtain ⟨u,v⟩ := seamEndRows (h := h) km
  by_cases a : x=2
  · subst x
    have a₀ : col (fillBoard L R) 2 (k*(h+1))=0 := by
      rcases u with e|⟨i,hi,e⟩
      · rw [e]
        exact fillMid L R (Sum.inl false)
      · let j : Fin m := ⟨i,hi⟩
        have g := fillMid L R (Sum.inr (j,Fin.last h))
        rw [atLast,centerLast hh] at g
        exact e.symm ▸ g
    have a₁ : col (fillBoard L R) 2 (bottom h k)=1 := by
      rcases v with e|⟨i,hi,e⟩
      · rw [e]
        exact fillMid L R (Sum.inl true)
      · let j : Fin m := ⟨i,hi⟩
        have g := fillMid L R (Sum.inr (j,0))
        rw [atFirst,centerFirst] at g
        exact e.symm ▸ g
    rw [a₀,a₁]
    decide
  · have p := fillBorder L R x hx a
    let up : Fin 3 := if x=0 ∨ x=4 then 0 else 1
    let down : Fin 3 := if x=0 ∨ x=4 then 1 else 0
    have b₀ : col (fillBoard L R) x (k*(h+1))=up := by
      rcases u with e|⟨i,hi,e⟩
      · rw [e]; exact p.1
      · rw [e]; exact (p.2.2 i hi).2
    have b₁ : col (fillBoard L R) x (bottom h k)=down := by
      rcases v with e|⟨i,hi,e⟩
      · rw [e]; exact p.2.1
      · rw [e]; exact (p.2.2 i hi).1
    rw [b₀,b₁]
    unfold up down
    split <;> simp_all

theorem fillLegal {m h : ℕ} (hh : 2≤h) (L R : Fin m → Street h) :
    validPaint (fillBoard L R) := by
  intro x hx y hy
  obtain ⟨a,ae⟩ := rowCase y hy
  refine ⟨?_,fun l => ⟨?_,?_⟩⟩
  · intro l
    have eq : x=2 := by by_contra n; exact l (noHoleColumn n)
    subst x
    rw [←ae,fillMid]
    exact rowLiveZero a (ae ▸ l)
  · intro xx ll
    rw [←ae] at l ll ⊢
    have cases : x=0 ∨ x=1 ∨ x=2 ∨ x=3 := by omega
    rcases cases with rfl|rfl|rfl|rfl
    · rw [fillL0,fillL1]
      exact (rowRail L a).property.symm
    · rw [fillL1,fillMid]
      exact (middleDiff (by omega) L a ll).symm
    · rw [fillMid,fillR3]
      exact middleDiff (by omega) R a l
    · rw [fillR3,fillR4]
      exact (rowRail R a).property
  · intro ylt next
    rcases stepRows ylt with ⟨k,km,e⟩|⟨i,j,jh,e⟩
    · rw [e,show k*(h+1)+1=bottom h k by unfold bottom; ring]
      exact fillSeam (by omega) L R km hx
    · let k : Fin (h+1) := ⟨j.val+1,by omega⟩
      have e' : y+1=(rowVal (Sum.inr (i,k))).val := by
        change y+1=bottom h i.val+(j.val+1)
        change y=bottom h i.val+j.val at e
        omega
      have xne : x≠2 := by
        intro hx
        subst x
        rw [e] at l
        rw [e'] at next
        have p := (holeRow i j).mp l
        have q := (holeRow i k).mp next
        change j.val+1=0 ∨ j.val+1=h at q
        omega
      have resj : residue j.val=j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
      have resk : residue (j.val+1)=k := Fin.ext (Nat.mod_eq_of_lt k.isLt)
      have l' : bothLegal ((L i).val j) ((L i).val k) := by
        have leg := (L i).property.2.2 j.val jh
        rwa [resj,resk] at leg
      have r' : bothLegal ((R i).val j) ((R i).val k) := by
        have leg := (R i).property.2.2 j.val jh
        rwa [resj,resk] at leg
      have link : (rowVal (Sum.inr (i,j))).val+1=(rowVal (Sum.inr (i,k))).val :=
        (congrArg (·+1) e).symm.trans e'
      rw [e,link]
      have d : x=0 ∨ x=1 ∨ x=3 ∨ x=4 := by omega
      rcases d with rfl|rfl|rfl|rfl
      · rw [fillL0,fillL0]; exact l'.2
      · rw [fillL1,fillL1]; exact l'.1
      · rw [fillR3,fillR3]; exact r'.1
      · rw [fillR4,fillR4]; exact r'.2

theorem filledRise {m h : ℕ} (hh : 2≤h) (L R : Fin m → Street h) (i : Fin m) :
    rise (fillBoard L R) (bottom h i.val)=streetWind (R i)-streetWind (L i) := by
  rw [bareRise (fillBorder L R) (fillLegal hh L R) i.val i.isLt]
  have a (k : ℕ) (hk : k≤h) :
      col (fillBoard L R) 3 (bottom h i.val+k)=inner ((R i).val (residue k)) := by
    have u := fillR3 L R (.inr (i,⟨k,by omega⟩))
    rw [residueEq (show k<h+1 by omega)]
    exact u
  have b (k : ℕ) (hk : k≤h) :
      col (fillBoard L R) 1 (bottom h i.val+k)=inner ((L i).val (residue k)) := by
    have u := fillL1 L R (.inr (i,⟨k,by omega⟩))
    rw [residueEq (show k<h+1 by omega)]
    exact u
  unfold streetWind laneSum
  congr 1 <;> apply sum_congr rfl <;> intro k hk <;> have t := mem_range.mp hk
  · dsimp only
    rw [Nat.add_assoc,a k (by omega),a (k+1) (by omega)]
  · dsimp only
    rw [Nat.add_assoc,b k (by omega),b (k+1) (by omega)]

theorem chargeCriterion {n : ℕ} (x t : Fin (2*n)) :
    (∃ i j : Fin n,(j.val:ℤ)-(i.val:ℤ) ≡ (n:ℤ)-(x.val:ℤ)+(t.val:ℤ) [ZMOD ((2*n:ℕ):ℤ)]) ↔ x≠t := by
  have xp := x.isLt
  have tp := t.isLt
  have n₀ : 0<(n:ℤ) := by omega
  push_cast
  constructor
  · rintro ⟨i,j,e⟩ rfl
    have ip := i.isLt
    have jp := j.isLt
    obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp e
    by_cases h : k≤0
    · have b : (2*(n:ℤ))*k≤0 := by
        simpa using mul_le_mul_of_nonneg_left h (show 0≤2*(n:ℤ) by omega)
      omega
    · have b : 2*(n:ℤ)≤(2*(n:ℤ))*k := by
        simpa using mul_le_mul_of_nonneg_left (show 1≤k by omega) (show 0≤2*(n:ℤ) by omega)
      omega
  · intro h
    have ne : x.val≠t.val := fun e => h (Fin.ext e)
    let d : ℤ := if x.val<t.val then (t.val:ℤ)-(x.val:ℤ)-(n:ℤ) else (n:ℤ)-(x.val:ℤ)+(t.val:ℤ)
    have db : -(n:ℤ)<d ∧ d<(n:ℤ) := by dsimp only [d]; split <;> omega
    let i : Fin n := ⟨(-d).toNat,by omega⟩
    let j : Fin n := ⟨d.toNat,by omega⟩
    have eq : (j.val:ℤ)-(i.val:ℤ)=d := by dsimp [i,j]; omega
    refine ⟨i,j,?_⟩
    rw [eq]
    apply Int.modEq_iff_dvd.mpr
    by_cases xt : x.val<t.val
    · exact ⟨1,by simp [d,xt]; ring⟩
    · exact ⟨0,by simp [d,xt]⟩

theorem knownCharge {m n : ℕ} [NeZero m] {w : Fin m → Fin (2*n)} {t : Fin (2*n)}
    {c : C m (3*n)} (ok : admissibleBoard w t c) (i : Fin m) :
    ∃ a b : Fin n,(b.val:ℤ)-(a.val:ℤ) ≡ (n:ℤ)-(w i).val+(t.val:ℤ) [ZMOD ((2*n:ℕ):ℤ)] := by
  let g (x : ℕ) (j : ℕ) := col c x (bottom (3*n) i.val+j)
  have good (x : ℕ) (x₄ : x≤4) (x₂ : x≠2) (lo : g x 0=0) (hi : g x (3*n)=1) :
      ∃ j : Fin n,laneSum (g x) (3*n)=6*(j.val:ℤ)-3*(n:ℤ)+4 := by
    apply laneIndex (g x) _ lo hi
    intro j jh
    have hb := bottomBound i.isLt j (by omega : j≤3*n)
    have x' := ((ok.1 x x₄ _ hb.le).2 (noHoleColumn x₂)).2 hb (noHoleColumn x₂)
    simpa [g,Nat.add_assoc] using x'
  obtain ⟨l,r,l',r'⟩ := borderInner ok.2.1 i.val i.isLt
  obtain ⟨a,ha⟩ := good 1 (by decide) (by decide) (by simpa [g] using l) l'
  obtain ⟨b,hb⟩ := good 3 (by decide) (by decide) (by simpa [g] using r) r'
  have br : rise c (bottom (3*n) i.val)=laneSum (g 3) (3*n)-laneSum (g 1) (3*n) := by
    rw [bareRise ok.2.1 ok.1 _ i.isLt]
    simp only [laneSum,g,Nat.add_assoc]
  have riseEq : rise c (bottom (3*n) i.val)=6*((b.val:ℤ)-(a.val:ℤ)) := by
    rw [br,ha,hb]
    ring
  have tested := ok.2.2 i.val i.isLt
  have conv : Fin.ofNat m i.val=i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  rw [riseEq,conv] at tested
  exact ⟨a,b,(scaleSix _ _ _).mp tested⟩

theorem constructBoard {m n : ℕ} [NeZero m] (hn : 0<n)
    (w : Fin m → Fin (2*n)) (t : Fin (2*n)) (missing : ∀ i,t≠w i) :
    ∃ c : C m (3*n), admissibleBoard w t c := by
  classical
  have ex (i : Fin m) := (chargeCriterion (w i) t).mpr (missing i).symm
  choose a b eq using ex
  let L (i : Fin m) := chargeStreet (a i)
  let R (i : Fin m) := chargeStreet (b i)
  have ht : 2≤3*n := by omega
  refine ⟨fillBoard L R,fillLegal ht L R,fillBorder L R,fun j jh => ?_⟩
  let i : Fin m := ⟨j,jh⟩
  have r : rise (fillBoard L R) (bottom (3*n) j)=streetWind (chargeStreet (b i))-streetWind (chargeStreet (a i)) :=
    filledRise ht L R i
  rw [chargeWind,chargeWind] at r
  have s : rise (fillBoard L R) (bottom (3*n) j)=6*((b i).val-(a i).val : ℤ) := by
    rw [r]; ring
  rw [s,show Fin.ofNat m j=i from Fin.ext (Nat.mod_eq_of_lt jh)]
  exact (scaleSix _ _ _).mpr (eq i)

theorem physicalIff {n : ℕ} [NeZero (2*n)] (hn : 0<n) (x : Word (2*n)) :
    physical x ↔ ¬Function.Injective x := by
  classical
  constructor
  · rintro ⟨c,t,ok⟩ inj
    obtain ⟨i,hi⟩ := (Finite.injective_iff_surjective.mp inj) t
    exact ((chargeCriterion _ _).mp (knownCharge ok i)) hi
  · intro h
    have ns : ¬Function.Surjective x := fun s => h (Finite.injective_iff_surjective.mpr s)
    unfold Function.Surjective at ns
    push Not at ns
    obtain ⟨t,mt⟩ := ns
    obtain ⟨c,ok⟩ := constructBoard hn x t (fun i => (mt i).symm)
    exact ⟨c,t,ok⟩

def family {p r : ℕ} (E : Fin p → Fin p → Prop) (S U : Finset (Fin p))
    (M : Fin r → Finset (Fin p×Fin p)) :=
  (∀ i,crossPairs E S (M i)) ∧ (∀ i a,a∈M i → a.1∈U ∧ a.2∈U) ∧
    Function.Injective (fun i => (M i).image Prod.snd)

theorem emptyFamily {p : ℕ} (E : Fin p → Fin p → Prop) (S U : Finset (Fin p)) :
    family E S U (fun _ : Fin 1 => ∅) := by
  refine ⟨?_,?_,fun a b _ => Subsingleton.elim a b⟩
  · intro i
    exact ⟨fun a m => (notMem_empty a m).elim,fun a m => (notMem_empty a m).elim⟩
  · intro i a ha
    exact (notMem_empty a ha).elim

theorem extendFamily {p r : ℕ} {E : Fin p → Fin p → Prop} {S U D : Finset (Fin p)}
    {w : Fin p} (wS : w∈S) (wU : w∈U) (wD : w∉D) (dU : D⊆U)
    (A : Finset (Fin p)) (sep : Disjoint A D)
    (ok : ∀ a∈A,a∉S ∧ E w a ∧ a∈U)
    {M : Fin r → Finset (Fin p×Fin p)} (mf : family E S D M) :
    ∃ B : Fin ((A.card+1)*r) → Finset (Fin p×Fin p),family E S U B := by
  classical
  let mark : Option ↥A → Finset (Fin p×Fin p)
    | none => ∅
    | some a => {(w,a.val)}
  have markFacts (o : Option ↥A) (a : Fin p×Fin p) (h : a∈mark o) : a.1=w ∧ a.2∈A := by
    cases o with
    | none => exact (notMem_empty a h).elim
    | some u =>
      have e : a=(w,u.val) := mem_singleton.mp h
      rw [e]
      exact ⟨rfl,u.property⟩
  have markSingle (o : Option ↥A) (a b : Fin p×Fin p) (ha : a∈mark o) (hb : b∈mark o) : a=b := by
    cases o with
    | none => exact (notMem_empty a ha).elim
    | some u => exact (mem_singleton.mp ha).trans (mem_singleton.mp hb).symm
  have markDistinct : Function.Injective (fun o => (mark o).image Prod.snd) := by
    rintro (a|a) (b|b) h
    · rfl
    · simp [mark] at h
    · simp [mark] at h
    · have e : a.val=b.val := by simpa [mark] using h
      exact congrArg some (Subtype.ext e)
  let f (z : Option ↥A × Fin r) := M z.2∪mark z.1
  have fc (z : Option ↥A × Fin r) : crossPairs E S (f z) := by
    constructor
    · intro a ha
      rcases mem_union.mp ha with m|m
      · exact (mf.1 z.2).1 a m
      · have ⟨x,y⟩ := markFacts z.1 a m
        exact ⟨x.symm ▸ wS,(ok _ y).1,x.symm ▸ (ok _ y).2.1⟩
    · have noHit (a b : Fin p×Fin p) (ha : a∈M z.2) (hb : b∈mark z.1) :
          ¬(a.1=b.1 ∨ a.2=b.2) := by
        have ⟨a₁,a₂⟩ := mf.2.1 z.2 a ha
        have ⟨b₁,b₂⟩ := markFacts z.1 b hb
        rintro (e|e)
        · exact wD (b₁ ▸ (e ▸ a₁))
        · exact (Finset.disjoint_left.mp sep) b₂ (e ▸ a₂)
      intro a ha b hb meet
      rcases mem_union.mp ha with aa|aa <;> rcases mem_union.mp hb with bb|bb
      · exact (mf.1 z.2).2 a aa b bb meet
      · exact (noHit a b aa bb meet).elim
      · exact (noHit b a bb aa (meet.elim (fun h => .inl h.symm) (fun h => .inr h.symm))).elim
      · exact markSingle z.1 a b aa bb
  have mu (z : Option ↥A × Fin r) (a : Fin p×Fin p) (az : a∈f z) : a.1∈U ∧ a.2∈U := by
    rcases mem_union.mp az with h|h
    · exact ⟨dU (mf.2.1 _ _ h).1,dU (mf.2.1 _ _ h).2⟩
    · have m := markFacts _ _ h
      exact ⟨m.1.symm ▸ wU,(ok _ m.2).2.2⟩
  have parts (z : Option ↥A × Fin r) :
      ((f z).image Prod.snd)∩D=(M z.2).image Prod.snd ∧
      ((f z).image Prod.snd)\D=(mark z.1).image Prod.snd := by
    have l (y : Fin p) (h : y∈(M z.2).image Prod.snd) : y∈D := by
      obtain ⟨a,ma,rfl⟩ := mem_image.mp h
      exact (mf.2.1 _ _ ma).2
    have r (y : Fin p) (h : y∈(mark z.1).image Prod.snd) : y∉D := by
      obtain ⟨a,ma,rfl⟩ := mem_image.mp h
      exact (Finset.disjoint_left.mp sep) (markFacts _ _ ma).2
    constructor <;> ext x <;> simp only [f,image_union,mem_inter,mem_union,mem_sdiff] <;> tauto
  have fi : Function.Injective (fun z => (f z).image Prod.snd) := by
    intro a b eq
    apply Prod.ext
    · apply markDistinct
      change (mark a.1).image Prod.snd=(mark b.1).image Prod.snd
      rw [←(parts a).2,←(parts b).2]
      rw [show (f a).image Prod.snd=(f b).image Prod.snd from eq]
    · apply mf.2.2
      change (M a.2).image Prod.snd=(M b.2).image Prod.snd
      rw [←(parts a).1,←(parts b).1]
      rw [show (f a).image Prod.snd=(f b).image Prod.snd from eq]
  let e : Fin ((A.card+1)*r) ≃ Option ↥A × Fin r := Fintype.equivOfCardEq (by simp [Fintype.card_prod])
  exact ⟨fun i => f (e i),fun i => fc (e i),fun i => mu (e i),fi.comp e.injective⟩

theorem childListChar {p : ℕ} [NeZero p] (v : ℕ) {z : Fin p} :
    z∈childList v ↔ ∃ i : Fin 3, z=Fin.ofNat p (treeChild v i) := by
  constructor
  · intro h
    simp only [childList,mem_insert,mem_singleton] at h
    rcases h with e|e|e
    · exact ⟨0,e⟩
    · exact ⟨1,e⟩
    · exact ⟨2,e⟩
  · rintro ⟨i,rfl⟩
    exact childListMem v i

theorem childListExact {p d h v : ℕ} [NeZero p] (b : band d v) (fit : levelLo (d+(h+1)+1)≤p) :
    (childList (p := p) v).card=3 := by
  let child (i : Fin 3) : Fin p := Fin.ofNat p (treeChild v i)
  have inj : Function.Injective child := by
    intro a c e
    by_contra n
    have h₁ := rootFit (childIndexBand b a) (childFit fit)
    have h₂ := rootFit (childIndexBand b c) (childFit fit)
    have eq := congrArg Fin.val e
    change (treeChild v a)%p=(treeChild v c)%p at eq
    rw [Nat.mod_eq_of_lt h₁,Nat.mod_eq_of_lt h₂] at eq
    exact childIndexNe n eq
  have image : childList v=(univ : Finset (Fin 3)).image child := by
    ext z
    simp only [childListChar,mem_image,mem_univ,true_and]
    exact ⟨fun ⟨i,h⟩ => ⟨i,h.symm⟩,fun ⟨i,h⟩ => ⟨i,h.symm⟩⟩
  rw [image,card_image_of_injective _ inj]
  simp

theorem levelGe (h : ℕ) : h≤levelLo h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    change h+1≤3*levelLo h+1
    omega

theorem descentCut {p : ℕ} [NeZero p] (h v : ℕ) :
    smallCut (p := p) (h+1) v (h+1)=insert (Fin.ofNat p v) (smallCut h (treeChild v 0) h) := by
  rw [smallParts]
  have hL := levelGe (h+1)
  rw [show h-levelLo (h+1)=0 by omega,show h-2*levelLo (h+1)=0 by omega,smallZero,smallZero]
  simp

theorem capEq {h : ℕ} (h₁ : 1≤h) : depthCap h=4*3^(h-1) := by
  cases h with
  | zero => omega
  | succ h => rfl

theorem dfsFamily {p d h v : ℕ} [NeZero p] (b : band d v) (fit : levelLo (d+h+1)≤p) :
    ∃ M : Fin (depthCap h) → Finset (Fin p×Fin p),
      family (edge (levelLo (d+h+1))) (smallCut h v h) (vertices h v) M := by
  classical
  induction h generalizing d v with
  | zero => exact ⟨_,emptyFamily _ _ _⟩
  | succ h ih =>
    let N := levelLo (d+(h+1)+1)
    let w : Fin p := Fin.ofNat p v
    let S : Finset (Fin p) := smallCut (h+1) v (h+1)
    let U : Finset (Fin p) := vertices (h+1) v
    let T : Finset (Fin p) := smallCut h (treeChild v 0) h
    let D : Finset (Fin p) := vertices h (treeChild v 0)
    let L : Finset (Fin p) := childList v
    have S₀ : S=insert w T := descentCut h v
    have wS : w∈S := smallRoot h v h
    have wU : w∈U := rootVertex b fit
    have wD : w∉D := childNoRoot b fit (childIndexLo 0) (childIndexHi 0)
    have Dsub : D⊆U := childSubtree h v 0
    have childRoot (z : Fin p) (hz : z∈L) :
        ∃ i : Fin 3,z=Fin.ofNat p (treeChild v i) ∧ z∈vertices h (treeChild v i) ∧ edge N w z := by
      obtain ⟨i,rfl⟩ := (childListChar v).mp hz
      exact ⟨i,rfl,rootVertex (childIndexBand b i) (childFit fit),childLink b fit (childIndexLo i) (childIndexHi i)⟩
    have cardL := childListExact b fit
    by_cases h₀ : h=0
    · have S1 : S={w} := by
        change smallCut (h+1) v (h+1)={Fin.ofNat p v}
        rw [h₀,cutAtRoot]
      have ok : ∀ z∈L,z∉S ∧ edge N w z ∧ z∈U := by
        intro z hz
        obtain ⟨i,_,loc,e⟩ := childRoot z hz
        exact ⟨fun h => edgeDistinct e (mem_singleton.mp (S1 ▸ h)).symm,e,childSubtree h v i loc⟩
      obtain ⟨M,okM⟩ := extendFamily wS wU (notMem_empty w) (empty_subset U) L (disjoint_empty_right _)
        ok (emptyFamily (edge N) S ∅)
      have eq : (L.card+1)*1=depthCap (h+1) := by rw [h₀]; change (L.card+1)*1=4; rw [cardL]
      exact eq ▸ ⟨M,okM⟩
    · let A := L.erase (Fin.ofNat p (treeChild v 0))
      have sep : Disjoint A D := by
        apply Finset.disjoint_left.mpr
        intro z ha hd
        obtain ⟨ne,mem⟩ := mem_erase.mp ha
        obtain ⟨i,r,hm,_⟩ := childRoot z mem
        have i0 : i≠0 := fun q => ne (q ▸ r)
        exact (Finset.disjoint_left.mp (subtreeDisjoint (childIndexBand b i) (childIndexBand b 0)
          (childFit fit) (childIndexNe i0))) hm hd
      have ok : ∀ z∈A,z∉S ∧ edge N w z ∧ z∈U := by
        intro z az
        obtain ⟨i,_,inT,e⟩ := childRoot z (mem_erase.mp az).2
        refine ⟨?_,e,childSubtree h v i inT⟩
        rw [S₀]
        intro h
        rcases mem_insert.mp h with eq|h
        · exact edgeDistinct e eq.symm
        · exact (Finset.disjoint_left.mp sep) az (smallSub _ _ _ h)
      obtain ⟨M,okM⟩ := ih (childIndexBand b 0) (childFit fit)
      have trans : family (edge N) S D M := by
        refine ⟨?_,okM.2.1,okM.2.2⟩
        intro i
        refine ⟨?_,(okM.1 i).2⟩
        intro z hz
        obtain ⟨l,r,ed⟩ := (okM.1 i).1 z hz
        have hN : levelLo (d+1+h+1)=N := by dsimp [N]; congr 1; omega
        have zr : z.2≠w := fun he => wD (he ▸ (okM.2.1 _ _ hz).2)
        refine ⟨S₀.symm ▸ mem_insert_of_mem l,?_,hN ▸ ed⟩
        intro nr
        exact (mem_insert.mp (S₀ ▸ nr)).elim zr r
      obtain ⟨B,hB⟩ := extendFamily wS wU wD Dsub A sep ok trans
      have aCard : A.card=2 := by
        change ((childList v).erase (Fin.ofNat p (treeChild v 0))).card=2
        rw [card_erase_of_mem (childListMem v 0),cardL]
      have eq : (A.card+1)*depthCap h=depthCap (h+1) := by
        rw [aCard,capEq (by omega : 1≤h)]
        change 3*(4*3^(h-1))=4*3^h
        nth_rw 2 [show h=(h-1)+1 by omega]
        rw [pow_succ]
        ring
      exact eq ▸ ⟨B,hB⟩

theorem matchSide {p : ℕ} {S : Finset (Fin p)} {E : Fin p → Fin p → Prop}
    {M : Finset (Fin p×Fin p)} (ok : crossPairs E S M) : M.card≤S.card := by
  have inj : Set.InjOn Prod.fst (↑M : Set (Fin p×Fin p)) :=
    fun _ a _ b e => ok.2 _ a _ b (.inl e)
  have sub : M.image Prod.fst⊆S := by
    intro a ha
    obtain ⟨z,m,rfl⟩ := mem_image.mp ha
    exact (ok.1 z m).1
  have c := card_le_card sub
  rwa [card_image_of_injOn inj] at c

theorem anyScanLower {p q h : ℕ} [NeZero p] (fit : levelLo (h+1)≤p) (hh : 2≤h)
    (pos : Equiv.Perm (Fin p)) {out F : Word p → Prop} (rd : reader q (fun i => pos i) out)
    (covers : ∀ x, target (edge (levelLo (h+1))) x → out x)
    (bad : ∀ x,¬Function.Injective x→F x) (no : ∀ x,out x→¬ F x) : 2^h+1≤q := by
  have hx : levelLo (0+h+1)≤p := by simpa using fit
  obtain ⟨k,kp,M,mC,ok,loc⟩ := branchMatching rootBand hx (by omega) pos
  have c := matchSide ok
  rw [mC] at c
  simp only [Nat.zero_add] at ok
  have eq := List.take_append_drop k (List.range p)
  have lo := readerPowersetLower (fun i => pos i) pos.bijective rd (fun _ _ => edgeSymm)
    covers bad no _ _ eq _ rfl (hh.trans c) M ok
  simpa only [mC] using lo

theorem descentNotSmall {p h : ℕ} [NeZero p] (fit : levelLo (h+1)≤p) (hh : 2≤h) :
    2≤(smallCut (p := p) h 0 h).card := by
  cases h with
  | zero => omega
  | succ h =>
    let w : Fin p := Fin.ofNat p 0
    let u : Fin p := Fin.ofNat p (treeChild 0 0)
    have larger := (levelGe (h+1+1)).trans fit
    have ne : w≠u := by
      intro eq
      have v := congrArg Fin.val eq
      change 0%p=1%p at v
      rw [Nat.zero_mod,Nat.mod_eq_of_lt (by omega : 1<p)] at v
      omega
    have um : u∈smallCut h (treeChild 0 0) h := by
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show h≠0 by omega)
      exact smallHead (j+1) (treeChild 0 0) j
    rw [descentCut]
    exact one_lt_card.mpr ⟨w,mem_insert_self _ _,u,mem_insert_of_mem um,ne⟩

theorem dfsScanLower {p q h : ℕ} [NeZero p] (fit : levelLo (h+1)≤p) (hh : 2≤h)
    {out F : Word p → Prop} (rd : reader q (listPos (dfsSeq p h)) out)
    (covers : ∀ x, target (edge (levelLo (h+1))) x → out x)
    (bad : ∀ x,¬Function.Injective x→F x) (no : ∀ x,out x→¬ F x) : depthCap h+1≤q := by
  let pos : Fin p → Fin p := listPos (dfsSeq p h)
  let S : Finset (Fin p) := smallCut h 0 h
  have data := dfsData fit
  have bij : Function.Bijective pos := listPosBij data.1 data.2.1 data.2.2
  have e : prefixCut pos h=S := by
    change prefixCut (listPos (dfsSeq p h)) h=S
    rw [prefixLabels data.1 data.2.2]
    unfold dfsSeq
    have len : h≤(walk h 0).length := by rw [walkLen]; have := levelGe (h+1); omega
    rw [List.take_append_of_le_length len]
    rfl
  have hx : levelLo (0+h+1)≤p := by simpa using fit
  obtain ⟨M,ok,loc,uniq⟩ := dfsFamily rootBand hx
  simp only [Nat.zero_add] at ok
  have e' := List.take_append_drop h (List.range p)
  have ans := readerCrossLower pos bij rd (fun _ _ => edgeSymm) covers bad no _ _ e'
    S e.symm (descentNotSmall fit hh) M ok uniq
  simpa only [Fintype.card_fin] using ans

def covers {p : ℕ} [NeZero p] (q : ℕ) (pos : Fin p → Fin p)
    (E : Fin p → Fin p → Prop) (F : Word p → Prop) :=
  ∃ D : Word p → Prop, reader q pos D ∧ ∀ x, (target E x → D x) ∧ (D x → ¬ F x)

def treeCovers {p : ℕ} (q : ℕ) (E : Fin p → Fin p → Prop) (F : Word p → Prop) :=
  ∃ D : Word p → Prop, treeReads q D ∧ ∀ x, (target E x → D x) ∧ (D x → ¬ F x)

theorem complete {n h : ℕ} [NeZero (2*n)] (hh : 2≤h) (fit : levelLo (h+1)≤2*n)
    (F : Word (2*n) → Prop) (phys : ∀ x,F x ↔ ¬Function.Injective x) :
    let E := edge (p := 2*n) (levelLo (h+1))
    let dfs := listPos (p := 2*n) (dfsSeq (2*n) h)
    Function.Bijective dfs ∧ ∀ q : ℕ,
      (treeReads q (target E) ↔ 6≤q) ∧ (treeCovers q E F ↔ 6≤q) ∧
      (∀ pos : Equiv.Perm (Fin (2*n)), covers q (fun i => pos i) E F → 2^h+1≤q) ∧
      (covers q dfs E F ↔ 4*3^(h-1)+1≤q) ∧
      (reader q dfs (target E) ↔ 4*3^(h-1)+1≤q) := by
  dsimp only
  have data := dfsData fit
  refine ⟨listPosBij data.1 data.2.1 data.2.2,fun q => ?_⟩
  let E := edge (p := 2*n) (levelLo (h+1))
  let dfs := listPos (p := 2*n) (dfsSeq (2*n) h)
  have yes (x : Word (2*n)) (he : target E x) : ¬F x :=
    fun f => ((phys x).mp f) (targetInj he)
  have bad (x : Word (2*n)) (he : ¬Function.Injective x) : F x := (phys x).mpr he
  have N₇ : 7≤levelLo (h+1) :=
    (show 7≤levelLo 3 by decide).trans (levelStrict.monotone (by omega))
  have low : treeCovers q E F → 6≤q := by
    rintro ⟨D,r,imp⟩
    exact treeSixLower N₇ fit r (fun x => (imp x).1) bad (fun x => (imp x).2)
  have tc : treeCovers q E F ↔ 6≤q :=
    ⟨low,fun le => ⟨target E,treeUpper fit le,fun x => ⟨id,yes x⟩⟩⟩
  have exactT : treeReads q (target E) ↔ 6≤q :=
    ⟨fun rd => low ⟨target E,rd,fun x => ⟨id,yes x⟩⟩,treeUpper fit⟩
  have allPos (pos : Equiv.Perm (Fin (2*n))) : covers q (fun i => pos i) E F → 2^h+1≤q := by
    rintro ⟨D,rd,co⟩
    exact anyScanLower fit hh pos rd (fun x => (co x).1) bad (fun x => (co x).2)
  have cap := capEq (show 1≤h by omega)
  have up : 4*3^(h-1)+1≤q → reader q dfs (target E) := fun le => dfsUpper fit (cap.symm ▸ le)
  have dc : covers q dfs E F ↔ 4*3^(h-1)+1≤q := by
    refine ⟨?_,fun le => ⟨target E,up le,fun x => ⟨id,yes x⟩⟩⟩
    rintro ⟨D,rd,co⟩
    have lb := dfsScanLower fit hh rd (fun x => (co x).1) bad (fun x => (co x).2)
    rwa [cap] at lb
  exact ⟨exactT,tc,allPos,dc,⟨fun rd => dc.mp ⟨target E,rd,fun x => ⟨id,yes x⟩⟩,up⟩⟩

theorem walkRec (h : ℕ) :
    walk h = Nat.rec (motive := fun _ => Nat → List Nat) (fun v => [v])
      (fun _ prev v => [v] ++ prev (3*v+1) ++ prev (3*v+2) ++ prev (3*v+3)) h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    funext v
    change v :: (walk h (3*v+1) ++ walk h (3*v+2) ++ walk h (3*v+3)) = _
    rw [ih]
    rfl

theorem stepUnder (a b : Fin 3) (d : Decidable ((a.val+1)%3=b.val)) :
    @ite ℤ ((a.val+1)%3=b.val) d 1 (-1) = step a b :=
  congrArg (fun D => @ite ℤ ((a.val+1)%3=b.val) D 1 (-1)) (Subsingleton.elim _ _)

end PEqualNP.Outside.L_lib_3077_aux

open PEqualNP.Outside.L_lib_3077_aux

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 2000 in
theorem PEqualNP.Outside.L_lib_3077 :
letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  ∀ k : Nat,
  let n := k+1
  let p := 2*n
  let m := p
  let V := Fin m
  let h := 3*n
  let bottom := fun (i : Nat) => 1+i*(h+1)
  let fits := fun (holes : Nat) (names : Nat → Nat) =>
    let Y := bottom holes
    let live := fun (x y : Nat) => ∀ i < holes, ¬ (x=2 ∧ bottom i < y ∧ y < bottom i+h)
    let step := fun (a b : Fin 3) => if (a.val+1) % 3 = b.val then (1 : Int) else -1
    let ok := fun (f : Fin 5 → Fin (Y+1) → Fin 3) (name : Nat → Nat) (t : Nat) =>
      let c := fun (x y : Nat) => f (Fin.ofNat 5 x) (Fin.ofNat (Y+1) y)
      (∀ x ≤ 4, ∀ y ≤ Y,
        (¬ live x y → c x y = 0) ∧
        (live x y → (x < 4 → live (x+1) y → c x y ≠ c (x+1) y) ∧
          (y < Y → live x (y+1) → c x y ≠ c x (y+1)))) ∧
      (∀ x ≤ 4, x ≠ 2 →
        let b : Fin 3 := if x=0 ∨ x=4 then 1 else 0
        let u : Fin 3 := if x=0 ∨ x=4 then 0 else 1
        c x 0 = u ∧ c x Y = b ∧ ∀ i < holes, c x (bottom i) = b ∧ c x (bottom i+h) = u) ∧
      (∀ i < holes,
        let y := bottom i
        let rise := (∑ x ∈ Finset.range 2, (step (c (1+x) y) (c (2+x) y) -
            step (c (1+x) (y+h)) (c (2+x) (y+h)))) +
          (∑ j ∈ Finset.range h, (step (c 3 (y+j)) (c 3 (y+j+1)) -
            step (c 1 (y+j)) (c 1 (y+j+1))))
        rise % (6*(p : Int)) = (6*((n : Int) - (name i : Int) + (t : Int))) % (6*(p : Int)))
    ∃ (f : Fin 5 → Fin (Y+1) → Fin 3) (t : Fin p), ok f names t.val
  let F := fun (x : V → Fin p) => fits m (fun i => (x (Fin.ofNat m i)).val)
  let Word := V → Fin p
  let reader := fun (q : Nat) (pos : V → V) (out : Word → Prop) =>
    ∃ (start : Fin q) (stepAt : Nat → Fin q → Fin p → Fin q) (reject : Fin q → Prop),
      ∀ x : Word, out x ↔ reject ((List.range p).foldl
        (fun state i => stepAt i state (x (pos (Fin.ofNat p i)))) start)
  let target := fun (E : V → V → Prop) (x : Word) =>
    ∀ i : V, x (x i) = i ∧ (x i = i ∨ E i (x i))
  let covers := fun (q : Nat) (pos : V → V) (E : V → V → Prop) =>
    ∃ D : Word → Prop, reader q pos D ∧
      ∀ x : Word, (target E x → D x) ∧ (D x → ¬ F x)
  let treeReads := fun (q : Nat) (out : Word → Prop) =>
    ∃ (cuts : Finset (Finset V)) (tab : Finset V → Word → Fin q) (final : Fin q → Prop),
      (Finset.univ : Finset V) ∈ cuts ∧ (∀ i : V, {i} ∈ cuts) ∧
      (∀ S ∈ cuts, S.Nonempty) ∧
      (∀ S ∈ cuts, ∀ T ∈ cuts, S ⊆ T ∨ T ⊆ S ∨ Disjoint S T) ∧
      (∀ i : V, ∃ readName : V → Fin q, ∀ x : Word, tab {i} x = readName (x i)) ∧
      (∀ S ∈ cuts, 2 ≤ S.card → ∃ L ∈ cuts, ∃ R ∈ cuts,
        Disjoint L R ∧ L ∪ R = S ∧ ∃ combine : Fin q → Fin q → Fin q,
          ∀ x : Word, tab S x = combine (tab L x) (tab R x)) ∧
      ∀ x : Word, out x ↔ final (tab Finset.univ x)
  ∀ hgt : Nat, 2 ≤ hgt →
    let N := (3^(hgt+1)-1)/2
    N ≤ p →
    let E := fun i j : V => i.val < N ∧ j.val < N ∧
      ((0 < j.val ∧ (j.val-1)/3 = i.val) ∨ (0 < i.val ∧ (i.val-1)/3 = j.val))
    let walk := Nat.rec (motive := fun _ => Nat → List Nat) (fun v => [v])
      (fun _ prev v => [v] ++ prev (3*v+1) ++ prev (3*v+2) ++ prev (3*v+3)) hgt
    let seq := walk 0 ++ (List.range p).drop N
    let dfs := fun (i : V) => Fin.ofNat p (seq[i.val]?.getD 0)
    Function.Bijective dfs ∧ ∀ q : Nat,
      (treeReads q (target E) ↔ 6 ≤ q) ∧
      ((∃ D : Word → Prop, treeReads q D ∧
          ∀ x : Word, (target E x → D x) ∧ (D x → ¬ F x)) ↔ 6 ≤ q) ∧
      (∀ pos : Equiv.Perm V, covers q (fun i => pos i) E → 2^hgt+1 ≤ q) ∧
      (covers q dfs E ↔ 4*3^(hgt-1)+1 ≤ q) ∧
      (reader q dfs (target E) ↔ 4*3^(hgt-1)+1 ≤ q) := by
  intro k n p m V h bot fits F Word sread chosen scovers tread hgt hh N fit E w seq dfs
  have phys (x : Word) : F x ↔ ¬Function.Injective x := by
    refine Iff.trans ?_ (physicalIff (n := k+1) (by omega) x)
    unfold physical admissibleBoard
    dsimp only [F,fits,bot,h,m,p,n,V]
    refine exists_congr fun f => exists_congr fun t => and_congr Iff.rfl (and_congr ?_ ?_)
    · unfold border
      refine forall_congr' fun a => forall_congr' fun _ => forall_congr' fun _ => ?_
      dsimp only [col,bottom]
      by_cases he : a=0 ∨ a=4
      · simp only [he,ite_true]
      · simp only [he,ite_false]
    · refine forall_congr' fun i => forall_congr' fun _ => ?_
      unfold rise
      dsimp only [col,bottom]
      simp only [stepUnder]
  have bound : levelLo (hgt+1)≤2*(k+1) := by rw [levelSize]; exact fit
  have out := complete (n := k+1) hh bound F phys
  unfold dfsSeq listPos at out
  rw [walkRec,levelSize] at out
  unfold treeCovers covers reader treeReads target edge parent at out
  dsimp only at out
  dsimp only [sread,chosen,scovers,tread,dfs,E,w,seq]
  convert out using 1
  congr!

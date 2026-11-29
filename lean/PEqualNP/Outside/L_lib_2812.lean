import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2812_aux

open Finset

abbrev E (n : ℕ) := {ij : Fin n × Fin n // ij.1 < ij.2}

def step (a b : Fin 3) : ℤ := if (a.val+1)%3=b.val then 1 else -1

def good {n : ℕ} (D : Finset (E n)) :=
  ∃ (h : Fin n → ℤ) (f : Fin n → ℕ → Fin 3) (mid : E n → Fin 3),
    (∀ i, f i 0=0 ∧ f i 6=0 ∧ (∀ a < 6, f i a≠f i (a+1)) ∧
      (∑ a ∈ range 6, step (f i a) (f i (a+1)))=6*h i) ∧
    ∀ e : E n, mid e≠f e.val.1 6 ∧ mid e≠f e.val.2 6 ∧
      |h e.val.2-h e.val.1|≤1 ∧ (e∈D → h e.val.1≠h e.val.2)

def cuts {n : ℕ} (b : Fin n → Bool) (e : E n) := b e.val.1 ≠ b e.val.2
def bip {n : ℕ} (D : Finset (E n)) := ∃ b : Fin n → Bool, ∀ e∈D, cuts b e

def flat (a : ℕ) : Fin 3 := ⟨a%2,by omega⟩
def spin (a : ℕ) : Fin 3 := ⟨a%3,by omega⟩

theorem flatProper (a : ℕ) : flat a≠flat (a+1) := by
  intro h
  have e := congrArg Fin.val h
  change a%2=(a+1)%2 at e
  omega

theorem spinProper (a : ℕ) : spin a≠spin (a+1) := by
  intro h
  have e := congrArg Fin.val h
  change a%3=(a+1)%3 at e
  omega

theorem flatWind : (∑ a ∈ range 6, step (flat a) (flat (a+1)))=0 := by decide
theorem spinWind : (∑ a ∈ range 6, step (spin a) (spin (a+1)))=6 := by decide

theorem goodIff {n : ℕ} (D : Finset (E n)) : good D ↔ bip D := by
  constructor
  · rintro ⟨h,_,_,_,ok⟩
    refine ⟨fun i => decide (h i%2=0),fun e he => ?_⟩
    have a := abs_le.mp (ok e).2.2.1
    have b := (ok e).2.2.2 he
    unfold cuts
    by_cases hz : h e.val.1%2=0
    · have hp : ¬ h e.val.2%2=0 := by omega
      change decide (h e.val.1%2=0) ≠ decide (h e.val.2%2=0)
      simp only [decide_eq_true hz,decide_eq_false hp]
      decide
    · have hp : h e.val.2%2=0 := by omega
      change decide (h e.val.1%2=0) ≠ decide (h e.val.2%2=0)
      simp only [decide_eq_false hz,decide_eq_true hp]
      decide
  · rintro ⟨b,hb⟩
    let h (i : Fin n) : ℤ := if b i then 1 else 0
    let f (i : Fin n) : ℕ → Fin 3 := if b i then spin else flat
    refine ⟨h,f,fun _ => 1,fun i => ?_,fun e => ?_⟩
    · cases bi : b i
      · simpa only [h,f,bi,Bool.false_eq_true,ite_false,mul_zero] using
          (show flat 0=0 ∧ flat 6=0 ∧ (∀ a < 6, flat a≠flat (a+1)) ∧ _ from
            ⟨rfl,rfl,fun _ _ => flatProper _,flatWind⟩)
      · simpa only [h,f,bi,ite_true,mul_one] using
          (show spin 0=0 ∧ spin 6=0 ∧ (∀ a < 6, spin a≠spin (a+1)) ∧ _ from
            ⟨rfl,rfl,fun _ _ => spinProper _,spinWind⟩)
    · have ne (i : Fin n) : (1:Fin 3)≠f i 6 := by unfold f; split <;> decide
      refine ⟨ne _,ne _,?_,?_⟩
      · unfold h
        split <;> (try split) <;> norm_num
      · intro he
        have hh := hb e he
        unfold cuts at hh
        cases h1 : b e.val.1 <;> cases h2 : b e.val.2 <;> simp [h,h1,h2] at hh ⊢

def edge {n : ℕ} (a b : Fin n) (ne : a≠b) : E n :=
  if h : a<b then ⟨(a,b),h⟩ else ⟨(b,a),lt_of_le_of_ne (le_of_not_gt h) (Ne.symm ne)⟩

theorem edgeCut {n : ℕ} (g : Fin n → Bool) {a b : Fin n} (ne : a≠b) :
    cuts g (edge a b ne) ↔ g a≠g b := by
  unfold edge
  split
  · rfl
  · exact ⟨Ne.symm,Ne.symm⟩

def orient {n : ℕ} (e : E n) (s : Bool) : Fin n × Fin n :=
  if s then e.val else e.val.swap

theorem orientNe {n : ℕ} (e : E n) (s : Bool) : (orient e s).1≠(orient e s).2 := by
  cases s
  · exact (ne_of_lt e.property).symm
  · exact ne_of_lt e.property

theorem orientEdge {n : ℕ} (e : E n) (s : Bool) :
    edge (orient e s).1 (orient e s).2 (orientNe e s)=e := by
  cases s <;> simp [orient,edge,e.property,not_lt_of_ge e.property.le]

theorem orientInj {n : ℕ} {e f : E n} {a b : Bool} (h : orient e a=orient f b) :
    e=f ∧ a=b := by
  cases a <;> cases b
  · exact ⟨Subtype.ext (congrArg Prod.swap h),rfl⟩
  · change e.val.swap=f.val at h
    have hh := f.property
    rw [← h] at hh
    exact (not_lt_of_ge e.property.le hh).elim
  · change e.val=f.val.swap at h
    have hh := e.property
    rw [h] at hh
    exact (not_lt_of_ge f.property.le hh).elim
  · exact ⟨Subtype.ext h,rfl⟩

theorem edgeCard {n : ℕ} : n*n≤n+2*Fintype.card (E n) := by
  classical
  let f (p : Fin n × Fin n) : Fin n ⊕ (E n × Bool) :=
    if h : p.1=p.2 then Sum.inl p.1 else Sum.inr (edge p.1 p.2 h, decide (p.1<p.2))
  let g (s : Fin n ⊕ (E n × Bool)) :=
    s.elim (fun i => (i,i)) (fun e => orient e.1 e.2)
  have h : Function.LeftInverse g f := by
    rintro ⟨a,b⟩
    by_cases eq : a=b
    · subst b; simp [f,g]
    · by_cases cl : a<b <;> simp [f,g,edge,orient,eq,cl]
  have hh := Fintype.card_le_of_injective f h.injective
  simpa [Nat.mul_comm] using hh

abbrev apart {n : ℕ} (e f : E n) :=
  e.val.1≠f.val.1 ∧ e.val.1≠f.val.2 ∧ e.val.2≠f.val.1 ∧ e.val.2≠f.val.2

noncomputable def touches {n : ℕ} (B : Finset (E n)) (v : Fin n) :=
  B.filter (fun e => e.val.1=v ∨ e.val.2=v)

noncomputable def separated {n : ℕ} (B : Finset (E n)) (e : E n) :=
  B.filter (fun f => apart e f)

theorem touchesCard {n : ℕ} (B : Finset (E n)) (v : Fin n) : (touches B v).card≤n := by
  classical
  let f (e : E n) : Fin n := if e.val.1=v then e.val.2 else e.val.1
  have inj : Set.InjOn f (↑(touches B v) : Set (E n)) := by
    intro a ha b hb eq
    have ha' := (mem_filter.mp ha).2
    have hb' := (mem_filter.mp hb).2
    have ax := a.property
    have bx := b.property
    by_cases h₁ : a.val.1=v <;> by_cases h₂ : b.val.1=v
    · exact Subtype.ext (Prod.ext (h₁.trans h₂.symm) (by simpa [f,h₁,h₂] using eq))
    · have h₃ := hb'.resolve_left h₂
      have h₄ : a.val.2=b.val.1 := by simpa [f,h₁,h₂] using eq
      rw [h₁,h₄,← h₃] at ax
      exact (lt_asymm ax bx).elim
    · have h₃ := ha'.resolve_left h₁
      have h₄ : a.val.1=b.val.2 := by simpa [f,h₁,h₂] using eq
      rw [h₂,← h₄,← h₃] at bx
      exact (lt_asymm ax bx).elim
    · exact Subtype.ext (Prod.ext (by simpa [f,h₁,h₂] using eq)
        ((ha'.resolve_left h₁).trans (hb'.resolve_left h₂).symm))
  simpa using card_le_card_of_injOn f (t := (univ : Finset (Fin n))) (fun _ _ => mem_univ _) inj

theorem separatedCard {n : ℕ} (B : Finset (E n)) (e : E n) :
    B.card-2*n≤(separated B e).card := by
  classical
  have sub : B ⊆ separated B e ∪ (touches B e.val.1 ∪ touches B e.val.2) := by
    intro x hx
    by_cases h : apart e x
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,h⟩)
    · have h' : e.val.1=x.val.1 ∨ e.val.1=x.val.2 ∨ e.val.2=x.val.1 ∨ e.val.2=x.val.2 := by
        by_contra hn
        exact h ⟨fun e => hn (.inl e),fun e => hn (.inr (.inl e)),
          fun e => hn (.inr (.inr (.inl e))),fun e => hn (.inr (.inr (.inr e)))⟩
      simp only [mem_union,touches,mem_filter,hx,true_and]
      rcases h' with h|h|h|h
      · exact Or.inr (Or.inl (Or.inl h.symm))
      · exact Or.inr (Or.inl (Or.inr h.symm))
      · exact Or.inr (Or.inr (Or.inl h.symm))
      · exact Or.inr (Or.inr (Or.inr h.symm))
  have a := (card_le_card sub).trans (card_union_le _ _)
  have b := card_union_le (touches B e.val.1) (touches B e.val.2)
  have c := touchesCard B e.val.1
  have d := touchesCard B e.val.2
  omega

def vector4 {α : Type*} (a b c d : α) (i : Fin 4) :=
  if i.val=0 then a else if i.val=1 then b else if i.val=2 then c else d

def four {α : Type*} (a b c d : α)
    (ab : a≠b) (ac : a≠c) (ad : a≠d) (bc : b≠c) (bd : b≠d) (cd : c≠d) : Fin 4 ↪ α where
  toFun := vector4 a b c d
  inj' := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact (ab h).elim
      | exact (ab h.symm).elim
      | exact (ac h).elim
      | exact (ac h.symm).elim
      | exact (ad h).elim
      | exact (ad h.symm).elim
      | exact (bc h).elim
      | exact (bc h.symm).elim
      | exact (bd h).elim
      | exact (bd h.symm).elim
      | exact (cd h).elim
      | exact (cd h.symm).elim

abbrev Quad (n : ℕ) := Fin 4 ↪ Fin n

def leftQuad {n : ℕ} (q : Quad n) : E n := edge (q 0) (q 1) (fun h => by have := q.injective h; contradiction)
def rightQuad {n : ℕ} (q : Quad n) : E n := edge (q 2) (q 3) (fun h => by have := q.injective h; contradiction)

noncomputable def goodQuads {n : ℕ} (A B : Finset (E n)) : Finset (Quad n) :=
  univ.filter (fun q => leftQuad q ∈ A ∧ rightQuad q ∈ B)

theorem apartOrient {n : ℕ} {e f : E n} (h : apart e f) (s t : Bool) :
    (orient e s).1≠(orient f t).1 ∧ (orient e s).1≠(orient f t).2 ∧
    (orient e s).2≠(orient f t).1 ∧ (orient e s).2≠(orient f t).2 := by
  cases s <;> cases t <;> simp only [orient,Bool.false_eq_true,ite_false,ite_true,Prod.fst_swap,Prod.snd_swap] <;>
    change _ ∧ _ ∧ _ ∧ _ at h <;> tauto

def pairedQuad {n : ℕ} (e f : E n) (h : apart e f) (s t : Bool) : Quad n :=
  let p := orient e s
  let q := orient f t
  let hh := apartOrient h s t
  four p.1 p.2 q.1 q.2 (orientNe e s) hh.1 hh.2.1 hh.2.2.1 hh.2.2.2 (orientNe f t)

theorem quadCount {n : ℕ} (A B : Finset (E n)) :
    4*(A.card*(B.card-2*n))≤(goodQuads A B).card := by
  classical
  let P : Finset (Σ _ : E n, E n) := A.sigma (separated B)
  let S := P ×ˢ (univ : Finset (Bool × Bool))
  have hp : A.card*(B.card-2*n)≤P.card := by
    rw [show P.card=∑ e ∈ A,(separated B e).card from card_sigma _ _]
    simpa using sum_le_sum (s := A) (fun e _ => separatedCard B e)
  have geth (p : (Σ _ : E n,E n) × (Bool × Bool)) (s : p∈S) : apart p.1.1 p.1.2 :=
    (mem_filter.mp (mem_sigma.mp (mem_product.mp s).1).2).2
  let F : ↥S → ↥(goodQuads A B) := fun p =>
    ⟨pairedQuad p.val.1.1 p.val.1.2 (geth _ p.property) p.val.2.1 p.val.2.2,by
      have h := mem_sigma.mp (mem_product.mp p.property).1
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      change edge (orient p.val.1.1 p.val.2.1).1 (orient p.val.1.1 p.val.2.1).2
          (orientNe _ _)∈A ∧ edge (orient p.val.1.2 p.val.2.2).1 (orient p.val.1.2 p.val.2.2).2
          (orientNe _ _)∈B
      rw [orientEdge,orientEdge]
      exact ⟨h.1,(mem_filter.mp h.2).1⟩⟩
  have inj : Function.Injective F := by
    rintro ⟨⟨⟨a,b⟩,s,t⟩,ha⟩ ⟨⟨⟨c,d⟩,u,v⟩,hc⟩ h
    have eq := congrArg Subtype.val h
    have left : orient a s=orient c u :=
      Prod.ext (congrArg (fun q : Quad n => q 0) eq) (congrArg (fun q : Quad n => q 1) eq)
    have right : orient b t=orient d v :=
      Prod.ext (congrArg (fun q : Quad n => q 2) eq) (congrArg (fun q : Quad n => q 3) eq)
    obtain ⟨rfl,rfl⟩ := orientInj left
    obtain ⟨rfl,rfl⟩ := orientInj right
    rfl
  have hm : S.card ≤ (goodQuads A B).card := by
    simpa using Fintype.card_le_of_injective F inj
  have hs : S.card=P.card*4 := by simp [S]
  rw [hs] at hm
  calc
    _ = (A.card*(B.card-2*n))*4 := by ring
    _ ≤ P.card*4 := Nat.mul_le_mul_right _ hp
    _ ≤ _ := hm

theorem quadDensity {n : ℕ} (hn : 169≤n) (A B : Finset (E n))
    (hA : Fintype.card (E n)≤3*A.card) (hB : Fintype.card (E n)≤3*B.card) :
    Fintype.card (Quad n)≤12*(goodQuads A B).card := by
  classical
  have size := edgeCard (n := n)
  have large := Nat.mul_le_mul_right n hn
  have a : 2*(n*n)≤13*A.card := by omega
  have b : 2*(n*n)≤13*(B.card-2*n) := by omega
  have lb : 4*n^4≤169*(A.card*(B.card-2*n)) := calc
    _ = (2*(n*n))*(2*(n*n)) := by ring
    _ ≤ (13*A.card)*(13*(B.card-2*n)) := Nat.mul_le_mul a b
    _ = _ := by ring
  have ul : Fintype.card (Quad n)≤n^4 := by
    simpa using Fintype.card_le_of_injective
      (fun q : Quad n => (fun i : Fin 4 => q i))
      (fun a b e => Function.Embedding.ext fun i => congrFun e i)
  have countPair := quadCount A B
  omega

theorem extendPerm {d n : ℕ} (a b : Fin d ↪ Fin n) :
    ∃ π : Equiv.Perm (Fin n), ∀ i, π (a i)=b i := by
  classical
  have part (k : ℕ) (hk : k≤d) :
      ∃ π : Equiv.Perm (Fin n), ∀ i : Fin d, i.val<k → π (a i)=b i := by
    induction k with
    | zero => exact ⟨Equiv.refl _,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
    | succ k ih =>
      let j : Fin d := ⟨k,by omega⟩
      obtain ⟨π,hπ⟩ := ih (by omega)
      refine ⟨π.trans (Equiv.swap (π (a j)) (b j)),fun i hi => ?_⟩
      change Equiv.swap (π (a j)) (b j) (π (a i))=b i
      by_cases eq : i.val=k
      · have : i=j := Fin.ext eq
        subst i
        simp
      · have hi' : i.val<k := by omega
        have e := hπ i hi'
        have na : π (a i)≠π (a j) := by
          intro h
          exact eq (congrArg Fin.val (a.injective (π.injective h)))
        have nb : π (a i)≠b j := by
          rw [e]
          intro h
          exact eq (congrArg Fin.val (b.injective h))
        rw [Equiv.swap_apply_of_ne_of_ne na nb,e]
  obtain ⟨π,hπ⟩ := part d le_rfl
  exact ⟨π,fun i => hπ i i.isLt⟩

def takeQuad {n : ℕ} (s : Quad n) (π : Equiv.Perm (Fin n)) : Quad n := s.trans π.toEmbedding

noncomputable def select {α : Type*} [Fintype α] (P : α → Prop) : Finset α :=
  @Finset.filter _ P (fun _ => Classical.propDecidable _) univ

theorem selectMem {α : Type*} [Fintype α] {P : α → Prop} {a : α} : a∈select P ↔ P a := by
  unfold select
  rw [@mem_filter _ _ (fun _ => Classical.propDecidable _) _ _]
  simp

theorem fiberUniform {n : ℕ} (s a b : Quad n) :
    (select (fun π => takeQuad s π=a)).card=(select (fun π => takeQuad s π=b)).card := by
  classical
  obtain ⟨ρ,hρ⟩ := extendPerm a b
  refine card_bij (fun π _ => π.trans ρ) ?_ ?_ ?_
  · intro π h
    have eq := selectMem.mp h
    apply selectMem.mpr
    apply Function.Embedding.ext
    intro j
    change ρ (π (s j))=b j
    rw [show π (s j)=a j from congrArg (fun q : Quad n => q j) eq,hρ j]
  · intro π _ τ _ e
    exact Equiv.ext (fun j => ρ.injective (congrArg (fun q : Equiv.Perm (Fin n) => q j) e))
  · intro π h
    have eq := selectMem.mp h
    refine ⟨π.trans ρ.symm,selectMem.mpr (Function.Embedding.ext (fun j => ?_)),?_⟩
    · change ρ.symm (π (s j))=a j
      rw [show π (s j)=b j from congrArg (fun q : Quad n => q j) eq,← hρ j]
      simp
    · apply Equiv.ext
      intro j
      exact ρ.apply_symm_apply _

theorem counted {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] :
    (univ.filter p).card = ∑ a : α, if p a then 1 else 0 := by
  rw [← sum_filter]
  simp

theorem selectCount {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] :
    (select P).card = ∑ a : α, if P a then 1 else 0 := by
  have e : select P=univ.filter P := Finset.ext fun x => by simp [selectMem]
  rw [e,counted]

theorem sumFibers {α β : Type*} [Fintype α] [DecidableEq β] (f : α → β) (S : Finset β) :
    (select (fun a => f a∈S)).card = ∑ b ∈ S,(select (fun a => f a=b)).card := by
  simp_rw [selectCount]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  by_cases h : f a∈S
  · rw [ite_eq_left h,sum_eq_single_of_mem (f a) h]
    · simp
    · intro b _ hh
      exact ite_eq_right hh.symm
  · rw [ite_eq_right h]
    symm
    apply sum_eq_zero
    intro b hb
    have e : f a≠b := fun eq => h (by rwa [eq])
    exact ite_eq_right e

theorem evalDensity {n : ℕ} (s : Quad n) (G : Finset (Quad n))
    (bound : Fintype.card (Quad n)≤12*G.card) :
    Fintype.card (Equiv.Perm (Fin n)) ≤ 12*(select (fun π => takeQuad s π∈G)).card := by
  classical
  let k := (select (fun π => takeQuad s π=s)).card
  have fib (b : Quad n) : (select (fun π => takeQuad s π=b)).card=k := fiberUniform s b s
  have exactG : (select (fun π => takeQuad s π∈G)).card=G.card*k := by
    rw [sumFibers]
    simp [fib]
  have exactAll : Fintype.card (Equiv.Perm (Fin n))=Fintype.card (Quad n)*k := by
    have h := sumFibers (takeQuad s) (univ : Finset (Quad n))
    have e : select (fun π => takeQuad s π∈(univ : Finset (Quad n)))=univ :=
      Finset.ext fun x => by simp [selectMem]
    rw [e] at h
    simpa [fib] using h
  rw [exactG,exactAll,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right k bound

abbrev Cell (m : ℕ) := Fin m × Fin m
abbrev Roles (m : ℕ) := Fin 5 × Fin m

theorem roleNe {m : ℕ} {r s : Fin 5} (h : r≠s) (i j : Fin m) :
    (r,i) ≠ (s,j) := fun e => h (congrArg Prod.fst e)

def slots {m : ℕ} (c : Cell m) : Fin 4 ↪ Roles m :=
  four (0,c.1) (2,c.2) (1,c.1) (4,c.2)
    (roleNe (by decide) _ _) (roleNe (by decide) _ _) (roleNe (by decide) _ _)
    (roleNe (by decide) _ _) (roleNe (by decide) _ _) (roleNe (by decide) _ _)

noncomputable def cells {m n : ℕ} (f : Roles m ↪ Fin n) (A B : Finset (E n)) : Finset (Cell m) :=
  univ.filter (fun c => (slots c).trans f∈goodQuads A B)

theorem cellDense {n t : ℕ} (ht : 0<t) (hn : 240*t≤n) (A B : Finset (E n))
    (hA : Fintype.card (E n)≤3*A.card) (hB : Fintype.card (E n)≤3*B.card) :
    ∃ f : Roles (48*t) ↪ Fin n, 192*t*t≤(cells f A B).card := by
  classical
  let m := 48*t
  have bound : 5*m ≤ n := by dsimp [m]; omega
  let base : Roles m ↪ Fin n :=
    (finProdFinEquiv : Roles m ≃ Fin (5*m)).toEmbedding.trans (Fin.castLEEmb bound)
  let G := goodQuads A B
  let K := Fintype.card (Equiv.Perm (Fin n))
  let s := 192*t*t
  let F (π : Equiv.Perm (Fin n)) := base.trans π.toEmbedding
  have sz : Fintype.card (Quad n)≤12*G.card := quadDensity (by omega) A B hA hB
  have bycell (c : Cell m) : K ≤ 12*(univ.filter (fun π => c∈cells (F π) A B)).card := by
    have h := evalDensity ((slots c).trans base) G sz
    have eq (π : Equiv.Perm (Fin n)) :
        c∈cells (F π) A B ↔ takeQuad ((slots c).trans base) π ∈ G := by
      simp [cells,takeQuad,F,G,Function.Embedding.trans_assoc]
    have e : (univ.filter (fun π => c∈cells (F π) A B)) =
        select (fun π => takeQuad ((slots c).trans base) π∈G) :=
      Finset.ext fun π => by simp [selectMem,eq π]
    rwa [e]
  have mass : (∑ c : Cell m,(univ.filter (fun π => c∈cells (F π) A B)).card) =
      ∑ π : Equiv.Perm (Fin n), (cells (F π) A B).card := by
    simp_rw [counted,show ∀ π : Equiv.Perm (Fin n), (cells (F π) A B).card =
        ∑ c : Cell m, if c∈cells (F π) A B then 1 else 0 by
      intro π
      rw [← sum_filter]
      simp]
    exact sum_comm
  have total : m*m*K ≤ 12*(∑ π : Equiv.Perm (Fin n), (cells (F π) A B).card) := by
    have h := sum_le_sum (s := (univ : Finset (Cell m))) (fun c _ => bycell c)
    rw [← mul_sum,mass] at h
    simpa using h
  by_contra no
  have lt : ∀ π : Equiv.Perm (Fin n), (cells (F π) A B).card<s :=
    fun π => Nat.lt_of_not_ge (fun h => no ⟨F π,h⟩)
  have lt' : (∑ π : Equiv.Perm (Fin n),(cells (F π) A B).card) < K*s := by
    calc
      _ < ∑ _π : Equiv.Perm (Fin n),s := sum_lt_sum (fun π _ => (lt π).le)
        ⟨Equiv.refl _,mem_univ _,lt (Equiv.refl _)⟩
      _ = _ := by simp [K]
  have e : m*m*K=12*(K*s) := by dsimp [m,s]; ring
  rw [e] at total
  exact (not_lt_of_ge total) (Nat.mul_lt_mul_of_pos_left lt' (by decide))

def matching {m : ℕ} (M : Finset (Cell m)) :=
  ∀ c∈M, ∀ d∈M, (c.1=d.1 ∨ c.2=d.2) → c=d

noncomputable def matchings {m : ℕ} (G : Finset (Cell m)) (k : ℕ) : Finset (Finset (Cell m)) := by
  classical
  exact (G.powersetCard k).filter matching

theorem memberMatchings {m k : ℕ} {G M : Finset (Cell m)} :
    M∈matchings G k ↔ (M⊆G ∧ M.card=k) ∧ matching M := by
  classical
  simp [matchings,mem_powersetCard]

def freeOf {m : ℕ} (M : Finset (Cell m)) (c : Cell m) :=
  ∀ d∈M, d.1≠c.1 ∧ d.2≠c.2

noncomputable def fresh {m : ℕ} (G M : Finset (Cell m)) : Finset (Cell m) := by
  classical
  exact G.filter (freeOf M)

theorem freshMem {m : ℕ} {G M : Finset (Cell m)} {c : Cell m} :
    c∈fresh G M ↔ c∈G ∧ freeOf M c := by classical simp [fresh]

theorem freshNotMem {m : ℕ} {M : Finset (Cell m)} {c : Cell m} (h : freeOf M c) :
    c∉M := fun hc => (h c hc).1 rfl

noncomputable def strip {m : ℕ} (c : Cell m) : Finset (Cell m) :=
  (univ.image (fun i => (c.1,i))) ∪ (univ.image (fun i => (i,c.2)))

theorem stripCount {m : ℕ} (c : Cell m) : (strip c).card≤2*m := by
  classical
  have a : (univ.image (fun i : Fin m => (c.1,i))).card≤m := by
    simpa using (card_image_le (s := (univ : Finset (Fin m))) (f := fun i => (c.1,i)))
  have b : (univ.image (fun i : Fin m => (i,c.2))).card≤m := by
    simpa using (card_image_le (s := (univ : Finset (Fin m))) (f := fun i => (i,c.2)))
  exact (card_union_le _ _).trans (by omega)

theorem freshCount {m : ℕ} (G M : Finset (Cell m)) :
    G.card≤(fresh G M).card+M.card*(2*m) := by
  classical
  let U := M.biUnion strip
  have hu : U.card≤M.card*(2*m) := by
    apply card_biUnion_le.trans
    simpa using sum_le_sum (s := M) (fun c _ => stripCount c)
  have sub : G ⊆ fresh G M ∪ U := by
    intro c hc
    by_cases hz : c∈U
    · exact mem_union_right _ hz
    · apply mem_union_left
      apply freshMem.mpr
      refine ⟨hc,fun d hd => ⟨?_,?_⟩⟩
      · intro e
        exact hz (mem_biUnion.mpr ⟨d,hd,mem_union_left _
          (mem_image.mpr ⟨c.2,mem_univ _,Prod.ext e rfl⟩)⟩)
      · intro e
        exact hz (mem_biUnion.mpr ⟨d,hd,mem_union_right _
          (mem_image.mpr ⟨c.1,mem_univ _,Prod.ext rfl e⟩)⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left hu _))

theorem insertMatch {m : ℕ} {M : Finset (Cell m)} {c : Cell m}
    (hM : matching M) (hc : freeOf M c) : matching (insert c M) := by
  intro u hu v hv e
  rcases mem_insert.mp hu with rfl|huM
  · rcases mem_insert.mp hv with rfl|hvM
    · rfl
    · exact (e.elim (fun h => (hc v hvM).1 h.symm) (fun h => (hc v hvM).2 h.symm)).elim
  · rcases mem_insert.mp hv with rfl|hvM
    · exact (e.elim (hc u huM).1 (hc u huM).2).elim
    · exact hM u huM v hvM e

theorem matchesGrow {t k : ℕ} (ht : 0<t) (hk : k<t) {G : Finset (Cell (48*t))}
    (dense : 192*t*t≤G.card) :
    (matchings G k).card*(96*t) ≤ (matchings G (k+1)).card := by
  classical
  let A := matchings G k
  let B := matchings G (k+1)
  let X := A.sigma (fresh G)
  let Y := B.sigma (fun S => S)
  have xc : A.card*(96*t*t)≤X.card := by
    rw [show X.card=∑ S ∈ A,(fresh G S).card from card_sigma _ _]
    have l (S : Finset (Cell (48*t))) (h : S∈A) : 96*t*t≤(fresh G S).card := by
      have hS := (memberMatchings.mp h).1.2
      have hh := freshCount G S
      have p := Nat.mul_le_mul_right (2*(48*t)) (show S.card≤t by omega)
      rw [show t*(2*(48*t))=96*t*t by ring] at p
      have db : 192*t*t=2*(96*t*t) := by ring
      omega
    simpa using sum_le_sum (s := A) l
  have yc : Y.card=B.card*(k+1) := by
    rw [show Y.card=∑ S ∈ B,S.card from card_sigma _ _]
    rw [sum_congr rfl (fun S (h : S∈B) => (memberMatchings.mp h).1.2)]
    simp
  let f (p : Σ _ : Finset (Cell (48*t)), Cell (48*t)) : Σ _ : Finset (Cell (48*t)), Cell (48*t) :=
    ⟨insert p.2 p.1,p.2⟩
  have sub : ∀ p∈X, f p ∈ Y := by
    rintro ⟨S,c⟩ h
    obtain ⟨hS,hc⟩ := mem_sigma.mp h
    obtain ⟨⟨sub,hs⟩,mat⟩ := memberMatchings.mp hS
    obtain ⟨cg,cf⟩ := freshMem.mp hc
    apply mem_sigma.mpr
    refine ⟨memberMatchings.mpr ⟨⟨insert_subset cg sub,?_⟩,insertMatch mat cf⟩,mem_insert_self _ _⟩
    rw [card_insert_of_notMem (freshNotMem cf),hs]
  have recover (p : Σ _ : Finset (Cell (48*t)), Cell (48*t)) (h : p∈X) :
      (f p).1.erase (f p).2=p.1 := by
    have n : p.2∉p.1 := freshNotMem (freshMem.mp (mem_sigma.mp h).2).2
    change (insert p.2 p.1).erase p.2=p.1
    ext c
    by_cases h : c=p.2
    · subst c; simp [n]
    · simp [h]
  have inj : Set.InjOn f (↑X : Set (Σ _ : Finset (Cell (48*t)), Cell (48*t))) := by
    rintro ⟨S,c⟩ hs ⟨T,d⟩ ht eq
    have e := (recover _ hs).symm.trans (congrArg (fun p => p.1.erase p.2) eq |>.trans (recover _ ht))
    have h := congrArg (fun p => p.2) eq
    change S=T at e
    change c=d at h
    subst T
    subst d
    rfl
  have h := card_le_card_of_injOn f sub inj
  have q : (A.card*(96*t))*t≤B.card*t := calc
    _ = A.card*(96*t*t) := by ring
    _ ≤ X.card := xc
    _ ≤ Y.card := h
    _ = B.card*(k+1) := yc
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  by_contra hn
  have z := Nat.mul_lt_mul_of_pos_right (Nat.lt_of_not_ge hn) ht
  exact (not_lt_of_ge q) z

theorem manyMatches {t : ℕ} (ht : 0<t) {G : Finset (Cell (48*t))}
    (dense : 192*t*t≤G.card) : (96*t)^t≤(matchings G t).card := by
  have h (k : ℕ) (hk : k≤t) : (96*t)^k≤(matchings G k).card := by
    induction k with
    | zero =>
      simp only [pow_zero]
      exact card_pos.mpr ⟨∅,memberMatchings.mpr ⟨⟨empty_subset _,rfl⟩,by simp [matching]⟩⟩
    | succ k ih =>
      rw [pow_succ]
      exact (Nat.mul_le_mul_right _ (ih (by omega))).trans (matchesGrow ht (by omega) dense)
  exact h t le_rfl

def leftCell {m n : ℕ} (f : Roles m ↪ Fin n) (c : Cell m) : E n :=
  leftQuad ((slots c).trans f)

def rightCell {m n : ℕ} (f : Roles m ↪ Fin n) (c : Cell m) : E n :=
  rightQuad ((slots c).trans f)

theorem cellsMem {m n : ℕ} {f : Roles m ↪ Fin n} {A B : Finset (E n)} {c : Cell m} :
    c∈cells f A B ↔ leftCell f c∈A ∧ rightCell f c∈B := by
  classical
  simp [cells,goodQuads,leftCell,rightCell]

theorem leftCellCut {m n : ℕ} (f : Roles m ↪ Fin n) (g : Fin n → Bool) (c : Cell m) :
    cuts g (leftCell f c) ↔ g (f (0,c.1))≠g (f (2,c.2)) :=
  edgeCut g (fun h => roleNe (by decide : (0:Fin 5)≠2) _ _ (f.injective h))

theorem rightCellCut {m n : ℕ} (f : Roles m ↪ Fin n) (g : Fin n → Bool) (c : Cell m) :
    cuts g (rightCell f c) ↔ g (f (1,c.1))≠g (f (4,c.2)) :=
  edgeCut g (fun h => roleNe (by decide : (1:Fin 5)≠4) _ _ (f.injective h))

def wire {m n : ℕ} (f : Roles m ↪ Fin n) (r s : Fin 5) (ne : r≠s) (i : Fin m) :=
  edge (f (r,i)) (f (s,i)) (fun h => roleNe ne i i (f.injective h))

theorem wireCut {m n : ℕ} (f : Roles m ↪ Fin n) (g : Fin n → Bool) (r s : Fin 5)
    (ne : r≠s) (i : Fin m) : cuts g (wire f r s ne i) ↔ g (f (r,i))≠g (f (s,i)) := edgeCut g _

def rowWire {m n : ℕ} (f : Roles m ↪ Fin n) := wire f 0 1 (by decide)
def colHead {m n : ℕ} (f : Roles m ↪ Fin n) := wire f 2 3 (by decide)
def colTail {m n : ℕ} (f : Roles m ↪ Fin n) := wire f 3 4 (by decide)

noncomputable def scaffold {m n : ℕ} (f : Roles m ↪ Fin n) : Finset (E n) :=
  (univ.image (rowWire f)) ∪ ((univ.image (colHead f)) ∪ (univ.image (colTail f)))

theorem scaffoldMem {m n : ℕ} {f : Roles m ↪ Fin n} {e : E n} :
    e∈scaffold f ↔ (∃ i, rowWire f i=e) ∨ (∃ j, colHead f j=e) ∨ (∃ j, colTail f j=e) := by
  classical
  simp [scaffold,mem_image]

noncomputable def testGraph {m n : ℕ} (f : Roles m ↪ Fin n) (S : Finset (Cell m)) (c : Cell m) :=
  (scaffold f ∪ S.image (leftCell f)) ∪ {rightCell f c}

theorem oppositeTwice {a b d : Bool} (h : a≠b) (j : b≠d) : a=d := by
  cases a <;> cases b <;> cases d <;> simp_all

theorem queryTest {m n : ℕ} (f : Roles m ↪ Fin n) {S : Finset (Cell m)} (mat : matching S) (c : Cell m) :
    bip (testGraph f S c) ↔ c∉S := by
  classical
  constructor
  · rintro ⟨g,ok⟩ hc
    have rail (e : E n) (h : e∈scaffold f) : cuts g e :=
      ok e (mem_union_left _ (mem_union_left _ h))
    have a := (wireCut f g 0 1 _ c.1).mp (rail _ (scaffoldMem.mpr (.inl ⟨c.1,rfl⟩)))
    have b := (wireCut f g 2 3 _ c.2).mp (rail _ (scaffoldMem.mpr (.inr (.inl ⟨c.2,rfl⟩))))
    have d := (wireCut f g 3 4 _ c.2).mp (rail _ (scaffoldMem.mpr (.inr (.inr ⟨c.2,rfl⟩))))
    have e := (leftCellCut f g c).mp (ok _ (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hc))))
    have j := (rightCellCut f g c).mp (ok _ (mem_union_right _ (mem_singleton_self _)))
    exact j ((oppositeTwice a.symm e).trans (oppositeTwice b d))
  · intro hn
    let row (i : Fin m) : Bool := if i=c.1 then false else true
    let col (j : Fin m) : Bool := if h : ∃ i : Fin m, (i,j)∈S then row (Classical.choose h) else true
    have coupled (i j : Fin m) (h : (i,j)∈S) : col j=row i := by
      unfold col
      split <;> rename_i hh
      · have eq := mat (Classical.choose hh,j) (Classical.choose_spec hh) (i,j) h (Or.inr rfl)
        exact congrArg row (congrArg Prod.fst eq)
      · exact (hh ⟨i,h⟩).elim
    have rowC : row c.1=false := by simp [row]
    have colC : col c.2=true := by
      unfold col
      split <;> rename_i hh
      · have e : Classical.choose hh ≠ c.1 := by
          intro eq
          have h := Classical.choose_spec hh
          rw [eq] at h
          exact hn h
        exact ite_eq_right e
      · rfl
    let roleColor (v : Roles m) : Bool :=
      if v.1=0 then !(row v.2) else if v.1=1 then row v.2 else
      if v.1=2 then col v.2 else if v.1=3 then !(col v.2) else col v.2
    letI : Nonempty (Roles m) := ⟨(0,c.1)⟩
    let g (v : Fin n) : Bool := roleColor (Function.invFun (fun w : Roles m => f w) v)
    have correct (r : Fin 5) (i : Fin m) : g (f (r,i))=roleColor (r,i) :=
      congrArg roleColor (Function.leftInverse_invFun f.injective (r,i))
    have g0 (i : Fin m) : g (f (0,i))= !(row i) := correct 0 i
    have g1 (i : Fin m) : g (f (1,i))=row i := correct 1 i
    have g2 (i : Fin m) : g (f (2,i))=col i := correct 2 i
    have g3 (i : Fin m) : g (f (3,i))= !(col i) := correct 3 i
    have g4 (i : Fin m) : g (f (4,i))=col i := correct 4 i
    refine ⟨g,?_⟩
    intro e he
    simp only [testGraph,mem_union,mem_singleton] at he
    rcases he with (s|matS)|rfl
    · rcases scaffoldMem.mp s with ⟨i,rfl⟩|⟨j,rfl⟩|⟨j,rfl⟩
      · rw [rowWire,wireCut,g0,g1]
        cases h : row i <;> simp [h]
      · rw [colHead,wireCut,g2,g3]
        cases h : col j <;> simp [h]
      · rw [colTail,wireCut,g3,g4]
        cases h : col j <;> simp [h]
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp matS
      rw [leftCellCut,g0,g2,coupled i.1 i.2 hi]
      cases h : row i.1 <;> simp [h]
    · rw [rightCellCut,g1,g4,rowC,colC]
      decide

noncomputable def leftMessage {m n : ℕ} (f : Roles m ↪ Fin n) (A : Finset (E n)) (S : Finset (Cell m)) :=
  (scaffold f ∩ A) ∪ S.image (leftCell f)

noncomputable def rightMessage {m n : ℕ} (f : Roles m ↪ Fin n) (B : Finset (E n)) (c : Cell m) :=
  (scaffold f ∩ B) ∪ {rightCell f c}

theorem joinMessage {m n : ℕ} (f : Roles m ↪ Fin n) (A B : Finset (E n)) (cover : A∪B=univ)
    (S : Finset (Cell m)) (c : Cell m) :
    leftMessage f A S ∪ rightMessage f B c = testGraph f S c := by
  classical
  ext e
  have h : e∈A ∨ e∈B := mem_union.mp (by rw [cover]; exact mem_univ _)
  simp only [leftMessage,rightMessage,testGraph,mem_union,mem_inter]
  tauto

noncomputable def replies {n : ℕ} (B X : Finset (E n)) : Finset (Finset (E n)) :=
  @Finset.filter _ (fun Y => good (X∪Y)) (fun _ => Classical.propDecidable _) B.powerset

theorem repliesMem {n : ℕ} {B X Y : Finset (E n)} :
    Y∈replies B X ↔ Y⊆B ∧ good (X∪Y) := by
  unfold replies
  rw [@mem_filter _ _ (fun _ => Classical.propDecidable _) _ _,mem_powerset]

noncomputable def messages {n : ℕ} (A B : Finset (E n)) := A.powerset.image (replies B)

theorem countLower {n t : ℕ} (ht : 0<t) (hn : 240*t≤n) (A B : Finset (E n))
    (hA : Fintype.card (E n)≤3*A.card) (hB : Fintype.card (E n)≤3*B.card)
    (cover : A∪B=univ) : (96*t)^t≤(messages A B).card := by
  classical
  obtain ⟨f,fd⟩ := cellDense ht hn A B hA hB
  let G := cells f A B
  let M := matchings G t
  let go (S : Finset (Cell (48*t))) := replies B (leftMessage f A S)
  have maps (S : Finset (Cell (48*t))) (h : S∈M) : go S∈messages A B := by
    have s := (memberMatchings.mp h).1.1
    apply mem_image.mpr
    refine ⟨leftMessage f A S,mem_powerset.mpr ?_,rfl⟩
    intro e he
    rcases mem_union.mp he with hi|hr
    · exact (mem_inter.mp hi).2
    · obtain ⟨c,hc,rfl⟩ := mem_image.mp hr
      exact (cellsMem.mp (s hc)).1
  have detects {S : Finset (Cell (48*t))} (h : S∈M) {c : Cell (48*t)} (hc : c∈G) :
      rightMessage f B c∈go S ↔ c∉S := by
    have y : rightMessage f B c⊆B := by
      intro e he
      rcases mem_union.mp he with he|he
      · exact (mem_inter.mp he).2
      · obtain rfl := mem_singleton.mp he
        exact (cellsMem.mp hc).2
    simp only [go,repliesMem,y,true_and,joinMessage f A B cover,goodIff,queryTest f (memberMatchings.mp h).2]
  have inject : Set.InjOn go (↑M : Set (Finset (Cell (48*t)))) := by
    intro S hs T ht' eq
    ext c
    by_cases hc : c∈G
    · have h₁ := detects hs hc
      have h₂ := detects ht' hc
      rw [eq] at h₁
      tauto
    · have h₁ : c∉S := fun m => hc ((memberMatchings.mp hs).1.1 m)
      have h₂ : c∉T := fun m => hc ((memberMatchings.mp ht').1.1 m)
      simp [h₁,h₂]
  exact (manyMatches ht fd).trans (card_le_card_of_injOn go maps inject)

theorem main (n : ℕ) :
    (∀ D : Finset (E n), good D ↔ bip D) ∧
    ∀ (t : ℕ) (A : Finset (E n)), 0<t → 240*t≤n →
      Fintype.card (E n)≤3*A.card → Fintype.card (E n)≤3*Aᶜ.card →
        (96*t)^t≤(messages A Aᶜ).card ∧ (96*t)^t≤(messages Aᶜ A).card := by
  classical
  refine ⟨goodIff,fun t A ht hn ha hb => ?_⟩
  have cover : A ∪ Aᶜ=univ := by ext e; simp
  exact ⟨countLower ht hn A Aᶜ ha hb cover,
    countLower ht hn Aᶜ A hb ha (by rw [union_comm,cover])⟩

end PEqualNP.Outside.L_lib_2812_aux

open PEqualNP.Outside.L_lib_2812_aux in
set_option maxHeartbeats 1000000 in
theorem PEqualNP.Outside.L_lib_2812 : letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ n : ℕ,
  let V := Fin n
  let E := {ij : V × V // ij.1 < ij.2}
  let good := fun D : Finset E =>
    ∃ (h : V → ℤ) (f : V → ℕ → Fin 3) (mid : E → Fin 3),
      (∀ i, f i 0 = 0 ∧ f i 6 = 0 ∧ (∀ a < 6, f i a ≠ f i (a+1)) ∧
        (∑ a ∈ Finset.range 6,
          if ((f i a).val+1) % 3 = (f i (a+1)).val then (1 : ℤ) else -1) = 6*h i) ∧
        ∀ e : E, mid e ≠ f e.val.1 6 ∧ mid e ≠ f e.val.2 6 ∧
          |h e.val.2 - h e.val.1| ≤ 1 ∧ (e ∈ D → h e.val.1 ≠ h e.val.2)
  let count := fun A B : Finset E =>
    (A.powerset.image (fun X => B.powerset.filter (fun Y => good (X ∪ Y)))).card
  (∀ D, good D ↔ ∃ b : V → Bool, ∀ e ∈ D, b e.val.1 ≠ b e.val.2) ∧
    ∀ (t : ℕ) (A : Finset E), 0 < t → 240*t ≤ n →
      Fintype.card E ≤ 3*A.card → Fintype.card E ≤ 3*Aᶜ.card →
        (96*t)^t ≤ count A Aᶜ ∧ (96*t)^t ≤ count Aᶜ A := by
  classical
  dsimp only
  intro n
  have h := main n
  unfold messages replies bip cuts good step at h
  convert h using 1 <;> congr! <;> apply Subsingleton.elim

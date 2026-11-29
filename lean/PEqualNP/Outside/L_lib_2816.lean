import PEqualNP.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace PEqualNP.Outside.L_lib_2816.Concentrator

def middle (n : ℕ) : ℕ := (3*n+3)/4

theorem middle_pos {n : ℕ} (hn : 0<n) : 0<middle n := by unfold middle; omega

theorem middle_big (n : ℕ) : 3*n≤4*middle n := by unfold middle; omega

theorem half_le (n : ℕ) : n/2≤middle n := by
  have h := middle_big n
  omega

private theorem choose_bound {N s : ℕ} (pos : 0<s) (fits : s≤N) :
    (N.choose s:ℝ) ≤ (3*(N:ℝ)/(s:ℝ))^s := by
  have hn : 0<(N:ℝ) := by exact_mod_cast (pos.trans_le fits)
  have hs : 0<(s:ℝ) := by exact_mod_cast pos
  let r : ℝ := (s:ℝ)/(N:ℝ)
  have pr : 0<r := div_pos hs hn
  have term : r^s * (N.choose s:ℝ) ≤ (r+1)^N := by
    rw [add_pow]
    simp only [one_pow,mul_one]
    exact Finset.single_le_sum (f:=fun i => r^i*(N.choose i:ℝ)) (fun i _ => by positivity)
      (show s∈Finset.range (N+1) from Finset.mem_range.mpr (by omega))
  have exp_bound : (r+1)^N ≤ (Real.exp 1)^s := by
    have eq : (N:ℝ)*r=(s:ℝ) := by dsimp [r]; field_simp
    calc
      _ ≤ (Real.exp r)^N := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
      _ = Real.exp (N*r) := by rw [Real.exp_nat_mul]
      _ = (Real.exp 1)^s := by rw [eq,← Real.exp_nat_mul]; simp
  have tail := term.trans (exp_bound.trans
    (pow_le_pow_left₀ (Real.exp_nonneg _) Real.exp_one_lt_three.le _))
  calc
    _ ≤ 3^s/r^s := (le_div_iff₀ (pow_pos pr s)).mpr (by rwa [mul_comm])
    _ = _ := by
      rw [← div_pow]
      congr 1
      dsimp [r]
      field_simp

private theorem layer_ratio {n s : ℕ} (hn : 0<n) (hs : 0<s) (half : s≤n/2) :
    (n.choose s:ℝ)*( (middle n).choose s:ℝ) * ((s:ℝ)/(middle n:ℝ))^(10*s) ≤ (1/2:ℝ)^s := by
  let m := middle n
  change (n.choose s:ℝ)*(m.choose s:ℝ)*((s:ℝ)/(m:ℝ))^(10*s)≤_
  have pm : 0<(m:ℝ) := by exact_mod_cast (middle_pos hn)
  have pn : 0<(n:ℝ) := by exact_mod_cast hn
  have ps : 0<(s:ℝ) := by exact_mod_cast hs
  have nFit : s≤n := by omega
  have mFit : s≤m := half.trans (half_le n)
  have main : (3*(n:ℝ)/(s:ℝ))*(3*(m:ℝ)/(s:ℝ))*((s:ℝ)/(m:ℝ))^10
        = 9*((n:ℝ)/(m:ℝ))*((s:ℝ)/(m:ℝ))^8 := by
    field_simp
    ring
  have mLarge : (3:ℝ)*(n:ℝ)≤4*(m:ℝ) := by exact_mod_cast middle_big n
  have sh : 2*(s:ℝ)≤(n:ℝ) := by exact_mod_cast (show 2*s≤n by omega)
  have ratN : (n:ℝ)/(m:ℝ)≤4/3 := (div_le_iff₀ pm).mpr (by linarith)
  have ratS : (s:ℝ)/(m:ℝ)≤2/3 := (div_le_iff₀ pm).mpr (by linarith)
  have upper : 9*((n:ℝ)/(m:ℝ))*((s:ℝ)/(m:ℝ))^8 ≤ 1/2 := by
    calc
      _ ≤ 9*(4/3:ℝ)*(2/3)^8 := by
        gcongr
      _ ≤ _ := by norm_num
  calc
    _ ≤ (3*(n:ℝ)/(s:ℝ))^s*(3*(m:ℝ)/(s:ℝ))^s*((s:ℝ)/(m:ℝ))^(10*s) := by
      gcongr
      · exact choose_bound hs nFit
      · exact choose_bound hs mFit
    _ = (9*((n:ℝ)/(m:ℝ))*((s:ℝ)/(m:ℝ))^8)^s := by
      rw [pow_mul,← mul_pow,← mul_pow,main]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) upper _

abbrev Choice (n m : ℕ) := Fin n × Fin 10 → Fin m

noncomputable def bad {n m : ℕ} (S : Finset (Fin n)) (T : Finset (Fin m)) : Finset (Choice n m) := by
  classical
  exact Finset.univ.filter (fun f => ∀ i∈S, ∀ j, f (i,j)∈T)

theorem mem_bad {n m : ℕ} {S : Finset (Fin n)} {T : Finset (Fin m)} {f : Choice n m} :
    f∈bad S T ↔ ∀ i∈S,∀ j, f (i,j)∈T := by
  classical
  simp [bad]

private theorem bad_count {n m : ℕ} (S : Finset (Fin n)) (T : Finset (Fin m)) :
    (bad S T).card≤T.card^(S.card*10)*m^((n-S.card)*10) := by
  classical
  let left := ↥S × Fin 10
  let right := ↥(Sᶜ) × Fin 10
  let encode (f : ↥(bad S T)) : (left→↥T)×(right→Fin m) :=
    (fun q => ⟨f.val (q.1.val,q.2),(mem_bad.mp f.property) q.1.val q.1.property q.2⟩,
     fun q => f.val (q.1.val,q.2))
  have injective : Function.Injective encode := by
    intro f g eq
    apply Subtype.ext
    funext q
    rcases q with ⟨i,j⟩
    by_cases h : i∈S
    · exact congrArg (fun r : (left→↥T)×(right→Fin m) => (r.1 (⟨i,h⟩,j)).val) eq
    · exact congrArg (fun r : (left→↥T)×(right→Fin m) => r.2 (⟨i,Finset.mem_compl.mpr h⟩,j)) eq
  have bounds := Fintype.card_le_of_injective encode injective
  simpa [left,right,Fintype.card_fun,Fintype.card_prod,Finset.card_compl] using bounds

noncomputable def pairs (n m s : ℕ) : Finset (Finset (Fin n) × Finset (Fin m)) :=
  ((Finset.univ : Finset (Fin n)).powersetCard s) ×ˢ ((Finset.univ : Finset (Fin m)).powersetCard s)

noncomputable def layerBad (n m s : ℕ) : Finset (Choice n m) := by
  classical
  exact (pairs n m s).biUnion (fun p => bad p.1 p.2)

private theorem layer_nat (n m s : ℕ) :
    (layerBad n m s).card ≤ (n.choose s*m.choose s)*(s^(s*10)*m^((n-s)*10)) := by
  classical
  unfold layerBad
  calc
    _ ≤ ∑ p∈pairs n m s,(bad p.1 p.2).card := Finset.card_biUnion_le
    _ ≤ ∑ _p∈pairs n m s,s^(s*10)*m^((n-s)*10) := by
      apply Finset.sum_le_sum
      intro p h
      obtain ⟨a,b⟩ := Finset.mem_product.mp h
      have aCard := (Finset.mem_powersetCard.mp a).2
      have bCard := (Finset.mem_powersetCard.mp b).2
      simpa only [aCard,bCard] using bad_count p.1 p.2
    _ = _ := by simp [pairs,Finset.card_powersetCard]

private theorem layer_real {n s : ℕ} (hn : 0<n) (hs : 0<s) (half : s≤n/2) :
    ((layerBad n (middle n) s).card:ℝ) ≤ (1/2:ℝ)^s * (middle n:ℝ)^(10*n) := by
  let m := middle n
  change ((layerBad n m s).card:ℝ) ≤ (1/2:ℝ)^s*(m:ℝ)^(10*n)
  have pm : 0<(m:ℝ) := by exact_mod_cast middle_pos hn
  have ss : s≤n := by omega
  have combine : 10*s+(n-s)*10=10*n := by omega
  have factor :
      (s:ℝ)^(s*10)*(m:ℝ)^((n-s)*10) = ((s:ℝ)/(m:ℝ))^(10*s)*(m:ℝ)^(10*n) := by
    rw [← combine,pow_add,← mul_assoc,div_pow,div_mul_cancel₀ _ (pow_ne_zero _ pm.ne')]
    rw [Nat.mul_comm s 10]
  calc
    _ ≤ ((n.choose s:ℝ)*(m.choose s:ℝ))*((s:ℝ)^(s*10)*(m:ℝ)^((n-s)*10)) := by
      exact_mod_cast layer_nat n m s
    _ = ((n.choose s:ℝ)*(m.choose s:ℝ)*((s:ℝ)/(m:ℝ))^(10*s))*(m:ℝ)^(10*n) := by
      rw [factor]
      ac_rfl
    _ ≤ _ := mul_le_mul_of_nonneg_right (layer_ratio hn hs half) (by positivity)

noncomputable def allBad (n m : ℕ) : Finset (Choice n m) := by
  classical
  exact (Finset.range (n/2)).biUnion fun j => layerBad n m (j+1)

private theorem half_series (n : ℕ) : (∑ j∈Finset.range n,(1/2:ℝ)^(j+1))=1-(1/2:ℝ)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih]
    simp only [pow_succ]
    ring

theorem exists_expand (n : ℕ) (hn : 0<n) :
    ∃ f : Choice n (middle n), ∀ S : Finset (Fin n), S.card≤n/2 →
      S.card≤((S ×ˢ (Finset.univ : Finset (Fin 10))).image f).card := by
  classical
  let m := middle n
  let B := allBad n m
  let total : ℝ := (m:ℝ)^(10*n)
  have positive : 0<total := by
    have mm : 0<(m:ℝ) := by exact_mod_cast middle_pos hn
    exact pow_pos mm _
  have small : (B.card:ℝ)<total := by
    have union : (B.card:ℝ) ≤ ∑ j∈Finset.range (n/2), ((layerBad n m (j+1)).card:ℝ) := by
      exact_mod_cast (Finset.card_biUnion_le (s:=Finset.range (n/2))
        (t:=fun j => layerBad n m (j+1)))
    calc
      _ ≤ ∑ j∈Finset.range (n/2), ((layerBad n m (j+1)).card:ℝ) := union
      _ ≤ ∑ j∈Finset.range (n/2),(1/2:ℝ)^(j+1)*total := by
        apply Finset.sum_le_sum
        intro j hj
        exact layer_real hn (Nat.zero_lt_succ _) (Finset.mem_range.mp hj)
      _ = (1-(1/2:ℝ)^(n/2))*total := by rw [← Finset.sum_mul,half_series]
      _ < total := by
        have h : 0<(1/2:ℝ)^(n/2) := by positivity
        simpa using mul_lt_mul_of_pos_right (show 1-(1/2:ℝ)^(n/2)<1 by linarith) positive
  have size : ((Finset.univ : Finset (Choice n m)).card:ℝ)=total := by
    simp [Choice,Fintype.card_prod,total,Nat.mul_comm]
  have somewhere : ∃ f : Choice n m, f∉B := by
    by_contra! h
    have eq : B=Finset.univ := Finset.eq_univ_iff_forall.mpr h
    rw [eq,size] at small
    exact (lt_irrefl total) small
  obtain ⟨f,fresh⟩ := somewhere
  refine ⟨f,?_⟩
  intro S half
  let neighbor := (S ×ˢ (Finset.univ : Finset (Fin 10))).image f
  change S.card ≤ neighbor.card
  by_contra! tooFew
  let s := S.card
  have pos : 0<s := by omega
  obtain ⟨T,Tl,_,card⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ neighbor) (Nat.le_of_lt tooFew) (by
      simpa only [Finset.card_univ,Fintype.card_fin] using half.trans (half_le n))
  have inLayer : (S,T)∈pairs n m s := by
    apply Finset.mem_product.mpr
    exact ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,rfl⟩,
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,card⟩⟩
  have inBad : f∈bad S T := mem_bad.mpr (by
    intro i hi j
    exact Tl (Finset.mem_image.mpr ⟨(i,j),Finset.mem_product.mpr ⟨hi,Finset.mem_univ _⟩,rfl⟩))
  have inUnion : f∈layerBad n m s := Finset.mem_biUnion.mpr ⟨(S,T),inLayer,inBad⟩
  have tag : s-1∈Finset.range (n/2) := Finset.mem_range.mpr (by omega)
  have step : s-1+1=s := by omega
  apply fresh
  apply Finset.mem_biUnion.mpr
  exact ⟨s-1,tag,by simpa only [step] using inUnion⟩

theorem exists_routes (n : ℕ) (hn : 0<n) :
    ∃ f : Fin n × Fin 10→Fin (middle n), ∀ S : Finset (Fin n), S.card≤n/2 →
      ∃ g : S→Fin (middle n), Function.Injective g ∧ ∀ i, ∃ j : Fin 10, f (i.val,j)=g i := by
  classical
  obtain ⟨f,expand⟩ := exists_expand n hn
  refine ⟨f,?_⟩
  intro S half
  let neigh (i : S) := (Finset.univ : Finset (Fin 10)).image (fun j => f (i.val,j))
  have hall (U : Finset S) : U.card≤(U.biUnion neigh).card := by
    let P := U.image Subtype.val
    have card : P.card=U.card := Finset.card_image_of_injective _ Subtype.val_injective
    have sub : P⊆S := by
      intro i h
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
      exact j.property
    have union : (P ×ˢ (Finset.univ : Finset (Fin 10))).image f = U.biUnion neigh := by
      ext j
      constructor
      · rintro h
        obtain ⟨⟨i,k⟩,step,rfl⟩ := Finset.mem_image.mp h
        obtain ⟨h,uk⟩ := Finset.mem_product.mp step
        obtain ⟨a,ua,rfl⟩ := Finset.mem_image.mp h
        exact Finset.mem_biUnion.mpr ⟨a,ua,Finset.mem_image.mpr ⟨k,uk,rfl⟩⟩
      · intro h
        obtain ⟨i,ui,hi⟩ := Finset.mem_biUnion.mp h
        obtain ⟨k,uk,rfl⟩ := Finset.mem_image.mp hi
        exact Finset.mem_image.mpr ⟨(i.val,k),
          Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨i,ui,rfl⟩,uk⟩,rfl⟩
    have h := expand P ((Finset.card_le_card sub).trans half)
    rwa [union,card] at h
  obtain ⟨g,injective,mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective neigh).mp hall
  refine ⟨g,injective,fun i => ?_⟩
  obtain ⟨j,_,e⟩ := Finset.mem_image.mp (mem i)
  exact ⟨j,e⟩

end PEqualNP.Outside.L_lib_2816.Concentrator

namespace PEqualNP.Outside.L_lib_2816

structure Network (n : ℕ) (I E : Type) where
  tail : E → Fin n ⊕ I
  head : E → Fin n ⊕ I

def Hits {E V : Type} (f : E → V) (R : Set E) (x : V) : Prop := ∃ e ∈ R, f e=x

structure Routed {n : ℕ} {I E : Type} (N : Network n I E)
    (S T : Finset (Fin n)) (R : Set E) : Prop where
  source : ∀ x, Hits N.tail R (.inl x) ↔ x∈S
  target : ∀ x, Hits N.head R (.inl x) ↔ x∈T
  internal : ∀ x, Hits N.tail R (.inr x) ↔ Hits N.head R (.inr x)
  uniqueTail : Set.InjOn N.tail R
  uniqueHead : Set.InjOn N.head R

def Routable {n : ℕ} {I E : Type} (N : Network n I E) : Prop :=
  ∀ S T : Finset (Fin n), S.card=T.card → ∃ R, Routed N S T R

structure Package (n : ℕ) where
  I : Type
  E : Type
  finiteI : Fintype I
  finiteE : Fintype E
  cost : @Fintype.card I finiteI + @Fintype.card E finiteE ≤ 100*n
  net : Network n I E
  routes : Routable net

def complete (n : ℕ) : Network n Empty (Fin n × Fin n) :=
  ⟨fun e => .inl e.1,fun e => .inl e.2⟩

theorem complete_routes (n : ℕ) : Routable (complete n) := by
  classical
  intro S T equal
  let p : S ≃ T := Fintype.equivOfCardEq (by simpa using equal)
  let R : Set (Fin n × Fin n) := Set.range (fun a : S => (a.val,(p a).val))
  have left (x : Fin n) : Hits (complete n).tail R (.inl x) ↔ x∈S := by
    constructor
    · rintro ⟨_,⟨a,rfl⟩,e⟩
      exact (Sum.inl.inj e) ▸ a.prop
    · intro h
      exact ⟨(x,(p ⟨x,h⟩).val),⟨⟨x,h⟩,rfl⟩,rfl⟩
  have right (x : Fin n) : Hits (complete n).head R (.inl x) ↔ x∈T := by
    constructor
    · rintro ⟨_,⟨a,rfl⟩,e⟩
      exact (Sum.inl.inj e) ▸ (p a).prop
    · intro h
      have eq : (p (p.symm ⟨x,h⟩)).val=x := by simp
      exact ⟨_,⟨p.symm ⟨x,h⟩,rfl⟩,congrArg Sum.inl eq⟩
  refine ⟨R,⟨left,right,fun x => x.elim,?_,?_⟩⟩
  · rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ e
    have eq : a=b := Subtype.ext (Sum.inl.inj e)
    rw [eq]
  · rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ e
    have eq : a=b := p.injective (Subtype.ext (Sum.inl.inj e))
    rw [eq]

namespace Join

variable {n m : ℕ} {I E : Type}

abbrev Ports (m : ℕ) (I : Type) := Fin m ⊕ (Fin m ⊕ I)
abbrev Links (n : ℕ) := Fin n × Fin 10
abbrev Steps (n : ℕ) (E : Type) := Fin n ⊕ (Links n ⊕ (E ⊕ Links n))

abbrev straight (x : Fin n) : Steps n E := .inl x
abbrev left (x : Links n) : Steps n E := .inr (.inl x)
abbrev middle (x : E) : Steps n E := .inr (.inr (.inl x))
abbrev right (x : Links n) : Steps n E := .inr (.inr (.inr x))

def intoLeft (x : Fin m ⊕ I) : Fin n ⊕ Ports m I :=
  x.elim (fun a => .inr (.inl a)) (fun b => .inr (.inr (.inr b)))

def intoRight (x : Fin m ⊕ I) : Fin n ⊕ Ports m I :=
  x.elim (fun a => .inr (.inr (.inl a))) (fun b => .inr (.inr (.inr b)))

theorem left_injective : Function.Injective (intoLeft (n:=n) (m:=m) (I:=I)) := by
  intro a b
  cases a <;> cases b <;> simp [intoLeft]

theorem right_injective : Function.Injective (intoRight (n:=n) (m:=m) (I:=I)) := by
  intro a b
  cases a <;> cases b <;> simp [intoRight]

def combine (f : Links n → Fin m) (N : Network m I E) : Network n (Ports m I) (Steps n E) :=
  ⟨fun e => match e with
    | .inl u => .inl u
    | .inr (.inl a) => .inl a.1
    | .inr (.inr (.inl e)) => intoLeft (N.tail e)
    | .inr (.inr (.inr b)) => .inr (.inr (.inl (f b))),
    fun e => match e with
    | .inl u => .inl u
    | .inr (.inl a) => .inr (.inl (f a))
    | .inr (.inr (.inl e)) => intoRight (N.head e)
    | .inr (.inr (.inr b)) => .inl b.1⟩

structure Matching (f : Links n → Fin m) (S : Finset (Fin n))
    (T : Finset (Fin m)) (R : Set (Links n)) : Prop where
  source : ∀ x, Hits Prod.fst R x ↔ x∈S
  target : ∀ x, Hits f R x ↔ x∈T
  uniqueSource : Set.InjOn Prod.fst R
  uniqueTarget : Set.InjOn f R

theorem link (f : Links n → Fin m) (S : Finset (Fin n))
    (g : S → Fin m) (inj : Function.Injective g) (choosePort : ∀ x : S, ∃ j : Fin 10, f (x.val,j)=g x) :
    ∃ T : Finset (Fin m), ∃ R : Set (Links n), T.card=S.card ∧ Matching f S T R := by
  classical
  choose slot valid using choosePort
  let T := Finset.univ.image g
  let R : Set (Links n) := Set.range fun a : S => (a.val,slot a)
  have size : T.card=S.card := by
    simp [T,Finset.card_image_of_injective _ inj]
  refine ⟨T,R,size,⟨?_,?_,?_,?_⟩⟩
  · intro x
    constructor
    · rintro ⟨_,⟨a,rfl⟩,e⟩
      exact e ▸ a.prop
    · intro h
      exact ⟨_,⟨⟨x,h⟩,rfl⟩,rfl⟩
  · intro x
    constructor
    · rintro ⟨_,⟨a,rfl⟩,e⟩
      exact Finset.mem_image.mpr ⟨a,Finset.mem_univ _,(valid a).symm.trans e⟩
    · intro h
      obtain ⟨a,_,e⟩ := Finset.mem_image.mp h
      exact ⟨_,⟨a,rfl⟩,(valid a).trans e⟩
  · rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ e
    rw [show a=b from Subtype.ext e]
  · rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ e
    have q : a=b := inj ((valid a).symm.trans (e.trans (valid b)))
    rw [q]

def picked (D : Finset (Fin n)) (A : Set (Links n)) (P : Set E) (B : Set (Links n)) :
    Set (Steps n E) :=
  {e | match e with
    | .inl x => x∈D
    | .inr (.inl a) => a∈A
    | .inr (.inr (.inl e)) => e∈P
    | .inr (.inr (.inr b)) => b∈B}

@[local simp] theorem intoLeft_outer (a : Fin m ⊕ I) (x : Fin n) :
    intoLeft a ≠ Sum.inl x := by cases a <;> simp [intoLeft]

@[local simp] theorem intoRight_outer (a : Fin m ⊕ I) (x : Fin n) :
    intoRight a ≠ Sum.inl x := by cases a <;> simp [intoRight]

@[local simp] theorem intoLeft_other (a : Fin m ⊕ I) (x : Fin m) :
    intoLeft (n:=n) a ≠ Sum.inr (Sum.inr (Sum.inl x)) := by
  cases a <;> simp [intoLeft]

@[local simp] theorem intoRight_other (a : Fin m ⊕ I) (x : Fin m) :
    intoRight (n:=n) a ≠ Sum.inr (Sum.inl x) := by
  cases a <;> simp [intoRight]

@[local simp] theorem intoLeft_port (a : Fin m ⊕ I) (x : Fin m) :
    intoLeft (n:=n) a = Sum.inr (Sum.inl x) ↔ a=Sum.inl x := by
  cases a <;> simp [intoLeft]

@[local simp] theorem intoRight_port (a : Fin m ⊕ I) (x : Fin m) :
    intoRight (n:=n) a = Sum.inr (Sum.inr (Sum.inl x)) ↔ a=Sum.inl x := by
  cases a <;> simp [intoRight]

@[local simp] theorem intoLeft_inner (a : Fin m ⊕ I) (x : I) :
    intoLeft (n:=n) a = Sum.inr (Sum.inr (Sum.inr x)) ↔ a=Sum.inr x := by
  cases a <;> simp [intoLeft]

@[local simp] theorem intoRight_inner (a : Fin m ⊕ I) (x : I) :
    intoRight (n:=n) a = Sum.inr (Sum.inr (Sum.inr x)) ↔ a=Sum.inr x := by
  cases a <;> simp [intoRight]

theorem combine_route {f : Links n → Fin m} {N : Network m I E}
    {S T : Finset (Fin n)} {U V : Finset (Fin m)}
    {A B : Set (Links n)} {P : Set E}
    (a : Matching f (S\T) U A) (b : Matching f (T\S) V B)
    (route : Routed N U V P) :
    Routed (combine f N) S T (picked (S∩T) A P B) := by
  classical
  let joined := picked (S∩T) A P B
  have leftTail (x : Fin n) : Hits (combine f N).tail joined (.inl x) ↔
      x∈S∩T ∨ Hits Prod.fst A x := by
    simp only [Hits,Sum.exists]
    simp [joined,picked,combine]
  have rightHead (x : Fin n) : Hits (combine f N).head joined (.inl x) ↔
      x∈S∩T ∨ Hits Prod.fst B x := by
    simp only [Hits,Sum.exists]
    simp [joined,picked,combine]
  have atL (x : Fin m) :
      (Hits (combine f N).tail joined (.inr (.inl x)) ↔ Hits N.tail P (.inl x)) ∧
      (Hits (combine f N).head joined (.inr (.inl x)) ↔ Hits f A x) := by
    simp only [Hits,Sum.exists]
    simp [joined,picked,combine]
  have atR (x : Fin m) :
      (Hits (combine f N).tail joined (.inr (.inr (.inl x))) ↔ Hits f B x) ∧
      (Hits (combine f N).head joined (.inr (.inr (.inl x))) ↔ Hits N.head P (.inl x)) := by
    simp only [Hits,Sum.exists]
    simp [joined,picked,combine]
  have atI (x : I) :
      (Hits (combine f N).tail joined (.inr (.inr (.inr x))) ↔ Hits N.tail P (.inr x)) ∧
      (Hits (combine f N).head joined (.inr (.inr (.inr x))) ↔ Hits N.head P (.inr x)) := by
    simp only [Hits,Sum.exists]
    simp [joined,picked,combine]
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro x
    rw [leftTail,a.source]
    simp only [Finset.mem_inter,Finset.mem_sdiff]
    tauto
  · intro x
    rw [rightHead,b.source]
    simp only [Finset.mem_inter,Finset.mem_sdiff]
    tauto
  · rintro (x|x|x)
    · rw [(atL x).1,(atL x).2,route.source,a.target]
    · rw [(atR x).1,(atR x).2,route.target,b.target]
    · rw [(atI x).1,(atI x).2,route.internal]
  · rintro (x|x|x|x) hx (y|y|y|y) hy e <;>
      simp only [combine,picked,Set.mem_ofPred_eq,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq] at hx hy e ⊢
    · exact e
    · have mem := (a.source y.1).mp ⟨y,hy,rfl⟩
      exact False.elim ((Finset.mem_sdiff.mp mem).2 (by rw [← e]; exact (Finset.mem_inter.mp hx).2))
    · cases z : N.tail y <;> simp [intoLeft,z] at e
    · have mem := (a.source x.1).mp ⟨x,hx,rfl⟩
      exact False.elim ((Finset.mem_sdiff.mp mem).2 (by rw [e]; exact (Finset.mem_inter.mp hy).2))
    · exact a.uniqueSource hx hy e
    · cases z : N.tail y <;> simp [intoLeft,z] at e
    · cases z : N.tail x <;> simp [intoLeft,z] at e
    · cases z : N.tail x <;> simp [intoLeft,z] at e
    · exact route.uniqueTail hx hy (left_injective e)
    · cases z : N.tail x <;> simp [intoLeft,z] at e
    · cases z : N.tail y <;> simp [intoLeft,z] at e
    · exact b.uniqueTarget hx hy e
  · rintro (x|x|x|x) hx (y|y|y|y) hy e <;>
      simp only [combine,picked,Set.mem_ofPred_eq,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq] at hx hy e ⊢
    · exact e
    · cases z : N.head y <;> simp [intoRight,z] at e
    · have mem := (b.source y.1).mp ⟨y,hy,rfl⟩
      exact False.elim ((Finset.mem_sdiff.mp mem).2 (by rw [← e]; exact (Finset.mem_inter.mp hx).1))
    · exact a.uniqueTarget hx hy e
    · cases z : N.head y <;> simp [intoRight,z] at e
    · cases z : N.head x <;> simp [intoRight,z] at e
    · cases z : N.head x <;> simp [intoRight,z] at e
    · exact route.uniqueHead hx hy (right_injective e)
    · cases z : N.head x <;> simp [intoRight,z] at e
    · have mem := (b.source x.1).mp ⟨x,hx,rfl⟩
      exact False.elim ((Finset.mem_sdiff.mp mem).2 (by rw [e]; exact (Finset.mem_inter.mp hy).1))
    · cases z : N.head y <;> simp [intoRight,z] at e
    · exact b.uniqueSource hx hy e

theorem combine_routes {f : Links n → Fin m} {N : Network m I E} (r : Routable N)
    (expand : ∀ S : Finset (Fin n), S.card ≤ n/2 →
      ∃ g : S → Fin m, Function.Injective g ∧ ∀ i, ∃ j : Fin 10, f (i.val,j)=g i) :
    Routable (combine f N) := by
  classical
  intro S T equal
  have lc := Finset.card_sdiff_add_card_inter S T
  have rc := Finset.card_sdiff_add_card_inter T S
  rw [Finset.inter_comm T S] at rc
  have counts : (S\T).card=(T\S).card := by omega
  have disjoint : Disjoint (S\T) (T\S) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp hy).1
  have sum := Finset.card_union_of_disjoint disjoint
  have fit := Finset.card_le_univ ((S\T)∪(T\S))
  rw [Fintype.card_fin] at fit
  have half : (S\T).card ≤ n/2 := by omega
  obtain ⟨l,li,lc⟩ := expand (S\T) half
  obtain ⟨g,gi,gc⟩ := expand (T\S) (counts ▸ half)
  obtain ⟨U,A,ulen,la⟩ := link f (S\T) l li lc
  obtain ⟨V,B,vlen,lb⟩ := link f (T\S) g gi gc
  obtain ⟨P,route⟩ := r U V (by omega)
  exact ⟨_,combine_route la lb route⟩

end Join

theorem build_network
    (concentrate : ∀ n : ℕ, 0 < n → ∃ f : Join.Links n → Fin ((3*n+3)/4),
      ∀ S : Finset (Fin n), S.card ≤ n/2 →
        ∃ g : S → Fin ((3*n+3)/4), Function.Injective g ∧
          ∀ i, ∃ j : Fin 10, f (i.val,j)=g i) (n : ℕ) : Nonempty (Package n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases small : n ≤ 31
    · refine ⟨⟨Empty,Fin n×Fin n,inferInstance,inferInstance,?_,complete n,complete_routes n⟩⟩
      simp only [Fintype.card_empty,Fintype.card_prod,Fintype.card_fin,zero_add]
      exact Nat.mul_le_mul_right n (by omega)
    · let m := (3*n+3)/4
      have below : m < n := by omega
      obtain ⟨P⟩ := ih m below
      obtain ⟨f,found⟩ := concentrate n (by omega)
      let _ : Fintype P.I := P.finiteI
      let _ : Fintype P.E := P.finiteE
      have cost := P.cost
      refine ⟨⟨Join.Ports m P.I,Join.Steps n P.E,inferInstance,inferInstance,?_,
        Join.combine f P.net,Join.combine_routes P.routes found⟩⟩
      simp only [Join.Ports,Join.Steps,Join.Links,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
      change Fintype.card P.I+Fintype.card P.E ≤ 100*m at cost
      omega

end PEqualNP.Outside.L_lib_2816

namespace PEqualNP.Outside.L_lib_2816.Selector

variable {V : Type}

noncomputable def selected (K : Type) [Field K] (C : Matrix V V Bool) (used : V → Prop) :
    Matrix V V K := by
  classical
  exact fun i j => if used i then (if C i j then 1 else 0) else if i=j then 1 else 0

private theorem compatible (K : Type) [Field K] (C : Matrix V V Bool) (used : V → Prop)
    (p : Equiv.Perm V) (entries : ∀ x, selected K C used x (p x) ≠ 0) :
    (∀ x, ¬used x → p x=x) ∧ (∀ x, used x → used (p x) ∧ C x (p x)=true) := by
  classical
  have inactive (i : V) (hi : ¬used i) : p i=i := by
    by_contra diff
    exact entries i (by simp [selected,hi,Ne.symm diff])
  refine ⟨inactive,fun i hi => ⟨?_,?_⟩⟩
  · by_contra no
    have same : i=p i := p.injective (inactive (p i) no).symm
    exact no (same ▸ hi)
  · by_contra no
    exact entries i (by simp [selected,hi,no])

theorem selected_perm (K : Type) [Field K] [Fintype V] [DecidableEq V]
    (C : Matrix V V Bool) (used : V → Prop) (nz : (selected K C used).det ≠ 0) :
    ∃ p : Equiv.Perm V, (∀ x, ¬used x → p x=x) ∧ (∀ x, used x → used (p x) ∧ C x (p x)=true) := by
  classical
  let M := selected K C used
  have existsTerm : ∃ p : Equiv.Perm V, ∀ i, M (p i) i ≠ 0 := by
    by_contra! no
    apply nz
    change M.det=0
    rw [Matrix.det_apply']
    apply Finset.sum_eq_zero
    intro p _
    obtain ⟨i,h⟩ := no p
    rw [Finset.prod_eq_zero (f:=fun j => M (p j) j) (Finset.mem_univ i) h,mul_zero]
  obtain ⟨p,good⟩ := existsTerm
  exact ⟨p.symm,compatible K C used p.symm (fun i => by simpa using good (p.symm i))⟩

theorem selected_nonzero (K : Type) [Field K] [Fintype V] [DecidableEq V]
    (C : Matrix V V Bool) (used : V→Prop)
    (outgoing : ∀ x, used x → ∃! y, used y ∧ C x y=true)
    (incoming : ∀ y, used y → ∃! x, used x ∧ C x y=true) :
    (selected K C used).det ≠ 0 := by
  classical
  let next (x : V) := if hx : used x then Classical.choose (outgoing x hx) else x
  have on (x : V) (hx : used x) : used (next x) ∧ C x (next x)=true := by
    unfold next
    rw [dite_eq_left hx]
    exact (Classical.choose_spec (outgoing x hx)).1
  have off (x : V) (hx : ¬used x) : next x=x := by simp [next,hx]
  have inj : Function.Injective next := by
    intro x y eq
    by_cases hx : used x <;> by_cases hy : used y
    · obtain ⟨a,_,only⟩ := incoming (next x) (on x hx).1
      exact (only x ⟨hx,(on x hx).2⟩).trans (only y ⟨hy,eq ▸ (on y hy).2⟩).symm
    · rw [off y hy] at eq
      exact False.elim (hy (eq ▸ (on x hx).1))
    · rw [off x hx] at eq
      exact False.elim (hx (eq.symm ▸ (on y hy).1))
    · simpa only [off x hx,off y hy] using eq
  let p : Equiv.Perm V := Equiv.ofBijective next ⟨inj,Finite.surjective_of_injective inj⟩
  let M := selected K C used
  have ones : ∀ x, M x (p x)=1 := by
    intro x
    change selected K C used x (next x)=1
    by_cases hx : used x
    · simp [selected,hx,(on x hx).2]
    · simp [selected,hx,off x hx]
  have unique (q : Equiv.Perm V) (entries : ∀ x, M x (q x) ≠ 0) : q=p := by
    have props := compatible K C used q entries
    ext x
    change q x=next x
    by_cases hx : used x
    · obtain ⟨a,_,only⟩ := outgoing x hx
      exact (only (q x) (props.2 x hx)).trans (only (next x) (on x hx)).symm
    · rw [off x hx,props.1 x hx]
  have product : (∏ i, M (p.symm i) i)=1 := by
    apply Finset.prod_eq_one
    intro i _
    simpa using ones (p.symm i)
  change M.det ≠ 0
  rw [Matrix.det_apply',Finset.sum_eq_single p.symm]
  · rw [product,mul_one]
    rcases Int.units_eq_one_or (Equiv.Perm.sign p.symm) with h|h <;> simp [h]
  · intro q _ ne
    have zero : ∃ i,M (q i) i=0 := by
      by_contra! nonzero
      have eq := unique q.symm (fun x => by simpa using nonzero (q.symm x))
      exact ne (by simpa using congrArg Equiv.symm eq)
    obtain ⟨i,z⟩ := zero
    rw [Finset.prod_eq_zero (f:=fun j => M (q j) j) (Finset.mem_univ i) z,mul_zero]
  · simp

end PEqualNP.Outside.L_lib_2816.Selector

namespace PEqualNP.Outside.L_lib_2816.Selector

abbrev Aux (I E : Type) := (I ⊕ E) ⊕ (I ⊕ E)
abbrev Index (n : ℕ) (I E : Type) := (Fin n ⊕ Fin n) ⊕ Aux I E

variable {n : ℕ} {I E : Type}

abbrev lTerm (x : Fin n) : Index n I E := .inl (.inl x)
abbrev rTerm (x : Fin n) : Index n I E := .inl (.inr x)
abbrev fInside (x : I) : Index n I E := .inr (.inl (.inl x))
abbrev bInside (x : I) : Index n I E := .inr (.inr (.inl x))
abbrev fEdge (e : E) : Index n I E := .inr (.inl (.inr e))
abbrev bEdge (e : E) : Index n I E := .inr (.inr (.inr e))

def Arrow (N : Network n I E) : Index n I E → Index n I E → Prop
  | .inl (.inl x), .inr (.inl (.inr e)) => N.tail e=.inl x
  | .inl (.inr x), .inr (.inr (.inr e)) => N.head e=.inl x
  | .inr (.inl (.inl x)), .inr (.inl (.inr e)) => N.tail e=.inr x
  | .inr (.inr (.inl x)), .inr (.inr (.inr e)) => N.head e=.inr x
  | .inr (.inl (.inr e)), .inl (.inr x) => N.head e=.inl x
  | .inr (.inl (.inr e)), .inr (.inl (.inl x)) => N.head e=.inr x
  | .inr (.inr (.inr e)), .inl (.inl x) => N.tail e=.inl x
  | .inr (.inr (.inr e)), .inr (.inr (.inl x)) => N.tail e=.inr x
  | _, _ => False

noncomputable def matrix (N : Network n I E) : Matrix (Index n I E) (Index n I E) Bool := by
  classical
  exact fun x y => decide (Arrow N x y)

theorem matrix_true (N : Network n I E) (x y : Index n I E) :
    matrix N x y=true ↔ Arrow N x y := by simp [matrix]

def use (S T : Finset (Fin n)) (H : Finset (Aux I E)) : Index n I E → Prop :=
  Sum.elim (Sum.elim (·∈S) (·∈T)) (·∈H)

def swap : Index n I E → Index n I E :=
  Sum.elim Sum.inl (fun a => .inr a.swap)

theorem swap_swap (x : Index n I E) : swap (swap x)=x := by
  rcases x with x | (x|x) <;> rfl

theorem arrow_swap (N : Network n I E) (x y : Index n I E) :
    Arrow N x y ↔ Arrow N (swap y) (swap x) := by
  rcases x with (x|x) | ((x|x)|(x|x)) <;>
    rcases y with (y|y) | ((y|y)|(y|y)) <;> rfl

def live (N : Network n I E) (S T : Finset (Fin n)) (R : Set E) : Index n I E → Prop
  | .inl (.inl x) => x∈S
  | .inl (.inr x) => x∈T
  | .inr (.inl (.inl x)) => Hits N.tail R (.inr x)
  | .inr (.inl (.inr e)) => e∈R
  | .inr (.inr (.inl x)) => Hits N.tail R (.inr x)
  | .inr (.inr (.inr e)) => e∈R

theorem live_swap (N : Network n I E) (S T : Finset (Fin n)) (R : Set E)
    (x : Index n I E) : live N S T R (swap x) ↔ live N S T R x := by
  rcases x with (x|x) | ((x|x)|(x|x)) <;> rfl

noncomputable def chosen [Fintype I] [Fintype E] (N : Network n I E) (R : Set E) :
    Finset (Aux I E) := by
  classical
  exact Finset.univ.filter (fun a => a.elim
    (Sum.elim (fun x => Hits N.tail R (.inr x)) (·∈R))
    (Sum.elim (fun x => Hits N.tail R (.inr x)) (·∈R)))

theorem chosen_use [Fintype I] [Fintype E] (N : Network n I E) (S T : Finset (Fin n)) (R : Set E)
    (x : Index n I E) : use S T (chosen N R) x ↔ live N S T R x := by
  rcases x with (x|x) | ((x|x)|(x|x)) <;> simp [chosen,use,live]

private theorem unique_hit {X : Type} {f : E → X} {R : Set E} {x : X}
    (inj : Set.InjOn f R) (h : Hits f R x) : ∃! e, e∈R ∧ f e=x := by
  obtain ⟨e,he,p⟩ := h
  exact ⟨e,⟨he,p⟩,fun z h => inj h.1 he (h.2.trans p.symm)⟩

private theorem unique_lift {X Y : Type} {Q : X → Prop} {P : Y → Prop}
    (tag : X → Y) (matchTag : ∀ y, P y ↔ ∃ x, Q x ∧ tag x=y)
    (w : ∃! x, Q x) : ∃! y, P y := by
  obtain ⟨x,h,uniq⟩ := w
  exact ⟨tag x,(matchTag _).mpr ⟨x,h,rfl⟩,fun y hy => by
    obtain ⟨z,hz,e⟩ := (matchTag _).mp hy
    exact e.symm.trans (congrArg tag (uniq z hz))⟩

private theorem unique_eq {V : Type} {P : V → Prop} (i : V)
    (matchTag : ∀ x, P x ↔ x=i) : ∃! x, P x :=
  ⟨i,(matchTag _).mpr rfl,fun _ h => (matchTag _).mp h⟩

theorem outgoing {N : Network n I E} {S T : Finset (Fin n)} {R : Set E}
    (r : Routed N S T R) (x : Index n I E) (hx : live N S T R x) :
    ∃! y, live N S T R y ∧ Arrow N x y := by
  rcases x with (x|x) | ((x|x)|(x|x))
  · apply unique_lift fEdge _ (unique_hit r.uniqueTail ((r.source x).mpr hx))
    rintro ((y|y)|((y|y)|(y|y))) <;> simp [Arrow,live,and_assoc]
  · apply unique_lift bEdge _ (unique_hit r.uniqueHead ((r.target x).mpr hx))
    rintro ((y|y)|((y|y)|(y|y))) <;> simp [Arrow,live,and_assoc]
  · apply unique_lift fEdge _ (unique_hit r.uniqueTail hx)
    rintro ((y|y)|((y|y)|(y|y))) <;> simp [Arrow,live,and_assoc]
  · have hx' : x∈R := hx
    cases e : N.head x with
    | inl j =>
      have hj := (r.target j).mp ⟨x,hx',e⟩
      apply unique_eq (rTerm j)
      rintro ((y|y)|((y|y)|(y|y))) <;> simp [Arrow,live,e,eq_comm]
      exact fun same => same ▸ hj
    | inr j =>
      have hj := (r.internal j).mpr ⟨x,hx',e⟩
      apply unique_eq (fInside j)
      rintro ((y|y)|((y|y)|(y|y))) <;> simp [Arrow,live,e,eq_comm]
      exact fun same => same ▸ hj
  · apply unique_lift bEdge _ (unique_hit r.uniqueHead ((r.internal x).mp hx))
    rintro ((y|y)|((y|y)|(y|y))) <;> simp [Arrow,live,and_assoc]
  · have hx' : x∈R := hx
    cases e : N.tail x with
    | inl j =>
      have hj := (r.source j).mp ⟨x,hx',e⟩
      apply unique_eq (lTerm j)
      rintro ((y|y)|((y|y)|(y|y))) <;> simp [Arrow,live,e,eq_comm]
      exact fun same => same ▸ hj
    | inr j =>
      have hj : Hits N.tail R (.inr j) := ⟨x,hx',e⟩
      apply unique_eq (bInside j)
      rintro ((y|y)|((y|y)|(y|y))) <;> simp [Arrow,live,e,eq_comm]
      exact fun same => same ▸ hj

theorem incoming {N : Network n I E} {S T : Finset (Fin n)} {R : Set E}
    (r : Routed N S T R) (y : Index n I E) (hy : live N S T R y) :
    ∃! x, live N S T R x ∧ Arrow N x y := by
  obtain ⟨z,h,uniq⟩ := outgoing r (swap y) ((live_swap N S T R y).mpr hy)
  refine ⟨swap z,⟨(live_swap N S T R z).mpr h.1,?_⟩,?_⟩
  · have h' := (arrow_swap N (swap y) z).mp h.2
    simpa only [swap_swap] using h'
  · intro x hx
    have q := uniq (swap x) ⟨(live_swap N S T R x).mpr hx.1,(arrow_swap N x y).mp hx.2⟩
    simpa only [swap_swap] using congrArg swap q

theorem balanced_of_moves (N : Network n I E)
    (S T : Finset (Fin n)) (H : Finset (Aux I E)) (p : Equiv.Perm (Index n I E))
    (moves : ∀ x, use S T H x → use S T H (p x) ∧ Arrow N x (p x)) : S.card=T.card := by
  classical
  let F : Finset (Aux I E) := H.filter fun x => x.isLeft=true
  let B : Finset (Aux I E) := H.filter fun x => x.isLeft=false
  let empty : Finset (Fin n) := ∅
  let fsrc : Finset (Index n I E) := (S.disjSum empty).disjSum F
  let fdst : Finset (Index n I E) := (empty.disjSum T).disjSum F
  let bsrc : Finset (Index n I E) := (empty.disjSum T).disjSum B
  let bdst : Finset (Index n I E) := (S.disjSum empty).disjSum B
  have useF (x : Index n I E) (h : x∈fsrc) : use S T H x := by
    rcases x with (x|x)|(x|x) <;> simp [fsrc,empty,F,use] at h ⊢ <;> tauto
  have useB (x : Index n I E) (h : x∈bsrc) : use S T H x := by
    rcases x with (x|x)|(x|x) <;> simp [bsrc,empty,B,use] at h ⊢ <;> tauto
  have stepF (x y : Index n I E) (hx : x∈fsrc) (hy : use S T H y) (edge : Arrow N x y) :
      y∈fdst := by
    rcases x with (x|x)|((x|x)|(x|x)) <;> rcases y with (y|y)|((y|y)|(y|y)) <;>
      simp [fsrc,fdst,empty,F,use,Arrow] at hx hy edge ⊢ <;> tauto
  have stepB (x y : Index n I E) (hx : x∈bsrc) (hy : use S T H y) (edge : Arrow N x y) :
      y∈bdst := by
    rcases x with (x|x)|((x|x)|(x|x)) <;> rcases y with (y|y)|((y|y)|(y|y)) <;>
      simp [bsrc,bdst,empty,B,use,Arrow] at hx hy edge ⊢ <;> tauto
  have fsub : fsrc.map p.toEmbedding ⊆ fdst := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hy
    have e := moves x (useF x hx)
    exact stepF x (p x) hx e.1 e.2
  have bsub : bsrc.map p.toEmbedding ⊆ bdst := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hy
    have e := moves x (useB x hx)
    exact stepB x (p x) hx e.1 e.2
  have less : S.card+F.card≤T.card+F.card := by
    simpa only [fsrc,fdst,empty,Finset.card_map,Finset.card_disjSum,Finset.card_empty,add_zero,zero_add]
      using Finset.card_le_card fsub
  have more : T.card+B.card≤S.card+B.card := by
    simpa only [bsrc,bdst,empty,Finset.card_map,Finset.card_disjSum,Finset.card_empty,add_zero,zero_add]
      using Finset.card_le_card bsub
  omega

end PEqualNP.Outside.L_lib_2816.Selector

namespace PEqualNP.Outside.L_lib_2816.Selector

variable {n : ℕ} {I E : Type}

theorem balanced_of_det (K : Type) [Field K] [Fintype I] [Fintype E] (N : Network n I E)
    (S T : Finset (Fin n)) (H : Finset (Aux I E)) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    (selected K (matrix N) (use S T H)).det ≠ 0 → S.card=T.card := by
  intro nonzero
  obtain ⟨p,_,moves⟩ := @selected_perm (Index n I E) K inferInstance inferInstance
    (fun a b => Classical.propDecidable (a=b)) (matrix N) (use S T H) nonzero
  exact balanced_of_moves N S T H p fun x hx =>
    let e := moves x hx
    ⟨e.1,(matrix_true N _ _).mp e.2⟩

theorem realize (K : Type) [Field K] [Fintype I] [Fintype E] (N : Network n I E)
    (routes : Routable N) (S T : Finset (Fin n)) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    (∃ H : Finset (Aux I E), (selected K (matrix N) (use S T H)).det ≠ 0) ↔ S.card=T.card := by
  constructor
  · rintro ⟨H,det⟩
    exact balanced_of_det K N S T H det
  · intro eq
    obtain ⟨R,r⟩ := routes S T eq
    refine ⟨chosen N R,@selected_nonzero (Index n I E) K inferInstance inferInstance
      (fun a b => Classical.propDecidable (a=b)) (matrix N) (use S T (chosen N R)) ?_ ?_⟩
    · intro x h
      have real := (chosen_use N S T R x).mp h
      obtain ⟨y,ok,only⟩ := outgoing r x real
      exact ⟨y,⟨(chosen_use N S T R y).mpr ok.1,(matrix_true N x y).mpr ok.2⟩,
        fun z valid => only z ⟨(chosen_use N S T R z).mp valid.1,(matrix_true N x z).mp valid.2⟩⟩
    · intro x h
      have real := (chosen_use N S T R x).mp h
      obtain ⟨y,ok,only⟩ := incoming r x real
      exact ⟨y,⟨(chosen_use N S T R y).mpr ok.1,(matrix_true N y x).mpr ok.2⟩,
        fun z valid => only z ⟨(chosen_use N S T R z).mp valid.1,(matrix_true N z x).mp valid.2⟩⟩

end PEqualNP.Outside.L_lib_2816.Selector

namespace PEqualNP.Outside.L_lib_2816.Assembly

abbrev Index (n : ℕ) (A : Type) := (Fin n ⊕ Fin n) ⊕ A

def useIndex {n : ℕ} {A : Type} (S T : Finset (Fin n)) (H : Finset A) : Index n A → Prop :=
  Sum.elim (Sum.elim (fun i => i∈S) (fun j => j∈T)) (fun a => a∈H)

noncomputable def selectRows {V : Type} (K : Type) [Field K] (C : Matrix V V Bool)
    (used : V → Prop) : Matrix V V K :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  fun i j => if used i then (if C i j then 1 else 0) else (if i=j then 1 else 0)

def Accepts {n : ℕ} {A : Type} [Fintype A] (K : Type) [Field K]
    (C : Matrix (Index n A) (Index n A) Bool) (S T : Finset (Fin n)) (H : Finset A) : Prop :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (selectRows K C (useIndex S T H)).det ≠ 0

private def allIndices {n k : ℕ} {A : Type} (eq : A ≃ Fin k) :
    Index n A ≃ Index n (Fin k) :=
  Equiv.sumCongr (Equiv.refl _) eq

private theorem use_reindex {n k : ℕ} {A : Type} (eq : A ≃ Fin k)
    (S T : Finset (Fin n)) (H : Finset A) (i : Index n (Fin k)) :
    useIndex S T (H.map eq.toEmbedding) i ↔
      useIndex S T H ((allIndices eq).symm i) := by
  cases i with
  | inl i => rfl
  | inr i =>
    change i∈H.map eq.toEmbedding ↔ eq.symm i∈H
    constructor
    · intro hi
      obtain ⟨a,ha,he⟩ := Finset.mem_map.mp hi
      have hx : a=eq.symm i := eq.symm_apply_eq.mpr he.symm |>.symm
      exact hx ▸ ha
    · intro hi
      exact Finset.mem_map.mpr ⟨eq.symm i,hi,eq.apply_symm_apply _⟩

private theorem select_reindex {n k : ℕ} {A : Type} (eq : A ≃ Fin k)
    (K : Type) [Field K] (C : Matrix (Index n A) (Index n A) Bool)
    (S T : Finset (Fin n)) (H : Finset A) :
    selectRows K (Matrix.reindex (allIndices eq) (allIndices eq) C)
      (useIndex S T (H.map eq.toEmbedding)) =
      Matrix.reindex (allIndices eq) (allIndices eq) (selectRows K C (useIndex S T H)) := by
  classical
  ext i j
  simp only [selectRows,Matrix.reindex_apply,Matrix.submatrix_apply]
  have same : (allIndices eq).symm i=(allIndices eq).symm j ↔ i=j :=
    (allIndices eq).symm.injective.eq_iff
  have used := use_reindex eq S T H i
  by_cases hit : useIndex S T (H.map eq.toEmbedding) i
  · by_cases value : C ((allIndices eq).symm i) ((allIndices eq).symm j) = true <;>
      simp [hit,used.mp hit,value]
  · simp [hit,mt used.mpr hit,same]

private theorem accepts_reindex {n k : ℕ} {A : Type} [Fintype A] (eq : A ≃ Fin k)
    (K : Type) [Field K] (C : Matrix (Index n A) (Index n A) Bool)
    (S T : Finset (Fin n)) (H : Finset A) :
    Accepts K (Matrix.reindex (allIndices eq) (allIndices eq) C) S T (H.map eq.toEmbedding) ↔
      Accepts K C S T H := by
  unfold Accepts
  rw [select_reindex]
  have detEq := @Matrix.det_reindex_self (Index n A) (Index n (Fin k))
    (fun a b => Classical.propDecidable (a=b)) inferInstance
    (fun a b => Classical.propDecidable (a=b)) inferInstance K inferInstance
    (allIndices eq) (selectRows K C (useIndex S T H))
  exact Iff.of_eq (congrArg (fun d : K => d≠0) detEq)

private theorem exists_transport {n k : ℕ} {A : Type} [Fintype A] (eq : A ≃ Fin k)
    (K : Type) [Field K] (C : Matrix (Index n A) (Index n A) Bool)
    (S T : Finset (Fin n)) :
    (∃ H, Accepts K (Matrix.reindex (allIndices eq) (allIndices eq) C) S T H) ↔
      ∃ H, Accepts K C S T H := by
  constructor
  · rintro ⟨H,hH⟩
    let back := H.map eq.symm.toEmbedding
    have backEq : back.map eq.toEmbedding=H := by
      ext i
      simp [back]
    exact ⟨back,(accepts_reindex eq K C S T back).mp (backEq.symm ▸ hH)⟩
  · rintro ⟨H,hH⟩
    exact ⟨H.map eq.toEmbedding,(accepts_reindex eq K C S T H).mpr hH⟩

private theorem interval_counts {n : ℕ} (L U P Q : Finset (Fin n)) (lu : L⊆U) (pq : P⊆Q) :
    (∃ S T : Finset (Fin n), L⊆S ∧ S⊆U ∧ P⊆T ∧ T⊆Q ∧ S.card=T.card) ↔
      max L.card P.card ≤ min U.card Q.card := by
  constructor
  · rintro ⟨S,T,l,s,p,t,e⟩
    have pLower : P.card≤S.card := by rw [e]; exact Finset.card_le_card p
    have qUpper : S.card≤Q.card := by rw [e]; exact Finset.card_le_card t
    exact (max_le (Finset.card_le_card l) pLower).trans (le_min (Finset.card_le_card s) qUpper)
  · intro h
    let needed := max L.card P.card
    have nu : needed≤U.card := (le_min_iff.mp h).1
    have nq : needed≤Q.card := (le_min_iff.mp h).2
    obtain ⟨S,l,s,es⟩ := Finset.exists_subsuperset_card_eq lu (le_max_left L.card P.card) nu
    obtain ⟨T,p,t,et⟩ := Finset.exists_subsuperset_card_eq pq (le_max_right L.card P.card) nq
    exact ⟨S,T,l,s,p,t,es.trans et.symm⟩

theorem transportIntervals {n k : ℕ} {A : Type} [Fintype A] (eq : A ≃ Fin k)
    (C : Matrix (Index n A) (Index n A) Bool)
    (exactCard : ∀ (K : Type) [Field K] (S T : Finset (Fin n)),
      (∃ H, Accepts K C S T H) ↔ S.card=T.card) :
    ∃ D : Matrix (Index n (Fin k)) (Index n (Fin k)) Bool,
      ∀ (K : Type) [Field K] (L U P Q : Finset (Fin n)), L⊆U → P⊆Q →
        ((∃ S T : Finset (Fin n), L⊆S ∧ S⊆U ∧ P⊆T ∧ T⊆Q ∧ ∃ H, Accepts K D S T H) ↔
          max L.card P.card ≤ min U.card Q.card) := by
  let D := Matrix.reindex (allIndices eq) (allIndices eq) C
  refine ⟨D,?_⟩
  intro K _ L U P Q lu pq
  have equal (S T : Finset (Fin n)) : (∃ H, Accepts K D S T H) ↔ S.card=T.card :=
    (exists_transport eq K C S T).trans (exactCard K S T)
  simp only [equal]
  exact interval_counts L U P Q lu pq

def Claim : Prop :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ n : Nat, ∃ k : Nat, k ≤ 200*n ∧
      let W := Sum (Sum (Fin n) (Fin n)) (Fin k)
      ∃ C : Matrix W W Bool, ∀ (K : Type) [Field K],
        let accepts := fun (S : Finset (Fin n)) (T : Finset (Fin n)) (H : Finset (Fin k)) =>
          let use := Sum.elim (Sum.elim (fun i => i ∈ S) (fun j => j ∈ T)) (fun h => h ∈ H)
          (Matrix.det (fun i j : W => if use i then (if C i j then (1 : K) else 0)
            else (if i = j then 1 else 0))) ≠ 0
        ∀ L U P Q : Finset (Fin n), L ⊆ U → P ⊆ Q →
          ((∃ S T : Finset (Fin n), L ⊆ S ∧ S ⊆ U ∧ P ⊆ T ∧ T ⊆ Q ∧
            ∃ H : Finset (Fin k), accepts S T H) ↔
          max L.card P.card ≤ min U.card Q.card)

theorem fromRealize
    (realize : ∀ {n : ℕ} {I E : Type} [Fintype I] [Fintype E]
      (N : Network n I E), Routable N → ∀ (K : Type) [Field K] (S T : Finset (Fin n)),
        (∃ H : Finset (Selector.Aux I E), Accepts K (Selector.matrix N) S T H) ↔ S.card=T.card) :
    Claim := by
  intro n
  obtain ⟨P⟩ := build_network Concentrator.exists_routes n
  let _ : Fintype P.I := P.finiteI
  let _ : Fintype P.E := P.finiteE
  let A := Selector.Aux P.I P.E
  let k := Fintype.card A
  have cap : k≤200*n := by
    have cost := P.cost
    change Fintype.card P.I+Fintype.card P.E≤100*n at cost
    change Fintype.card ((P.I ⊕ P.E) ⊕ (P.I ⊕ P.E))≤200*n
    simp only [Fintype.card_sum]
    omega
  refine ⟨k,cap,?_⟩
  have transformed := transportIntervals (Fintype.equivFin A) (Selector.matrix P.net)
    (fun K _ S T => realize P.net P.routes K S T)
  exact transformed

theorem assembled : Claim := by
  apply fromRealize
  intro n I E _ _ N routes K _ S T
  have rows (H : Finset (Selector.Aux I E)) :
      selectRows K (Selector.matrix N) (useIndex S T H) =
        Selector.selected K (Selector.matrix N) (Selector.use S T H) := by
    classical
    have use_eq : useIndex S T H = Selector.use S T H := rfl
    rw [use_eq]
    ext i j
    by_cases used : Selector.use S T H i
    · by_cases entry : Selector.matrix N i j = true <;>
        simp [selectRows,Selector.selected,used,entry]
    · by_cases diagonal : i=j <;> simp [selectRows,Selector.selected,used,diagonal]
  have dets : (∃ H, Accepts K (Selector.matrix N) S T H) ↔
      (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
       ∃ H : Finset (Selector.Aux I E),
         (Selector.selected K (Selector.matrix N) (Selector.use S T H)).det ≠ 0) := by
    apply exists_congr
    intro H
    unfold Accepts
    rw [rows H]
  exact dets.trans (Selector.realize K N routes S T)

end PEqualNP.Outside.L_lib_2816.Assembly

theorem PEqualNP.Outside.L_lib_2816 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n : Nat, ∃ k : Nat, k ≤ 200*n ∧
      let W := Sum (Sum (Fin n) (Fin n)) (Fin k)
      ∃ C : Matrix W W Bool, ∀ (K : Type) [Field K],
        let accepts := fun (S : Finset (Fin n)) (T : Finset (Fin n)) (H : Finset (Fin k)) =>
          let use := Sum.elim (Sum.elim (fun i => i ∈ S) (fun j => j ∈ T)) (fun h => h ∈ H)
          (Matrix.det (fun i j : W => if use i then (if C i j then (1 : K) else 0)
            else (if i = j then 1 else 0))) ≠ 0
        ∀ L U P Q : Finset (Fin n), L ⊆ U → P ⊆ Q →
          ((∃ S T : Finset (Fin n), L ⊆ S ∧ S ⊆ U ∧ P ⊆ T ∧ T ⊆ Q ∧
            ∃ H : Finset (Fin k), accepts S T H) ↔
          max L.card P.card ≤ min U.card Q.card)) := by
  exact PEqualNP.Outside.L_lib_2816.Assembly.assembled


import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3097_aux

/- Adapted from devtrf, open-goat/pequalnp-proofs PR #67124, commit e6fa06795c21ae733637b1bbdee4be8014504fc1, Apache-2.0. -/

namespace TreeSource3090

open Equiv Finset
open scoped BigOperators

def bitSign (b : Bool) : ℝ := if b then -1 else 1

lemma bitSign_square (b : Bool) : bitSign b ^ 2 = 1 := by
  cases b <;> norm_num [bitSign]

lemma bitSign_abs (b : Bool) : |bitSign b| = 1 := by
  cases b <;> norm_num [bitSign]

def querySign {K : Type} [Fintype K] (p : Perm K) (x y : K → Bool) : ℝ :=
  ∏ i, bitSign (x i && y (p i))

lemma querySign_abs {K : Type} [Fintype K] (p : Perm K) (x y : K → Bool) :
    |querySign p x y| = 1 := by simp [querySign,Finset.abs_prod,bitSign_abs]

lemma bitCorrelation (a b : Bool) :
    (∑ x : Bool, bitSign (x && a) * bitSign (x && b)) = if a=b then 2 else 0 := by
  cases a <;> cases b <;> norm_num [Fintype.univ_bool,bitSign]

lemma sumLeft {K : Type} [Fintype K] [DecidableEq K] (p q : Perm K) (y : K → Bool) :
    (∑ x : K → Bool, querySign p x y * querySign q x y) =
      if ∀ i, y (p i) = y (q i) then (2:ℝ)^(Fintype.card K) else 0 := by
  classical
  calc
    _ = ∑ x : K → Bool, ∏ i, bitSign (x i && y (p i)) * bitSign (x i && y (q i)) := by
      simp only [querySign,Finset.prod_mul_distrib]
    _ = ∏ i, ∑ x : Bool, bitSign (x && y (p i)) * bitSign (x && y (q i)) :=
      (Fintype.prod_sum (fun i (b : Bool) => bitSign (b && y (p i)) * bitSign (b && y (q i)))).symm
    _ = _ := by
      simp only [bitCorrelation]
      by_cases good : ∀ i, y (p i) = y (q i)
      · simp [good]
      · obtain ⟨i,hi⟩ := not_forall.mp good
        rw [if_neg good]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

lemma queryInvariant {K : Type} (p q : Perm K) (y : K → Bool) :
    (∀ i, y (p i) = y (q i)) ↔ ∀ j, y ((q * p⁻¹) j) = y j := by
  constructor
  · intro h j
    simpa [Perm.mul_apply] using (h (p.symm j)).symm
  · intro h i
    simpa [Perm.mul_apply] using (h (p i)).symm

abbrev Cycles {K : Type} (p : Perm K) := Quotient (Perm.SameCycle.setoid p)

noncomputable def cycleCount {K : Type} (p : Perm K) := Nat.card (Cycles p)

noncomputable def deficit {K : Type} [Fintype K] (p : Perm K) := Fintype.card K - cycleCount p

lemma cycleCount_le {K : Type} [Fintype K] (p : Perm K) : cycleCount p ≤ Fintype.card K := by
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_surjective (Quotient.mk (Perm.SameCycle.setoid p)) Quotient.mk_surjective

def fixedBits {K : Type} (p : Perm K) := { y : K → Bool // ∀ i, y (p i) = y i }

lemma orbit_constant {K : Type} [Finite K] (p : Perm K) (x : fixedBits p)
    {i j : K} (same : Perm.SameCycle p i j) : x.val i = x.val j := by
  obtain ⟨n,lt,hn⟩ := same.exists_pow_eq'
  rw [←hn]
  clear same hn lt
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ',Perm.mul_apply,x.property,←ih]

def labelCycles {K : Type} [Finite K] (p : Perm K) : fixedBits p ≃ (Cycles p → Bool) where
  toFun x := Quotient.lift x.val (fun _ _ same => orbit_constant p x same)
  invFun colors := ⟨fun i => colors (Quotient.mk _ i), fun i => congrArg colors
    (Quotient.sound (⟨(-1:ℤ), by simp⟩ : Perm.SameCycle p (p i) i))⟩
  left_inv _ := rfl
  right_inv f := by funext x; induction x using Quotient.inductionOn; rfl

theorem fixedBits_card {K : Type} [Fintype K] (p : Perm K) :
    Nat.card (fixedBits p) = 2^cycleCount p := by
  classical
  haveI : Fintype (Cycles p) := Fintype.ofFinite _
  rw [Nat.card_congr (labelCycles p)]
  simp [Nat.card_eq_fintype_card,cycleCount]

theorem queryCorrelation {K : Type} [Fintype K] [DecidableEq K] (p q : Perm K) :
    (∑ xy : (K → Bool) × (K → Bool), querySign p xy.1 xy.2 * querySign q xy.1 xy.2) =
      ((2:ℝ)^(Fintype.card K))*2^cycleCount (q*p⁻¹) := by
  classical
  rw [Fintype.sum_prod_type_right]
  simp only [sumLeft]
  let a := (2:ℝ)^(Fintype.card K)
  have normalization : (∑ y : K → Bool, if ∀ i, y (p i) = y (q i) then a else 0) =
      a*2^cycleCount (q*p⁻¹) := by
    simp only [queryInvariant p q]
    rw [show (∑ y : K → Bool, if ∀ i, y ((q*p⁻¹) i) = y i then a else 0) =
      ∑ y ∈ Finset.univ.filter (fun y : K → Bool => ∀ i, y ((q*p⁻¹) i) = y i), a
      from (by rw [Finset.sum_filter])]
    have card : (Finset.univ.filter (fun y : K → Bool => ∀ i, y ((q*p⁻¹) i) = y i)).card =
        Nat.card (fixedBits (q*p⁻¹)) := by
      rw [← Fintype.card_coe,← Nat.card_eq_fintype_card]
      apply Nat.card_congr
      exact Equiv.subtypeEquivRight (fun _ =>
        ⟨fun hx => (Finset.mem_filter.mp hx).2, fun hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩⟩)
    simp only [Finset.sum_const,nsmul_eq_mul,card,fixedBits_card,Nat.cast_pow,Nat.cast_ofNat,mul_comm]
  exact normalization

end TreeSource3090

namespace TreeSource3090
open Equiv

variable {K : Type} [DecidableEq K]

def detach (p : Perm K) (a : K) : Perm K := swap a (p a) * p

lemma detach_at (p : Perm K) (a : K) : detach p a a = a := by
  simp [detach,Perm.mul_apply]

lemma detach_before (p : Perm K) (a i : K) (h : p i = a) :
    detach p a i = p a := by
  simp [detach,Perm.mul_apply,h]

lemma detach_other (p : Perm K) (a i : K) (hi : i≠a) (hp : p i≠a) :
    detach p a i = p i := by
  rw [detach,Perm.mul_apply]
  exact swap_apply_of_ne_of_ne hp (fun eq => hi (p.injective eq))

def normalizedBits (p : Perm K) (a : K) (moved : p a≠a)
    (b : fixedBits (detach p a)) : fixedBits p := by
  refine ⟨Function.update b.val a (b.val (p a)),?_⟩
  intro i
  by_cases hi : i=a
  · subst i
    rw [Function.update_of_ne moved,Function.update_self]
  · by_cases hp : p i=a
    · have law := b.property i
      rw [detach_before p a i hp] at law
      rw [hp,Function.update_self,Function.update_of_ne hi]
      exact law
    · have law := b.property i
      rw [detach_other p a i hi hp] at law
      rwa [Function.update_of_ne hp,Function.update_of_ne hi]

def extendedBits (p : Perm K) (a : K) (moved : p a≠a)
    (b : fixedBits p) (v : Bool) : fixedBits (detach p a) := by
  refine ⟨Function.update b.val a v,?_⟩
  intro i
  by_cases hi : i=a
  · subst i
    rw [detach_at]
  · by_cases hp : p i=a
    · rw [detach_before p a i hp,Function.update_of_ne moved,Function.update_of_ne hi,
        b.property a]
      have law := b.property i
      rwa [hp] at law
    · rw [detach_other p a i hi hp,Function.update_of_ne hp,Function.update_of_ne hi]
      exact b.property i

def detachedEquiv (p : Perm K) (a : K) (moved : p a≠a) :
    fixedBits (detach p a) ≃ fixedBits p × Bool where
  toFun b := (normalizedBits p a moved b,b.val a)
  invFun v := extendedBits p a moved v.1 v.2
  left_inv b := by
    apply Subtype.ext
    funext i
    by_cases hi : i=a
    · subst i
      simp [extendedBits]
    · simp [extendedBits,normalizedBits,Function.update_of_ne hi]
  right_inv v := by
    apply Prod.ext
    · apply Subtype.ext
      funext i
      by_cases hi : i=a
      · subst i
        simp [normalizedBits,extendedBits,Function.update_of_ne moved,v.1.property a]
      · simp [normalizedBits,extendedBits,Function.update_of_ne hi]
    · simp [extendedBits]

variable [Fintype K]

lemma count_detach (p : Perm K) (a : K) (moved : p a≠a) :
    cycleCount (detach p a) = cycleCount p + 1 := by
  have h := Nat.card_congr (detachedEquiv p a moved)
  rw [fixedBits_card,Nat.card_prod,fixedBits_card] at h
  simp only [Nat.card_eq_fintype_card,Fintype.card_bool,←pow_succ] at h
  exact Nat.pow_right_injective (by decide : 1<(2:ℕ)) h

lemma deficit_detach (p : Perm K) (a : K) (moved : p a≠a) :
    deficit (detach p a)+1 = deficit p := by
  unfold deficit
  have bound := cycleCount_le (detach p a)
  have law := count_detach p a moved
  omega

theorem sparseSwaps (p : Perm K) :
    ∃ l : List (K×K), l.length ≤ deficit p ∧ (l.map (fun e => swap e.1 e.2)).prod = p := by
  generalize amount : deficit p = n
  induction n using Nat.strong_induction_on generalizing p with
  | ind n ih =>
    by_cases one : p=1
    · exact ⟨[],by simp,by simp [one]⟩
    · have moves : ∃ i, p i≠i := by
        by_contra! fixed
        apply one
        ext i
        exact fixed i
      obtain ⟨a,ha⟩ := moves
      have drop := deficit_detach p a ha
      obtain ⟨l,len,value⟩ := ih (deficit (detach p a)) (by omega) (detach p a) rfl
      refine ⟨(a,p a)::l,by simp only [List.length_cons]; omega,?_⟩
      simp [value,detach,←mul_assoc]

end TreeSource3090

namespace TreeSource3090

open Equiv Finset

abbrev PairQuery (K : Type) := (K → Bool) × (K → Bool)

lemma queryCorrelation_div {K : Type} [Fintype K] [DecidableEq K] (p q : Perm K) :
    (∑ s : PairQuery K, querySign p s.1 s.2 * querySign q s.1 s.2) =
      (Fintype.card (PairQuery K):ℝ)/(2:ℝ)^deficit (q*p⁻¹) := by
  rw [queryCorrelation]
  let d := deficit (q*p⁻¹)
  let c := cycleCount (q*p⁻¹)
  have split : c+d = Fintype.card K := by
    dsimp only [c,d,deficit]
    have le := cycleCount_le (q*p⁻¹)
    omega
  apply (eq_div_iff (by positivity : (2:ℝ)^deficit (q*p⁻¹)≠0)).mpr
  change (2:ℝ)^Fintype.card K * 2^c * 2^d = (Fintype.card (PairQuery K):ℝ)
  rw [mul_assoc,←pow_add,split]
  simp [PairQuery,Fintype.card_prod,Fintype.card_fun,Nat.cast_mul,Nat.cast_pow]

variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]

def allSign (p : I → Perm K) (s : I → PairQuery K) : ℝ :=
  ∏ i, querySign (p i) (s i).1 (s i).2

noncomputable def separation (p q : I → Perm K) : ℕ :=
  ∑ i, deficit (q i * (p i)⁻¹)

theorem tensorCorrelation (p q : I → Perm K) :
    (∑ s : I → PairQuery K, allSign p s * allSign q s) =
      (Fintype.card (I → PairQuery K):ℝ)/(2:ℝ)^separation p q := by
  classical
  calc
    _ = ∏ i, ∑ s : PairQuery K, querySign (p i) s.1 s.2 * querySign (q i) s.1 s.2 := by
      rw [Fintype.prod_sum]
      simp only [allSign,Finset.prod_mul_distrib]
    _ = _ := by
      simp only [queryCorrelation_div,separation,Finset.prod_div_distrib,Finset.prod_pow_eq_pow_sum]
      simp [Fintype.card_fun,Nat.cast_pow]

theorem tensor_small (p q : I → Perm K) (d : ℕ) (far : d ≤ separation p q) :
    (∑ s : I → PairQuery K, allSign p s * allSign q s) ≤
      (Fintype.card (I → PairQuery K):ℝ)*(1/(2:ℝ)^d) := by
  rw [tensorCorrelation,div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) far))
    (Nat.cast_nonneg _)

end TreeSource3090

namespace TreeSource3090

open Equiv Finset

variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]

def injectPerm (i : I) : Perm K →* (I → Perm K) where
  toFun p j := if j=i then p else 1
  map_one' := by funext j; split <;> rfl
  map_mul' p q := by
    funext j
    by_cases h : j=i <;> simp [h,Pi.mul_apply]

abbrev Exchange (I K : Type) := I × (K × K)

def exchange (a : Exchange I K) : I → Perm K :=
  injectPerm a.1 (swap a.2.1 a.2.2)

lemma oneBlock (i : I) (l : List (K × K)) :
    ((l.map fun a => (i,a)).map exchange).prod =
      injectPerm i ((l.map fun a => swap a.1 a.2).prod) := by
  rw [map_list_prod,List.map_map,List.map_map]
  rfl

theorem sparseTuple (p : I → Perm K) :
    ∃ commands : List (Exchange I K),
      commands.length ≤ ∑ i, deficit (p i) ∧ (commands.map exchange).prod = p := by
  classical
  have limited (s : Finset I) : ∃ commands : List (Exchange I K),
      commands.length ≤ ∑ i ∈ s, deficit (p i) ∧
      (commands.map exchange).prod = fun j => if j ∈ s then p j else 1 := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨[],by simp,by funext j; simp⟩
    | @insert i s no ih =>
      obtain ⟨part,hpart,code⟩ := ih
      obtain ⟨swaps,hswaps,swapCode⟩ := sparseSwaps (p i)
      refine ⟨(swaps.map fun a => (i,a)) ++ part, ?_, ?_⟩
      · rw [List.length_append,List.length_map,sum_insert no]
        exact Nat.add_le_add hswaps hpart
      · rw [List.map_append,List.prod_append,oneBlock,swapCode,code]
        funext j
        by_cases same : j=i
        · subst j
          simp [injectPerm,Pi.mul_apply,no]
        · simp [injectPerm,Pi.mul_apply,same]
  simpa using limited univ

def optionalExchange : Option (Exchange I K) → (I → Perm K)
  | none => 1
  | some a => exchange a

theorem padsSwaps (p : I → Perm K) (r : ℕ) (bound : (∑ i, deficit (p i)) ≤ r) :
    ∃ w : Fin r → Option (Exchange I K), ((List.ofFn w).map optionalExchange).prod = p := by
  obtain ⟨l,short,correct⟩ := sparseTuple p
  let extended := l.map some ++ List.replicate (r-l.length) none
  have length : extended.length = r := by
    simp only [extended,List.length_append,List.length_map,List.length_replicate]
    omega
  let w (i : Fin r) : Option (Exchange I K) := extended[i.val]'(by rw [length]; exact i.isLt)
  have exactWord : List.ofFn w = extended := by
    apply List.ext_getElem
    · simp [length]
    · intro i h₁ h₂
      simp [w]
  refine ⟨w,?_⟩
  rw [exactWord]
  simpa [extended,List.map_map,optionalExchange,Function.comp_def] using correct

theorem nearCount (p : I → Perm K) (d : ℕ) (dp : 1≤d) :
    (univ.filter fun q => separation p q < d).card ≤
      (1+Fintype.card I*(Fintype.card K)^2)^(d-1) := by
  classical
  let code (w : Fin (d-1) → Option (Exchange I K)) :=
    ((List.ofFn w).map optionalExchange).prod * p
  have covered : (univ.filter fun q => separation p q < d) ⊆ univ.image code := by
    intro q hq
    have close := (mem_filter.mp hq).2
    have le : (∑ i, deficit (q i * (p i)⁻¹)) ≤ d-1 := by
      unfold separation at close
      omega
    obtain ⟨w,hw⟩ := padsSwaps (q*p⁻¹) (d-1) le
    refine mem_image.mpr ⟨w,mem_univ _,?_⟩
    dsimp [code]
    rw [hw]
    group
  exact (card_le_card covered).trans (card_image_le.trans (by
    simp [Fintype.card_fun,Fintype.card_option,Fintype.card_prod,Exchange,pow_two,Nat.add_comm]))

theorem nearCountWithin {A : Type} [Fintype A] (p : A → (I → Perm K))
    (inj : Function.Injective p) (a : A) (d : ℕ) (dp : 1≤d) :
    (univ.filter fun b => separation (p a) (p b) < d).card ≤
      (1+Fintype.card I*(Fintype.card K)^2)^(d-1) := by
  classical
  have inside : (univ.filter fun b => separation (p a) (p b) < d).image p ⊆
      univ.filter fun q => separation (p a) q < d := by
    rintro q mem
    obtain ⟨b,hb,rfl⟩ := mem_image.mp mem
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hb).2⟩
  have h := card_le_card inside
  rw [card_image_of_injective _ inj] at h
  exact h.trans (nearCount (p a) d dp)

end TreeSource3090

namespace TreeSource3090

open Finset

variable {A X M : Type} [Fintype A] [Fintype X] [Fintype M]

def gram (s : A → X → ℝ) (a b : A) : ℝ := ∑ x, s a x * s b x

theorem cellMoment (s : A → X → ℝ) (close : A → A → Prop) [∀ a, DecidablePred (close a)] (C : Finset A)
    (N : ℕ) (ε : ℝ) (ep : 0 ≤ ε)
    (near : ∀ a, (univ.filter (close a)).card ≤ N)
    (gnear : ∀ a b, gram s a b ≤ Fintype.card X)
    (gfar : ∀ a b, ¬ close a b → gram s a b ≤ (Fintype.card X : ℝ)*ε) :
    (∑ x : X, (∑ a ∈ C, s a x)^2) ≤
      (Fintype.card X : ℝ)*((C.card : ℝ)*N + (C.card : ℝ)^2*ε) := by
  classical
  have bound (a b : A) : gram s a b ≤
      (Fintype.card X : ℝ)*((if close a b then 1 else 0)+ε) := by
    by_cases hit : close a b
    · simp only [ite_eq_left hit]
      exact (gnear a b).trans (by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left
          (show (1:ℝ) ≤ 1+ε by linarith) (Nat.cast_nonneg _))
    · simpa only [ite_eq_right hit,zero_add] using gfar a b hit
  have once (a : A) : (∑ b ∈ C, gram s a b) ≤
      (Fintype.card X : ℝ)*(N+(C.card : ℝ)*ε) := by
    have chosen : (C.filter (close a)).card ≤ N :=
      (card_le_card (filter_subset_filter _ (subset_univ _))).trans (near a)
    calc
      _ ≤ ∑ b ∈ C, (Fintype.card X : ℝ)*((if close a b then 1 else 0)+ε) :=
        sum_le_sum fun b _ => bound a b
      _ = (Fintype.card X : ℝ)*((C.filter (close a)).card+(C.card : ℝ)*ε) := by
        rw [←mul_sum,sum_add_distrib,sum_boole]
        simp [nsmul_eq_mul]
      _ ≤ _ := by
        have num : ((C.filter (close a)).card:ℝ) ≤ N := by exact_mod_cast chosen
        exact mul_le_mul_of_nonneg_left (by linarith only [num]) (Nat.cast_nonneg _)
  have rearrange : (∑ x : X, (∑ a ∈ C, s a x)^2) = ∑ a ∈ C, ∑ b ∈ C, gram s a b := by
    simp only [pow_two,sum_mul,mul_sum,gram]
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    rw [sum_comm]
    apply sum_congr rfl
    intro b _
    apply sum_congr rfl
    intro x _
    exact mul_comm _ _
  calc
    _ = ∑ a ∈ C, ∑ b ∈ C, gram s a b := rearrange
    _ ≤ ∑ _a ∈ C, (Fintype.card X : ℝ)*(N+(C.card : ℝ)*ε) :=
      sum_le_sum fun a _ => once a
    _ = _ := by simp only [sum_const,nsmul_eq_mul]; ring

end TreeSource3090

namespace TreeSource3090

open Finset

theorem weightedSquares {M : Type} [Fintype M] (f mass : M → ℝ) (N ε : ℝ)
    (pn : 0 ≤ N) (pe : 0 ≤ ε) (pos : ∀ m, 0 ≤ mass m)
    (budget : ∀ m, (f m)^2 ≤ mass m*(N+ε*mass m)) :
    (∑ m, f m)^2 ≤ (∑ m, mass m)*((Fintype.card M:ℝ)*N+ε*(∑ m, mass m)) := by
  classical
  let w (m : M) := Real.sqrt (mass m)
  have squares (m : M) : (w m)^2=mass m := Real.sq_sqrt (pos m)
  have wprod (m : M) : w m*(f m/w m)=f m := by
    by_cases hz : mass m=0
    · have val := budget m
      rw [hz,zero_mul] at val
      have eq : (f m)^2=0 := le_antisymm val (sq_nonneg _)
      rw [sq_eq_zero_iff.mp eq,zero_div,mul_zero]
    · have nz : w m≠0 := fun h => hz (by rw [←squares m,h]; norm_num)
      field_simp
  have each (m : M) : (f m/w m)^2 ≤ N+ε*mass m := by
    rw [div_pow,squares m]
    by_cases hz : mass m=0
    · simp [hz,pn]
    · exact (div_le_iff₀ (lt_of_le_of_ne (pos m) (Ne.symm hz))).mpr
        (by simpa only [mul_comm] using budget m)
  have first := sum_mul_sq_le_sq_mul_sq (s:=univ) w (fun m => f m/w m)
  simp only [wprod,squares] at first
  apply first.trans
  refine mul_le_mul_of_nonneg_left ((sum_le_sum fun m _ => each m).trans_eq ?_)
    (sum_nonneg (fun m _ => pos m))
  rw [sum_add_distrib,←mul_sum]
  simp [nsmul_eq_mul]

lemma sumCells {A M : Type} [Fintype A] [Fintype M] [DecidableEq M] (msg : A → M)
    (v : A → ℝ) :
    (∑ m : M, ∑ a ∈ univ.filter (fun a => msg a=m), v a) = ∑ a, v a := by
  classical
  simp only [sum_filter]
  rw [sum_comm]
  exact sum_congr rfl (fun a _ => by simp)

end TreeSource3090

namespace TreeSource3090

open Finset

variable {A X M : Type} [Fintype A] [Fintype X] [Fintype M]
variable [DecidableEq M] [Nonempty A] [Nonempty X]

theorem messageBias (s : A → X → ℝ) (msg : A → M) (predict : M → X → ℝ)
    (unit : ∀ m x, (predict m x)^2=1)
    (close : A → A → Prop) [∀ a, DecidablePred (close a)]
    (N : ℕ) (ε : ℝ) (ep : 0 ≤ ε)
    (near : ∀ a, (univ.filter (close a)).card ≤ N)
    (gnear : ∀ a b, gram s a b ≤ Fintype.card X)
    (gfar : ∀ a b, ¬ close a b → gram s a b ≤ (Fintype.card X : ℝ)*ε) :
    let mean := (∑ a, ∑ x, s a x * predict (msg a) x) /
      ((Fintype.card A:ℝ)*(Fintype.card X:ℝ))
    (mean^2-ε)*(Fintype.card A:ℝ) ≤ (Fintype.card M:ℝ)*N := by
  classical
  intro mean
  let P : ℝ := Fintype.card A
  let Q : ℝ := Fintype.card X
  let cell (m : M) := univ.filter (fun a => msg a=m)
  let mass (m : M) : ℝ := (cell m).card
  let sums (m : M) (x : X) := ∑ a ∈ cell m, s a x
  let value (m : M) := (∑ x, predict m x * sums m x)/Q
  have pp : 0 < P := by dsimp [P]; exact_mod_cast Fintype.card_pos (α:=A)
  have qp : 0 < Q := by dsimp [Q]; exact_mod_cast Fintype.card_pos (α:=X)
  have masspos (m : M) : 0 ≤ mass m := Nat.cast_nonneg _
  have massTotal : ∑ m, mass m = P := by
    simpa [mass,cell,P] using sumCells msg (fun _ => (1:ℝ))
  have localBound (m : M) : (value m)^2 ≤ mass m*(N+ε*mass m) := by
    have cs := sum_mul_sq_le_sq_mul_sq (s:=univ) (predict m) (sums m)
    simp only [unit,sum_const,card_univ,nsmul_eq_mul,mul_one] at cs
    have moment := cellMoment s close (cell m) N ε ep near gnear gfar
    have bound := cs.trans (mul_le_mul_of_nonneg_left moment qp.le)
    change (∑ x, predict m x * sums m x)^2 ≤ Q*(Q*(mass m*N+(mass m)^2*ε)) at bound
    change ((∑ x, predict m x * sums m x)/Q)^2 ≤ _
    rw [div_pow]
    exact (div_le_iff₀ (sq_pos_of_pos qp)).mpr (bound.trans_eq (by ring))
  have localGrouped (x : X) :
      (∑ m, predict m x * sums m x) = ∑ a, s a x * predict (msg a) x := by
    rw [← sumCells msg (fun a => s a x * predict (msg a) x)]
    apply sum_congr rfl
    intro m _
    change predict m x * (∑ a ∈ cell m, s a x) = _
    rw [mul_sum]
    apply sum_congr rfl
    intro a ha
    rw [(mem_filter.mp ha).2,mul_comm]
  have allGrouped : (∑ m, value m) = mean*P := by
    calc
      _ = (∑ m, ∑ x, predict m x*sums m x)/Q := by simp only [value,sum_div]
      _ = (∑ x, ∑ m, predict m x*sums m x)/Q := by rw [sum_comm]
      _ = (∑ x, ∑ a, s a x*predict (msg a) x)/Q := by simp only [localGrouped]
      _ = (∑ a, ∑ x, s a x*predict (msg a) x)/Q := by rw [sum_comm]
      _ = _ := by
        change _ = ((∑ a, ∑ x, s a x*predict (msg a) x)/(P*Q))*P
        field_simp
  have total := weightedSquares value mass N ε (Nat.cast_nonneg _) ep masspos localBound
  rw [allGrouped,massTotal] at total
  have simplified : mean^2*P ≤ (Fintype.card M:ℝ)*N+ε*P := by
    apply le_of_mul_le_mul_right _ pp
    convert total using 1 <;> ring
  change (mean^2-ε)*P ≤ _
  linarith only [simplified]

end TreeSource3090

namespace TreeSource3090

open Equiv Finset

theorem permutationBias {I K A M : Type} [Fintype I] [Fintype K] [Fintype A] [Fintype M]
    [DecidableEq I] [DecidableEq K] [DecidableEq M] [Nonempty A]
    (place : A ↪ (I → Perm K)) (msg : A → M) (predict : M → (I → PairQuery K) → ℝ)
    (unit : ∀ u v, (predict u v)^2=1) (d : ℕ) (dp : 1≤d) :
    let mean := (∑ a, ∑ b, allSign (place a) b * predict (msg a) b) /
      ((Fintype.card A:ℝ)*(Fintype.card (I → PairQuery K):ℝ))
    (mean^2-1/(2:ℝ)^d)*(Fintype.card A:ℝ) ≤
      (Fintype.card M:ℝ)*((1+Fintype.card I*(Fintype.card K)^2)^(d-1):ℕ) := by
  let z (a b : A) := separation (place a) (place b) < d
  let s (a : A) := allSign (place a)
  let L := (1+Fintype.card I*(Fintype.card K)^2)^(d-1)
  have hclose (a : A) : (univ.filter (z a)).card ≤ L :=
    nearCountWithin place place.injective a d dp
  have possible (a b : A) : gram s a b ≤ Fintype.card (I → PairQuery K) := by
    simpa only [gram,s,pow_zero,div_one,mul_one] using
      tensor_small (place a) (place b) 0 (Nat.zero_le _)
  have impossible (a b : A) (no : ¬ z a b) :
      gram s a b ≤ (Fintype.card (I → PairQuery K):ℝ)*(1/(2:ℝ)^d) :=
    tensor_small (place a) (place b) d (Nat.le_of_not_gt no)
  exact messageBias s msg predict unit z L _ (by positivity) hclose possible impossible

theorem meanPreservesSquare {T : Type} [Fintype T] [Nonempty T]
    (score : T → ℝ) (P ε L : ℝ) (pp : 0<P) (bound : ∀ t, ((score t)^2-ε)*P ≤ L) :
    let mean := (∑ t, score t)/(Fintype.card T:ℝ)
    (mean^2-ε)*P ≤ L := by
  intro mean
  let R : ℝ := Fintype.card T
  have rp : 0<R := by dsimp [R]; exact_mod_cast Fintype.card_pos (α:=T)
  have each (t : T) : (score t)^2 ≤ (L+ε*P)/P :=
    (le_div_iff₀ pp).mpr (by nlinarith only [bound t])
  have many : (∑ t,(score t)^2) ≤ R*((L+ε*P)/P) := by
    calc
      _ ≤ ∑ _t : T, (L+ε*P)/P := sum_le_sum fun t _ => each t
      _ = _ := by simp [R,nsmul_eq_mul]
  have cauchy := sq_sum_le_card_mul_sum_sq (s:=univ) (f:=score)
  simp only [card_univ] at cauchy
  have uniform : (∑ t,score t)^2 ≤ R^2*((L+ε*P)/P) :=
    (cauchy.trans (mul_le_mul_of_nonneg_left many rp.le)).trans_eq (by ring)
  have averaged : mean^2 ≤ (L+ε*P)/P := by
    change ((∑ t,score t)/R)^2 ≤ _
    rw [div_pow]
    exact (div_le_iff₀ (sq_pos_of_pos rp)).mpr (uniform.trans_eq (by ring))
  have f := (le_div_iff₀ pp).mp averaged
  nlinarith only [f]

end TreeSource3090

namespace TreeSource3090

abbrev LocalLeft := Fin 36
abbrev LocalRight := Fin 36
abbrev LocalVertex := LocalLeft ⊕ LocalRight
abbrev LocalEdge := LocalLeft × LocalRight
abbrev SwitchSite := (LocalLeft × LocalLeft) × (LocalRight × LocalRight)


def columnLeft : List LocalLeft := [11, 12, 14, 16, 29, 30, 32, 34]

def columnRight : List LocalRight := [10, 11, 12, 15, 28, 29, 30, 33]

def isColumn : LocalVertex → Bool
  | .inl a => columnLeft.contains a
  | .inr a => columnRight.contains a

def localEntry : Fin 2 → LocalVertex :=
  ![.inl 1, .inl 0]

def localExit : Fin 2 → LocalVertex :=
  ![.inr 18, .inr 19]


def staticLocalEdges : List LocalEdge := [(5,2), (6,3), (7,4), (2,2), (7,7), (0,8), (9,8), (9,9), (8,9), (1,7), (10,6), (10,0), (4,1), (8,13), (13,13), (11,12), (2,14), (14,10), (3,16), (15,16), (12,15), (17,5), (17,17), (16,11), (11,10), (12,11), (23,20), (24,21), (25,22), (20,20), (25,25), (18,26), (27,26), (27,27), (26,27), (19,25), (28,24), (28,18), (22,19), (26,31), (31,31), (29,30), (20,32), (32,28), (21,34), (33,34), (30,33), (35,23), (35,35), (34,29), (18,1), (19,0)]

def senderLocalEdges : List LocalEdge := [(13,12), (14,14), (15,15), (16,17), (31,30), (32,32), (33,33), (34,35)]

def rowSwitchSites : List SwitchSite := [((3,4),(3,4)), ((5,6),(5,6)), ((21,22),(21,22)), ((23,24),(23,24))]

def columnSwitchSites : List SwitchSite := [((29,30),(28,29))]


def switchPair (s : SwitchSite) (x : Bool) : List LocalEdge :=
  if x then [(s.1.1,s.2.2),(s.1.2,s.2.1)] else [(s.1.1,s.2.1),(s.1.2,s.2.2)]

def localRecipe (x y : Bool) : Finset LocalEdge :=
  (staticLocalEdges ++ senderLocalEdges ++ rowSwitchSites.flatMap (fun s => switchPair s x) ++
    columnSwitchSites.flatMap (fun s => switchPair s y)).toFinset

def trace : Bool → Bool → Fin 2 → List LocalVertex

  | false, false, i => if i = 0 then

      [.inl 1, .inr 7, .inl 7, .inr 4, .inl 4, .inr 1, .inl 18, .inr 26, .inl 27, .inr 27, .inl 26, .inr 31, .inl 31, .inr 30, .inl 29, .inr 28, .inl 32, .inr 32, .inl 20, .inr 20, .inl 23, .inr 23, .inl 35, .inr 35, .inl 34, .inr 29, .inl 30, .inr 33, .inl 33, .inr 34, .inl 21, .inr 21, .inl 24, .inr 24, .inl 28, .inr 18]

    else [.inl 0, .inr 8, .inl 9, .inr 9, .inl 8, .inr 13, .inl 13, .inr 12, .inl 11, .inr 10, .inl 14, .inr 14, .inl 2, .inr 2, .inl 5, .inr 5, .inl 17, .inr 17, .inl 16, .inr 11, .inl 12, .inr 15, .inl 15, .inr 16, .inl 3, .inr 3, .inl 6, .inr 6, .inl 10, .inr 0, .inl 19, .inr 25, .inl 25, .inr 22, .inl 22, .inr 19]

  | false, true, i => if i = 0 then

      [.inl 1, .inr 7, .inl 7, .inr 4, .inl 4, .inr 1, .inl 18, .inr 26, .inl 27, .inr 27, .inl 26, .inr 31, .inl 31, .inr 30, .inl 29, .inr 29, .inl 34, .inr 35, .inl 35, .inr 23, .inl 23, .inr 20, .inl 20, .inr 32, .inl 32, .inr 28, .inl 30, .inr 33, .inl 33, .inr 34, .inl 21, .inr 21, .inl 24, .inr 24, .inl 28, .inr 18]

    else [.inl 0, .inr 8, .inl 9, .inr 9, .inl 8, .inr 13, .inl 13, .inr 12, .inl 11, .inr 10, .inl 14, .inr 14, .inl 2, .inr 2, .inl 5, .inr 5, .inl 17, .inr 17, .inl 16, .inr 11, .inl 12, .inr 15, .inl 15, .inr 16, .inl 3, .inr 3, .inl 6, .inr 6, .inl 10, .inr 0, .inl 19, .inr 25, .inl 25, .inr 22, .inl 22, .inr 19]

  | true, false, i => if i = 0 then

      [.inl 1, .inr 7, .inl 7, .inr 4, .inl 3, .inr 16, .inl 15, .inr 15, .inl 12, .inr 11, .inl 16, .inr 17, .inl 17, .inr 5, .inl 6, .inr 3, .inl 4, .inr 1, .inl 18, .inr 26, .inl 27, .inr 27, .inl 26, .inr 31, .inl 31, .inr 30, .inl 29, .inr 28, .inl 32, .inr 32, .inl 20, .inr 20, .inl 23, .inr 24, .inl 28, .inr 18]

    else [.inl 0, .inr 8, .inl 9, .inr 9, .inl 8, .inr 13, .inl 13, .inr 12, .inl 11, .inr 10, .inl 14, .inr 14, .inl 2, .inr 2, .inl 5, .inr 6, .inl 10, .inr 0, .inl 19, .inr 25, .inl 25, .inr 22, .inl 21, .inr 34, .inl 33, .inr 33, .inl 30, .inr 29, .inl 34, .inr 35, .inl 35, .inr 23, .inl 24, .inr 21, .inl 22, .inr 19]

  | true, true, i => if i = 0 then

      [.inl 1, .inr 7, .inl 7, .inr 4, .inl 3, .inr 16, .inl 15, .inr 15, .inl 12, .inr 11, .inl 16, .inr 17, .inl 17, .inr 5, .inl 6, .inr 3, .inl 4, .inr 1, .inl 18, .inr 26, .inl 27, .inr 27, .inl 26, .inr 31, .inl 31, .inr 30, .inl 29, .inr 29, .inl 34, .inr 35, .inl 35, .inr 23, .inl 24, .inr 21, .inl 22, .inr 19]

    else [.inl 0, .inr 8, .inl 9, .inr 9, .inl 8, .inr 13, .inl 13, .inr 12, .inl 11, .inr 10, .inl 14, .inr 14, .inl 2, .inr 2, .inl 5, .inr 6, .inl 10, .inr 0, .inl 19, .inr 25, .inl 25, .inr 22, .inl 21, .inr 34, .inl 33, .inr 33, .inl 30, .inr 28, .inl 32, .inr 32, .inl 20, .inr 20, .inl 23, .inr 24, .inl 28, .inr 18]


def toLocalEdge : LocalVertex × LocalVertex → Option LocalEdge
  | (.inl a,.inr b) => some (a,b)
  | (.inr b,.inl a) => some (a,b)
  | _ => none

def localSteps (p : List LocalVertex) : List LocalEdge :=
  (p.zip p.tail).filterMap toLocalEdge

def exitIndex (x y : Bool) (i : Fin 2) : Fin 2 :=
  if x && y then i.rev else i

theorem localRoutes (x y : Bool) :
    ((trace x y 0 ++ trace x y 1).Nodup ∧
      (trace x y 0 ++ trace x y 1).toFinset = Finset.univ) ∧
    ((localSteps (trace x y 0) ++ localSteps (trace x y 1)).Nodup ∧
      (localSteps (trace x y 0) ++ localSteps (trace x y 1)).toFinset = localRecipe x y) ∧
    ∀ i : Fin 2, (trace x y i).length = 36 ∧ (localSteps (trace x y i)).length = 35 ∧
      (trace x y i).head? = some (localEntry i) ∧
      (trace x y i).getLast? = some (localExit (exitIndex x y i)) := by
  cases x <;> cases y <;> decide +kernel

def rectVertices (s : SwitchSite) : List LocalVertex :=
  [.inl s.1.1,.inl s.1.2,.inr s.2.1,.inr s.2.2]

def senderVertices (e : LocalEdge) : List LocalVertex := [.inl e.1,.inr e.2]

theorem localRoles :
    senderLocalEdges.length = 8 ∧ rowSwitchSites.length = 4 ∧ columnSwitchSites.length = 1 ∧
    (∀ e ∈ staticLocalEdges, isColumn (.inl e.1) = isColumn (.inr e.2)) ∧
    (∀ e ∈ senderLocalEdges, isColumn (.inl e.1) ≠ isColumn (.inr e.2)) ∧
    (∀ s ∈ rowSwitchSites, ∀ v ∈ rectVertices s, isColumn v = false) ∧
    (∀ s ∈ columnSwitchSites, ∀ v ∈ rectVertices s, isColumn v = true) ∧
    (senderLocalEdges.flatMap senderVertices ++
      (rowSwitchSites ++ columnSwitchSites).flatMap rectVertices).Nodup ∧
    ∀ i : Fin 2, isColumn (localEntry i) = false ∧ isColumn (localExit i) = false := by
  refine ⟨by decide,by decide,by decide,?_,?_,?_,?_,by decide +kernel,by decide +kernel⟩
  · have test : staticLocalEdges.all (fun e =>
          decide (isColumn (.inl e.1) = isColumn (.inr e.2))) = true := by decide +kernel
    exact fun e h => of_decide_eq_true (List.all_eq_true.mp test e h)
  · have test : senderLocalEdges.all (fun e =>
          decide (isColumn (.inl e.1) ≠ isColumn (.inr e.2))) = true := by decide +kernel
    exact fun e h => of_decide_eq_true (List.all_eq_true.mp test e h)
  · have test : rowSwitchSites.all
        (fun s => (rectVertices s).all (fun v => decide (isColumn v = false))) = true := by decide +kernel
    exact fun s h v hv => of_decide_eq_true
      (List.all_eq_true.mp (List.all_eq_true.mp test s h) v hv)
  · have test : columnSwitchSites.all (fun s => (rectVertices s).all isColumn) = true := by decide +kernel
    exact fun s h v hv => List.all_eq_true.mp (List.all_eq_true.mp test s h) v hv

end TreeSource3090

namespace TreeSource3090.Placement

open Finset

abbrev Edges (n : ℕ) := Finset (Fin n × Fin n)

def near {n : ℕ} (B : Edges n) (r : Fin n) : Finset (Fin n) :=
  univ.filter fun l => (l,r) ∈ B

lemma mem_near {n} {B : Edges n} {l r : Fin n} : l ∈ near B r ↔ (l,r) ∈ B := by
  simp [near]

lemma near_sum {n} (B : Edges n) : ∑ r : Fin n, (near B r).card = B.card := by
  classical
  let f (r : Fin n) (l : Fin n) : Fin n × Fin n := (l,r)
  have h (r : Fin n) : Function.Injective (f r) := fun _ _ e => congrArg Prod.fst e
  have eq : (univ : Finset (Fin n)).biUnion (fun r => (near B r).image (f r)) = B := by
    ext ⟨l,r⟩
    simp [f, mem_near]
  conv_rhs => rw [← eq]
  rw [card_biUnion]
  · exact (sum_congr rfl fun r _ => card_image_of_injective _ (h r)).symm
  · intro a _ b _ different
    rw [Function.onFun,disjoint_left]
    rintro e ha hb
    obtain ⟨x,_,rfl⟩ := mem_image.mp ha
    obtain ⟨y,_,same⟩ := mem_image.mp hb
    exact different (congrArg Prod.snd same).symm

def avoid {n} (G : Edges n) (L R : Finset (Fin n)) : Edges n :=
  G.filter (fun e => e.1 ∉ L ∧ e.2 ∉ R)

lemma mem_avoid {n} {G : Edges n} {L R : Finset (Fin n)} {l r : Fin n} :
    (l,r) ∈ avoid G L R ↔ (l,r) ∈ G ∧ l ∉ L ∧ r ∉ R := by simp [avoid]

lemma avoid_card {n} (G : Edges n) (L R : Finset (Fin n)) :
    G.card ≤ (avoid G L R).card + (L.card + R.card) * n := by
  classical
  let gone : Edges n := G \ avoid G L R
  have incl : gone ⊆ L ×ˢ univ ∪ univ ×ˢ R := by
    intro e h
    rcases e with ⟨l,r⟩
    obtain ⟨inG,notIn⟩ := mem_sdiff.mp h
    by_cases hl : l ∈ L
    · exact mem_union_left _ (mem_product.mpr ⟨hl,mem_univ _⟩)
    · have hr : r ∈ R := by
        by_contra no
        exact notIn (mem_avoid.mpr ⟨inG,hl,no⟩)
      exact mem_union_right _ (mem_product.mpr ⟨mem_univ _,hr⟩)
  have goneCard := (card_le_card incl).trans (card_union_le _ _)
  rw [card_product,card_product,card_univ,Fintype.card_fin,mul_comm n R.card,← add_mul] at goneCard
  have sep : (avoid G L R).card + gone.card = G.card := by
    have sub : avoid G L R ⊆ G := filter_subset _ _
    unfold gone
    rw [card_sdiff_of_subset sub]
    exact Nat.add_sub_of_le (card_le_card sub)
  omega

lemma dense_avoid {n q : ℕ} (G : Edges n) (dense : n*n ≤ (2*q)*G.card)
    (L R : Finset (Fin n)) (budget : (4*q)*(L.card+R.card) ≤ n) :
    n*n ≤ (4*q)*(avoid G L R).card := by
  have lost := Nat.mul_le_mul_right n budget
  have whole := Nat.mul_le_mul_left (4*q) (avoid_card G L R)
  rw [Nat.mul_add,← Nat.mul_assoc (4*q) (L.card+R.card) n] at whole
  have lower : 2*(n*n) ≤ (4*q)*G.card :=
    (Nat.mul_le_mul_left 2 dense).trans_eq (by ring)
  omega

theorem dense_rectangle {n q : ℕ} (pos : 0<n) (large : 32*q^2<n)
    (G : Edges n) (dense : n*n ≤ (4*q)*G.card) :
    ∃ a b x y : Fin n, a≠b ∧ x≠y ∧
      (a,x) ∈ G ∧ (a,y) ∈ G ∧ (b,x) ∈ G ∧ (b,y) ∈ G := by
  classical
  by_contra absent
  let Triple := Σ c : Fin n, ↥(near G c) × ↥(near G c)
  let target (x : Triple) : ↥G ⊕ (Fin n × Fin n) :=
    if x.2.1.val=x.2.2.val then
      Sum.inl ⟨(x.2.1.val,x.1),mem_near.mp x.2.1.property⟩
    else Sum.inr (x.2.1.val,x.2.2.val)
  have inj : Function.Injective target := by
    rintro ⟨r,a,b⟩ ⟨s,c,d⟩ same
    by_cases ab : a.val=b.val <;> by_cases cd : c.val=d.val
    · simp only [target,ite_eq_left ab,ite_eq_left cd,Sum.inl.injEq,Subtype.mk.injEq] at same
      obtain ⟨val,rs⟩ := Prod.mk.inj same
      subst s
      have ac : a=c := Subtype.ext val
      have bd : b=d := Subtype.ext (ab.symm.trans (val.trans cd))
      subst c
      subst d
      rfl
    · have bad : False := by simpa only [target,ite_eq_left ab,ite_eq_right cd,Sum.inl_ne_inr] using same
      exact bad.elim
    · have bad : False := by simpa only [target,ite_eq_right ab,ite_eq_left cd,Sum.inr_ne_inl] using same
      exact bad.elim
    · simp only [target,ite_eq_right ab,ite_eq_right cd,Sum.inr.injEq] at same
      obtain ⟨ac,bd⟩ := Prod.mk.inj same
      have rs : r=s := by
        by_contra different
        exact absent ⟨a.val,b.val,r,s,ab,different,mem_near.mp a.property,
          ac.symm ▸ mem_near.mp c.property,mem_near.mp b.property,bd.symm ▸ mem_near.mp d.property⟩
      subst s
      have h₁ : a=c := Subtype.ext ac
      have h₂ : b=d := Subtype.ext bd
      subst c
      subst d
      rfl
  have pairs := Fintype.card_le_of_injective target inj
  have total : ∑ r : Fin n, (near G r).card^2 ≤ G.card+n*n := by
    simpa [Triple,Fintype.card_sigma,Fintype.card_prod,pow_two] using pairs
  have cauchy := sq_sum_le_card_mul_sum_sq (s:=univ) (f:=fun r : Fin n => (near G r).card)
  have upper : G.card^2 ≤ n*(G.card+n*n) := by
    rw [near_sum,card_univ,Fintype.card_fin] at cauchy
    exact cauchy.trans (Nat.mul_le_mul_left n total)
  have gc : G.card ≤ n*n := by
    simpa [Fintype.card_prod] using card_le_univ G
  have impossible : n^4 ≤ (32*q^2)*n^3 := calc
    _ = (n*n)^2 := by ring
    _ ≤ ((4*q)*G.card)^2 := Nat.pow_le_pow_left dense _
    _ = (4*q)^2*G.card^2 := by ring
    _ ≤ (4*q)^2*(n*(G.card+n*n)) := Nat.mul_le_mul_left _ upper
    _ ≤ (4*q)^2*(n*(n*n+n*n)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right gc _))
    _ = _ := by ring
  rw [pow_succ] at impossible
  have contradiction : n ≤ 32*q^2 :=
    Nat.le_of_mul_le_mul_right (by simpa [Nat.mul_comm] using impossible) (pow_pos pos _)
  omega

end TreeSource3090.Placement

namespace TreeSource3090.Placement

open Finset

lemma snoc_ports {α : Type*} {r : ℕ} {f : Fin r → Bool → α} {g : Bool → α}
    (old : Function.Injective (fun x : Fin r × Bool => f x.1 x.2))
    (two : Function.Injective g) (fresh : ∀ i b c, f i b ≠ g c) :
    Function.Injective (fun x : Fin (r+1) × Bool => ((Fin.snoc f g) : Fin (r+1) → Bool → α) x.1 x.2) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ same
  cases i using Fin.lastCases with
  | last =>
    cases j using Fin.lastCases with
    | last => exact Prod.ext rfl (two (by simpa using same))
    | cast j => exact (fresh j c b (by simpa using same.symm)).elim
  | cast i =>
    cases j using Fin.lastCases with
    | last => exact (fresh i b c (by simpa using same)).elim
    | cast j =>
      have h : (i,b)=(j,c) := old (by simpa using same)
      have hc : b=c := congrArg (fun z : Fin r × Bool => z.2) h
      exact Prod.ext (congrArg Fin.castSucc (congrArg Prod.fst h)) hc

lemma reserve_switches {n q r : ℕ} (positive : 0 < n) (large : 32*q^2 < n)
    (B : Fin r → Edges n) (dense : ∀ i, n*n ≤ (2*q)*(B i).card)
    (L R : Finset (Fin n)) (room : (4*q)*(L.card+R.card+4*r) ≤ n) :
    ∃ (l rports : Fin r → Bool → Fin n), Function.Injective (fun x : Fin r × Bool => l x.1 x.2) ∧
      Function.Injective (fun x : Fin r × Bool => rports x.1 x.2) ∧
      (∀ i b, l i b ∉ L ∧ rports i b ∉ R) ∧ (∀ i b c, (l i b,rports i c) ∈ B i) := by
  classical
  induction r with
  | zero => exact ⟨Fin.elim0,Fin.elim0,fun x => x.1.elim0,fun x => x.1.elim0,fun i => i.elim0,fun i => i.elim0⟩
  | succ r ih =>
    have smaller : (4*q)*(L.card+R.card+4*r) ≤ n :=
      (Nat.mul_le_mul_left _ (by omega)).trans room
    obtain ⟨l,rp,il,ir,safe,edges⟩ :=
      ih (fun i => B i.castSucc) (fun i => dense i.castSucc) smaller
    let last := B (Fin.last r)
    let FL := L ∪ univ.image (fun x : Fin r × Bool => l x.1 x.2)
    let FR := R ∪ univ.image (fun x : Fin r × Bool => rp x.1 x.2)
    have leftCard : FL.card ≤ L.card + 2*r := by
      apply (card_union_le _ _).trans
      apply Nat.add_le_add_left
      refine card_image_le.trans ?_
      simp [mul_comm]
    have rightCard : FR.card ≤ R.card + 2*r := by
      apply (card_union_le _ _).trans
      apply Nat.add_le_add_left
      refine card_image_le.trans ?_
      simp [mul_comm]
    have increased : (4*q)*(FL.card+FR.card) ≤ n :=
      (Nat.mul_le_mul_left _ (by omega)).trans smaller
    have ample := dense_avoid last (dense (Fin.last r)) FL FR increased
    obtain ⟨a,b,x,y,dab,dxy,ax,ay,bx,byy⟩ := dense_rectangle positive large (avoid last FL FR) ample
    let ml (c : Bool) := bif c then b else a
    let mr (c : Bool) := bif c then y else x
    have hrect (j c : Bool) : (ml j,mr c) ∈ avoid last FL FR := by
      cases j <;> cases c <;> simp_all [ml,mr]
    have lnew (c : Bool) : ml c ∉ FL := (mem_avoid.mp (hrect c false)).2.1
    have rnew (c : Bool) : mr c ∉ FR := (mem_avoid.mp (hrect false c)).2.2
    have iln : Function.Injective ml := by intro p q h; cases p <;> cases q <;> simp_all [ml]
    have irn : Function.Injective mr := by intro p q h; cases p <;> cases q <;> simp_all [mr]
    refine ⟨Fin.snoc l ml,Fin.snoc rp mr,snoc_ports il iln ?_,snoc_ports ir irn ?_,?_,?_⟩
    · intro i j c same
      exact lnew c (mem_union_right _ (mem_image.mpr ⟨(i,j),mem_univ _,same⟩))
    · intro i j c same
      exact rnew c (mem_union_right _ (mem_image.mpr ⟨(i,j),mem_univ _,same⟩))
    · intro i c
      cases i using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last]
        exact ⟨fun h => lnew c (mem_union_left _ h),fun h => rnew c (mem_union_left _ h)⟩
      | cast i => simpa using safe i c
    · intro i b c
      cases i using Fin.lastCases with
      | last => simpa using (mem_avoid.mp (hrect b c)).1
      | cast i => simpa using edges i b c

end TreeSource3090.Placement

namespace TreeSource3090.Placement

open Finset

lemma snoc_inj {α : Type*} {r : ℕ} {f : Fin r → α} {x : α}
    (inj : Function.Injective f) (fresh : ∀ a, f a ≠ x) : Function.Injective (Fin.snoc f x) := by
  intro a b equal
  cases a using Fin.lastCases with
  | last =>
    cases b using Fin.lastCases with
    | last => rfl
    | cast b => simp only [Fin.snoc_last,Fin.snoc_castSucc] at equal
                exact (fresh b equal.symm).elim
  | cast a =>
    cases b using Fin.lastCases with
    | last => simp only [Fin.snoc_last,Fin.snoc_castSucc] at equal
              exact (fresh a equal).elim
    | cast b => simp only [Fin.snoc_castSucc] at equal
                exact congrArg Fin.castSucc (inj equal)

abbrev Pairing (n r : ℕ) := Fin r → Fin n × Fin n

def legal {n r} (A : Edges n) (L R : Finset (Fin n)) (u : Pairing n r) : Prop :=
  Function.Injective (fun a => (u a).1) ∧ Function.Injective (fun a => (u a).2) ∧
  ∀ a, u a ∈ avoid A L R

noncomputable def pairings {n} (A : Edges n) (L R : Finset (Fin n)) (r : ℕ) : Finset (Pairing n r) := by
  classical
  exact univ.filter (legal A L R)

lemma mem_pairings {n r} {A : Edges n} {L R : Finset (Fin n)} {u : Pairing n r} :
    u ∈ pairings A L R r ↔ legal A L R u := by
  classical
  simp [pairings]

def usedL {n r} (L : Finset (Fin n)) (u : Pairing n r) : Finset (Fin n) :=
  L ∪ univ.image (fun i => (u i).1)

def usedR {n r} (R : Finset (Fin n)) (u : Pairing n r) : Finset (Fin n) :=
  R ∪ univ.image (fun i => (u i).2)

lemma usedL_card {n r} (L : Finset (Fin n)) (u : Pairing n r) : (usedL L u).card ≤ L.card+r := by
  exact (card_union_le _ _).trans (Nat.add_le_add_left (card_image_le.trans (by simp)) _)

lemma usedR_card {n r} (R : Finset (Fin n)) (u : Pairing n r) : (usedR R u).card ≤ R.card+r := by
  exact (card_union_le _ _).trans (Nat.add_le_add_left (card_image_le.trans (by simp)) _)

lemma extension_legal {n r} {A : Edges n} {L R : Finset (Fin n)}
    {u : Pairing n r} {e : Fin n × Fin n} (lu : legal A L R u)
    (le : e ∈ avoid A (usedL L u) (usedR R u)) : legal A L R (Fin.snoc u e) := by
  rcases e with ⟨l,s⟩
  obtain ⟨le,lf,rf⟩ := mem_avoid.mp le
  have hleft : (fun i => (((Fin.snoc u (l,s)) : Pairing n (r+1)) i).1) = Fin.snoc (fun i => (u i).1) l := by
    funext i; cases i using Fin.lastCases <;> simp
  have hright : (fun i => (((Fin.snoc u (l,s)) : Pairing n (r+1)) i).2) = Fin.snoc (fun i => (u i).2) s := by
    funext i; cases i using Fin.lastCases <;> simp
  refine ⟨hleft.symm ▸ snoc_inj lu.1 ?_,hright.symm ▸ snoc_inj lu.2.1 ?_,?_⟩
  · intro i hi
    exact lf (mem_union_right _ (mem_image.mpr ⟨i,mem_univ _,hi⟩))
  · intro i hi
    exact rf (mem_union_right _ (mem_image.mpr ⟨i,mem_univ _,hi⟩))
  · intro i
    cases i using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last]
      exact mem_avoid.mpr ⟨le,fun h => lf (mem_union_left _ h),fun h => rf (mem_union_left _ h)⟩
    | cast i => simpa using lu.2.2 i

lemma pairing_step {n q r} (A : Edges n) (hA : n*n ≤ (2*q)*A.card)
    (L R : Finset (Fin n)) (room : (4*q)*(L.card+R.card+2*r) ≤ n) :
    (pairings A L R r).card*(n*n) ≤ (4*q)*(pairings A L R (r+1)).card := by
  classical
  let choose (u : Pairing n r) := avoid A (usedL L u) (usedR R u)
  let extensions := (pairings A L R r).sigma choose
  let append : (Σ _u : Pairing n r, Fin n × Fin n) → Pairing n (r+1) := fun a => Fin.snoc a.1 a.2
  have injective : Function.Injective append := by
    rintro ⟨u,e⟩ ⟨v,f⟩ eq
    have he : e=f := by simpa [append] using congrFun eq (Fin.last r)
    have hu : u=v := by
      funext i
      simpa [append] using congrFun eq (Fin.castSucc i)
    subst u; subst e; rfl
  have valid : extensions.image append ⊆ pairings A L R (r+1) := by
    intro v hv
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
    obtain ⟨inPrev,inNext⟩ := mem_sigma.mp ha
    exact mem_pairings.mpr (extension_legal (mem_pairings.mp inPrev) inNext)
  have bound := card_le_card valid
  rw [card_image_of_injective _ injective, show extensions.card = ∑ u ∈ pairings A L R r, (choose u).card from card_sigma _ _] at bound
  have enough (u : Pairing n r) : n*n ≤ (4*q)*(choose u).card := by
    apply dense_avoid A hA
    have hl := usedL_card L u
    have hr := usedR_card R u
    exact (Nat.mul_le_mul_left _ (by omega)).trans room
  calc
    _ = ∑ _ ∈ pairings A L R r, n*n := by simp
    _ ≤ ∑ u ∈ pairings A L R r, (4*q)*(choose u).card := sum_le_sum fun u _ => enough u
    _ ≤ _ := by rw [← mul_sum]; exact Nat.mul_le_mul_left _ bound

lemma many_pairings {n q} (A : Edges n) (hA : n*n ≤ (2*q)*A.card)
    (L R : Finset (Fin n)) (r : ℕ) (room : (4*q)*(L.card+R.card+2*r) ≤ n) :
    (n*n)^r ≤ (4*q)^r*(pairings A L R r).card := by
  classical
  induction r with
  | zero =>
    have existsEmpty : (pairings A L R 0).Nonempty := ⟨Fin.elim0,mem_pairings.mpr
      ⟨fun i => i.elim0,fun i => i.elim0,fun i => i.elim0⟩⟩
    simpa using card_pos.mpr existsEmpty
  | succ r ih =>
    have smaller : (4*q)*(L.card+R.card+2*r) ≤ n :=
      (Nat.mul_le_mul_left _ (by omega)).trans room
    rw [pow_succ,pow_succ]
    calc
      _ ≤ ((4*q)^r*(pairings A L R r).card)*(n*n) := Nat.mul_le_mul_right _ (ih smaller)
      _ = (4*q)^r*((pairings A L R r).card*(n*n)) := by ac_rfl
      _ ≤ (4*q)^r*((4*q)*(pairings A L R (r+1)).card) := Nat.mul_le_mul_left _ (pairing_step A hA L R smaller)
      _ = _ := by ac_rfl


def trackImage {tracks k : ℕ} (turn : Fin tracks → Bool) (π : Equiv.Perm (Fin k))
    (b : Fin tracks) (i : Fin k) : Fin k := if turn b then π.symm i else π i

def trackMove {tracks k : ℕ} (turn : Fin tracks → Bool) (π : Equiv.Perm (Fin k)) :
    Equiv.Perm (Fin tracks × Fin k) where
  toFun p := (p.1,trackImage turn π p.1 p.2)
  invFun p := (p.1,trackImage turn π.symm p.1 p.2)
  left_inv p := by rcases p with ⟨b,i⟩; cases h : turn b <;> simp [trackImage,h]
  right_inv p := by rcases p with ⟨b,i⟩; cases h : turn b <;> simp [trackImage,h]

def reindex {tracks k : ℕ} (turn : Fin tracks → Bool) (π : Equiv.Perm (Fin k)) :
    Equiv.Perm (Fin (tracks*k)) :=
  finProdFinEquiv.symm.trans ((trackMove turn π).trans finProdFinEquiv)

lemma reindex_at {tracks k : ℕ} (turn : Fin tracks → Bool) (π : Equiv.Perm (Fin k))
    (b : Fin tracks) (i : Fin k) :
    reindex turn π (finProdFinEquiv (b,i)) = finProdFinEquiv (b,trackImage turn π b i) := by
  simp [reindex,trackMove]

def shifted {n r} (p : Equiv.Perm (Fin r)) : Equiv.Perm (Pairing n r) where
  toFun u i := ((u i).1,(u (p i)).2)
  invFun u i := ((u i).1,(u (p.symm i)).2)
  left_inv u := by funext i; simp
  right_inv u := by funext i; simp

noncomputable def family {n k tracks} (turn : Fin tracks → Bool) (A : Edges n) (L R : Finset (Fin n)) (u : Pairing n (tracks*k)) :
    Finset (Equiv.Perm (Fin k)) := by
  classical
  exact univ.filter (fun p => legal A L R (shifted (reindex turn p) u))

lemma family_mem {n k tracks} {turn : Fin tracks → Bool} {A : Edges n} {L R : Finset (Fin n)} {u : Pairing n (tracks*k)}
    {π : Equiv.Perm (Fin k)} : π ∈ family turn A L R u ↔ legal A L R (shifted (reindex turn π) u) := by
  classical
  simp [family]

noncomputable def movedPairings {n r} (A : Edges n) (L R : Finset (Fin n)) (p : Equiv.Perm (Fin r)) :
    Finset (Pairing n r) := by
  classical
  exact univ.filter fun u => legal A L R (shifted p u)

lemma count_shifted {n r} (A : Edges n) (L R : Finset (Fin n)) (p : Equiv.Perm (Fin r)) :
    (movedPairings A L R p).card = (pairings A L R r).card := by
  classical
  unfold movedPairings
  refine card_bij (fun u _ => shifted p u) ?_ ?_ ?_
  · intro u h; exact mem_pairings.mpr (mem_filter.mp h).2
  · intro a _ b _ same; exact (shifted p).injective same
  · intro u h
    refine ⟨(shifted p).symm u, mem_filter.mpr ⟨mem_univ _,?_⟩, (shifted p).apply_symm_apply u⟩
    simpa using mem_pairings.mp h

lemma average_family {n q k tracks} (turn : Fin tracks → Bool) (pos : 0 < n) (A : Edges n) (hA : n*n ≤ (2*q)*A.card)
    (L R : Finset (Fin n)) (room : (4*q)*(L.card+R.card+2*(tracks*k)) ≤ n) :
    ∃ u : Pairing n (tracks*k), k.factorial ≤ (4*q)^(tracks*k)*(family turn A L R u).card := by
  classical
  have totals : (∑ u : Pairing n (tracks*k), (family turn A L R u).card) =
      (Fintype.card (Equiv.Perm (Fin k)))*(pairings A L R (tracks*k)).card := by
    calc
      _ = ∑ u : Pairing n (tracks*k), ∑ p : Equiv.Perm (Fin k),
           if legal A L R (shifted (reindex turn p) u) then 1 else 0 := by
        apply sum_congr rfl
        intro u _
        simp [family, sum_boole]
      _ = ∑ p : Equiv.Perm (Fin k), ∑ u : Pairing n (tracks*k),
           if legal A L R (shifted (reindex turn p) u) then 1 else 0 := Finset.sum_comm
      _ = ∑ _p : Equiv.Perm (Fin k), (pairings A L R (tracks*k)).card := by
        refine sum_congr rfl fun p _ => ?_
        rw [sum_boole]
        simpa [movedPairings] using count_shifted A L R (reindex turn p)
      _ = _ := by simp
  have fcard : Fintype.card (Equiv.Perm (Fin k)) = k.factorial := by simp [Fintype.card_perm]
  have lc : Fintype.card (Pairing n (tracks*k)) ≤ (4*q)^(tracks*k)*(pairings A L R (tracks*k)).card := by
    have hc := many_pairings A hA L R (tracks*k) room
    simpa [Fintype.card_fun,Fintype.card_prod] using hc
  by_contra! lack
  have some : (univ : Finset (Pairing n (tracks*k))).Nonempty := ⟨fun _ => (⟨0,pos⟩,⟨0,pos⟩),mem_univ _⟩
  have strict := sum_lt_sum_of_nonempty (s:=univ) some
    (fun (u : Pairing n (tracks*k)) _ => lack u)
  rw [← mul_sum,totals,fcard] at strict
  simp only [sum_const, card_univ, smul_eq_mul] at strict
  have hmul := Nat.mul_le_mul_right k.factorial lc
  have rearrange : ((4*q)^(tracks*k)*(pairings A L R (tracks*k)).card)*k.factorial =
      (4*q)^(tracks*k)*(k.factorial*(pairings A L R (tracks*k)).card) := by ac_rfl
  rw [rearrange] at hmul
  omega

lemma sender_labels {n q k tracks} (turn : Fin tracks → Bool) (pos : 0 < n) (A : Edges n) (hA : n*n ≤ (2*q)*A.card)
    (L R : Finset (Fin n)) (room : (4*q)*(L.card+R.card+2*(tracks*k)) ≤ n) :
    ∃ (l r : (Fin tracks × Fin k) ↪ Fin n) (F : Finset (Equiv.Perm (Fin k))),
      k.factorial ≤ (4*q)^(tracks*k)*F.card ∧ (∀ b i, l (b,i) ∉ L ∧ r (b,i) ∉ R) ∧
      ∀ π ∈ F, ∀ b i, (l (b,i),r (b,trackImage turn π b i)) ∈ A := by
  classical
  obtain ⟨u, bound⟩ := average_family turn pos A hA L R room
  let F := family turn A L R u
  have positive : 0 < F.card := by
    by_contra! zero
    have : F.card=0 := by omega
    change k.factorial ≤ (4*q)^(tracks*k)*F.card at bound
    rw [this,mul_zero] at bound
    have := Nat.factorial_pos k
    omega
  obtain ⟨p, hp⟩ := card_pos.mp positive
  have legalP := family_mem.mp hp
  have left (x : Fin (tracks*k)) : (u x).1 ∉ L := (mem_avoid.mp (legalP.2.2 x)).2.1
  have right (x : Fin (tracks*k)) : (u x).2 ∉ R := by
    have h := (mem_avoid.mp (legalP.2.2 ((reindex turn p).symm x))).2.2
    simpa [shifted] using h
  have leftI : Function.Injective (fun x => (u x).1) := legalP.1
  have rightI : Function.Injective (fun x => (u x).2) := by
    intro a b eq
    have pinj : Function.Injective (fun x => (shifted (reindex turn p) u x).2) := legalP.2.1
    have h := @pinj ((reindex turn p).symm a) ((reindex turn p).symm b) (by simpa [shifted] using eq)
    exact (reindex turn p).symm.injective h
  let l := finProdFinEquiv.toEmbedding.trans ⟨fun x => (u x).1,leftI⟩
  let r := finProdFinEquiv.toEmbedding.trans ⟨fun x => (u x).2,rightI⟩
  refine ⟨l,r,F,bound,fun b i => ⟨left _,right _⟩,?_⟩
  intro π hπ b i
  have h := (mem_avoid.mp ((family_mem.mp hπ).2.2 (finProdFinEquiv (b,i)))).1
  simpa [l,r,shifted,reindex_at] using h


end TreeSource3090.Placement

namespace TreeSource3090.Placement

open Finset

lemma snoc_slots {α β : Type*} {r : ℕ} {f : Fin r → β → α} {g : β → α}
    (old : Function.Injective (fun x : Fin r × β => f x.1 x.2))
    (two : Function.Injective g) (fresh : ∀ i b c, f i b ≠ g c) :
    Function.Injective (fun x : Fin (r+1) × β => ((Fin.snoc f g) : Fin (r+1) → β → α) x.1 x.2) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ same
  cases i using Fin.lastCases with
  | last =>
    cases j using Fin.lastCases with
    | last => exact Prod.ext rfl (two (by simpa using same))
    | cast j => exact (fresh j c b (by simpa using same.symm)).elim
  | cast i =>
    cases j using Fin.lastCases with
    | last => exact (fresh i b c (by simpa using same)).elim
    | cast j =>
      have h : (i,b)=(j,c) := old (by simpa using same)
      have hc : b=c := congrArg (fun z : Fin r × β => z.2) h
      exact Prod.ext (congrArg Fin.castSucc (congrArg Prod.fst h)) hc

theorem reserve_sender {n q g tracks k : ℕ} (pos : 0<n)
    (turn : Fin tracks → Bool) (B : Fin g → Edges n)
    (dense : ∀ i, n*n ≤ (2*q)*(B i).card) (L R : Finset (Fin n))
    (room : (4*q)*(L.card+R.card+2*(g*(tracks*k))) ≤ n) :
    ∃ (l r : Fin g → (Fin tracks × Fin k) → Fin n)
      (P : Fin g → Finset (Equiv.Perm (Fin k))),
      Function.Injective (fun x : Fin g × (Fin tracks × Fin k) => l x.1 x.2) ∧
      Function.Injective (fun x : Fin g × (Fin tracks × Fin k) => r x.1 x.2) ∧
      (∀ i a, l i a ∉ L ∧ r i a ∉ R) ∧
      (∀ i, k.factorial ≤ (4*q)^(tracks*k)*(P i).card) ∧
      ∀ i π, π ∈ P i → ∀ b j, (l i (b,j),r i (b,trackImage turn π b j)) ∈ B i := by
  classical
  induction g with
  | zero =>
    refine ⟨Fin.elim0,Fin.elim0,Fin.elim0,fun x => x.1.elim0,fun x => x.1.elim0,?_,?_,?_⟩
    all_goals exact fun i => i.elim0
  | succ g ih =>
    have smaller : (4*q)*(L.card+R.card+2*(g*(tracks*k))) ≤ n := by
      apply (Nat.mul_le_mul_left (4*q) ?_).trans room
      rw [Nat.add_mul g 1 (tracks*k),Nat.one_mul]
      omega
    obtain ⟨l,r,P,li,ri,safe,amount,cells⟩ :=
      ih (fun i => B i.castSucc) (fun i => dense i.castSucc) smaller
    let lUsed := L ∪ univ.image (fun x : Fin g × (Fin tracks × Fin k) => l x.1 x.2)
    let rUsed := R ∪ univ.image (fun x : Fin g × (Fin tracks × Fin k) => r x.1 x.2)
    have lc : lUsed.card ≤ L.card+g*(tracks*k) :=
      (card_union_le _ _).trans (Nat.add_le_add_left (card_image_le.trans (by simp [Fintype.card_prod])) _)
    have rc : rUsed.card ≤ R.card+g*(tracks*k) :=
      (card_union_le _ _).trans (Nat.add_le_add_left (card_image_le.trans (by simp [Fintype.card_prod])) _)
    have roomLast : (4*q)*(lUsed.card+rUsed.card+2*(tracks*k)) ≤ n := by
      apply (Nat.mul_le_mul_left (4*q) ?_).trans room
      rw [Nat.add_mul g 1 (tracks*k),Nat.one_mul]
      omega
    obtain ⟨ll,rr,Pn,count,newSafe,newCells⟩ :=
      sender_labels turn pos (B (Fin.last g)) (dense (Fin.last g)) lUsed rUsed roomLast
    have lf (i : Fin g) (a b : Fin tracks × Fin k) : l i a ≠ ll b := by
      intro eq
      exact (newSafe b.1 b.2).1 (mem_union_right _ (mem_image.mpr ⟨(i,a),mem_univ _,eq⟩))
    have rf (i : Fin g) (a b : Fin tracks × Fin k) : r i a ≠ rr b := by
      intro eq
      exact (newSafe b.1 b.2).2 (mem_union_right _ (mem_image.mpr ⟨(i,a),mem_univ _,eq⟩))
    refine ⟨Fin.snoc l ll,Fin.snoc r rr,Fin.snoc P Pn,
      snoc_slots li ll.injective lf,snoc_slots ri rr.injective rf,?_,?_,?_⟩
    · intro i a
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [Fin.snoc_last] using
          (show ll a ∉ L ∧ rr a ∉ R from
            ⟨fun h => (newSafe a.1 a.2).1 (mem_union_left _ h),
              fun h => (newSafe a.1 a.2).2 (mem_union_left _ h)⟩)
      · simpa only [Fin.snoc_castSucc] using safe j a
    · intro i
      exact Fin.lastCases (by simpa using count) (fun j => by simpa using amount j) i
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [Fin.snoc_last] using newCells
      · simpa only [Fin.snoc_castSucc] using cells j

end TreeSource3090.Placement

namespace TreeSource3090.Placement

open Finset

lemma extendToEquiv {α : Type*} [Fintype α] [DecidableEq α] {a : ℕ}
    (ha : a ≤ Fintype.card α) (p : Fin a ↪ α) :
    ∃ e : Fin (Fintype.card α) ≃ α, ∀ i : Fin a, e ⟨i.val, Nat.lt_of_lt_of_le i.isLt ha⟩ = p i := by
  classical
  let img : Finset α := univ.image p
  have himg : img.card = a := by
    rw [card_image_of_injective _ p.injective, card_univ, Fintype.card_fin]
  let rest : Finset α := univ \ img
  have hrest : rest.card = Fintype.card α - a := by
    rw [show rest = univ \ img from rfl, card_sdiff, inter_univ, card_univ, himg]
  let eqR : Fin (Fintype.card α - a) ≃ ↥rest :=
    (Fin.castOrderIso hrest.symm).toEquiv.trans rest.equivFin.symm
  let g : Fin (Fintype.card α) → α := fun i =>
    if h : i.val < a then p ⟨i.val, h⟩
    else (eqR ⟨i.val - a, by have := i.isLt; omega⟩).val
  have hg_inj : Function.Injective g := by
    intro i j hij
    by_cases hi : i.val < a <;> by_cases hj : j.val < a
    · have hli : g i = p ⟨i.val, hi⟩ := by simp [g, hi]
      have hlj : g j = p ⟨j.val, hj⟩ := by simp [g, hj]
      rw [hli, hlj] at hij
      have := p.injective hij
      exact Fin.ext (by simpa using congrArg Fin.val this)
    · exfalso
      have hli : g i = p ⟨i.val, hi⟩ := by simp [g, hi]
      have hlj : g j = (eqR ⟨j.val - a, by have := j.isLt; omega⟩).val := by simp [g, hj]
      rw [hli, hlj] at hij
      have hmem : p ⟨i.val, hi⟩ ∈ img := mem_image_of_mem _ (mem_univ _)
      have hnot : (eqR ⟨j.val - a, by have := j.isLt; omega⟩).val ∈ rest := (eqR _).property
      rw [← hij] at hnot
      exact (mem_sdiff.mp hnot).2 hmem
    · exfalso
      have hli : g i = (eqR ⟨i.val - a, by have := i.isLt; omega⟩).val := by simp [g, hi]
      have hlj : g j = p ⟨j.val, hj⟩ := by simp [g, hj]
      rw [hli, hlj] at hij
      have hmem : p ⟨j.val, hj⟩ ∈ img := mem_image_of_mem _ (mem_univ _)
      have hnot : (eqR ⟨i.val - a, by have := i.isLt; omega⟩).val ∈ rest := (eqR _).property
      rw [hij] at hnot
      exact (mem_sdiff.mp hnot).2 hmem
    · have hli : g i = (eqR ⟨i.val - a, by have := i.isLt; omega⟩).val := by simp [g, hi]
      have hlj : g j = (eqR ⟨j.val - a, by have := j.isLt; omega⟩).val := by simp [g, hj]
      rw [hli, hlj] at hij
      have hval : eqR ⟨i.val - a, by have := i.isLt; omega⟩ =
          eqR ⟨j.val - a, by have := j.isLt; omega⟩ := Subtype.ext hij
      have hfin := eqR.injective hval
      have hsub : i.val - a = j.val - a := congrArg Fin.val hfin
      exact Fin.ext (by omega)
  have hbij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, by simp⟩
  refine ⟨Equiv.ofBijective g hbij, fun i => ?_⟩
  simp [Equiv.ofBijective_apply, g]

theorem extendPartial {A B T : Type} [Fintype A] [Fintype B] [Fintype T]
    (size : Fintype.card A = Fintype.card B) (keys : T ↪ A) (assigned : T ↪ B) :
    ∃ e : A ≃ B, ∀ t, e (keys t) = assigned t := by
  classical
  let c := Fintype.equivFin T
  have aSize := Fintype.card_le_of_injective _ keys.injective
  have bSize := Fintype.card_le_of_injective _ assigned.injective
  obtain ⟨ea,ha⟩ := extendToEquiv aSize (c.symm.toEmbedding.trans keys)
  obtain ⟨eb,hb⟩ := extendToEquiv bSize (c.symm.toEmbedding.trans assigned)
  let e := ea.symm.trans ((finCongr size).trans eb)
  refine ⟨e,fun t => ?_⟩
  let i := c t
  have a : ea ⟨i.val,Nat.lt_of_lt_of_le i.isLt aSize⟩ = keys t := by
    simpa only [Function.Embedding.trans_apply,Equiv.coe_toEmbedding,i,Equiv.symm_apply_apply] using ha i
  have b : eb ⟨i.val,Nat.lt_of_lt_of_le i.isLt bSize⟩ = assigned t := by
    simpa only [Function.Embedding.trans_apply,Equiv.coe_toEmbedding,i,Equiv.symm_apply_apply] using hb i
  change eb (finCongr size (ea.symm (keys t))) = assigned t
  rw [←a,Equiv.symm_apply_apply]
  exact (congrArg eb (Fin.ext rfl)).trans b

end TreeSource3090.Placement

namespace TreeSource3090.Placement

abbrev LocalSlot := Fin 8 ⊕ (Fin 5 × Bool)

def sendPort (u : Fin 8) : LocalEdge :=
  senderLocalEdges[u.val]'(by exact u.isLt)

def sites : List SwitchSite := rowSwitchSites ++ columnSwitchSites

def switchPort (u : Fin 5) : SwitchSite :=
  sites[u.val]'(by exact u.isLt)

def leftSlot : LocalSlot → Fin 36
  | .inl b => (sendPort b).1
  | .inr (s,i) => bif i then (switchPort s).1.2 else (switchPort s).1.1

def rightSlot : LocalSlot → Fin 36
  | .inl b => (sendPort b).2
  | .inr (s,i) => bif i then (switchPort s).2.2 else (switchPort s).2.1

theorem leftSlot_inj : Function.Injective leftSlot := by decide +kernel
theorem rightSlot_inj : Function.Injective rightSlot := by decide +kernel

def turn (b : Fin 8) : Bool := isColumn (.inl (sendPort b).1)

theorem oppositeSide (b : Fin 8) : isColumn (.inr (sendPort b).2) = !(turn b) := by
  revert b
  decide +kernel

abbrev Key (g k pad : ℕ) := (Fin g × Fin k × Fin 36) ⊕ Fin pad
abbrev SelectedKey (g k : ℕ) := Fin 2 ⊕ (Fin g × Fin k × LocalSlot)

def selected {g k pad : ℕ} (pins : Fin 2 ↪ Fin pad) (slot : LocalSlot ↪ Fin 36) :
    SelectedKey g k ↪ Key g k pad :=
  ((Equiv.sumComm _ _).toEmbedding).trans
    ((Function.Embedding.prodMap (Function.Embedding.refl _) ((Function.Embedding.prodMap
      (Function.Embedding.refl _) slot))).sumMap pins)

def rectAddress {g k : ℕ} : (Fin g × Fin k × Fin 5) ≃ Fin (g*(k*5)) :=
  (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv

end TreeSource3090.Placement

namespace TreeSource3090.Placement

open Finset

def bankEdges {n q : ℕ} (bank : Fin n × Fin n → Fin q) (b : Fin q) : Edges n :=
  univ.filter (fun e => bank e=b)

lemma mem_bankEdges {n q : ℕ} (bank : Fin n × Fin n → Fin q) {b : Fin q} {e : Fin n×Fin n} :
    e ∈ bankEdges bank b ↔ bank e=b := by simp [bankEdges]

def rectCoordinates {g k : ℕ} :
    (Fin g × Fin k × Fin 5 × Bool) ≃ (Fin (g*(k*5)) × Bool) where
  toFun x := (rectAddress (x.1,x.2.1,x.2.2.1),x.2.2.2)
  invFun x :=
    let a := rectAddress.symm x.1
    (a.1,a.2.1,a.2.2,x.2)
  left_inv := by rintro ⟨i,j,s,b⟩; simp
  right_inv := by rintro ⟨addr,b⟩; simp

def extractSites {g k : ℕ} :
    (Fin g × Fin k × LocalSlot) ≃
      (Fin g × Fin k × Fin 8) ⊕ (Fin g × Fin k × Fin 5 × Bool) where
  toFun
    | (i,j,.inl b) => .inl (i,j,b)
    | (i,j,.inr (s,b)) => .inr (i,j,s,b)
  invFun
    | .inl (i,j,b) => (i,j,.inl b)
    | .inr (i,j,s,b) => (i,j,.inr (s,b))
  left_inv := by rintro ⟨i,j,b | ⟨s,b⟩⟩ <;> rfl
  right_inv := by rintro (⟨i,j,b⟩ | ⟨i,j,s,b⟩) <;> rfl

def sendCoordinates {g k : ℕ} :
    (Fin g × Fin k × Fin 8) ≃ (Fin g × (Fin 8 × Fin k)) :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)

def disjointCombine {A B C : Type} (f : A ↪ C) (g : B ↪ C)
    (apart : ∀ a b, f a≠g b) : A ⊕ B ↪ C where
  toFun := Sum.elim f g
  inj' := by
    rintro (a | b) (a' | b') h
    · exact congrArg Sum.inl (f.injective h)
    · exact (apart a b' h).elim
    · exact (apart a' b h.symm).elim
    · exact congrArg Sum.inr (g.injective h)

lemma placeRoom {n q g k : ℕ} (qp : 0<q) (size : 1024*q*(q+g*k) ≤ n) :
    (4*q)*(4+36*(g*k)) ≤ n := by
  have h : 4*(4+36*(g*k)) ≤ 1024*(q+g*k) := by omega
  calc
    _ = q*(4*(4+36*(g*k))) := by ring
    _ ≤ q*(1024*(q+g*k)) := Nat.mul_le_mul_left _ h
    _ = _ := by ring
    _ ≤ _ := size

lemma placeLarge {n q g k : ℕ} (qp : 0<q) (size : 1024*q*(q+g*k) ≤ n) :
    32*q^2<n := by
  have h : 1024*q*q ≤ n := (Nat.mul_le_mul_left _ (Nat.le_add_right q (g*k))).trans size
  have mul := Nat.mul_pos qp qp
  nlinarith only [h,mul]

end TreeSource3090.Placement

namespace TreeSource3090.Placement

open Finset

variable {n q g k pad : ℕ}

structure Placed (bank : Fin n × Fin n → Fin q) (src dst : Fin g → Fin q)
    (pinL pinR : Fin 2 ↪ Fin n) (keyL keyR : Fin 2 ↪ Fin pad) where
  left : Key g k pad ≃ Fin n
  right : Key g k pad ≃ Fin n
  perms : Fin g → Finset (Equiv.Perm (Fin k))
  budget : ∀ i, k.factorial ≤ (4*q)^(8*k)*(perms i).card
  leftPin : ∀ j, left (.inr (keyL j)) = pinL j
  rightPin : ∀ j, right (.inr (keyR j)) = pinR j
  send : ∀ i π, π ∈ perms i → ∀ b j, bank
    (left (.inl (i,j,(sendPort b).1)),right (.inl (i,trackImage turn π b j,(sendPort b).2))) = src i
  rect : ∀ i j s b c, bank (left (.inl (i,j,leftSlot (.inr (s,b)))),
    right (.inl (i,j,rightSlot (.inr (s,c))))) = dst i

theorem placeBanks (bank : Fin n × Fin n → Fin q) (src dst : Fin g → Fin q)
    (pinL pinR : Fin 2 ↪ Fin n) (keyL keyR : Fin 2 ↪ Fin pad)
    (qp : 0<q) (size : 1024*q*(q+g*k) ≤ n)
    (equal : g*(k*36)+pad=n)
    (dense : ∀ b, n*n ≤ (2*q)*(bankEdges bank b).card) :
    Nonempty (Placed (k:=k) bank src dst pinL pinR keyL keyR) := by
  classical
  let takenL := univ.image pinL
  let takenR := univ.image pinR
  have tl : takenL.card ≤ 2 := card_image_le.trans (by simp)
  have tr : takenR.card ≤ 2 := card_image_le.trans (by simp)
  have room := placeRoom qp size
  have large := placeLarge qp size
  have np : 0<n := Nat.zero_lt_of_lt large
  have rectRoom : (4*q)*(takenL.card+takenR.card+4*(g*(k*5))) ≤ n := by
    apply (Nat.mul_le_mul_left (4*q) ?_).trans room
    have eq : g*(k*5)=5*(g*k) := by ring
    rw [eq]
    omega
  let color (i : Fin (g*(k*5))) := bankEdges bank (dst (rectAddress.symm i).1)
  obtain ⟨lr,rr,lri,rri,rSafe,rEdges⟩ :=
    reserve_switches np large color (fun i => dense (dst (rectAddress.symm i).1))
      takenL takenR rectRoom
  let usedL := takenL ∪ univ.image (fun x : Fin (g*(k*5)) × Bool => lr x.1 x.2)
  let usedR := takenR ∪ univ.image (fun x : Fin (g*(k*5)) × Bool => rr x.1 x.2)
  have ml : usedL.card ≤ takenL.card + 2*(g*(k*5)) :=
    (card_union_le _ _).trans (Nat.add_le_add_left
      (card_image_le.trans (by simp [Fintype.card_prod,Nat.mul_comm])) _)
  have mr : usedR.card ≤ takenR.card + 2*(g*(k*5)) :=
    (card_union_le _ _).trans (Nat.add_le_add_left
      (card_image_le.trans (by simp [Fintype.card_prod,Nat.mul_comm])) _)
  have sendRoom : (4*q)*(usedL.card+usedR.card+2*(g*(8*k))) ≤ n := by
    apply (Nat.mul_le_mul_left (4*q) ?_).trans room
    have e₁ : g*(k*5) = 5*(g*k) := by ring
    have e₂ : g*(8*k) = 8*(g*k) := by ring
    rw [e₁] at ml mr
    rw [e₂]
    omega
  obtain ⟨ls,rs,P,lsi,rsi,sSafe,sCounts,sEdges⟩ :=
    reserve_sender np turn (fun i => bankEdges bank (src i)) (fun i => dense (src i))
      usedL usedR sendRoom
  let rectL := rectCoordinates.toEmbedding.trans ⟨fun x => lr x.1 x.2,lri⟩
  let rectR := rectCoordinates.toEmbedding.trans ⟨fun x => rr x.1 x.2,rri⟩
  let sendL := sendCoordinates.toEmbedding.trans ⟨fun x => ls x.1 x.2,lsi⟩
  let sendR := sendCoordinates.toEmbedding.trans ⟨fun x => rs x.1 x.2,rsi⟩
  have apartL (a : Fin g × Fin k × Fin 8) (b : Fin g × Fin k × Fin 5 × Bool) :
      sendL a ≠ rectL b := by
    rcases a with ⟨i,j,z⟩
    rcases b with ⟨i',j',z',p⟩
    intro same
    exact (sSafe i (z,j)).1 (mem_union_right _ (mem_image.mpr
      ⟨(rectAddress (i',j',z'),p),mem_univ _,same.symm⟩))
  have apartR (a : Fin g × Fin k × Fin 8) (b : Fin g × Fin k × Fin 5 × Bool) :
      sendR a ≠ rectR b := by
    rcases a with ⟨i,j,z⟩
    rcases b with ⟨i',j',z',p⟩
    intro same
    exact (sSafe i (z,j)).2 (mem_union_right _ (mem_image.mpr
      ⟨(rectAddress (i',j',z'),p),mem_univ _,same.symm⟩))
  let occupiedL := extractSites.toEmbedding.trans (disjointCombine sendL rectL apartL)
  let occupiedR := extractSites.toEmbedding.trans (disjointCombine sendR rectR apartR)
  have pinnedL (p : Fin 2) (a : Fin g × Fin k × LocalSlot) : pinL p ≠ occupiedL a := by
    rintro same
    have pinMem : pinL p ∈ takenL := mem_image.mpr ⟨p,mem_univ _,rfl⟩
    rcases a with ⟨i,j,b | ⟨s,b⟩⟩
    · exact (sSafe i (b,j)).1 (mem_union_left _ (Eq.mp (congrArg (fun v : Fin n => v ∈ takenL) same) pinMem))
    · exact (rSafe (rectAddress (i,j,s)) b).1 (Eq.mp (congrArg (fun v : Fin n => v ∈ takenL) same) pinMem)
  have pinnedR (p : Fin 2) (a : Fin g × Fin k × LocalSlot) : pinR p ≠ occupiedR a := by
    rintro same
    have pinMem : pinR p ∈ takenR := mem_image.mpr ⟨p,mem_univ _,rfl⟩
    rcases a with ⟨i,j,b | ⟨s,b⟩⟩
    · exact (sSafe i (b,j)).2 (mem_union_left _ (Eq.mp (congrArg (fun v : Fin n => v ∈ takenR) same) pinMem))
    · exact (rSafe (rectAddress (i,j,s)) b).2 (Eq.mp (congrArg (fun v : Fin n => v ∈ takenR) same) pinMem)
  have cardEq : Fintype.card (Key g k pad) = Fintype.card (Fin n) := by
    simpa only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin] using equal
  obtain ⟨left,lBind⟩ := extendPartial cardEq
    (selected keyL ⟨leftSlot,leftSlot_inj⟩) (disjointCombine pinL occupiedL pinnedL)
  obtain ⟨right,rBind⟩ := extendPartial cardEq
    (selected keyR ⟨rightSlot,rightSlot_inj⟩) (disjointCombine pinR occupiedR pinnedR)
  have lPos (i : Fin g) (j : Fin k) (slot : LocalSlot) :
      left (.inl (i,j,leftSlot slot)) = occupiedL (i,j,slot) := lBind (.inr (i,j,slot))
  have rPos (i : Fin g) (j : Fin k) (slot : LocalSlot) :
      right (.inl (i,j,rightSlot slot)) = occupiedR (i,j,slot) := rBind (.inr (i,j,slot))
  refine ⟨⟨left,right,P,sCounts,fun j => lBind (.inl j),fun j => rBind (.inl j),?_,?_⟩⟩
  · intro i p hp b j
    change bank (left (.inl (i,j,leftSlot (.inl b))),
      right (.inl (i,trackImage turn p b j,rightSlot (.inl b)))) = src i
    rw [lPos,rPos]
    exact (mem_bankEdges bank).mp (sEdges i p hp b j)
  · intro i j s b c
    rw [lPos,rPos]
    have h := rEdges (rectAddress (i,j,s)) b c
    have h' : (lr (rectAddress (i,j,s)) b, rr (rectAddress (i,j,s)) c) ∈
        bankEdges bank (dst i) := by simpa only [color,Equiv.symm_apply_apply] using h
    exact (mem_bankEdges bank).mp h'

end TreeSource3090.Placement

namespace TreeSource3090.Placement

open Finset Equiv

variable {n q g k pad : ℕ}
variable {bank : Fin n × Fin n → Fin q} {src dst : Fin g → Fin q}
variable {pinL pinR : Fin 2 ↪ Fin n} {keyL keyR : Fin 2 ↪ Fin pad}

def selectCoord (b : Bool) (p : Perm (Fin k)) (j : Fin k) : Fin k :=
  if b then p j else j

def leftAt (L : (Placed (k:=k) bank src dst pinL pinR keyL keyR)) (i : Fin g) (j : Fin k) (a : LocalLeft) : Fin n :=
  L.left (.inl (i,j,a))

def rightAt (L : (Placed (k:=k) bank src dst pinL pinR keyL keyR)) (i : Fin g) (j : Fin k) (b : LocalRight) : Fin n :=
  L.right (.inl (i,j,b))

def physical (L : (Placed (k:=k) bank src dst pinL pinR keyL keyR)) (i : Fin g) (p : Perm (Fin k)) (j : Fin k) : LocalVertex → Fin n ⊕ Fin n
  | .inl a => .inl (leftAt L i (selectCoord (isColumn (.inl a)) p j) a)
  | .inr b => .inr (rightAt L i (selectCoord (isColumn (.inr b)) p j) b)

def physicalEdge (L : (Placed (k:=k) bank src dst pinL pinR keyL keyR)) (i : Fin g) (p : Perm (Fin k)) (j : Fin k)
    (e : LocalEdge) : Fin n × Fin n :=
  (leftAt L i (selectCoord (isColumn (.inl e.1)) p j) e.1,
    rightAt L i (selectCoord (isColumn (.inr e.2)) p j) e.2)

lemma coord_inj (b : Bool) (p : Perm (Fin k)) : Function.Injective (selectCoord b p) := by
  cases b
  · exact fun _ _ h => h
  · exact p.injective

theorem allPlaces_inj (L : (Placed (k:=k) bank src dst pinL pinR keyL keyR)) (p : Fin g → Perm (Fin k)) :
    Function.Injective (fun v : Fin g × Fin k × LocalVertex => physical L v.1 (p v.1) v.2.1 v.2.2) := by
  rintro ⟨i,j,a | b⟩ ⟨u,v,c | d⟩ same
  · have eq := L.left.injective (Sum.inl.inj same)
    have first := Prod.mk.inj (Sum.inl.inj eq)
    have second := Prod.mk.inj first.2
    obtain rfl := first.1
    obtain rfl := second.2
    obtain rfl := coord_inj _ _ second.1
    rfl
  · cases same
  · cases same
  · have eq := L.right.injective (Sum.inr.inj same)
    have first := Prod.mk.inj (Sum.inl.inj eq)
    have second := Prod.mk.inj first.2
    obtain rfl := first.1
    obtain rfl := second.2
    obtain rfl := coord_inj _ _ second.1
    rfl

def staticBlock (L : (Placed (k:=k) bank src dst pinL pinR keyL keyR)) (i : Fin g) : Edges n :=
  univ.biUnion (fun j : Fin k => staticLocalEdges.toFinset.image (physicalEdge L i 1 j))

def sendBlock (L : (Placed (k:=k) bank src dst pinL pinR keyL keyR)) (i : Fin g) (p : Perm (Fin k)) : Edges n :=
  univ.biUnion (fun j : Fin k => senderLocalEdges.toFinset.image (physicalEdge L i p j))

def selectedSwitch (s : Fin 5) (toggle x : Bool) : LocalEdge :=
  (leftSlot (.inr (s,x)),rightSlot (.inr (s,x ^^ toggle)))

def placeSwitch (L : (Placed (k:=k) bank src dst pinL pinR keyL keyR)) (i : Fin g) (j : Fin k) (s : Fin 5) (toggle x : Bool) :
    Fin n × Fin n :=
  (leftAt L i j (selectedSwitch s toggle x).1,rightAt L i j (selectedSwitch s toggle x).2)

def rowBlock (L : (Placed (k:=k) bank src dst pinL pinR keyL keyR)) (i : Fin g) (x : Fin k → Bool) : Edges n :=
  univ.image (fun a : Fin k × Fin 4 × Bool => placeSwitch L i a.1 a.2.1.castSucc (x a.1) a.2.2)

def colBlock (L : (Placed (k:=k) bank src dst pinL pinR keyL keyR)) (i : Fin g) (y : Fin k → Bool) : Edges n :=
  univ.image (fun a : Fin k × Bool => placeSwitch L i a.1 (Fin.last 4) (y a.1) a.2)

def receiveBlock (L : (Placed (k:=k) bank src dst pinL pinR keyL keyR)) (i : Fin g) (x : PairQuery (Fin k)) : Edges n :=
  rowBlock L i x.1 ∪ colBlock L i x.2

lemma receive_bank (L : (Placed (k:=k) bank src dst pinL pinR keyL keyR)) (i : Fin g) (x : PairQuery (Fin k)) {e : Fin n×Fin n}
    (h : e ∈ receiveBlock L i x) : bank e=dst i := by
  rcases mem_union.mp h with h | h
  · obtain ⟨⟨j,s,b⟩,_,rfl⟩ := mem_image.mp h
    exact L.rect i j s.castSucc b (b ^^ x.1 j)
  · obtain ⟨⟨j,b⟩,_,rfl⟩ := mem_image.mp h
    exact L.rect i j (Fin.last 4) b (b ^^ x.2 j)

lemma everySend (e : LocalEdge) (h : e ∈ senderLocalEdges) :
    ∃ b : Fin 8, sendPort b=e := by
  obtain ⟨i,bd,eq⟩ := List.mem_iff_getElem.mp h
  exact ⟨⟨i,bd⟩,eq⟩

lemma physSender (L : (Placed (k:=k) bank src dst pinL pinR keyL keyR)) (i : Fin g) (p : Perm (Fin k)) (j : Fin k) (b : Fin 8)
    (hp : p ∈ L.perms i) : bank (physicalEdge L i p j (sendPort b)) = src i := by
  have ends := oppositeSide b
  have leftFlag : isColumn (.inl (sendPort b).1) = turn b := rfl
  cases h : turn b
  · simp only [h,Bool.not_false] at ends
    simpa only [physicalEdge,leftFlag,h,ends,selectCoord,Bool.false_eq_true,ite_false,ite_true,
      trackImage,Bool.cond_false,leftAt,rightAt] using L.send i p hp b j
  · simp only [h,Bool.not_true] at ends
    simpa only [physicalEdge,leftFlag,h,ends,selectCoord,Bool.false_eq_true,ite_false,ite_true,
      trackImage,Bool.cond_true,Equiv.symm_apply_apply,leftAt,rightAt] using L.send i p hp b (p j)

lemma send_bank (L : (Placed (k:=k) bank src dst pinL pinR keyL keyR)) (i : Fin g) (p : Perm (Fin k)) (hp : p ∈ L.perms i)
    {e : Fin n×Fin n} (h : e ∈ sendBlock L i p) : bank e=src i := by
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp h
  obtain ⟨v,mem,rfl⟩ := mem_image.mp hj
  obtain ⟨b,rfl⟩ := everySend v (List.mem_toFinset.mp mem)
  exact physSender L i p j b hp

end TreeSource3090.Placement

namespace TreeSource3090.Placement

open Finset Equiv

variable {n q g k pad : ℕ}
variable {bank : Fin n × Fin n → Fin q} {src dst : Fin g → Fin q}
variable {pinL pinR : Fin 2 ↪ Fin n} {keyL keyR : Fin 2 ↪ Fin pad}

lemma staticInvariant (L : (Placed (k:=k) bank src dst pinL pinR keyL keyR)) (i : Fin g) (p : Perm (Fin k)) (j : Fin k)
    (e : LocalEdge) (he : e ∈ staticLocalEdges) : physicalEdge L i p j e ∈ staticBlock L i := by
  have h := localRoles.2.2.2.1 e he
  apply mem_biUnion.mpr
  refine ⟨selectCoord (isColumn (.inl e.1)) p j,mem_univ _,mem_image.mpr ⟨e,List.mem_toFinset.mpr he,?_⟩⟩
  simp only [physicalEdge,←h]
  cases isColumn (.inl e.1) <;> rfl

lemma rowSites : rowSwitchSites = List.ofFn (fun s : Fin 4 => switchPort s.castSucc) := by
  decide +kernel

lemma colSites : columnSwitchSites = [switchPort (Fin.last 4)] := by
  decide +kernel

lemma selectedMem (s : Fin 5) (t : Bool) (e : LocalEdge)
    (h : e ∈ switchPair (switchPort s) t) : ∃ b, selectedSwitch s t b = e := by
  cases t <;> simp only [switchPair,Bool.false_eq_true,ite_false,ite_true,List.mem_cons,List.mem_nil_iff,
    or_false] at h
  all_goals
    rcases h with rfl | rfl
    · exact ⟨false,rfl⟩
    · exact ⟨true,rfl⟩

lemma selectedRole (s : Fin 5) (t b : Bool) :
    isColumn (.inl (selectedSwitch s t b).1) = decide (s = Fin.last 4) ∧
    isColumn (.inr (selectedSwitch s t b).2) = decide (s = Fin.last 4) := by
  revert s t b
  decide +kernel

lemma physSwitch (L : (Placed (k:=k) bank src dst pinL pinR keyL keyR)) (i : Fin g) (p : Perm (Fin k)) (j : Fin k)
    (s : Fin 5) (t b : Bool) :
    physicalEdge L i p j (selectedSwitch s t b) =
      placeSwitch L i (selectCoord (decide (s = Fin.last 4)) p j) s t b := by
  simp only [physicalEdge, placeSwitch, (selectedRole s t b).1, (selectedRole s t b).2]

lemma recipe_mem (L : (Placed (k:=k) bank src dst pinL pinR keyL keyR)) (i : Fin g) (p : Perm (Fin k)) (j : Fin k)
    (xy : PairQuery (Fin k)) (e : LocalEdge) (he : e ∈ localRecipe (xy.1 j) (xy.2 (p j))) :
    physicalEdge L i p j e ∈ staticBlock L i ∪ sendBlock L i p ∪ receiveBlock L i xy := by
  have h := List.mem_toFinset.mp he
  simp only [localRecipe,List.mem_append,List.mem_flatMap] at h
  rcases h with ((h|h)|⟨s,hs,he⟩)|⟨s,hs,he⟩
  · exact mem_union_left _ (mem_union_left _ (staticInvariant L i p j e h))
  · exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
      ⟨j,mem_univ _,mem_image_of_mem _ (List.mem_toFinset.mpr h)⟩))
  · rw [rowSites,List.mem_ofFn] at hs
    obtain ⟨a,rfl⟩ := hs
    obtain ⟨b,rfl⟩ := selectedMem a.castSucc _ _ he
    have ha : a.castSucc ≠ Fin.last 4 := Fin.castSucc_ne_last a
    rw [physSwitch]
    exact mem_union_right _ (mem_union_left _ (mem_image.mpr
      ⟨(j,a,b),mem_univ _,by simp only [selectCoord,ha,decide_false,Bool.false_eq_true,ite_false]⟩))
  · rw [colSites,List.mem_singleton] at hs
    subst s
    obtain ⟨b,rfl⟩ := selectedMem (Fin.last 4) _ _ he
    rw [physSwitch]
    exact mem_union_right _ (mem_union_right _ (mem_image.mpr
      ⟨(p j,b),mem_univ _,by simp [selectCoord]⟩))

lemma localChain (x y : Bool) (b : Fin 2) :
    (trace x y b).IsChain (fun u v => ∃ e ∈ localRecipe x y,
      (u = Sum.inl e.1 ∧ v = Sum.inr e.2) ∨ (u = Sum.inr e.2 ∧ v = Sum.inl e.1)) := by
  revert b
  cases x <;> cases y <;> decide +kernel

end TreeSource3090.Placement

namespace TreeSource3090.Placement

open Finset Equiv

variable {n q g k pad : ℕ}
variable {bank : Fin n × Fin n → Fin q} {src dst : Fin g → Fin q}
variable {pinL pinR : Fin 2 ↪ Fin n} {keyL keyR : Fin 2 ↪ Fin pad}

def mark (L : (Placed (k:=k) bank src dst pinL pinR keyL keyR)) (i : Fin g) (j h : Fin k) (a b : LocalSlot) : Fin n × Fin n :=
  (leftAt L i j (leftSlot a),rightAt L i h (rightSlot b))

lemma leftKey_eq (L : (Placed (k:=k) bank src dst pinL pinR keyL keyR)) {i u : Fin g} {j v : Fin k} {a b : LocalLeft}
    (h : leftAt L i j a = leftAt L u v b) : i=u ∧ j=v ∧ a=b := by
  have e := Prod.mk.inj (Sum.inl.inj (L.left.injective h))
  exact ⟨e.1,(Prod.mk.inj e.2).1,(Prod.mk.inj e.2).2⟩

lemma rightKey_eq (L : (Placed (k:=k) bank src dst pinL pinR keyL keyR)) {i u : Fin g} {j v : Fin k} {a b : LocalRight}
    (h : rightAt L i j a = rightAt L u v b) : i=u ∧ j=v ∧ a=b := by
  have e := Prod.mk.inj (Sum.inl.inj (L.right.injective h))
  exact ⟨e.1,(Prod.mk.inj e.2).1,(Prod.mk.inj e.2).2⟩

lemma slot_eq (L : (Placed (k:=k) bank src dst pinL pinR keyL keyR)) {i u : Fin g} {j v h w : Fin k} {a b c d : LocalSlot}
    (eq : mark L i j h a b = mark L u v w c d) : i=u ∧ j=v ∧ h=w ∧ a=c ∧ b=d := by
  have l := leftKey_eq L (congrArg Prod.fst eq)
  have r := rightKey_eq L (congrArg Prod.snd eq)
  exact ⟨l.1,l.2.1,r.2.1,leftSlot_inj l.2.2,rightSlot_inj r.2.2⟩

lemma senderForm (L : (Placed (k:=k) bank src dst pinL pinR keyL keyR)) (i : Fin g) (p : Perm (Fin k)) (j : Fin k) (b : Fin 8) :
    physicalEdge L i p j (sendPort b) =
      mark L i (selectCoord (turn b) p j) (selectCoord (!(turn b)) p j) (.inl b) (.inl b) := by
  simp only [physicalEdge,mark,oppositeSide,turn]
  rfl

lemma notFixedSender (b : Fin 8) : (leftSlot (.inl b),rightSlot (.inl b)) ∉ staticLocalEdges := by
  revert b
  decide +kernel

lemma notFixedSwitch (s : Fin 5) (u v : Bool) :
    (leftSlot (.inr (s,u)),rightSlot (.inr (s,v))) ∉ staticLocalEdges := by
  revert s u v
  decide +kernel

lemma mark_not_static (L : (Placed (k:=k) bank src dst pinL pinR keyL keyR)) (i u : Fin g) (j h : Fin k) (a b : LocalSlot)
    (hf : (leftSlot a,rightSlot b) ∉ staticLocalEdges) :
    mark L i j h a b ∉ staticBlock L u := by
  intro mem
  obtain ⟨v,_,mem⟩ := mem_biUnion.mp mem
  obtain ⟨e,he,eq⟩ := mem_image.mp mem
  have l : e.1 = leftSlot a := (leftKey_eq L (congrArg Prod.fst eq)).2.2
  have r : e.2 = rightSlot b := (rightKey_eq L (congrArg Prod.snd eq)).2.2
  have h : e = (leftSlot a,rightSlot b) := Prod.ext l r
  exact hf (h ▸ List.mem_toFinset.mp he)

lemma markerSender (L : (Placed (k:=k) bank src dst pinL pinR keyL keyR)) (i u : Fin g) (p : Perm (Fin k)) (j h : Fin k) :
    mark L i j h (.inl 0) (.inl 0) ∈ sendBlock L u p ↔ i=u ∧ h=p j := by
  constructor
  · intro mem
    obtain ⟨v,_,mem⟩ := mem_biUnion.mp mem
    obtain ⟨e,he,eq⟩ := mem_image.mp mem
    obtain ⟨b,rfl⟩ := everySend e (List.mem_toFinset.mp he)
    rw [senderForm] at eq
    have z := slot_eq L eq
    have hb : b = 0 := Sum.inl.inj z.2.2.2.1
    subst b
    change u=i ∧ v=j ∧ p v=h ∧ _ at z
    exact ⟨z.1.symm,z.2.2.1.symm.trans (congrArg p z.2.1)⟩
  · rintro ⟨rfl,rfl⟩
    refine mem_biUnion.mpr ⟨j,mem_univ _,mem_image.mpr ⟨sendPort 0,?_,?_⟩⟩
    · exact List.mem_toFinset.mpr (List.getElem_mem (l:=senderLocalEdges) (n:=0) (by decide))
    · rw [senderForm]
      rfl

lemma switchForm (L : (Placed (k:=k) bank src dst pinL pinR keyL keyR)) (i : Fin g) (j : Fin k) (s : Fin 5) (b t : Bool) :
    placeSwitch L i j s t b = mark L i j j (.inr (s,b)) (.inr (s,b ^^ t)) := rfl

lemma termReceive (L : (Placed (k:=k) bank src dst pinL pinR keyL keyR)) {i : Fin g} {xy : PairQuery (Fin k)} {e : Fin n×Fin n}
    (mem : e ∈ receiveBlock L i xy) :
    ∃ j s b, e = mark L i j j (.inr (s,b)) (.inr (s,b ^^
      (if s = Fin.last 4 then xy.2 j else xy.1 j))) := by
  rcases mem_union.mp mem with hr|hc
  · obtain ⟨⟨j,s,b⟩,_,rfl⟩ := mem_image.mp hr
    exact ⟨j,s.castSucc,b,by rw [switchForm,if_neg (Fin.castSucc_ne_last s)]⟩
  · obtain ⟨⟨j,b⟩,_,rfl⟩ := mem_image.mp hc
    exact ⟨j,Fin.last 4,b,by rw [switchForm,if_pos rfl]⟩

lemma markerReceive (L : (Placed (k:=k) bank src dst pinL pinR keyL keyR)) (i u : Fin g) (xy : PairQuery (Fin k)) (j : Fin k) (s : Fin 5) :
    mark L i j j (.inr (s,false)) (.inr (s,true)) ∈ receiveBlock L u xy ↔
      i=u ∧ (if s = Fin.last 4 then xy.2 j else xy.1 j)=true := by
  constructor
  · intro mem
    obtain ⟨v,a,b,eq⟩ := termReceive L mem
    obtain ⟨rfl,rfl,_,left,right⟩ := slot_eq L eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inr.inj left)
    exact ⟨rfl,by simpa using (Prod.mk.inj (Sum.inr.inj right)).2.symm⟩
  · rintro ⟨rfl,bit⟩
    by_cases hs : s = Fin.last 4
    · subst s
      change xy.2 j = true at bit
      exact mem_union_right _ (mem_image.mpr
        ⟨(j,false),mem_univ _,by simp only [switchForm,Prod.fst,Prod.snd,bit,Bool.false_xor]⟩)
    · let a : Fin 4 := ⟨s.val,Nat.lt_of_le_of_ne (Nat.le_of_lt_succ s.isLt) (fun h => hs (Fin.ext h))⟩
      have eq : a.castSucc = s := Fin.ext rfl
      rw [if_neg hs] at bit
      exact mem_union_left _ (mem_image.mpr
        ⟨(j,a,false),mem_univ _,by simp only [switchForm,Prod.fst,Prod.snd,eq,bit,Bool.false_xor]⟩)

end TreeSource3090.Placement

namespace TreeSource3090.PathComposition

open Finset

structure Block (α : Type*) (R : α → α → Prop) where
  length : ℕ
  path : Fin 2 → List α
  length_eq : ∀ b, (path b).length = length
  together : (path 0 ++ path 1).Nodup
  chained : ∀ b, (path b).IsChain R
  entrance : Fin 2 → α
  exit : Fin 2 → α
  step : Equiv.Perm (Fin 2)
  head_eq : ∀ b, (path b).head? = some (entrance b)
  last_eq : ∀ b, (path b).getLast? = some (exit (step b))

namespace Block

variable {α : Type*} {R : α → α → Prop}

lemma path_ne_nil (P : Block α R) (b : Fin 2) : P.path b ≠ [] := by
  intro z
  have h := P.head_eq b
  simp [z] at h

lemma side_pair (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp

lemma stepDistinct (p : Equiv.Perm (Fin 2)) : p 0 ≠ p 1 := by
  exact fun e => (by decide : (0 : Fin 2) ≠ 1) (p.injective e)

lemma permPaths (P : Block α R) (e : Equiv.Perm (Fin 2)) :
    List.Perm (P.path (e 0) ++ P.path (e 1)) (P.path 0 ++ P.path 1) := by
  rcases side_pair (e 0) with h₀ | h₀ <;> rcases side_pair (e 1) with h₁ | h₁
  · exact (stepDistinct e (h₀.trans h₁.symm)).elim
  · simp [h₀,h₁]
  · simpa only [h₀,h₁] using List.perm_append_comm (l₁ := P.path 1) (l₂ := P.path 0)
  · exact (stepDistinct e (h₀.trans h₁.symm)).elim

lemma interleave (P Q : Block α R) :
    List.Perm ((P.path 0 ++ Q.path (P.step 0)) ++ (P.path 1 ++ Q.path (P.step 1)))
      ((P.path 0 ++ P.path 1) ++ (Q.path 0 ++ Q.path 1)) := by
  have move := ((List.perm_append_comm (l₁ := Q.path (P.step 0)) (l₂ := P.path 1)).append_right
    (Q.path (P.step 1))).append_left (P.path 0)
  have reform : List.Perm ((P.path 0 ++ Q.path (P.step 0)) ++ (P.path 1 ++ Q.path (P.step 1)))
      ((P.path 0 ++ P.path 1) ++ (Q.path (P.step 0) ++ Q.path (P.step 1))) := by
    simpa only [List.append_assoc] using move
  exact reform.trans ((Q.permPaths P.step).append_left _)

variable [DecidableEq α]

def support (P : Block α R) : Finset α := (P.path 0 ++ P.path 1).toFinset

lemma mem_support (P : Block α R) (x : α) : x ∈ P.support ↔ ∃ b, x ∈ P.path b := by
  simp only [support,List.mem_toFinset,List.mem_append]
  constructor
  · rintro (h|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
  · rintro ⟨b,hb⟩
    rcases side_pair b with rfl|rfl
    · exact Or.inl hb
    · exact Or.inr hb

def splice (P Q : Block α R) (apart : Disjoint P.support Q.support)
    (link : ∀ b : Fin 2, R (P.exit b) (Q.entrance b)) : Block α R where
  length := P.length + Q.length
  path b := P.path b ++ Q.path (P.step b)
  length_eq b := by simp [P.length_eq,Q.length_eq]
  together := by
    apply (P.interleave Q).nodup_iff.mpr
    refine P.together.append Q.together ?_
    intro x xp xq
    exact Finset.disjoint_left.mp apart (List.mem_toFinset.mpr xp) (List.mem_toFinset.mpr xq)
  chained b := by
    apply (P.chained b).append (Q.chained (P.step b))
    intro a ha c hc
    rw [P.last_eq] at ha
    rw [Q.head_eq] at hc
    simp only [Option.mem_some_iff] at ha hc
    subst a; subst c; exact link (P.step b)
  entrance := P.entrance
  exit := Q.exit
  step := P.step.trans Q.step
  head_eq b := by rw [List.head?_append_of_ne_nil _ (P.path_ne_nil b),P.head_eq]
  last_eq b := by
    rw [List.getLast?_append_of_ne_nil _ (Q.path_ne_nil (P.step b)),Q.last_eq]
    rfl

lemma splice_support (P Q : Block α R) (apart) (link) :
    (splice P Q apart link).support = P.support ∪ Q.support := by
  ext x
  simp only [support, splice, List.mem_toFinset,Finset.mem_union]
  exact (P.interleave Q).mem_iff.trans List.mem_append

def lastBlock (P : Block α R) : List (Block α R) → Block α R
  | [] => P
  | Q::rest => lastBlock Q rest

def effect : List (Block α R) → Equiv.Perm (Fin 2)
  | [] => Equiv.refl _
  | P::rest => P.step.trans (effect rest)

def connected (P Q : Block α R) : Prop := ∀ b, R (P.exit b) (Q.entrance b)

def separate (P Q : Block α R) : Prop := Disjoint P.support Q.support

theorem concatenate (P : Block α R) (more : List (Block α R))
    (links : (P::more).IsChain connected) (distinct : (P::more).Pairwise separate) :
    ∃ W : Block α R,
      W.length = ((P::more).map (·.length)).sum ∧
      W.entrance = P.entrance ∧ W.exit = (lastBlock P more).exit ∧ W.step = effect (P::more) ∧
      ∀ x, x ∈ W.support ↔ ∃ B ∈ P::more, x ∈ B.support := by
  induction more generalizing P with
  | nil => exact ⟨P, by simp, rfl, rfl, by simp [effect], fun x => by simp⟩
  | cons Q rest ih =>
    have link : connected P Q := (List.isChain_cons.mp links).1 _ (by simp)
    have d := List.pairwise_cons.mp distinct
    obtain ⟨V,len,enter,leave,route,keys⟩ := ih Q links.tail d.2
    have apart : Disjoint P.support V.support := by
      apply Finset.disjoint_left.mpr
      intro x xp xv
      obtain ⟨B,hB,hx⟩ := (keys x).mp xv
      exact Finset.disjoint_left.mp (d.1 B hB) xp hx
    have pvc : ∀ b, R (P.exit b) (V.entrance b) := by simpa [connected,enter] using link
    refine ⟨splice P V apart pvc, ?_,rfl,?_,?_,?_⟩
    · simp [splice,len]
    · exact leave
    · simp [splice,route,effect]
    · intro x
      rw [splice_support,Finset.mem_union,keys]
      constructor
      · rintro (xp | ⟨B,hB,hx⟩)
        · exact ⟨P,by simp,xp⟩
        · exact ⟨B,List.mem_cons_of_mem _ hB,hx⟩
      · rintro ⟨B,hB,hx⟩
        rcases List.mem_cons.mp hB with rfl | hB
        · exact Or.inl hx
        · exact Or.inr ⟨B,hB,hx⟩

end Block

def switch (flag : Bool) : Equiv.Perm (Fin 2) :=
  if flag then Equiv.swap 0 1 else Equiv.refl _

lemma switch_trans (a b : Bool) : (switch a).trans (switch b) = switch (a ^^ b) := by
  cases a <;> cases b <;> apply Equiv.ext <;> intro i <;> fin_cases i <;> decide +kernel

end TreeSource3090.PathComposition
namespace TreeSource3090.PathComposition.Block

variable {α : Type*} {R : α → α → Prop}

def indexOf (P : Block α R) {a : ℕ} (len : P.length = a) (p : Fin 2 × Fin a) : α :=
  (P.path p.1).get ⟨p.2.val,by rw [P.length_eq,len]; exact p.2.isLt⟩

lemma index_mem (P : Block α R) {a : ℕ} (len : P.length = a) (p : Fin 2 × Fin a) :
    indexOf P len p ∈ P.path p.1 := List.get_mem _ _

lemma index_inj (P : Block α R) {a : ℕ} (len : P.length = a) : Function.Injective (indexOf P len) := by
  rintro ⟨b,i⟩ ⟨c,j⟩ same
  have bEq : b = c := by
    by_contra n
    have hi := index_mem P len ⟨b,i⟩
    have hj := index_mem P len ⟨c,j⟩
    have dis := P.together.disjoint
    rcases side_pair b with rfl | rfl <;> rcases side_pair c with rfl | rfl
    · exact n rfl
    · exact dis hi (same.symm ▸ hj)
    · exact dis hj (same ▸ hi)
    · exact n rfl
  subst c
  have hn : (P.path b).Nodup := by
    rcases side_pair b with rfl|rfl
    · exact P.together.of_append_left
    · exact P.together.of_append_right
  have h := hn.injective_get same
  exact Prod.ext rfl (Fin.ext (congrArg (fun x : Fin (P.path b).length => x.val) h))

lemma index_first (P : Block α R) {a : ℕ} (len : P.length = a+1) (b : Fin 2) :
    indexOf P len (b,0) = P.entrance b := by
  have hz : 0 < (P.path b).length := by rw [P.length_eq,len]; omega
  have h := P.head_eq b
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hz] at h
  exact Option.some.inj h

lemma index_last (P : Block α R) {a : ℕ} (len : P.length = a+1) (b : Fin 2) :
    indexOf P len (b,Fin.last a) = P.exit (P.step b) := by
  have hz : a < (P.path b).length := by rw [P.length_eq,len]; omega
  have hi : (P.path b).length - 1 = a := by rw [P.length_eq,len]; omega
  have h := P.last_eq b
  rw [List.getLast?_eq_getElem?, hi, List.getElem?_eq_getElem hz] at h
  exact Option.some.inj h

lemma index_adj (P : Block α R) {a : ℕ} (len : P.length = a+1) (b : Fin 2) (i : Fin a) :
    R (indexOf P len (b,i.castSucc)) (indexOf P len (b,i.succ)) := by
  have hi : i.val+1 < (P.path b).length := by rw [P.length_eq,len]; omega
  exact List.isChain_iff_getElem.mp (P.chained b) i.val hi

lemma numbered [Fintype α] (P : Block α R) {a : ℕ} (len : P.length = a+1)
    (count : Fintype.card α = 2*(a+1)) :
    ∃ f : Fin 2 × Fin (a+1) ≃ α,
      (∀ b, f (b,0) = P.entrance b ∧ f (b,Fin.last a) = P.exit (P.step b)) ∧
      ∀ b (i : Fin a), R (f (b,i.castSucc)) (f (b,i.succ)) := by
  classical
  have hb : Function.Bijective (indexOf P len) := (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨index_inj P len, by simp [count]⟩
  exact ⟨Equiv.ofBijective _ hb,fun b => ⟨index_first P len b,index_last P len b⟩,index_adj P len⟩

end TreeSource3090.PathComposition.Block
namespace TreeSource3090.PathComposition

variable {n q : ℕ}

abbrev Pads (n q : ℕ) := (Fin 2 × Fin (q+1)) ↪ Fin n

def padPoint (left right : Pads n q) (b : Fin 2) (i : Fin (2*(q+1))) : Fin n ⊕ Fin n :=
  let j : Fin (q+1) := ⟨i.val / 2, by have h := i.isLt;omega⟩
  if i.val % 2 = 0 then Sum.inl (left (b,j)) else Sum.inr (right (b,j))

lemma padPoint_inj (left right : Pads n q) :
    Function.Injective (fun z : Fin 2 × Fin (2*(q+1)) => padPoint left right z.1 z.2) := by
  rintro ⟨b,i⟩ ⟨c,j⟩ equal
  dsimp only at equal
  have hi := i.isLt
  have hj := j.isLt
  by_cases ip : i.val % 2 = 0 <;> by_cases jp : j.val % 2 = 0
  · simp only [padPoint,ip,jp,ite_true,Sum.inl.injEq] at equal
    have h := left.injective equal
    exact Prod.ext (congrArg (fun v : Fin 2 × Fin (q+1) => v.1) h) (Fin.ext (by
      change i.val = j.val
      have ht := congrArg (fun v : Fin 2 × Fin (q+1) => v.2.val) h
      change i.val/2 = j.val/2 at ht
      omega))
  · simp [padPoint,ip,jp] at equal
  · simp [padPoint,ip,jp] at equal
  · simp only [padPoint,ip,jp,ite_false,Sum.inr.injEq] at equal
    have h := right.injective equal
    exact Prod.ext (congrArg (fun v : Fin 2 × Fin (q+1) => v.1) h) (Fin.ext (by
      change i.val = j.val
      have ht := congrArg (fun v : Fin 2 × Fin (q+1) => v.2.val) h
      change i.val/2 = j.val/2 at ht
      omega))

lemma pad_adj {R : (Fin n ⊕ Fin n) → (Fin n ⊕ Fin n) → Prop} (left right : Pads n q)
    (along : ∀ (b : Fin 2) (j : Fin (q+1)), R (Sum.inl (left (b,j))) (Sum.inr (right (b,j))))
    (across : ∀ (b : Fin 2) (j : Fin q), R (Sum.inr (right (b,j.castSucc))) (Sum.inl (left (b,j.succ))))
    (b : Fin 2) (i : ℕ) (hi : i+1 < 2*(q+1)) :
    R (padPoint left right b ⟨i,by omega⟩) (padPoint left right b ⟨i+1,hi⟩) := by
  by_cases even : i % 2 = 0
  · have odd : (i+1) % 2 ≠ 0 := by omega
    have half : (i+1)/2 = i/2 := by omega
    have eqIdx : (⟨(i+1)/2,by omega⟩ : Fin (q+1)) = ⟨i/2,by omega⟩ := Fin.ext half
    simp only [padPoint,even,odd,ite_true,ite_false,eqIdx]
    exact along b ⟨i/2,by omega⟩
  · have en : (i+1) % 2 = 0 := by omega
    have rj : i/2 < q := by omega
    let j : Fin q := ⟨i/2,rj⟩
    have eqI : (⟨i/2,by omega⟩ : Fin (q+1)) = j.castSucc := rfl
    have eqJ : (⟨(i+1)/2,by omega⟩ : Fin (q+1)) = j.succ := Fin.ext (by dsimp [j]; omega)
    simp only [padPoint,even,en,ite_true,ite_false,eqI,eqJ]
    exact across b j

def padBlock {R : (Fin n ⊕ Fin n) → (Fin n ⊕ Fin n) → Prop} (left right : Pads n q)
    (along : ∀ (b : Fin 2) (j : Fin (q+1)), R (Sum.inl (left (b,j))) (Sum.inr (right (b,j))))
    (across : ∀ (b : Fin 2) (j : Fin q), R (Sum.inr (right (b,j.castSucc))) (Sum.inl (left (b,j.succ)))) :
    Block (Fin n ⊕ Fin n) R where
  length := 2*(q+1)
  path b := List.ofFn (padPoint left right b)
  length_eq _ := List.length_ofFn
  together := by
    apply List.Nodup.append
    · apply List.nodup_ofFn_ofInjective
      intro i j eq
      exact congrArg Prod.snd (padPoint_inj left right (a₁ := ((0 : Fin 2),i)) (a₂ := (0,j)) eq)
    · apply List.nodup_ofFn_ofInjective
      intro i j eq
      exact congrArg Prod.snd (padPoint_inj left right (a₁ := ((1 : Fin 2),i)) (a₂ := (1,j)) eq)
    · intro x x₀ x₁
      obtain ⟨i,hi⟩ := (List.mem_ofFn' _ _).mp x₀
      obtain ⟨j,hj⟩ := (List.mem_ofFn' _ _).mp x₁
      exact (by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.fst
        (padPoint_inj left right (a₁ := ((0 : Fin 2),i)) (a₂ := (1,j)) (hi.trans hj.symm)))
  chained b := by
    rw [List.isChain_iff_getElem]
    intro i h
    simp only [List.length_ofFn] at h
    simp only [List.getElem_ofFn]
    exact pad_adj left right along across b i h
  entrance b := Sum.inl (left (b,0))
  exit b := Sum.inr (right (b,Fin.last q))
  step := Equiv.refl _
  head_eq b := by
    have lt : 0 < (List.ofFn (padPoint left right b)).length := by simp
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem lt,List.getElem_ofFn]
    simp [padPoint]
  last_eq b := by
    rw [List.getLast?_eq_getElem?,List.length_ofFn]
    have lt : 2*(q+1)-1 < (List.ofFn (padPoint left right b)).length := by simp; omega
    rw [List.getElem?_eq_getElem lt,List.getElem_ofFn]
    have modEq : (2*(q+1)-1) % 2 ≠ 0 := by omega
    have idxEq : (⟨(2*(q+1)-1)/2,by omega⟩ : Fin (q+1)) = Fin.last q := Fin.ext (by dsimp;omega)
    simp [padPoint,modEq,idxEq]

end TreeSource3090.PathComposition
namespace TreeSource3090.PathFrame

abbrev Vm (m : ℕ) := Fin (2*m+2)
abbrev Em (m : ℕ) := Vm m × Vm m

def IsPathWitness {m : ℕ} (s l t r : Vm m) (D : Finset (Em m))
    (f : (Fin 2 × Fin (2 * m + 2)) ≃ (Vm m ⊕ Vm m)) : Prop :=
  f (0, 0) = Sum.inl s ∧ f (1, 0) = Sum.inl l ∧
  ((f (0, Fin.last (2 * m + 1)) = Sum.inr t ∧ f (1, Fin.last (2 * m + 1)) = Sum.inr r) ∨
   (f (0, Fin.last (2 * m + 1)) = Sum.inr r ∧ f (1, Fin.last (2 * m + 1)) = Sum.inr t)) ∧
  ∀ (j : Fin 2) (i : Fin (2 * m + 1)), ∃ e ∈ D,
    (f (j, i.castSucc) = Sum.inl e.1 ∧ f (j, i.succ) = Sum.inr e.2) ∨
    (f (j, i.castSucc) = Sum.inr e.2 ∧ f (j, i.succ) = Sum.inl e.1)

noncomputable def pathEdgeOf {m : ℕ} {s l t r : Vm m} {D : Finset (Em m)}
    {f : (Fin 2 × Fin (2 * m + 2)) ≃ (Vm m ⊕ Vm m)} (hf : IsPathWitness s l t r D f)
    (ji : Fin 2 × Fin (2 * m + 1)) : Em m :=
  Classical.choose (hf.2.2.2 ji.1 ji.2)

lemma pathEdgeOf_spec {m : ℕ} {s l t r : Vm m} {D : Finset (Em m)}
    {f : (Fin 2 × Fin (2 * m + 2)) ≃ (Vm m ⊕ Vm m)} (hf : IsPathWitness s l t r D f)
    (ji : Fin 2 × Fin (2 * m + 1)) :
    pathEdgeOf hf ji ∈ D ∧
    ((f (ji.1, ji.2.castSucc) = Sum.inl (pathEdgeOf hf ji).1 ∧
      f (ji.1, ji.2.succ) = Sum.inr (pathEdgeOf hf ji).2) ∨
     (f (ji.1, ji.2.castSucc) = Sum.inr (pathEdgeOf hf ji).2 ∧
      f (ji.1, ji.2.succ) = Sum.inl (pathEdgeOf hf ji).1)) :=
  Classical.choose_spec (hf.2.2.2 ji.1 ji.2)

lemma pathEdgeOf_injective {m : ℕ} {s l t r : Vm m} {D : Finset (Em m)}
    {f : (Fin 2 × Fin (2 * m + 2)) ≃ (Vm m ⊕ Vm m)} (hf : IsPathWitness s l t r D f) :
    Function.Injective (pathEdgeOf hf) := by
  rintro ⟨j1, i1⟩ ⟨j2, i2⟩ heq
  have h1 := (pathEdgeOf_spec hf (j1, i1)).2
  have h2 := (pathEdgeOf_spec hf (j2, i2)).2
  rw [heq] at h1
  rcases h1 with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rcases h2 with ⟨a2, b2⟩ | ⟨a2, b2⟩
  · have h := f.injective (a1.trans a2.symm)
    rcases Prod.mk.inj h with ⟨rfl, hi⟩
    exact Prod.ext rfl (Fin.ext (by simpa using congrArg Fin.val hi))
  · have ha := f.injective (a1.trans b2.symm)
    have hb := f.injective (b1.trans a2.symm)
    have h1v := congrArg (fun p => p.2.val) ha
    have h2v := congrArg (fun p => p.2.val) hb
    simp at h1v h2v; omega
  · have ha := f.injective (b1.trans a2.symm)
    have hb := f.injective (a1.trans b2.symm)
    have h1v := congrArg (fun p => p.2.val) ha
    have h2v := congrArg (fun p => p.2.val) hb
    simp at h1v h2v; omega
  · have h := f.injective (a1.trans a2.symm)
    rcases Prod.mk.inj h with ⟨rfl, hi⟩
    exact Prod.ext rfl (Fin.ext (by simpa using congrArg Fin.val hi))

lemma edges_eq_image_pathEdgeOf {m : ℕ} {s l t r : Vm m} {D : Finset (Em m)}
    (hcard : D.card = 2 * (2 * m + 1))
    {f : (Fin 2 × Fin (2 * m + 2)) ≃ (Vm m ⊕ Vm m)} (hf : IsPathWitness s l t r D f) :
    D = (Finset.univ : Finset (Fin 2 × Fin (2 * m + 1))).image (pathEdgeOf hf) := by
  have hsub : (Finset.univ : Finset (Fin 2 × Fin (2 * m + 1))).image (pathEdgeOf hf) ⊆ D := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨ji, _, rfl⟩
    exact (pathEdgeOf_spec hf ji).1
  have hcard_img : ((Finset.univ : Finset (Fin 2 × Fin (2 * m + 1))).image (pathEdgeOf hf)).card =
      2 * (2 * m + 1) := by
    rw [Finset.card_image_of_injective _ (pathEdgeOf_injective hf), Finset.card_univ,
        Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard, hcard_img])).symm

def Good {m : ℕ} (s t : Vm m) (D : Finset (Em m)) : Prop :=
  ∃ (c p : Fin 3) (left right : Vm m → Fin 3), c ≠ p ∧ left s ≠ p ∧ right t ≠ p ∧
    (∀ i, left i ≠ c ∧ right i ≠ c) ∧ ∀ e ∈ D, left e.1 ≠ right e.2

lemma good_iff_crossed {m : ℕ} {s l t r : Vm m} (htr : t ≠ r) {D : Finset (Em m)}
    (hcard : D.card = 2 * (2 * m + 1))
    {f : (Fin 2 × Fin (2 * m + 2)) ≃ (Vm m ⊕ Vm m)} (hf : IsPathWitness s l t r D f) :
    Good s t D ↔ f (0, Fin.last (2 * m + 1)) = Sum.inr r := by
  constructor
  · rintro ⟨c, p, left, right, hcp, hls, hrt, hnc, hedge⟩
    let col : Vm m ⊕ Vm m → Fin 3 := Sum.elim left right
    have hcol_nc : ∀ x, col x ≠ c := by
      rintro (u | v)
      · exact (hnc u).1
      · exact (hnc v).2
    have hcol_adj : ∀ (i : Fin (2 * m + 1)), col (f (0, i.castSucc)) ≠ col (f (0, i.succ)) := by
      intro i
      rcases hf.2.2.2 0 i with ⟨e, heD, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · rw [h1, h2]; exact hedge e heD
      · rw [h1, h2]; exact (hedge e heD).symm
    have halt : ∀ (i : Fin (2 * m + 2)), col (f (0, i)) = p ↔ i.val % 2 = 1 := by
      intro i
      induction i using Fin.induction with
      | zero =>
        rw [hf.1]
        simpa [col] using hls
      | succ k ih =>
        have hneq := hcol_adj k
        have hnc1 := hcol_nc (f (0, k.castSucc))
        have hnc2 := hcol_nc (f (0, k.succ))
        have hflip : col (f (0, k.succ)) = p ↔ col (f (0, k.castSucc)) ≠ p := by
          generalize ha : col (f (0, k.castSucc)) = a
          generalize hb : col (f (0, k.succ)) = b
          fin_cases c <;> fin_cases p <;> fin_cases a <;> fin_cases b <;> simp_all
        rw [hflip]
        simp only [ne_eq, ih, Fin.val_castSucc, Fin.val_succ]
        omega
    have hlast : col (f (0, Fin.last (2 * m + 1))) = p := by
      rw [halt]
      simp
    rcases hf.2.2.1 with ⟨ht0, _⟩ | ⟨hr0, _⟩
    · rw [ht0] at hlast
      exact (hrt hlast).elim
    · exact hr0
  · intro hr0
    have ht1 : f (1, Fin.last (2 * m + 1)) = Sum.inr t := by
      rcases hf.2.2.1 with ⟨ht0, _⟩ | ⟨_, ht1⟩
      · rw [hr0] at ht0
        exact (htr (Sum.inr.inj ht0).symm).elim
      · exact ht1
    let col : Vm m ⊕ Vm m → Fin 3 := fun x =>
      let ji := f.symm x
      if (ji.1.val + ji.2.val) % 2 = 0 then 2 else 1
    refine ⟨0, 1, fun u => col (Sum.inl u), fun v => col (Sum.inr v),
      by decide, ?_, ?_, ?_, ?_⟩
    · have h0 : f.symm (Sum.inl s) = (0, 0) := by
        rw [← hf.1]; exact f.symm_apply_apply _
      simp [col, h0]
    · have h1 : f.symm (Sum.inr t) = (1, Fin.last (2 * m + 1)) := by
        rw [← ht1]; exact f.symm_apply_apply _
      have hev : (1 + (2 * m + 1)) % 2 = 0 := by omega
      simp [col, h1, hev]
    · intro i
      constructor <;> (dsimp only [col]; split_ifs <;> decide)
    · intro e heD
      rw [edges_eq_image_pathEdgeOf hcard hf] at heD
      rcases Finset.mem_image.mp heD with ⟨⟨j, i⟩, _, rfl⟩
      have hspec := (pathEdgeOf_spec hf (j, i)).2
      rcases hspec with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hs1 : f.symm (Sum.inl (pathEdgeOf hf (j, i)).1) = (j, i.castSucc) := by
          rw [← h1]; exact f.symm_apply_apply _
        have hs2 : f.symm (Sum.inr (pathEdgeOf hf (j, i)).2) = (j, i.succ) := by
          rw [← h2]; exact f.symm_apply_apply _
        simp only [col, hs1, hs2, Fin.val_castSucc, Fin.val_succ]
        split_ifs with ha hb
        · omega
        · decide
        · decide
        · omega
      · have hs1 : f.symm (Sum.inl (pathEdgeOf hf (j, i)).1) = (j, i.succ) := by
          rw [← h2]; exact f.symm_apply_apply _
        have hs2 : f.symm (Sum.inr (pathEdgeOf hf (j, i)).2) = (j, i.castSucc) := by
          rw [← h1]; exact f.symm_apply_apply _
        simp only [col, hs1, hs2, Fin.val_castSucc, Fin.val_succ]
        split_ifs with ha hb
        · omega
        · decide
        · decide
        · omega

open PathComposition

def edgeRelation {m : ℕ} (D : Finset (Em m)) (u v : Vm m ⊕ Vm m) : Prop :=
  ∃ e ∈ D, (u = Sum.inl e.1 ∧ v = Sum.inr e.2) ∨ (u = Sum.inr e.2 ∧ v = Sum.inl e.1)

lemma witnessLower {m : ℕ} {s l t r : Vm m} {D : Finset (Em m)}
    {f : (Fin 2 × Fin (2*m+2)) ≃ (Vm m ⊕ Vm m)} (fit : IsPathWitness s l t r D f) :
    2*(2*m+1) ≤ D.card := by
  classical
  have incl : (Finset.univ : Finset (Fin 2 × Fin (2*m+1))).image (pathEdgeOf fit) ⊆ D := by
    intro e he
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp he
    exact (pathEdgeOf_spec fit j).1
  have h := Finset.card_le_card incl
  rw [Finset.card_image_of_injective _ (pathEdgeOf_injective fit),Finset.card_univ,
    Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at h
  exact h

lemma fromBlock {m : ℕ} {s l t r : Vm m} (ht : t ≠ r) {D : Finset (Em m)}
    (P : Block (Vm m ⊕ Vm m) (edgeRelation D)) (len : P.length = 2*m+2)
    (ent₀ : P.entrance 0 = Sum.inl s) (ent₁ : P.entrance 1 = Sum.inl l)
    (ex₀ : P.exit 0 = Sum.inr t) (ex₁ : P.exit 1 = Sum.inr r)
    (b : Bool) (act : P.step = switch b) (upper : D.card ≤ 2*(2*m+1)) :
    D.card = 2*(2*m+1) ∧ (∃ f, IsPathWitness s l t r D f) ∧ (Good s t D ↔ b = true) := by
  have length' : P.length = (2*m+1)+1 := by omega
  have card : Fintype.card (Vm m ⊕ Vm m) = 2*((2*m+1)+1) := by
    simp [Vm,Fintype.card_sum]
    omega
  obtain ⟨f,ends,walk⟩ := Block.numbered P length' card
  have f₀ : f (0,0) = Sum.inl s := (ends 0).1.trans ent₀
  have f₁ : f (1,0) = Sum.inl l := (ends 1).1.trans ent₁
  have end₀ : f (0,Fin.last (2*m+1)) = if b then Sum.inr r else Sum.inr t := by
    rw [(ends 0).2,act]
    cases b <;> simp [switch,ex₀,ex₁]
  have end₁ : f (1,Fin.last (2*m+1)) = if b then Sum.inr t else Sum.inr r := by
    rw [(ends 1).2,act]
    cases b <;> simp [switch,ex₀,ex₁]
  have fit : IsPathWitness s l t r D f := by
    refine ⟨f₀,f₁,?_,walk⟩
    cases b
    · exact Or.inl ⟨end₀,end₁⟩
    · exact Or.inr ⟨end₀,end₁⟩
  have dcard := Nat.le_antisymm upper (witnessLower fit)
  refine ⟨dcard,⟨f,fit⟩,?_⟩
  rw [good_iff_crossed ht dcard fit,end₀]
  cases b <;> simp [ht]

end TreeSource3090.PathFrame

namespace TreeSource3090.Placement

open Finset Equiv
open TreeSource3090.PathComposition

variable {n q g k pad : ℕ}
variable {bank : Fin n × Fin n → Fin q} {src dst : Fin g → Fin q}
variable {pinL pinR : Fin 2 ↪ Fin n} {keyL keyR : Fin 2 ↪ Fin pad}

def cfgEdges (L : (Placed (k:=k) bank src dst pinL pinR keyL keyR)) (extra : Edges n) (p : Fin g → Perm (Fin k))
    (xy : Fin g → PairQuery (Fin k)) : Edges n :=
  extra ∪ univ.biUnion (fun i : Fin g => staticBlock L i ∪ sendBlock L i (p i) ∪ receiveBlock L i (xy i))

def edgeRel (D : Edges n) (u v : Fin n ⊕ Fin n) : Prop :=
  ∃ e ∈ D, (u = Sum.inl e.1 ∧ v = Sum.inr e.2) ∨ (u = Sum.inr e.2 ∧ v = Sum.inl e.1)

lemma tileInjective (L : (Placed (k:=k) bank src dst pinL pinR keyL keyR)) (p : Fin g → Perm (Fin k)) (i : Fin g) (j : Fin k) :
    Function.Injective (physical L i (p i) j) := by
  intro u v eq
  exact congrArg (fun w : Fin g × Fin k × LocalVertex => w.2.2) (allPlaces_inj L p
    (a₁:=(i,j,u)) (a₂:=(i,j,v)) eq)

lemma traceChain (L : (Placed (k:=k) bank src dst pinL pinR keyL keyR)) (extra : Edges n) (p : Fin g → Perm (Fin k))
    (xy : Fin g → PairQuery (Fin k)) (i : Fin g) (j : Fin k) (b : Fin 2) :
    ((trace ((xy i).1 j) ((xy i).2 (p i j)) b).map (physical L i (p i) j)).IsChain
      (edgeRel (cfgEdges L extra p xy)) := by
  refine List.isChain_map_of_isChain (physical L i (p i) j) ?_ (localChain _ _ b)
  intro u v h
  obtain ⟨e,he,ord|ord⟩ := h
  all_goals
    refine ⟨physicalEdge L i (p i) j e, ?_, ?_⟩
    · exact mem_union_right _ (mem_biUnion.mpr
          ⟨i,mem_univ _,recipe_mem L i (p i) j (xy i) e he⟩)
  · exact Or.inl ⟨by rw [ord.1];rfl, by rw [ord.2];rfl⟩
  · exact Or.inr ⟨by rw [ord.1];rfl, by rw [ord.2];rfl⟩

lemma terminalMap (L : (Placed (k:=k) bank src dst pinL pinR keyL keyR)) (i : Fin g) (p : Perm (Fin k)) (j : Fin k) (b : Fin 2) :
    physical L i p j (localEntry b) = physical L i 1 j (localEntry b) ∧
    physical L i p j (localExit b) = physical L i 1 j (localExit b) := by
  fin_cases b <;> exact ⟨rfl,rfl⟩

lemma localStep_eq (x y : Bool) (b : Fin 2) : exitIndex x y b = switch (x && y) b := by
  cases x <;> cases y <;> fin_cases b <;> decide +kernel

def tile (L : (Placed (k:=k) bank src dst pinL pinR keyL keyR)) (extra : Edges n) (p : Fin g → Perm (Fin k))
    (xy : Fin g → PairQuery (Fin k)) (i : Fin g) (j : Fin k) :
    Block (Fin n ⊕ Fin n) (edgeRel (cfgEdges L extra p xy)) where
  length := 36
  path b := (trace ((xy i).1 j) ((xy i).2 (p i j)) b).map (physical L i (p i) j)
  length_eq b := by rw [List.length_map]; exact ((localRoutes _ _).2.2 b).1
  together := by
    rw [←List.map_append]
    exact ((localRoutes _ _).1.1).map (tileInjective L p i j)
  chained b := traceChain L extra p xy i j b
  entrance b := physical L i 1 j (localEntry b)
  exit b := physical L i 1 j (localExit b)
  step := switch ((xy i).1 j && (xy i).2 (p i j))
  head_eq b := by
    rw [List.head?_map,((localRoutes _ _).2.2 b).2.2.1,Option.map_some,(terminalMap L i (p i) j b).1]
  last_eq b := by
    rw [List.getLast?_map,((localRoutes _ _).2.2 b).2.2.2,Option.map_some,localStep_eq,
      (terminalMap L i (p i) j _).2]

lemma tileSupport (L : (Placed (k:=k) bank src dst pinL pinR keyL keyR)) (extra : Edges n) (p : Fin g → Perm (Fin k))
    (xy : Fin g → PairQuery (Fin k)) (i : Fin g) (j : Fin k) (v : Fin n ⊕ Fin n)
    (h : v ∈ (tile L extra p xy i j).support) :
    ∃ a : LocalVertex, physical L i (p i) j a=v := by
  obtain ⟨b,hb⟩ := (Block.mem_support _ _).mp h
  obtain ⟨w,_,eq⟩ := List.mem_map.mp hb
  exact ⟨w,eq⟩

lemma tilesDisjoint (L : (Placed (k:=k) bank src dst pinL pinR keyL keyR)) (extra : Edges n) (p : Fin g → Perm (Fin k))
    (xy : Fin g → PairQuery (Fin k)) (ij uv : Fin g × Fin k) (h : ij ≠ uv) :
    Disjoint (tile L extra p xy ij.1 ij.2).support (tile L extra p xy uv.1 uv.2).support := by
  apply disjoint_left.mpr
  intro v h₁ h₂
  obtain ⟨a,ha⟩ := tileSupport L extra p xy _ _ v h₁
  obtain ⟨b,hb⟩ := tileSupport L extra p xy _ _ v h₂
  have eq := allPlaces_inj L p (a₁:=(ij.1,ij.2,a)) (a₂:=(uv.1,uv.2,b)) (ha.trans hb.symm)
  exact h (congrArg (fun w : Fin g × Fin k × LocalVertex => (w.1,w.2.1)) eq)

end TreeSource3090.Placement

namespace TreeSource3090.Protocol

open Finset Equiv

lemma bitSign_false : bitSign false = 1 := by norm_num [bitSign]
lemma bitSign_true : bitSign true = -1 := by norm_num [bitSign]

lemma sign_xor (u v : Bool) : bitSign (u ^^ v) = bitSign u * bitSign v := by
  cases u <;> cases v <;> norm_num [bitSign]

lemma bitSign_inj : Function.Injective bitSign := by
  intro a b h
  cases a <;> cases b <;> norm_num [bitSign] at h <;> rfl

lemma signProd {I : Type} (s : Finset I) (a : I → Bool) :
    ∃ b, ∏ i ∈ s, bitSign (a i) = bitSign b := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨false,by simp [bitSign]⟩
  | insert i s h ih =>
    obtain ⟨b,hb⟩ := ih
    exact ⟨a i ^^ b,by rw [prod_insert h,hb,sign_xor]⟩

lemma signOfAbs (v : ℝ) (h : |v|=1) : ∃ b, bitSign b=v := by
  rcases abs_eq (by norm_num : (0:ℝ)≤1) |>.mp h with h|h
  · exact ⟨false,bitSign_false.trans h.symm⟩
  · exact ⟨true,bitSign_true.trans h.symm⟩

noncomputable def signBit (v : ℝ) : Bool := decide (v = -1)

lemma signBit_right (b : Bool) : signBit (bitSign b) = b := by
  cases b <;> norm_num [signBit,bitSign]

lemma signBit_left (v : ℝ) (h : |v|=1) : bitSign (signBit v)=v := by
  obtain ⟨b,rfl⟩ := signOfAbs v h
  rw [signBit_right]

variable {g k q : ℕ}
abbrev Inputs (P : Fin g → Finset (Perm (Fin k))) :=
  (∀ i, ↥(P i)) × (Fin g → PairQuery (Fin k))

def perm {P : Fin g → Finset (Perm (Fin k))} (a : Inputs P) (i : Fin g) :
    Perm (Fin k) := a.1 i

def blockScore {P : Fin g → Finset (Perm (Fin k))} (a : Inputs P) (i : Fin g) : ℝ :=
  querySign (perm a i) (a.2 i).1 (a.2 i).2

lemma block_abs {P : Fin g → Finset (Perm (Fin k))} (a : Inputs P) (i : Fin g) :
    |blockScore a i|=1 := by simp [blockScore,querySign,Finset.abs_prod,bitSign_abs]

noncomputable def score {P : Fin g → Finset (Perm (Fin k))} (a : Inputs P) : ℝ :=
  ∏ i, blockScore a i

lemma score_abs {P : Fin g → Finset (Perm (Fin k))} (a : Inputs P) :
    |score a|=1 := by simp [score,Finset.abs_prod,block_abs]

def lower (src : Fin g → Fin q) (j : ℕ) (i : Fin g) : Prop := (src i).val < j
def available (src dst : Fin g → Fin q) (j : ℕ) (i : Fin g) : Prop :=
  lower src j i ∧ ¬ lower dst j i

instance (src : Fin g → Fin q) (j : ℕ) : DecidablePred (lower src j) :=
  fun _ => inferInstanceAs (Decidable (_ < _))

instance (src dst : Fin g → Fin q) (j : ℕ) : DecidablePred (available src dst j) :=
  fun _ => inferInstanceAs (Decidable (_ ∧ ¬ _))

lemma avail_eq (src dst : Fin g → Fin q) (j : ℕ) (i : Fin g) :
    available src dst j i ↔ (src i).val < j ∧ j ≤ (dst i).val := by
  simp [available,lower,Nat.not_lt]

def window (src dst : Fin g → Fin q) (j : ℕ) : Finset (Fin g) :=
  univ.filter (available src dst j)

lemma in_window (src dst : Fin g → Fin q) (j : ℕ) (i : Fin g) :
    i ∈ window src dst j ↔ available src dst j i := by simp [window]

abbrev PermTuple (P : Fin g → Finset (Perm (Fin k))) (W : Finset (Fin g)) :=
  ∀ i : ↥W, ↥(P i)

def cap (P : Fin g → Finset (Perm (Fin k))) (W : Finset (Fin g)) : ℕ :=
  ∏ i ∈ W, (P i).card

lemma card_permTuple (P : Fin g → Finset (Perm (Fin k))) (W : Finset (Fin g)) :
    Fintype.card (PermTuple P W) = cap P W := by
  classical
  simp only [PermTuple,Fintype.card_pi,Fintype.card_coe,cap]
  exact Finset.prod_coe_sort W (fun i => (P i).card)

lemma queries_card (k : ℕ) : Fintype.card (PairQuery (Fin k)) = 4^k := by
  simp [PairQuery,Fintype.card_prod,Fintype.card_fun,←mul_pow]

lemma inputs_card (P : Fin g → Finset (Perm (Fin k))) :
    Fintype.card (Inputs P) = ∏ i, (4^k*(P i).card) := by
  classical
  simp only [Inputs,Fintype.card_prod,Fintype.card_pi,Fintype.card_coe,Fintype.card_fun,
    queries_card,Fintype.card_fin,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ]
  simp only [Fintype.card_bool,←mul_pow]
  norm_num [Nat.mul_comm]

end TreeSource3090.Protocol

namespace TreeSource3090.Placement

open Finset Equiv Protocol

variable {n q g k pad : ℕ}
variable {bank : Fin n × Fin n → Fin q} {src dst : Fin g → Fin q}
variable {pinL pinR : Fin 2 ↪ Fin n} {keyL keyR : Fin 2 ↪ Fin pad}

def payloadGraph (L : (Placed (k:=k) bank src dst pinL pinR keyL keyR)) (extra : Edges n) (a : Inputs L.perms) : Edges n :=
  cfgEdges L extra (perm a) a.2

lemma filter_view (L : (Placed (k:=k) bank src dst pinL pinR keyL keyR)) (extra : Edges n) (c : Fin q → Prop) [DecidablePred c]
    (a b : Inputs L.perms)
    (hs : ∀ i, c (src i) → a.1 i = b.1 i) (hr : ∀ i, c (dst i) → a.2 i = b.2 i) :
    (payloadGraph L extra a).filter (fun e => c (bank e)) =
      (payloadGraph L extra b).filter (fun e => c (bank e)) := by
  have incl (a b : Inputs L.perms) (hs : ∀ i, c (src i) → a.1 i = b.1 i)
      (hr : ∀ i, c (dst i) → a.2 i = b.2 i) :
      (payloadGraph L extra a).filter (fun e => c (bank e)) ⊆
        (payloadGraph L extra b).filter (fun e => c (bank e)) := by
    intro e h
    obtain ⟨mem,bc⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨?_,bc⟩
    rcases mem_union.mp mem with fix|var
    · exact mem_union_left _ fix
    · obtain ⟨i,_,hi⟩ := mem_biUnion.mp var
      refine mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ i,?_⟩)
      rcases mem_union.mp hi with save|rec
      · rcases mem_union.mp save with static|s
        · exact mem_union_left _ (mem_union_left _ static)
        · have hc := hs i (send_bank L i (perm a i) (a.1 i).property s ▸ bc)
          exact mem_union_left _ (mem_union_right _ (show e ∈ sendBlock L i (perm b i) by simpa only [perm,hc] using s))
      · have hc := hr i (receive_bank L i _ rec ▸ bc)
        exact mem_union_right _ (hc ▸ rec)
  exact Subset.antisymm (incl a b hs hr) (incl b a (fun i h=> (hs i h).symm) (fun i h=> (hr i h).symm))

lemma sender_in_graph (L : (Placed (k:=k) bank src dst pinL pinR keyL keyR)) (extra : Edges n)
    (extraFree : ∀ i j h a b, mark L i j h a b ∉ extra)
    (a : Inputs L.perms) (i : Fin g) (j h : Fin k) :
    mark L i j h (.inl 0) (.inl 0) ∈ payloadGraph L extra a ↔ h=perm a i j := by
  constructor
  · intro e
    rcases mem_union.mp e with ext|e
    · exact (extraFree i j h _ _ ext).elim
    obtain ⟨u,_,hu⟩ := mem_biUnion.mp e
    rcases mem_union.mp hu with fixedOrSent|receive
    · rcases mem_union.mp fixedOrSent with fixed|send
      · exact (mark_not_static L i u j h _ _ (notFixedSender 0) fixed).elim
      · obtain ⟨rfl,h⟩ := (markerSender L i u _ j h).mp send
        exact h
    · obtain ⟨v,s,b,eq⟩ := termReceive L receive
      cases (slot_eq L eq).2.2.2.1
  · intro e
    exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,
      mem_union_left _ (mem_union_right _ ((markerSender L i i _ j h).mpr ⟨rfl,e⟩))⟩)

lemma receiver_in_graph (L : (Placed (k:=k) bank src dst pinL pinR keyL keyR)) (extra : Edges n)
    (extraFree : ∀ i j h a b, mark L i j h a b ∉ extra)
    (a : Inputs L.perms) (i : Fin g) (j : Fin k) (s : Fin 5) :
    mark L i j j (.inr (s,false)) (.inr (s,true)) ∈ payloadGraph L extra a ↔
      (if s=Fin.last 4 then (a.2 i).2 j else (a.2 i).1 j)=true := by
  constructor
  · intro e
    rcases mem_union.mp e with ext|e
    · exact (extraFree i j j _ _ ext).elim
    obtain ⟨u,_,hu⟩ := mem_biUnion.mp e
    rcases mem_union.mp hu with fixedOrSent|receive
    · rcases mem_union.mp fixedOrSent with fixed|send
      · exact (mark_not_static L i u j j _ _ (notFixedSwitch s false true) fixed).elim
      · obtain ⟨v,_,hv⟩ := mem_biUnion.mp send
        obtain ⟨e,he,eq⟩ := mem_image.mp hv
        obtain ⟨t,rfl⟩ := everySend e (List.mem_toFinset.mp he)
        rw [senderForm] at eq
        cases (slot_eq L eq).2.2.2.1
    · obtain ⟨rfl,h⟩ := (markerReceive L i u _ j s).mp receive
      exact h
  · intro e
    exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,
      mem_union_right _ ((markerReceive L i i _ j s).mpr ⟨rfl,e⟩)⟩)

lemma sender_decode (L : (Placed (k:=k) bank src dst pinL pinR keyL keyR)) (extra : Edges n)
    (extraFree : ∀ i j h a b, mark L i j h a b ∉ extra)
    (a b : Inputs L.perms) (i : Fin g)
    (same : (payloadGraph L extra a).filter (fun e => bank e = src i) =
      (payloadGraph L extra b).filter (fun e => bank e = src i)) : a.1 i = b.1 i := by
  apply Subtype.ext
  apply Equiv.ext
  intro j
  let e := mark L i j (perm a i j) (.inl 0) (.inl 0)
  have sm : e ∈ sendBlock L i (perm a i) := (markerSender L i i _ _ _).mpr ⟨rfl,rfl⟩
  have ec := send_bank L i (perm a i) (a.1 i).property sm
  have mem : e ∈ (payloadGraph L extra a).filter (fun e => bank e = src i) :=
    mem_filter.mpr ⟨(sender_in_graph L extra extraFree a i j _).mpr rfl,ec⟩
  rw [same] at mem
  exact (sender_in_graph L extra extraFree b i j _).mp ((mem_filter.mp mem).1)

lemma receiver_decode (L : (Placed (k:=k) bank src dst pinL pinR keyL keyR)) (extra : Edges n)
    (extraFree : ∀ i j h a b, mark L i j h a b ∉ extra)
    (a b : Inputs L.perms) (i : Fin g)
    (same : (payloadGraph L extra a).filter (fun e => bank e = dst i) =
      (payloadGraph L extra b).filter (fun e => bank e = dst i)) : a.2 i = b.2 i := by
  have entry (j : Fin k) (s : Fin 5) :
      (if s=Fin.last 4 then (a.2 i).2 j else (a.2 i).1 j) =
      (if s=Fin.last 4 then (b.2 i).2 j else (b.2 i).1 j) := by
    let e := mark L i j j (.inr (s,false)) (.inr (s,true))
    have es : bank e=dst i := L.rect i j s false true
    have common : e ∈ payloadGraph L extra a ↔ e ∈ payloadGraph L extra b := by
      have reform (x : Inputs L.perms) : e ∈ (payloadGraph L extra x).filter
          (fun e => bank e=dst i) ↔ e ∈ payloadGraph L extra x := by simp [es]
      rw [←reform a,←reform b,same]
    have hit := (receiver_in_graph L extra extraFree a i j s).symm.trans
      (common.trans (receiver_in_graph L extra extraFree b i j s))
    exact Bool.eq_iff_iff.mpr hit
  apply Prod.ext
  · funext j
    have h := entry j 0
    exact h
  · funext j
    have h := entry j (Fin.last 4)
    simpa only [ite_true] using h

lemma graph_inj (L : (Placed (k:=k) bank src dst pinL pinR keyL keyR)) (extra : Edges n)
    (extraFree : ∀ i j h a b, mark L i j h a b ∉ extra) :
    Function.Injective (payloadGraph L extra) := by
  intro a b h
  exact Prod.ext (funext fun i => sender_decode L extra extraFree a b i (by rw [h]))
    (funext fun i => receiver_decode L extra extraFree a b i (by rw [h]))

end TreeSource3090.Placement

namespace TreeSource3090.Placement

open Finset Equiv
open TreeSource3090.PathComposition

variable {n q g k a d : ℕ}
variable {bank : Fin n × Fin n → Fin q} {src dst : Fin g → Fin q}
variable {pinL pinR : Fin 2 ↪ Fin n}

def leadKey (a : ℕ) : (Fin 2 × Fin (a+1)) ↪ Fin (2*(a+2)) :=
  finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb (by omega))

def trailKey (a : ℕ) : Fin 2 ↪ Fin (2*(a+2)) :=
  ⟨fun b => ⟨2*(a+1)+b.val,by have := b.isLt; omega⟩,
    fun b c h => Fin.ext (by have z := congrArg Fin.val h; dsimp at z; omega)⟩

def firstPinKey (a : ℕ) : Fin 2 ↪ Fin (2*(a+2)) :=
  ⟨fun b => leadKey a (b,0),fun _ _ h => congrArg Prod.fst (Function.Embedding.injective _ h)⟩


lemma leadTrail (a : ℕ) (u : Fin 2 × Fin (a+1)) (b : Fin 2) :
    leadKey a u ≠ trailKey a b := by
  intro h
  have lt := (finProdFinEquiv u).isLt
  have he := congrArg Fin.val h
  change (finProdFinEquiv u).val = 2*(a+1)+b.val at he
  omega

def enterLeft (b : Fin 2) : LocalLeft := if b=0 then 1 else 0
def leaveRight (b : Fin 2) : LocalRight := if b=0 then 18 else 19

lemma localEnds (b : Fin 2) :
    localEntry b = .inl (enterLeft b) ∧ localExit b = .inr (leaveRight b) := by
  fin_cases b <;> exact ⟨rfl,rfl⟩

lemma terminalNotSlot (b : Fin 2) (s : LocalSlot) :
    enterLeft b ≠ leftSlot s ∧ leaveRight b ≠ rightSlot s := by
  revert b s
  decide +kernel

def coordAt (width : g*k=d+1) : Fin (d+1) ≃ Fin g × Fin k :=
  (finCongr width.symm).trans finProdFinEquiv.symm

def entryAt (L : (Placed (k:=k) bank src dst pinL pinR (firstPinKey a) (trailKey a))) (width : g*k=d+1) (i : Fin (d+1)) (b : Fin 2) : Fin n :=
  leftAt L (coordAt width i).1 (coordAt width i).2 (enterLeft b)

def exitAt (L : (Placed (k:=k) bank src dst pinL pinR (firstPinKey a) (trailKey a))) (width : g*k=d+1) (i : Fin (d+1)) (b : Fin 2) : Fin n :=
  rightAt L (coordAt width i).1 (coordAt width i).2 (leaveRight b)

def leadPad (a : ℕ) (e : Key g k (2*(a+2)) ≃ Fin n) : Pads n a :=
  (leadKey a).trans (Function.Embedding.inr.trans e.toEmbedding)

def trailPad (a : ℕ) (e : Key g k (2*(a+2)) ≃ Fin n) : Pads n 0 :=
  ⟨fun t => e (.inr (trailKey a t.1)),by
    intro t u h
    apply Prod.ext ((trailKey a).injective (Sum.inr.inj (e.injective h)))
    exact Fin.ext (by have := t.2.isLt; have := u.2.isLt; omega)⟩

def leadStraight (L : (Placed (k:=k) bank src dst pinL pinR (firstPinKey a) (trailKey a))) : Edges n :=
  univ.image (fun u : Fin 2 × Fin (a+1) => (leadPad a L.left u,leadPad a L.right u))

def leadCross (L : (Placed (k:=k) bank src dst pinL pinR (firstPinKey a) (trailKey a))) : Edges n :=
  univ.image (fun u : Fin 2 × Fin a =>
    (leadPad a L.left (u.1,u.2.succ),leadPad a L.right (u.1,u.2.castSucc)))

def intoTiles (L : (Placed (k:=k) bank src dst pinL pinR (firstPinKey a) (trailKey a))) (width : g*k=d+1) : Edges n :=
  univ.image (fun b : Fin 2 => (entryAt L width 0 b,leadPad a L.right (b,Fin.last a)))

def betweenTiles (L : (Placed (k:=k) bank src dst pinL pinR (firstPinKey a) (trailKey a))) (width : g*k=d+1) : Edges n :=
  univ.image (fun u : Fin 2 × Fin d =>
    (entryAt L width u.2.succ u.1,exitAt L width u.2.castSucc u.1))

def outOfTiles (L : (Placed (k:=k) bank src dst pinL pinR (firstPinKey a) (trailKey a))) (width : g*k=d+1) : Edges n :=
  univ.image (fun b : Fin 2 => (trailPad a L.left (b,0),exitAt L width (Fin.last d) b))

def trailStraight (L : (Placed (k:=k) bank src dst pinL pinR (firstPinKey a) (trailKey a))) : Edges n :=
  univ.image (fun b : Fin 2 => (trailPad a L.left (b,0),trailPad a L.right (b,0)))

def extras (L : (Placed (k:=k) bank src dst pinL pinR (firstPinKey a) (trailKey a))) (width : g*k=d+1) : Edges n :=
  leadStraight L ∪ (leadCross L ∪ (intoTiles L width ∪
    (betweenTiles L width ∪ (outOfTiles L width ∪ trailStraight L))))

lemma markedOutside (L : (Placed (k:=k) bank src dst pinL pinR (firstPinKey a) (trailKey a))) (width : g*k=d+1)
    (i : Fin g) (j h : Fin k) (u v : LocalSlot) : mark L i j h u v ∉ extras L width := by
  intro H
  rcases mem_union.mp H with H|H
  · obtain ⟨b,_,e⟩ := mem_image.mp H
    cases L.left.injective (congrArg Prod.fst e)
  rcases mem_union.mp H with H|H
  · obtain ⟨b,_,e⟩ := mem_image.mp H
    cases L.left.injective (congrArg Prod.fst e)
  rcases mem_union.mp H with H|H
  · obtain ⟨b,_,e⟩ := mem_image.mp H
    cases L.right.injective (congrArg Prod.snd e)
  rcases mem_union.mp H with H|H
  · obtain ⟨⟨b,z⟩,_,e⟩ := mem_image.mp H
    exact (terminalNotSlot b u).1 (leftKey_eq L (congrArg Prod.fst e)).2.2
  rcases mem_union.mp H with H|H
  · obtain ⟨b,_,e⟩ := mem_image.mp H
    cases L.left.injective (congrArg Prod.fst e)
  · obtain ⟨b,_,e⟩ := mem_image.mp H
    cases L.left.injective (congrArg Prod.fst e)

end TreeSource3090.Placement

namespace TreeSource3090.Placement

open Finset Equiv Protocol
open TreeSource3090.PathComposition

variable {n q g k a d : ℕ}
variable {bank : Fin n × Fin n → Fin q} {src dst : Fin g → Fin q}
variable {pinL pinR : Fin 2 ↪ Fin n}

lemma forwardEdge {D : Edges n} {e : Fin n × Fin n} (h : e ∈ D) :
    edgeRel D (Sum.inl e.1) (Sum.inr e.2) := ⟨e,h,Or.inl ⟨rfl,rfl⟩⟩

lemma backwardEdge {D : Edges n} {e : Fin n × Fin n} (h : e ∈ D) :
    edgeRel D (Sum.inr e.2) (Sum.inl e.1) := ⟨e,h,Or.inr ⟨rfl,rfl⟩⟩

abbrev BlockFor (L : (Placed (k:=k) bank src dst pinL pinR (firstPinKey a) (trailKey a))) (w : g*k=d+1) (p : Inputs L.perms) :=
  Block (Fin n ⊕ Fin n) (edgeRel (payloadGraph L (extras L w) p))

def graphLead (L : (Placed (k:=k) bank src dst pinL pinR (firstPinKey a) (trailKey a))) (w : g*k=d+1) (p : Inputs L.perms) : BlockFor L w p :=
  padBlock (leadPad a L.left) (leadPad a L.right)
    (fun b j => forwardEdge (mem_union_left _ (mem_union_left _ (mem_image_of_mem _ (mem_univ (b,j))))))
    (fun b j => backwardEdge (mem_union_left _
      (mem_union_right _ (mem_union_left _ (mem_image_of_mem _ (mem_univ (b,j)))))))

def graphTrail (L : (Placed (k:=k) bank src dst pinL pinR (firstPinKey a) (trailKey a))) (w : g*k=d+1) (p : Inputs L.perms) : BlockFor L w p :=
  padBlock (trailPad a L.left) (trailPad a L.right)
    (fun b j => forwardEdge (mem_union_left _
      (mem_union_right _ (mem_union_right _ (mem_union_right _
        (mem_union_right _ (mem_union_right _ (mem_image_of_mem _ (mem_univ b)))))))))
    (fun _ j => j.elim0)

def graphTile (L : (Placed (k:=k) bank src dst pinL pinR (firstPinKey a) (trailKey a))) (w : g*k=d+1) (p : Inputs L.perms) (i : Fin (d+1)) :
    BlockFor L w p :=
  tile L (extras L w) (perm p) p.2 (coordAt w i).1 (coordAt w i).2

lemma tileEntrance (L : (Placed (k:=k) bank src dst pinL pinR (firstPinKey a) (trailKey a))) (w : g*k=d+1) (p : Inputs L.perms) (i : Fin (d+1)) (b : Fin 2) :
    (graphTile L w p i).entrance b = Sum.inl (entryAt L w i b) := by
  change physical L _ _ _ (localEntry b) = _
  rw [(localEnds b).1]
  fin_cases b <;> rfl

lemma tileExit (L : (Placed (k:=k) bank src dst pinL pinR (firstPinKey a) (trailKey a))) (w : g*k=d+1) (p : Inputs L.perms) (i : Fin (d+1)) (b : Fin 2) :
    (graphTile L w p i).exit b = Sum.inr (exitAt L w i b) := by
  change physical L _ _ _ (localExit b) = _
  rw [(localEnds b).2]
  fin_cases b <;> rfl

lemma enterTiles (L : (Placed (k:=k) bank src dst pinL pinR (firstPinKey a) (trailKey a))) (w : g*k=d+1) (p : Inputs L.perms) :
    Block.connected (graphLead L w p) (graphTile L w p 0) := by
  intro b
  rw [tileEntrance]
  exact backwardEdge (mem_union_left _
    (mem_union_right _ (mem_union_right _ (mem_union_left _ (mem_image_of_mem _ (mem_univ b))))))

lemma linkTiles (L : (Placed (k:=k) bank src dst pinL pinR (firstPinKey a) (trailKey a))) (w : g*k=d+1) (p : Inputs L.perms) (j : Fin d) :
    Block.connected (graphTile L w p j.castSucc) (graphTile L w p j.succ) := by
  intro b
  rw [tileExit,tileEntrance]
  exact backwardEdge (mem_union_left _
    (mem_union_right _ (mem_union_right _ (mem_union_right _
      (mem_union_left _ (mem_image_of_mem _ (mem_univ (b,j))))))))

lemma leaveTiles (L : (Placed (k:=k) bank src dst pinL pinR (firstPinKey a) (trailKey a))) (w : g*k=d+1) (p : Inputs L.perms) :
    Block.connected (graphTile L w p (Fin.last d)) (graphTrail L w p) := by
  intro b
  rw [tileExit]
  exact backwardEdge (mem_union_left _
    (mem_union_right _ (mem_union_right _ (mem_union_right _
      (mem_union_right _ (mem_union_left _ (mem_image_of_mem _ (mem_univ b))))))))

lemma byPadSupport {u : ℕ} {R : (Fin n ⊕ Fin n) → (Fin n ⊕ Fin n) → Prop}
    (left right : Pads n u) (along across) (x : Fin n ⊕ Fin n)
    (h : x ∈ (padBlock (R:=R) left right along across).support) :
    (∃ z, x = Sum.inl (left z)) ∨ (∃ z, x = Sum.inr (right z)) := by
  obtain ⟨b,hb⟩ := (Block.mem_support _ _).mp h
  obtain ⟨i,hi⟩ := List.mem_ofFn.mp hb
  change padPoint left right b i = x at hi
  by_cases par : (i : ℕ) % 2=0
  · exact Or.inl ⟨_,(by simpa only [padPoint,par,ite_true] using hi.symm)⟩
  · exact Or.inr ⟨_,(by simpa only [padPoint,par,ite_false] using hi.symm)⟩

lemma tileSeparateLead (L : (Placed (k:=k) bank src dst pinL pinR (firstPinKey a) (trailKey a))) (w : g*k=d+1) (p : Inputs L.perms) (i : Fin (d+1)) :
    Block.separate (graphTile L w p i) (graphLead L w p) := by
  apply disjoint_left.mpr
  intro v ht hl
  obtain ⟨u,hu⟩ := tileSupport L _ _ _ _ _ _ ht
  have hp := byPadSupport (leadPad a L.left) (leadPad a L.right) _ _ v hl
  cases u <;> rcases hp with ⟨z,rfl⟩|⟨z,rfl⟩
  · cases L.left.injective (Sum.inl.inj hu)
  · cases hu
  · cases hu
  · cases L.right.injective (Sum.inr.inj hu)

lemma tileSeparateTrail (L : (Placed (k:=k) bank src dst pinL pinR (firstPinKey a) (trailKey a))) (w : g*k=d+1) (p : Inputs L.perms) (i : Fin (d+1)) :
    Block.separate (graphTile L w p i) (graphTrail L w p) := by
  apply disjoint_left.mpr
  intro v ht hl
  obtain ⟨u,hu⟩ := tileSupport L _ _ _ _ _ _ ht
  have hp := byPadSupport (trailPad a L.left) (trailPad a L.right) _ _ v hl
  cases u <;> rcases hp with ⟨z,rfl⟩|⟨z,rfl⟩
  · cases L.left.injective (Sum.inl.inj hu)
  · cases hu
  · cases hu
  · cases L.right.injective (Sum.inr.inj hu)

lemma padSeparate (L : (Placed (k:=k) bank src dst pinL pinR (firstPinKey a) (trailKey a))) (w : g*k=d+1) (p : Inputs L.perms) :
    Block.separate (graphLead L w p) (graphTrail L w p) := by
  apply disjoint_left.mpr
  intro v ha hb
  have ha' := byPadSupport (leadPad a L.left) (leadPad a L.right) _ _ v ha
  have hb' := byPadSupport (trailPad a L.left) (trailPad a L.right) _ _ v hb
  rcases ha' with ⟨u,rfl⟩|⟨u,rfl⟩ <;> rcases hb' with ⟨z,h⟩|⟨z,h⟩
  · exact leadTrail a u z.1 (Sum.inr.inj (L.left.injective (Sum.inl.inj h)))
  · cases h
  · cases h
  · exact leadTrail a u z.1 (Sum.inr.inj (L.right.injective (Sum.inr.inj h)))

end TreeSource3090.Placement

namespace TreeSource3090.Protocol

open Finset Equiv

variable {E : Type} [Fintype E] [DecidableEq E] {g k q : ℕ}

structure StreamRep (P : Fin g → Finset (Perm (Fin k))) (bank : E → Fin q)
    (src dst : Fin g → Fin q) where
  encode : Inputs P ↪ Finset E
  order : ∀ i, src i < dst i
  view : ∀ (c : Fin q → Prop) [DecidablePred c] (a b : Inputs P),
    (∀ i, c (src i) → a.1 i = b.1 i) → (∀ i, c (dst i) → a.2 i = b.2 i) →
    (encode a).filter (fun e => c (bank e)) = (encode b).filter (fun e => c (bank e))
  sender : ∀ a b i, (encode a).filter (fun e => bank e=src i) =
    (encode b).filter (fun e => bank e=src i) → a.1 i=b.1 i
  receiver : ∀ a b i, (encode a).filter (fun e => bank e=dst i) =
    (encode b).filter (fun e => bank e=dst i) → a.2 i=b.2 i

variable {P : Fin g → Finset (Perm (Fin k))} {bank : E → Fin q} {src dst : Fin g → Fin q}

def pastEdges (bank : E → Fin q) (j : ℕ) : Finset E :=
  univ.filter (fun e => (bank e).val < j)

lemma firstPart (R : StreamRep P bank src dst) (j : ℕ) (a b : Inputs P)
    (hs : ∀ i, lower src j i → a.1 i=b.1 i) (hr : ∀ i, lower dst j i → a.2 i=b.2 i) :
    R.encode a ∩ pastEdges bank j = R.encode b ∩ pastEdges bank j := by
  have eq (v : Inputs P) : R.encode v ∩ pastEdges bank j =
      (R.encode v).filter (fun e => (bank e).val < j) := by ext e; simp [pastEdges]
  rw [eq,eq]
  exact R.view (fun s => s.val<j) a b hs hr

lemma secondPart (R : StreamRep P bank src dst) (j : ℕ) (a b : Inputs P)
    (hs : ∀ i, ¬ lower src j i → a.1 i=b.1 i) (hr : ∀ i, ¬ lower dst j i → a.2 i=b.2 i) :
    R.encode a \ pastEdges bank j = R.encode b \ pastEdges bank j := by
  have eq (v : Inputs P) : R.encode v \ pastEdges bank j =
      (R.encode v).filter (fun e => ¬ (bank e).val < j) := by ext e; simp [pastEdges]
  rw [eq,eq]
  exact R.view (fun s => ¬ s.val<j) a b hs hr

def completed (dst : Fin g → Fin q) (j : ℕ) : Finset (Fin g) := univ.filter (lower dst j)

def levels (dst : Fin g → Fin q) (j : ℕ) : ℕ :=
  if ∃ i, lower dst j i then 2 else 1

abbrev Level (dst : Fin g → Fin q) (j : ℕ) := {b : Bool // (∃ i, lower dst j i) ∨ b=false}

lemma level_card (dst : Fin g → Fin q) (j : ℕ) :
    Fintype.card (Level dst j) = levels dst j := by
  classical
  by_cases h : ∃ i, lower dst j i
  · rw [levels,if_pos h]
    exact Fintype.card_congr
      ⟨Subtype.val,fun b=>⟨b,Or.inl h⟩,fun _=>rfl,fun _=>rfl⟩
  · rw [levels,if_neg h]
    letI : Unique (Level dst j) := {
      default := ⟨false,Or.inr rfl⟩,
      uniq b := Subtype.ext (b.property.resolve_left h) }
    exact Fintype.card_unique

abbrev Memory (P : Fin g → Finset (Perm (Fin k))) (src dst : Fin g → Fin q) (j : ℕ) :=
  Level dst j × PermTuple P (window src dst j)

lemma memory_card (P : Fin g → Finset (Perm (Fin k))) (src dst : Fin g → Fin q) (j : ℕ) :
    Fintype.card (Memory P src dst j) = levels dst j * cap P (window src dst j) := by
  rw [Fintype.card_prod,level_card,card_permTuple]

noncomputable def sharedScore (W : Finset (Fin g)) (a : Inputs P) : ℝ :=
  ∏ i ∈ W, blockScore a i

lemma shared_abs (W : Finset (Fin g)) (a : Inputs P) : |sharedScore W a|=1 := by
  simp [sharedScore,Finset.abs_prod,block_abs]

noncomputable def stored (P : Fin g → Finset (Perm (Fin k))) (src dst : Fin g → Fin q) (j : ℕ)
    (a : Inputs P) : Memory P src dst j :=
  (⟨signBit (sharedScore (completed dst j) a), by
    by_cases h : ∃ i, lower dst j i
    · exact Or.inl h
    · right
      have hc : completed dst j = ∅ := by
        ext i
        have hi : ¬ lower dst j i := fun p => h ⟨i,p⟩
        simp [completed,hi]
      simp [hc,sharedScore,←bitSign_false,signBit_right]⟩, fun i=>a.1 i)

lemma sameStoredScore {a b : Inputs P} {j : ℕ}
    (h : stored P src dst j a = stored P src dst j b) :
    sharedScore (completed dst j) a = sharedScore (completed dst j) b := by
  have eq := congrArg (fun v : Memory P src dst j => v.1.val) h
  exact (signBit_left _ (shared_abs _ a)).symm.trans
    ((congrArg bitSign eq).trans (signBit_left _ (shared_abs _ b)))

lemma sameStoredPerm {a b : Inputs P} {j : ℕ}
    (h : stored P src dst j a = stored P src dst j b) (i : Fin g)
    (hi : available src dst j i) : a.1 i=b.1 i := by
  exact congrArg (fun v : Memory P src dst j => v.2 ⟨i,(in_window src dst j i).mpr hi⟩) h

end TreeSource3090.Protocol

namespace TreeSource3090.Protocol

open Finset Equiv

variable {E : Type} [Fintype E] [DecidableEq E] {g k q : ℕ}
variable {P : Fin g → Finset (Perm (Fin k))} {bank : E → Fin q} {src dst : Fin g → Fin q}

lemma after_state (R : StreamRep P bank src dst) (j : Fin q) (a b : Inputs P)
    (hist : stored P src dst j.val a = stored P src dst j.val b)
    (same : (R.encode a).filter (fun e => bank e=j) =
      (R.encode b).filter (fun e => bank e=j)) :
    stored P src dst (j.val+1) a = stored P src dst (j.val+1) b := by
  have old_score := sameStoredScore hist
  let current := univ.filter (fun i : Fin g => dst i=j)
  have ij (i : Fin g) : (dst i).val=j.val ↔ dst i=j := Fin.ext_iff.symm
  have split : completed dst (j.val+1) = completed dst j.val ∪ current := by
    ext i
    simp only [completed,current,mem_filter,mem_union,mem_univ,true_and,lower,←ij]
    omega
  have apart : Disjoint (completed dst j.val) current := by
    apply disjoint_left.mpr
    intro i hi hj
    simp only [completed,current,mem_filter,mem_univ,true_and,lower,←ij] at hi hj
    omega
  have completedNow (i : Fin g) (hc : dst i=j) : available src dst j.val i := by
    have order := R.order i
    change (src i).val < (dst i).val at order
    simp [available,lower,hc] at order ⊢
    exact order
  have narrow : sharedScore current a = sharedScore current b := by
    apply prod_congr rfl
    intro i hi
    have hc := (mem_filter.mp hi).2
    have read := R.receiver a b i (by rw [hc]; exact same)
    have save := sameStoredPerm hist i (completedNow i hc)
    simp only [blockScore,perm,save,read]
  apply Prod.ext
  · apply Subtype.ext
    change signBit (sharedScore (completed dst (j.val+1)) a) =
      signBit (sharedScore (completed dst (j.val+1)) b)
    congr 1
    unfold sharedScore at old_score narrow ⊢
    rw [split,prod_union apart,prod_union apart,old_score,narrow]
  · funext i
    have hi := (in_window src dst (j.val+1) i).mp i.property
    change a.1 i=b.1 i
    by_cases old : lower src j.val i
    · apply sameStoredPerm hist i
      exact ⟨old,fun h => hi.2 (h.trans (Nat.lt_succ_self _))⟩
    · have now : src i=j := by
        apply Fin.ext
        have v := hi.1
        unfold lower at old v
        omega
      exact R.sender a b i (by rw [now]; exact same)

noncomputable def stateNumber (P : Fin g → Finset (Perm (Fin k))) (src dst : Fin g → Fin q)
    (j : ℕ) (a : Inputs P) : ℕ :=
  (Fintype.equivFin (Memory P src dst j) (stored P src dst j a)).val

lemma number_inj {j : ℕ} {a b : Inputs P}
    (same : stateNumber P src dst j a = stateNumber P src dst j b) :
    stored P src dst j a = stored P src dst j b := by
  exact (Fintype.equivFin _).injective (Fin.ext same)

lemma number_small (j : ℕ) (a : Inputs P) :
    stateNumber P src dst j a < levels dst j * cap P (window src dst j) := by
  rw [←memory_card]
  exact (Fintype.equivFin (Memory P src dst j) (stored P src dst j a)).isLt

lemma number_zero (a : Inputs P) : stateNumber P src dst 0 a = 0 := by
  have small := number_small (src:=src) (dst:=dst) 0 a
  have win : window src dst 0 = ∅ := by ext i; simp [window,available,lower]
  rw [win] at small
  simp [cap,levels,lower] at small
  exact small

lemma finalStored (a : Inputs P) :
    (stored P src dst q a).1.val = signBit (score a) := by
  have all : completed dst q = univ := by
    ext i
    simp [completed,lower,(dst i).isLt]
  simp only [stored,all,sharedScore,score]

lemma makeSweep (R : StreamRep P bank src dst) :
    ∃ (state : ℕ → Finset E → ℕ) (step : Fin q → ℕ → Finset E → ℕ) (read : ℕ → Bool),
      (∀ a, state 0 (R.encode a) = 0) ∧
      (∀ j a, state j (R.encode a) < levels dst j * cap P (window src dst j)) ∧
      (∀ (j : Fin q) a, state (j.val+1) (R.encode a) =
        step j (state j.val (R.encode a)) ((R.encode a).filter (fun e => bank e=j))) ∧
      ∀ a, read (state q (R.encode a)) = signBit (score a) := by
  classical
  let state (j : ℕ) (D : Finset E) :=
    if h : ∃ a, R.encode a=D then stateNumber P src dst j h.choose else 0
  have st (j : ℕ) (a : Inputs P) : state j (R.encode a) = stateNumber P src dst j a := by
    have h : ∃ b, R.encode b=R.encode a := ⟨a,rfl⟩
    dsimp only [state]
    rw [dif_pos h,R.encode.injective h.choose_spec]
  let step (j : Fin q) (v : ℕ) (D : Finset E) :=
    if h : ∃ a, stateNumber P src dst j.val a=v ∧ (R.encode a).filter (fun e => bank e=j)=D
    then stateNumber P src dst (j.val+1) h.choose else 0
  let read (v : ℕ) :=
    if h : ∃ a, stateNumber P src dst q a=v then signBit (score h.choose) else false
  refine ⟨state,step,read,fun a=> (st 0 a).trans (number_zero a),
    fun j a => (st j a).symm ▸ number_small j a,?_,?_⟩
  · intro j a
    rw [st,st]
    have h : ∃ b, stateNumber P src dst j.val b=stateNumber P src dst j.val a ∧
        (R.encode b).filter (fun e => bank e=j)=(R.encode a).filter (fun e => bank e=j) := ⟨a,rfl,rfl⟩
    dsimp only [step]
    rw [dif_pos h]
    exact congrArg (fun mem => (Fintype.equivFin (Memory P src dst (j.val+1)) mem).val)
      ((after_state R j h.choose a (number_inj h.choose_spec.1) h.choose_spec.2).symm)
  · intro a
    rw [st]
    have h : ∃ b, stateNumber P src dst q b=stateNumber P src dst q a := ⟨a,rfl⟩
    dsimp only [read]
    rw [dif_pos h,←finalStored (src:=src) (dst:=dst),←finalStored (src:=src) (dst:=dst)]
    exact congrArg (fun mem : Memory P src dst q => mem.1.val) (number_inj h.choose_spec)

end TreeSource3090.Protocol

namespace TreeSource3090.Placement

open Finset Equiv Protocol
open TreeSource3090.PathComposition

variable {n q g k a d : ℕ}
variable {bank : Fin n × Fin n → Fin q} {src dst : Fin g → Fin q}
variable {pinL pinR : Fin 2 ↪ Fin n}

lemma lastAdded {V : Type} {R : V → V → Prop} (A C : Block V R) (rest : List (Block V R)) :
    Block.lastBlock A (rest ++ [C])=C := by
  induction rest generalizing A with
  | nil => rfl
  | cons B rest ih => exact ih B

lemma effect_append {V : Type} {R : V → V → Prop} (x y : List (Block V R)) :
    Block.effect (x++y) = (Block.effect x).trans (Block.effect y) := by
  induction x with
  | nil => apply Equiv.ext; simp [Block.effect]
  | cons B x ih => simp [Block.effect,ih,Equiv.trans_assoc]

lemma ofFnEffect {V : Type} {R : V → V → Prop} {c : ℕ}
    (f : Fin c → Block V R) (b : Fin c → Bool) (hb : ∀ i, (f i).step=switch (b i)) :
    Block.effect (List.ofFn f) = switch (signBit (∏ i, bitSign (b i))) := by
  induction c with
  | zero => simp [List.ofFn_zero,Block.effect,←bitSign_false,signBit_right,switch]
  | succ c ih =>
    rw [List.ofFn_succ,Block.effect,hb,ih (fun i=>f i.succ) (fun i=>b i.succ) (fun i=>hb i.succ),
      switch_trans,Fin.prod_univ_succ]
    obtain ⟨v,hv⟩ := signProd (univ : Finset (Fin c)) (fun i=>b i.succ)
    rw [hv,signBit_right,←sign_xor,signBit_right]

lemma graph_effect (L : (Placed (k:=k) bank src dst pinL pinR (firstPinKey a) (trailKey a))) (w : g*k=d+1) (p : Inputs L.perms) :
    Block.effect (graphLead L w p :: (List.ofFn (graphTile L w p) ++ [graphTrail L w p])) =
      switch (signBit (score p)) := by
  rw [Block.effect,effect_append,Block.effect,Block.effect]
  change _ = _
  simp only [graphLead,graphTrail,padBlock,Equiv.refl_trans,Equiv.trans_refl]
  let b (i : Fin (d+1)) := (p.2 (coordAt w i).1).1 (coordAt w i).2 &&
    (p.2 (coordAt w i).1).2 (perm p (coordAt w i).1 (coordAt w i).2)
  rw [ofFnEffect _ b (fun _=>rfl)]
  have eq := Fintype.prod_equiv (coordAt w)
    (fun i=>bitSign (b i))
    (fun z : Fin g × Fin k=>bitSign ((p.2 z.1).1 z.2 && (p.2 z.1).2 (perm p z.1 z.2)))
    (fun _=>rfl)
  rw [eq,Fintype.prod_prod_type]
  rfl

theorem canSpan (L : (Placed (k:=k) bank src dst pinL pinR (firstPinKey a) (trailKey a))) (w : g*k=d+1) (p : Inputs L.perms) :
    ∃ B : BlockFor L w p, B.length=36*(d+1)+2*(a+2) ∧
      (∀ b, B.entrance b = Sum.inl (pinL b) ∧ B.exit b = Sum.inr (pinR b)) ∧
      B.step = switch (signBit (score p)) := by
  let tiles := List.ofFn (graphTile L w p)
  have len : tiles.length=d+1 := List.length_ofFn
  have hn : tiles ≠ [] := by intro h; rw [h] at len; simp at len
  have head : tiles.head? = some (graphTile L w p 0) := by
    rw [List.head?_eq_getElem?]
    simp [tiles,List.getElem?_ofFn]
  have last : tiles.getLast? = some (graphTile L w p (Fin.last d)) := by
    rw [List.getLast?_eq_getElem?,len]
    have z : d + 1 - 1 = d := by omega
    rw [z]
    change (List.ofFn (graphTile L w p))[d]? = _
    rw [List.getElem?_ofFn,dif_pos (Nat.lt_succ_self d)]
    rfl
  have tileChain : tiles.IsChain Block.connected :=
    List.isChain_ofFn.mpr (fun i hi => linkTiles L w p ⟨i,by omega⟩)
  have chain : (graphLead L w p :: (tiles ++ [graphTrail L w p])).IsChain Block.connected := by
    apply List.isChain_cons.mpr
    refine ⟨?_,tileChain.append (List.IsChain.singleton _) ?_⟩
    · intro B hB
      rw [List.head?_append_of_ne_nil _ hn,head] at hB
      obtain rfl := Option.mem_some_iff.mp hB
      exact enterTiles L w p
    · intro B hB C hC
      rw [last] at hB
      obtain rfl := Option.mem_some_iff.mp hB
      change C ∈ Option.some (graphTrail L w p) at hC
      obtain rfl := Option.mem_some_iff.mp hC
      exact leaveTiles L w p
  have separateTiles : tiles.Pairwise Block.separate := by
    apply List.pairwise_ofFn.mpr
    intro i j h
    exact tilesDisjoint L _ _ _ _ _ (fun e=>h.ne ((coordAt w).injective e))
  have sep : (graphLead L w p :: (tiles ++ [graphTrail L w p])).Pairwise Block.separate := by
    apply List.pairwise_cons.mpr
    refine ⟨?_,List.pairwise_append.mpr ⟨separateTiles,by simp,?_⟩⟩
    · intro B hB
      rcases List.mem_append.mp hB with ht|ht
      · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
        exact (tileSeparateLead L w p i).symm
      · obtain rfl := List.mem_singleton.mp ht
        exact padSeparate L w p
    · intro B hb C hc
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hb
      obtain rfl := List.mem_singleton.mp hc
      exact tileSeparateTrail L w p i
  obtain ⟨B,hB,enter,leave,step,_⟩ := Block.concatenate (graphLead L w p)
    (tiles ++ [graphTrail L w p]) chain sep
  have lengths : (tiles.map (·.length)).sum=36*(d+1) := by
    dsimp only [tiles]
    rw [List.map_ofFn]
    change (List.ofFn (fun _ : Fin (d+1)=>36)).sum=_
    simp [List.ofFn_const,Nat.mul_comm] <;> omega
  refine ⟨B,?_,?_,step.trans (graph_effect L w p)⟩
  · rw [hB,List.map_cons,List.sum_cons,List.map_append,List.sum_append,lengths]
    change 2*(a+1)+(36*(d+1)+(2+0))=_
    omega
  · intro b
    rw [enter,leave,lastAdded]
    exact ⟨congrArg Sum.inl (L.leftPin b),congrArg Sum.inr (L.rightPin b)⟩

end TreeSource3090.Placement

namespace TreeSource3090.Placement

open Finset Equiv Protocol
open TreeSource3090.PathFrame

variable {n q g k a d : ℕ}
variable {bank : Fin n × Fin n → Fin q} {src dst : Fin g → Fin q}
variable {pinL pinR : Fin 2 ↪ Fin n}

lemma imageCap {A X : Type} [Fintype A] [DecidableEq X] (f : A → X) :
    (univ.image f).card ≤ Fintype.card A :=
  card_image_le.trans_eq card_univ

lemma unionCap {A X : Type} [Fintype A] [DecidableEq X] (F : A → Finset X) (k : ℕ)
    (h : ∀ i, (F i).card≤k) : (univ.biUnion F).card ≤ Fintype.card A * k := by
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ i : A,k := sum_le_sum (fun i _=>h i)
    _ = _ := by simp

lemma extrasCap (L : (Placed (k:=k) bank src dst pinL pinR (firstPinKey a) (trailKey a))) (w : g*k=d+1) :
    (extras L w).card ≤ 4*(a+1)+2*d+4 := by
  have l₀ : (leadStraight L).card ≤ 2*(a+1) :=
    (imageCap _).trans_eq (by simp [Fintype.card_prod])
  have l₁ : (leadCross L).card ≤ 2*a :=
    (imageCap _).trans_eq (by simp [Fintype.card_prod])
  have in₀ : (intoTiles L w).card ≤ 2 := (imageCap _).trans_eq (by simp)
  have in₁ : (betweenTiles L w).card ≤ 2*d :=
    (imageCap _).trans_eq (by simp [Fintype.card_prod])
  have o₀ : (outOfTiles L w).card ≤ 2 := (imageCap _).trans_eq (by simp)
  have o₁ : (trailStraight L).card ≤ 2 := (imageCap _).trans_eq (by simp)
  have u := card_union_le (leadStraight L)
      (leadCross L ∪ (intoTiles L w ∪ (betweenTiles L w ∪ (outOfTiles L w ∪ trailStraight L))))
  have v := card_union_le (leadCross L)
      (intoTiles L w ∪ (betweenTiles L w ∪ (outOfTiles L w ∪ trailStraight L)))
  have w₀ := card_union_le (intoTiles L w) (betweenTiles L w ∪ (outOfTiles L w ∪ trailStraight L))
  have w₁ := card_union_le (betweenTiles L w) (outOfTiles L w ∪ trailStraight L)
  have z := card_union_le (outOfTiles L w) (trailStraight L)
  change (leadStraight L ∪ (leadCross L ∪ (intoTiles L w ∪
    (betweenTiles L w ∪ (outOfTiles L w ∪ trailStraight L))))).card ≤ _
  omega

lemma localEdgesCap (L : (Placed (k:=k) bank src dst pinL pinR (firstPinKey a) (trailKey a))) (p : Inputs L.perms) (i : Fin g) :
    (staticBlock L i ∪ sendBlock L i (perm p i) ∪ receiveBlock L i (p.2 i)).card ≤ 70*k := by
  have s₀ : (staticBlock L i).card ≤ k*52 := by
    apply (unionCap _ 52 ?_).trans_eq
    · simp
    · intro j
      exact card_image_le.trans ((List.toFinset_card_le (l:=staticLocalEdges)).trans (by decide))
  have s₁ : (sendBlock L i (perm p i)).card ≤ k*8 := by
    apply (unionCap _ 8 ?_).trans_eq
    · simp
    · intro j
      exact card_image_le.trans ((List.toFinset_card_le (l:=senderLocalEdges)).trans (by decide))
  have r₀ : (rowBlock L i (p.2 i).1).card ≤ k*8 :=
    (imageCap _).trans_eq (by simp [Fintype.card_prod,Fintype.card_bool])
  have r₁ : (colBlock L i (p.2 i).2).card ≤ k*2 :=
    (imageCap _).trans_eq (by simp [Fintype.card_prod,Fintype.card_bool])
  have h₀ := card_union_le (staticBlock L i) (sendBlock L i (perm p i))
  have h₁ := card_union_le (rowBlock L i (p.2 i).1) (colBlock L i (p.2 i).2)
  have h₂ := card_union_le (staticBlock L i ∪ sendBlock L i (perm p i)) (receiveBlock L i (p.2 i))
  unfold receiveBlock at h₂ ⊢
  omega

lemma graphCap (L : (Placed (k:=k) bank src dst pinL pinR (firstPinKey a) (trailKey a))) (w : g*k=d+1) (p : Inputs L.perms) :
    (payloadGraph L (extras L w) p).card ≤ 2*(36*(d+1)+2*(a+2))-2 := by
  have h := card_union_le (extras L w)
    (univ.biUnion (fun i : Fin g=>staticBlock L i ∪ sendBlock L i (perm p i) ∪ receiveBlock L i (p.2 i)))
  have c := unionCap _ (70*k) (localEdgesCap L p)
  have e := extrasCap L w
  simp only [Fintype.card_fin] at c
  have eq : g*(70*k)=70*(d+1) := by rw [←w]; ring
  rw [eq] at c
  unfold payloadGraph cfgEdges
  omega

end TreeSource3090.Placement

namespace TreeSource3090.Protocol

open Finset Equiv

variable {E : Type} [Fintype E] [DecidableEq E] {g k q : ℕ}
variable {P : Fin g → Finset (Perm (Fin k))} {bank : E → Fin q} {src dst : Fin g → Fin q}

def zeroQuery (k : ℕ) : PairQuery (Fin k) := (fun _=>false,fun _=>false)

def probe (a b : Fin k) : PairQuery (Fin k) := (fun i=>decide (i=a),fun j=>decide (j=b))

lemma zeroSign (p : Perm (Fin k)) : querySign p (zeroQuery k).1 (zeroQuery k).2=1 := by
  simp [querySign,zeroQuery,bitSign_false]

lemma probeSign (p : Perm (Fin k)) (a b : Fin k) :
    querySign p (probe a b).1 (probe a b).2 = bitSign (decide (p a=b)) := by
  unfold querySign
  rw [prod_eq_single a]
  · simp [probe]
  · intro i _ h
    simp [probe,h,bitSign_false]
  · simp

noncomputable def sample (base : ∀ i, ↥(P i)) (kp : 0<k) (j : ℕ)
    (s : Memory P src dst j) (queries : Fin g → PairQuery (Fin k)) : Inputs P := by
  classical
  let p (i : Fin g) := if h : available src dst j i
    then s.2 ⟨i,(in_window src dst j i).mpr h⟩ else base i
  let atZero : Fin k := ⟨0,kp⟩
  refine (p,fun i => if lower dst j i then ?_ else queries i)
  exact if done : ∃ u, lower dst j u then
    if i=done.choose ∧ s.1.val=true then probe atZero ((p i).val atZero) else zeroQuery k
    else zeroQuery k

lemma sample_perm (base : ∀ i, ↥(P i)) (kp : 0<k) (j : ℕ) (s : Memory P src dst j)
    (xy : Fin g → PairQuery (Fin k)) (i : ↥(window src dst j)) :
    (sample base kp j s xy).1 i=s.2 i := by
  have h := (in_window src dst j i).mp i.property
  simp only [sample,dif_pos h]

lemma samples_before (R : StreamRep P bank src dst) (base : ∀ i, ↥(P i)) (kp : 0<k)
    (j : ℕ) (s : Memory P src dst j) (x y : Fin g → PairQuery (Fin k)) :
    R.encode (sample base kp j s x) ∩ pastEdges bank j =
      R.encode (sample base kp j s y) ∩ pastEdges bank j := by
  apply firstPart R
  · intro i h
    rfl
  · intro i h
    simp only [sample,if_pos h]

lemma samples_after (R : StreamRep P bank src dst) (base : ∀ i, ↥(P i)) (kp : 0<k)
    (j : ℕ) (s t : Memory P src dst j) (x : Fin g → PairQuery (Fin k)) :
    R.encode (sample base kp j s x) \ pastEdges bank j =
      R.encode (sample base kp j t x) \ pastEdges bank j := by
  apply secondPart R
  · intro i h
    have no : ¬ available src dst j i := fun a=> h a.1
    simp only [sample,dif_neg no]
  · intro i h
    simp only [sample,if_neg h]

lemma sample_done (base : ∀ i, ↥(P i)) (kp : 0<k) (j : ℕ) (s : Memory P src dst j)
    (xy : Fin g → PairQuery (Fin k)) :
    sharedScore (completed dst j) (sample base kp j s xy) = bitSign s.1.val := by
  classical
  by_cases has : ∃ i, lower dst j i
  · have hc : has.choose ∈ completed dst j := mem_filter.mpr ⟨mem_univ _,has.choose_spec⟩
    unfold sharedScore
    rw [prod_eq_single has.choose]
    · unfold blockScore
      have b := has.choose_spec
      cases sflag : s.1.val
      · simp [sample,b,has,sflag,zeroSign,bitSign_false]
      · simp [sample,b,has,sflag,perm,probeSign,bitSign_true]
    · intro i hi ne
      have h := (mem_filter.mp hi).2
      simp [blockScore,sample,h,has,ne,zeroSign]
    · exact fun no => (no hc).elim
  · have eq : completed dst j = ∅ := by
      ext i
      have h : ¬ lower dst j i := fun v=>has ⟨i,v⟩
      simp [completed,h]
    have flag : s.1.val=false := s.1.property.resolve_left has
    simp [eq,flag,sharedScore,bitSign_false]

lemma sample_outcome (base : ∀ i, ↥(P i)) (kp : 0<k) (j : ℕ) (s : Memory P src dst j)
    (test : Option (↥(window src dst j) × Fin k × Fin k)) :
    let x (i : Fin g) :=
      match test with
      | none => zeroQuery k
      | some (u,a,b) => if i=u.val then probe a b else zeroQuery k
    score (sample base kp j s x) =
      bitSign s.1.val * (match test with
        | none => 1
        | some (u,a,b) => bitSign (decide ((s.2 u).val a=b))) := by
  classical
  intro x
  let A := sample base kp j s x
  have sp : score A = sharedScore (completed dst j) A *
      sharedScore (univ \ completed dst j) A := by
    unfold score sharedScore
    have eq : univ.filter (fun i => ¬ lower dst j i) = univ \ completed dst j := by
      ext i
      simp [completed]
    rw [←eq]
    exact (Finset.prod_filter_mul_prod_filter_not univ (lower dst j) (blockScore A)).symm
  rw [sp,sample_done]
  congr 1
  cases test with
  | none =>
    apply prod_eq_one
    intro i hi
    have hn : ¬ lower dst j i := by simpa [completed] using (mem_sdiff.mp hi).2
    simp [A,blockScore,sample,hn,x,zeroSign]
  | some t =>
    obtain ⟨i,a,b⟩ := t
    unfold sharedScore
    have hi := ((in_window src dst j i).mp i.property).2
    have mem : i.val ∈ univ \ completed dst j := by simp [completed,hi]
    rw [prod_eq_single i.val]
    · have qp : A.2 i = probe a b := by simp [A,sample,hi,x]
      rw [blockScore,qp,probeSign]
      have pr : A.1 i = s.2 i := sample_perm base kp j s x i
      simp [perm,pr]
    · intro u hu h
      have hn : ¬ lower dst j u := by simpa [completed] using (mem_sdiff.mp hu).2
      simp [A,blockScore,sample,hn,x,h,zeroSign]
    · exact fun no=>(no mem).elim

end TreeSource3090.Protocol

namespace TreeSource3090.Protocol

open Finset Equiv

variable {E : Type} [Fintype E] [DecidableEq E] {g k q : ℕ}
variable {P : Fin g → Finset (Perm (Fin k))} {bank : E → Fin q} {src dst : Fin g → Fin q}
variable {h seeds : ℕ}

def prediction (R : StreamRep P bank src dst) (j : ℕ)
    (msg : Fin seeds → Finset E → Fin h) (out : Fin seeds → Finset E → Fin h → Bool)
    (s : Fin seeds) (a : Inputs P) : Bool :=
  out s (R.encode a \ pastEdges bank j) (msg s (R.encode a ∩ pastEdges bank j))

noncomputable def hits (guess : Fin seeds → Inputs P → Bool) : ℕ :=
  ∑ s, (univ.filter (fun a => guess s a=signBit (score a))).card

noncomputable def probability (guess : Fin seeds → Inputs P → Bool) : ℝ :=
  (hits guess : ℝ) / ((seeds * Fintype.card (Inputs P) : ℕ) : ℝ)

lemma exactProbability [Nonempty (Inputs P)] (sp : 0<seeds)
    (guess : Fin seeds → Inputs P → Bool) (perfect : probability guess=1) :
    ∀ s a, guess s a=signBit (score a) := by
  classical
  have pos : 0<seeds * Fintype.card (Inputs P) := Nat.mul_pos sp Fintype.card_pos
  have ne : ((seeds * Fintype.card (Inputs P) : ℕ) : ℝ) ≠ 0 := by exact_mod_cast pos.ne'
  have eq : hits guess = seeds * Fintype.card (Inputs P) := by
    have hx := (div_eq_iff ne).mp perfect
    rw [one_mul] at hx
    exact_mod_cast hx
  have each (s : Fin seeds) :
      (univ.filter (fun a => guess s a=signBit (score a))).card = Fintype.card (Inputs P) := by
    by_contra hn
    have all : (∑ u : Fin seeds, (univ.filter (fun a => guess u a=signBit (score a))).card) <
      ∑ _u : Fin seeds,Fintype.card (Inputs P) := by
      apply Finset.sum_lt_sum
      · intro u _
        exact card_filter_le _ _
      · exact ⟨s,mem_univ _,lt_of_le_of_ne (card_filter_le _ _) hn⟩
    change hits guess < _ at all
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,eq] at all
    exact (lt_irrefl _ all)
  intro s a
  apply (Finset.card_filter_eq_iff.mp (each s)) a (mem_univ _)

lemma hitSignal (b t : Bool) :
    bitSign b * bitSign t = 2 * (if b=t then (1:ℝ) else 0) - 1 := by
  cases b <;> cases t <;> norm_num [bitSign]

lemma probabilityBias [Nonempty (Inputs P)] (sp : 0<seeds)
    (guess : Fin seeds → Inputs P → Bool) :
    ((∑ s, ∑ a, score a * bitSign (guess s a)) /
        ((seeds * Fintype.card (Inputs P) : ℕ) : ℝ)) = 2*probability guess-1 := by
  classical
  have each (s : Fin seeds) :
      (∑ a, score a * bitSign (guess s a)) =
        2 * ((univ.filter (fun a => guess s a=signBit (score a))).card : ℝ) -
          Fintype.card (Inputs P) := by
    calc
      _ = ∑ a, (2 * (if guess s a=signBit (score a) then (1:ℝ) else 0) - 1) := by
        apply sum_congr rfl
        intro a _
        calc
          _ = bitSign (guess s a) * bitSign (signBit (score a)) := by rw [signBit_left _ (score_abs a),mul_comm]
          _ = _ := hitSignal _ _
      _ = _ := by rw [sum_sub_distrib,←mul_sum,sum_boole]; simp
  simp_rw [each]
  rw [sum_sub_distrib,←mul_sum,←Nat.cast_sum]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,hits,probability,Nat.cast_mul]
  have u : (seeds:ℝ) ≠ 0 := by exact_mod_cast sp.ne'
  have v : (Fintype.card (Inputs P):ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α:=Inputs P)).ne'
  field_simp

theorem exactMessages (R : StreamRep P bank src dst) (base : ∀ i, ↥(P i))
    (kp : 0<k) (sp : 0<seeds) (j : ℕ)
    (msg : Fin seeds → Finset E → Fin h) (out : Fin seeds → Finset E → Fin h → Bool)
    (perfect : probability (prediction R j msg out)=1) :
    levels dst j * cap P (window src dst j) ≤ h := by
  classical
  letI : Nonempty (Inputs P) := ⟨(base,fun _=>zeroQuery k)⟩
  let u : Fin seeds := ⟨0,sp⟩
  let zeros := fun _ : Fin g => zeroQuery k
  let message (s : Memory P src dst j) :=
    msg u (R.encode (sample base kp j s zeros) ∩ pastEdges bank j)
  have inject : Function.Injective message := by
    intro s t eq
    have all (x : Fin g → PairQuery (Fin k)) :
        score (sample base kp j s x) = score (sample base kp j t x) := by
      have predEq : prediction R j msg out u (sample base kp j s x) =
          prediction R j msg out u (sample base kp j t x) := by
        unfold prediction
        rw [samples_after R,samples_before R base kp j s x zeros,samples_before R base kp j t x zeros]
        exact congrArg (out u (R.encode (sample base kp j t x) \ pastEdges bank j)) eq
      have h₁ := exactProbability sp (prediction R j msg out) perfect u (sample base kp j s x)
      have h₂ := exactProbability sp (prediction R j msg out) perfect u (sample base kp j t x)
      have e := h₁.symm.trans (predEq.trans h₂)
      simpa only [signBit_left _ (score_abs _)] using congrArg bitSign e
    have zero := all zeros
    have e₁ := sample_outcome base kp j s none
    have e₂ := sample_outcome base kp j t none
    dsimp only at e₁ e₂
    change score (sample base kp j s (fun _=>zeroQuery k)) = _ at zero
    rw [e₁,e₂,mul_one,mul_one] at zero
    apply Prod.ext (Subtype.ext (bitSign_inj zero))
    funext i
    apply Subtype.ext
    apply Equiv.ext
    intro a
    let b := (s.2 i).val a
    let x := fun j : Fin g => if j=i.val then probe a b else zeroQuery k
    have probed := all x
    have a₁ := sample_outcome base kp j s (some (i,a,b))
    have a₂ := sample_outcome base kp j t (some (i,a,b))
    change score (sample base kp j s x) = _ at a₁
    change score (sample base kp j t x) = _ at a₂
    rw [a₁,a₂,zero] at probed
    have nz : bitSign t.1.val ≠ 0 := by
      cases t.1.val <;> norm_num [bitSign]
    have bEq := bitSign_inj (mul_left_cancel₀ nz probed)
    have yes : decide ((s.2 i).val a=b)=true := decide_eq_true rfl
    have agree : (t.2 i).val a=b := of_decide_eq_true (bEq.symm.trans yes)
    exact agree.symm
  rw [←memory_card,←Fintype.card_fin (n:=h)]
  exact Fintype.card_le_of_injective _ inject

end TreeSource3090.Protocol

namespace TreeSource3090.Protocol

open Finset Equiv

variable {E : Type} [Fintype E] [DecidableEq E] {g k q : ℕ}
variable {P : Fin g → Finset (Perm (Fin k))} {bank : E → Fin q} {src dst : Fin g → Fin q}
variable {h seeds : ℕ}

def splitFn {I : Type} [Fintype I] [DecidableEq I] (W : Finset I) (A : I → Type) :
    (∀ i, A i) ≃ ((∀ i : ↥W, A i) × (∀ i : ↥(Wᶜ), A i)) where
  toFun f := (fun i=>f i,fun i=>f i)
  invFun u i := if h : i∈W then u.1 ⟨i,h⟩ else u.2 ⟨i,Finset.mem_compl.mpr h⟩
  left_inv f := by
    funext i
    by_cases h : i∈W <;> simp [h]
  right_inv u := by
    apply Prod.ext
    · funext i
      simp only [dite_eq_left i.property]
    · funext i
      simp only [dite_eq_right (Finset.mem_compl.mp i.property)]

abbrev LocalQueries (W : Finset (Fin g)) (k : ℕ) :=
  ↥W → PairQuery (Fin k)

abbrev Frozen (P : Fin g → Finset (Perm (Fin k))) (W : Finset (Fin g)) :=
  PermTuple P (Wᶜ) × LocalQueries (Wᶜ) k

def fuse (W : Finset (Fin g)) (z : Frozen P W) (a : PermTuple P W) (b : LocalQueries W k) : Inputs P :=
  ((splitFn W (fun i => ↥(P i))).symm (a,z.1),(splitFn W (fun _ => PairQuery (Fin k))).symm (b,z.2))

def slices (W : Finset (Fin g)) :
    (Fin seeds × Inputs P) ≃ ((Fin seeds × Frozen P W) × (PermTuple P W × LocalQueries W k)) where
  toFun j := let a := splitFn W (fun i => ↥(P i)) j.2.1
             let b := splitFn W (fun _ => PairQuery (Fin k)) j.2.2
             ((j.1,a.2,b.2),(a.1,b.1))
  invFun j := (j.1.1,fuse W j.1.2 j.2.1 j.2.2)
  left_inv j := by simp [fuse]
  right_inv j := by simp [fuse]

def tuplePlace (W : Finset (Fin g)) : PermTuple P W ↪ (↥W → Perm (Fin k)) where
  toFun f i := f i
  inj' := by intro x y h; funext i; exact Subtype.ext (congrFun h i)

noncomputable def frozenScore (W : Finset (Fin g)) (z : Frozen P W) : ℝ :=
  allSign (tuplePlace (Wᶜ) z.1) z.2

lemma frozen_abs (W : Finset (Fin g)) (z : Frozen P W) : |frozenScore W z|=1 := by
  simp [frozenScore,allSign,Finset.abs_prod,querySign,bitSign_abs]

lemma score_fuse (W : Finset (Fin g)) (z : Frozen P W) (a : PermTuple P W) (b : LocalQueries W k) :
    score (fuse W z a b) = allSign (tuplePlace W a) b * frozenScore W z := by
  let A := fuse W z a b
  have eqp := (splitFn W (fun i => ↥(P i))).apply_symm_apply (a,z.1)
  have eqx := (splitFn W (fun _ => PairQuery (Fin k))).apply_symm_apply (b,z.2)
  have a₀ : (fun i : ↥W => A.1 i) = a := congrArg Prod.fst eqp
  have a₁ : (fun i : ↥(Wᶜ) => A.1 i) = z.1 := congrArg Prod.snd eqp
  have b₀ : (fun i : ↥W => A.2 i) = b := congrArg Prod.fst eqx
  have b₁ : (fun i : ↥(Wᶜ) => A.2 i) = z.2 := congrArg Prod.snd eqx
  have h₀ : allSign (tuplePlace W a) b = ∏ i ∈ W, blockScore A i := by
    rw [←Finset.prod_coe_sort]
    apply prod_congr rfl
    intro i _
    change querySign (a i) (b i).1 (b i).2 = blockScore A i
    rw [←congrFun a₀ i,←congrFun b₀ i]
    rfl
  have h₁ : frozenScore W z = ∏ i ∈ Wᶜ, blockScore A i := by
    rw [←Finset.prod_coe_sort]
    apply prod_congr rfl
    intro i _
    change querySign (z.1 i) (z.2 i).1 (z.2 i).2 = blockScore A i
    rw [←congrFun a₁ i,←congrFun b₁ i]
    rfl
  rw [h₀,h₁,prod_mul_prod_compl]
  rfl

lemma fuse_before (R : StreamRep P bank src dst) (j : ℕ)
    (z : Frozen P (window src dst j)) (a : PermTuple P (window src dst j))
    (b c : LocalQueries (window src dst j) k) :
    R.encode (fuse _ z a b) ∩ pastEdges bank j =
      R.encode (fuse _ z a c) ∩ pastEdges bank j := by
  apply firstPart R
  · intro i h
    rfl
  · intro i h
    have no : i ∉ window src dst j := fun y => ((in_window src dst j i).mp y).2 h
    simp only [fuse,splitFn,Equiv.symm_mk,Equiv.coe_fn_mk,dite_eq_right no]

lemma fuse_after (R : StreamRep P bank src dst) (j : ℕ)
    (z : Frozen P (window src dst j)) (a c : PermTuple P (window src dst j))
    (b : LocalQueries (window src dst j) k) :
    R.encode (fuse _ z a b) \ pastEdges bank j =
      R.encode (fuse _ z c b) \ pastEdges bank j := by
  apply secondPart R
  · intro i h
    have no : i ∉ window src dst j := fun y => h ((in_window src dst j i).mp y).1
    simp only [fuse,splitFn,Equiv.symm_mk,Equiv.coe_fn_mk,dite_eq_right no]
  · intro i h
    rfl

end TreeSource3090.Protocol

namespace TreeSource3090.Protocol

open Finset Equiv

variable {E : Type} [Fintype E] [DecidableEq E] {g k q : ℕ}
variable {P : Fin g → Finset (Perm (Fin k))} {bank : E → Fin q} {src dst : Fin g → Fin q}
variable {h seeds : ℕ}

theorem biasMessages (R : StreamRep P bank src dst) (base : ∀ i, ↥(P i)) (sp : 0<seeds) (j : ℕ)
    (msg : Fin seeds → Finset E → Fin h) (out : Fin seeds → Finset E → Fin h → Bool)
    (d : ℕ) (dp : 1≤d) :
    ((2*probability (prediction R j msg out)-1)^2-1/(2:ℝ)^d)*(cap P (window src dst j):ℝ) ≤
      (h:ℝ)*(1+((window src dst j).card:ℝ)*(k:ℝ)^2)^(d-1) := by
  classical
  let W := window src dst j
  let A := PermTuple P W
  let B := LocalQueries W k
  let T := Fin seeds × Frozen P W
  let a₀ : A := fun i=>base i
  let b₀ : B := fun _=>zeroQuery k
  letI : Nonempty A := ⟨a₀⟩
  letI : Nonempty (Inputs P) := ⟨base,fun _=>zeroQuery k⟩
  letI : Nonempty T := ⟨⟨0,sp⟩,fun i=>base i,fun _=>zeroQuery k⟩
  let send (t : T) (a : A) := msg t.1 (R.encode (fuse W t.2 a b₀) ∩ pastEdges bank j)
  let recv (t : T) (u : Fin h) (b : B) :=
    bitSign (out t.1 (R.encode (fuse W t.2 a₀ b) \ pastEdges bank j) u) * frozenScore W t.2
  let μ (t : T) := (∑ a : A, ∑ b : B, allSign (tuplePlace W a) b * recv t (send t a) b) /
    ((Fintype.card A:ℝ)*(Fintype.card B:ℝ))
  let N : ℕ := (1+W.card*k^2)^(d-1)
  have unit (t : T) (u : Fin h) (b : B) : (recv t u b)^2=1 := by
    dsimp only [recv]
    rw [mul_pow,bitSign_square,one_mul,←sq_abs,frozen_abs,one_pow]
  have per (t : T) : ((μ t)^2-1/(2:ℝ)^d)*(Fintype.card A:ℝ) ≤ (h:ℝ)*(N:ℝ) := by
    simpa only [A,B,W,Fintype.card_fin,Fintype.card_coe,N] using
      permutationBias (tuplePlace (P:=P) W) (send t) (recv t) (unit t) d dp
  have pos : 0<(Fintype.card A:ℝ) := by exact_mod_cast Fintype.card_pos (α:=A)
  have agg := meanPreservesSquare μ (Fintype.card A:ℝ) (1/(2:ℝ)^d) ((h:ℝ)*N) pos per
  have partition (t : T) (a : A) (b : B) :
      allSign (tuplePlace W a) b * recv t (send t a) b =
      score (fuse W t.2 a b) * bitSign (prediction R j msg out t.1 (fuse W t.2 a b)) := by
    rw [score_fuse]
    dsimp only [recv,send,prediction]
    rw [fuse_before R j t.2 a b b₀,fuse_after R j t.2 a a₀ b]
    ring
  have reindex :
      (∑ t : T, ∑ a : A, ∑ b : B, allSign (tuplePlace W a) b * recv t (send t a) b) =
      ∑ u : Fin seeds, ∑ x : Inputs P, score x * bitSign (prediction R j msg out u x) := by
    simp_rw [partition]
    rw [←Fintype.sum_prod_type',←Fintype.sum_prod_type',←Fintype.sum_prod_type']
    apply Fintype.sum_equiv ((Equiv.prodAssoc T A B).trans (slices (P:=P) (seeds:=seeds) W).symm)
    intro v
    rfl
  have cardEq : seeds*Fintype.card (Inputs P) =
      Fintype.card T*(Fintype.card A*Fintype.card B) := by
    simpa only [A,B,T,Fintype.card_prod,Fintype.card_fin] using
      Fintype.card_congr (slices (P:=P) (seeds:=seeds) W)
  have average : ((∑ t, μ t)/(Fintype.card T:ℝ)) = 2*probability (prediction R j msg out)-1 := by
    unfold μ
    have eqD : ((seeds*Fintype.card (Inputs P):ℕ):ℝ) =
        (Fintype.card A:ℝ)*(Fintype.card B:ℝ)*(Fintype.card T:ℝ) := by
      rw [cardEq]
      push_cast
      ac_rfl
    rw [←Finset.sum_div,reindex,div_div,←eqD]
    exact probabilityBias sp (prediction R j msg out)
  dsimp only at agg
  rw [average,card_permTuple] at agg
  simpa only [N,W,Nat.cast_pow,Nat.cast_mul,Nat.cast_add,Nat.cast_one] using agg

end TreeSource3090.Protocol

namespace PathBankDensity3131
open scoped Classical

variable {E : Type} [Fintype E] {q : ℕ}

theorem extend (fixed : Finset E) (owner : E → Fin q) (pos : 0 < q)
    (room : 2*fixed.card + 2*q ≤ Fintype.card E) :
    ∃ bank : E → Fin q, (∀ e ∈ fixed, bank e = owner e) ∧
      ∀ b, Fintype.card E ≤ 2*q*(Finset.univ.filter (fun e => bank e = b)).card := by
  classical
  let N := Fintype.card E
  let t := N/(2*q) + 1
  let fresh := Finset.univ \ fixed
  have split := Nat.div_add_mod N (2*q)
  have small := Nat.mod_lt N (show 0 < 2*q by omega)
  have reach : N ≤ 2*q*t := by dsimp [t]; rw [Nat.mul_add_one]; omega
  have fit : q*t + fixed.card ≤ N := by
    have twice : 2*(q*t + fixed.card) = (2*q)*(N/(2*q)) + (2*q + 2*fixed.card) := by
      dsimp [t]; ring
    change 2*fixed.card + 2*q ≤ N at room
    omega
  have slots : Fintype.card (Fin q × Fin t) ≤ Fintype.card fresh := by
    rw [Fintype.card_coe,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,
      Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ]
    change q*t ≤ N-fixed.card
    omega
  obtain ⟨embed⟩ := Function.Embedding.nonempty_of_card_le slots
  let picked (p : Fin q × Fin t) : E := (embed p).val
  have inj : Function.Injective picked := fun _ _ eq => embed.injective (Subtype.ext eq)
  let bank (e : E) := if h : ∃ p, picked p = e then h.choose.1 else owner e
  have assigned (p : Fin q × Fin t) : bank (picked p) = p.1 := by
    have hit : ∃ a, picked a = picked p := ⟨p,rfl⟩
    rw [show bank (picked p) = hit.choose.1 from dite_eq_left hit]
    exact congrArg Prod.fst (inj hit.choose_spec)
  refine ⟨bank, ?_, ?_⟩
  · intro e he
    have miss : ¬∃ p, picked p = e := by
      rintro ⟨p,rfl⟩
      exact (Finset.mem_sdiff.mp (embed p).property).2 he
    exact dite_eq_right miss
  · intro b
    let fiber := Finset.univ.filter (fun e => bank e = b)
    let map (j : Fin t) : fiber :=
      ⟨picked (b,j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,assigned (b,j)⟩⟩
    have inject : Function.Injective map := by
      intro j k eq
      have same : picked (b,j) = picked (b,k) := congrArg (fun z : fiber => z.val) eq
      exact congrArg Prod.snd (inj same)
    have lower := Fintype.card_le_of_injective map inject
    rw [Fintype.card_coe,Fintype.card_fin] at lower
    exact reach.trans (Nat.mul_le_mul_left _ lower)

theorem path_family (n : ℕ) (fixed : Finset E) (owner : E → Fin q) (pos : 0 < q)
    (edges : Fintype.card E = n*n) (forced : fixed.card ≤ 128*q) (large : 48*q+8 ≤ n) :
    ∃ bank : E → Fin q, (∀ e ∈ fixed, bank e = owner e) ∧
      ∀ b, n*n ≤ 2*q*(Finset.univ.filter (fun e => bank e = b)).card := by
  rw [←edges]
  apply extend fixed owner pos
  rw [edges]
  have prod := Nat.mul_le_mul (show 48*q ≤ n by omega) (show 6 ≤ n by omega)
  omega

end PathBankDensity3131

namespace PathTreePlacement3097

open Finset Equiv TreeSource3090 TreeSource3090.Placement
open scoped Classical
noncomputable section

/-- When we choose the bank assignment ourselves, reserve the data rows
    before balancing the unused edges. All permutations then fit in each
    sender block. The two terminal rows are pinned independently. -/
theorem full_placement {n q g k pad : ℕ} (src dst : Fin g → Fin q)
    (pinL pinR : Fin 2 ↪ Fin n) (keyL keyR : Fin 2 ↪ Fin pad)
    (pos : 0 < q) (dim : g*(k*36)+pad=n) (room : 2*(g*(k*36))+2 ≤ n) (qn : q ≤ n) :
    ∃ bank : Fin n × Fin n → Fin q,
      (∀ v, n*n ≤ 2*q*(univ.filter (fun z : Fin n × Fin n => bank z = v)).card) ∧
      ∃ L : Placed (k:=k) bank src dst pinL pinR keyL keyR, ∀ i, L.perms i = univ := by
  classical
  have cardEq : Fintype.card (Key g k pad) = Fintype.card (Fin n) := by
    simpa only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin] using dim
  obtain ⟨left,hL⟩ := extendPartial cardEq (keyL.trans Function.Embedding.inr) pinL
  obtain ⟨right,hR⟩ := extendPartial cardEq (keyR.trans Function.Embedding.inr) pinR
  let rows := univ.image (fun a : Fin g × Fin k × Fin 36 => left (.inl a))
  let fixed := rows ×ˢ (univ : Finset (Fin n))
  let zero : Fin q := ⟨0,pos⟩
  let owner (e : Fin n × Fin n) : Fin q := match left.symm e.1 with
    | .inr _ => zero
    | .inl (i,_,s) => if ∃ b : Fin 8, leftSlot (.inl b) = s then src i else dst i
  have cap : rows.card ≤ g*(k*36) := Finset.card_image_le.trans (by simp)
  have spare : 2*fixed.card + 2*q ≤ Fintype.card (Fin n × Fin n) := by
    have step := Nat.mul_le_mul_right n room
    have cap' := Nat.mul_le_mul_right n cap
    simp only [fixed, Finset.card_product, Finset.card_univ, Fintype.card_fin, Fintype.card_prod]
    nlinarith only [step, cap', qn]
  obtain ⟨bank,keep,dense⟩ := PathBankDensity3131.extend fixed owner pos spare
  have keepAt (i : Fin g) (j : Fin k) (s : Fin 36) (y : Fin n) :
      bank (left (.inl (i,j,s)),y) = if ∃ b : Fin 8, leftSlot (.inl b) = s then src i else dst i := by
    rw [keep]
    · simp [owner]
    · exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ (mem_univ (i,j,s)),mem_univ y⟩
  refine ⟨bank,fun v => by simpa using dense v, ?_⟩
  refine ⟨⟨left,right,fun _ => univ,?_,hL,hR,?_,?_⟩,fun _ => rfl⟩
  · intro i
    simp only [card_univ,Fintype.card_perm,Fintype.card_fin]
    exact Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)
  · intro i π _ b j
    rw [keepAt, if_pos ⟨b,rfl⟩]
  · intro i j s b c
    rw [keepAt, if_neg]
    rintro ⟨v,h⟩
    have bad := leftSlot_inj h
    cases bad

end
end PathTreePlacement3097

namespace PathTreeFamily3097

open TreeSource3090 TreeSource3090.Placement TreeSource3090.Protocol TreeSource3090.PathFrame
open Finset Equiv
open scoped BigOperators Classical
noncomputable section

def family {m : ℕ} (s l t r : Vm m) : Finset (Finset (Em m)) :=
  univ.filter (fun D => D.card = 2*(2*m+1) ∧ ∃ f, IsPathWitness s l t r D f)

abbrev full (g k : ℕ) : Fin g → Finset (Perm (Fin k)) := fun _ => univ

structure Model {E : Type} [Fintype E] [DecidableEq E] {g k q : ℕ} (P : Fin g → Finset (Perm (Fin k)))
    (src dst : Fin g → Fin q) (bank : E → Fin q) (F : Finset (Finset E)) (good : Finset E → Prop) where
  encode : Inputs P ↪ Finset E
  fit : ∀ a, encode a ∈ F ∧ (good (encode a) ↔ signBit (score a) = true)
  view : ∀ (c : Fin q → Prop) [DecidablePred c] (a b : Inputs P),
    (∀ i, c (src i) → a.1 i = b.1 i) → (∀ i, c (dst i) → a.2 i = b.2 i) →
    (encode a).filter (fun e => c (bank e)) = (encode b).filter (fun e => c (bank e))
  sender : ∀ a b i, (encode a).filter (fun e => bank e=src i) =
    (encode b).filter (fun e => bank e=src i) → a.1 i=b.1 i
  receiver : ∀ a b i, (encode a).filter (fun e => bank e=dst i) =
    (encode b).filter (fun e => bank e=dst i) → a.2 i=b.2 i

set_option maxHeartbeats 2000000 in
theorem model (m q k : ℕ) (src dst : Fin (2*(q-1)) → Fin q)
    (s l t r : Vm m) (sl : s ≠ l) (tr : t ≠ r) (q2 : 2≤q) (kp : 0<k)
    (large : 1024*q*k ≤ 2*m+2) :
    ∃ bank : Em m → Fin q, (∀ v, (2*m+2)*(2*m+2) ≤ 2*q*(univ.filter (fun z : Em m => bank z=v)).card) ∧
      Nonempty (Model (full (2*(q-1)) k) src dst bank (family s l t r) (Good s t)) := by
  classical
  let g := 2*(q-1)
  let n := 2*m+2
  have gkpos : 0 < g*k := Nat.mul_pos (by dsimp [g]; omega) kp
  let d := g*k-1
  have w : g*k = d+1 := by dsimp [d]; omega
  have size : 1024*(q*k) ≤ n := by simpa [n,Nat.mul_assoc] using large
  have bound : g*k ≤ 2*(q*k) := by dsimp [g]; rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  have qk : q ≤ q*k := Nat.le_mul_of_pos_right _ kp
  let a := m-18*(g*k)-1
  have room : 2*(g*(k*36))+2 ≤ n := by
    rw [← Nat.mul_assoc g k 36]; omega
  have padLen : n=36*(d+1)+2*(a+2) := by rw [←w]; dsimp [a,n] at *; omega
  have exactLen : g*(k*36)+2*(a+2)=n := by rw [padLen,←w]; ring
  let leftPins : Fin 2 ↪ Vm m := ⟨fun b => if b=0 then s else l,by intro x y eq; fin_cases x <;> fin_cases y <;> simp_all⟩
  let rightPins : Fin 2 ↪ Vm m := ⟨fun b => if b=0 then t else r,by intro x y eq; fin_cases x <;> fin_cases y <;> simp_all⟩
  obtain ⟨bank,dense,placement,all⟩ := PathTreePlacement3097.full_placement src dst leftPins rightPins
    (firstPinKey a) (trailKey a) (by omega) exactLen room (by omega)
  let D₀ := extras placement w
  have no := markedOutside placement w
  let enc : Inputs placement.perms ↪ Finset (Em m) := ⟨payloadGraph placement D₀,graph_inj placement D₀ no⟩
  have fit (v : Inputs placement.perms) : enc v ∈ family s l t r ∧ (Good s t (enc v) ↔ signBit (score v)=true) := by
    obtain ⟨C,lenC,ends,act⟩ := canSpan placement w v
    have capC := graphCap placement w v
    have lenC' : C.length=2*m+2 := lenC.trans padLen.symm
    have hcap : (enc v).card ≤ 2*(2*m+1) := by change (payloadGraph placement (extras placement w) v).card ≤ _; dsimp [n] at padLen; omega
    have cooked := PathFrame.fromBlock tr C lenC'
      (ends 0).1 (ends 1).1 (ends 0).2 (ends 1).2 _ act hcap
    exact ⟨mem_filter.mpr ⟨mem_univ _,cooked.1,cooked.2.1⟩,cooked.2.2⟩
  refine ⟨bank,dense,?_⟩
  have allP : placement.perms = full g k := funext all
  rw [← allP]
  exact ⟨⟨enc,fit,filter_view placement D₀,sender_decode placement D₀ no,receiver_decode placement D₀ no⟩⟩

end
end PathTreeFamily3097

namespace PathTreeGoal3097

open scoped BigOperators Classical
noncomputable section

def Goal {E : Type} [Fintype E] [DecidableEq E] (F : Finset (Finset E)) (good : Finset E → Prop) (n q tH k : ℕ) : Prop :=
  let B := Fin q
    let alph := k.factorial*(1+(2^(k-1)-1)^2)
    let child := fun (v u : B) => 3*v.val+1 ≤ u.val ∧ u.val ≤ 3*v.val+3
    ∃ (bank : E → B) (H : Finset (Finset E)),
      (∀ v, n*n ≤ 2*q*(Finset.univ.filter (fun e : E => bank e = v)).card) ∧
      H.Nonempty ∧ H ⊆ F ∧ H.card = (4^k*k.factorial)^(2*(q-1)) ∧
      (∃ (root : B) (state : B → Finset E → ℕ)
        (combine : B → Finset E → (B → ℕ) → ℕ) (read : ℕ → Bool),
        root.val = 0 ∧ (∀ v, ∀ D ∈ H, state v D < 2*alph) ∧
        (∀ v, ∀ D ∈ H, state v D = combine v (D.filter (fun e => bank e = v))
          (fun u => if child v u then state u D else 0)) ∧
        (∀ D ∈ H, read (state root D) = true ↔ good D)) ∧
      ∀ order : Equiv.Perm B, ∃ j : ℕ, 0 < j ∧ j < q ∧
        let side := Finset.univ.filter (fun e : E => (order (bank e)).val < j)
        ∀ h seeds : ℕ, 0 < h → 0 < seeds →
          ∀ (msg : Fin seeds → Finset E → Fin h)
            (out : Fin seeds → Finset E → Fin h → Bool),
            let hits := ∑ u : Fin seeds, (H.filter (fun D =>
              out u (D \ side) (msg u (D ∩ side)) = true ↔ good D)).card
            let total := seeds*H.card
            (hits = total → 2*alph^(tH+1) ≤ h) ∧
              (3*total ≤ 4*hits → k.factorial^(tH+1) ≤ 8*h*(1+(tH+1)*k^2)^2)

end
end PathTreeGoal3097

namespace PathTreeCut3097

abbrev Word := List (Fin 3)

def Cross (order : Word → ℕ) (j : ℕ) (w : Word) : Prop :=
  ¬ (order w < j ↔ order w.dropLast < j)

theorem median (f : Fin 3 → ℕ) :
    ∃ a b c : Fin 3, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ f a ≤ f b ∧ f b ≤ f c := by
  by_cases x : f 0 ≤ f 1
  · by_cases y : f 1 ≤ f 2
    · exact ⟨0,1,2,by decide,by decide,by decide,x,y⟩
    · by_cases z : f 0 ≤ f 2
      · exact ⟨0,2,1,by decide,by decide,by decide,z,by omega⟩
      · exact ⟨2,0,1,by decide,by decide,by decide,by omega,x⟩
  · by_cases y : f 0 ≤ f 2
    · exact ⟨1,0,2,by decide,by decide,by decide,by omega,y⟩
    · by_cases z : f 1 ≤ f 2
      · exact ⟨1,2,0,by decide,by decide,by decide,z,by omega⟩
      · exact ⟨2,1,0,by decide,by decide,by decide,by omega,by omega⟩

private theorem prepend_drop (a : Fin 3) (w : Word) (ne : w ≠ []) :
    (a :: w).dropLast = a :: w.dropLast := by cases w <;> simp_all

private theorem path_cross (order : Word → ℕ) (j : ℕ) (w : Word)
    (sep : ¬ (order [] < j ↔ order w < j)) :
    ∃ v : Word, 0 < v.length ∧ v.length ≤ w.length ∧ v.head? = w.head? ∧ Cross order j v := by
  induction w generalizing order with
  | nil => exact (sep Iff.rfl).elim
  | cons a w ih =>
    by_cases first : order [] < j ↔ order [a] < j
    · obtain ⟨v,hv,hlen,_,cut⟩ := ih (fun z => order (a::z)) (by
        intro same
        exact sep (first.trans same))
      have ne : v ≠ [] := by intro eq; simp [eq] at hv
      refine ⟨a::v, by simp, by simpa using hlen, rfl, ?_⟩
      simpa [Cross,prepend_drop a v ne] using cut
    · exact ⟨[a], by simp, by simp, rfl, fun same => first same.symm⟩

private def Good (order : Word → ℕ) (h j : ℕ) (C : Finset Word) : Prop :=
  ∀ w ∈ C, 0 < w.length ∧ w.length ≤ h ∧ Cross order j w

private theorem two_sides {order : Word → ℕ} {h j : ℕ} {C : Finset Word}
    (ne : C.Nonempty) (ok : Good order h j C) :
    (∃ w : Word, w.length ≤ h ∧ order w < j) ∧
    (∃ w : Word, w.length ≤ h ∧ j ≤ order w) := by
  obtain ⟨w,hw⟩ := ne
  obtain ⟨_,len,cross⟩ := ok w hw
  have parlen : w.dropLast.length ≤ h := by simp only [List.length_dropLast]; omega
  unfold Cross at cross
  by_cases s : order w < j
  · exact ⟨⟨w,len,s⟩,⟨w.dropLast,parlen,by omega⟩⟩
  · exact ⟨⟨w.dropLast,parlen,by omega⟩,⟨w,len,by omega⟩⟩

private theorem star (order : Word → ℕ)
    (inj : ∀ x y : Word, x.length ≤ 1 → y.length ≤ 1 → order x = order y → x = y) :
    ∃ j C, 2 ≤ C.card ∧ Good order 1 j C := by
  classical
  obtain ⟨a,b,c,ab,bc,_,lo,hi⟩ := median (fun i => order [i])
  have root_ne : order [] ≠ order [b] := by
    intro eq
    have := inj [] [b] (by simp) (by simp) eq
    simp at this
  by_cases root : order [] < order [b]
  · refine ⟨order [b],{[b],[c]},by simp [bc],?_⟩
    intro w mem
    simp only [Finset.mem_insert,Finset.mem_singleton] at mem
    rcases mem with rfl|rfl <;> simp [Cross] <;> omega
  · refine ⟨order [b]+1,{[a],[b]},by simp [ab],?_⟩
    intro w mem
    simp only [Finset.mem_insert,Finset.mem_singleton] at mem
    rcases mem with rfl|rfl <;> simp [Cross] <;> omega

private theorem branch_step {h : ℕ} (order : Word → ℕ)
    (cuts : ∀ i : Fin 3, ∃ j C, h+1 ≤ C.card ∧ Good (fun w => order (i::w)) h j C) :
    ∃ j C, h+2 ≤ C.card ∧ Good order (h+1) j C := by
  classical
  choose rank cs card good using cuts
  obtain ⟨a,b,c,ab,bc,_,lo,hi⟩ := median rank
  obtain ⟨l,llen,lrank⟩ := (two_sides (Finset.card_pos.mp (by have := card a; omega)) (good a)).1
  obtain ⟨r,rlen,rrank⟩ := (two_sides (Finset.card_pos.mp (by have := card c; omega)) (good c)).2
  have other : ∃ w : Word, w.length ≤ h+1 ∧ w.head? ≠ some b ∧
      ¬ (order [] < rank b ↔ order w < rank b) := by
    by_cases root : order [] < rank b
    · exact ⟨c::r,by simpa using rlen,by simpa using Ne.symm bc,by omega⟩
    · exact ⟨a::l,by simpa using llen,by simpa using ab,by omega⟩
  obtain ⟨w,wlen,head,side⟩ := other
  obtain ⟨v,vpos,vlen,vhead,vcross⟩ := path_cross order (rank b) w side
  let emb : Word ↪ Word := ⟨List.cons b,fun _ _ h => (List.cons.inj h).2⟩
  have fresh : v ∉ (cs b).map emb := by
    intro mem
    obtain ⟨u,_,eq⟩ := Finset.mem_map.mp mem
    exact head (vhead ▸ eq ▸ rfl)
  refine ⟨rank b,insert v ((cs b).map emb),?_,?_⟩
  · rw [Finset.card_insert_of_notMem fresh,Finset.card_map]
    have := card b
    omega
  · intro z hz
    rcases Finset.mem_insert.mp hz with rfl|mem
    · exact ⟨vpos,vlen.trans wlen,vcross⟩
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp mem
    obtain ⟨upos,ulen,ucross⟩ := good b u hu
    have une : u ≠ [] := by intro eq; simp [eq] at upos
    change 0 < (b::u).length ∧ (b::u).length ≤ h+1 ∧ Cross order (rank b) (b::u)
    exact ⟨by simp,by simpa using ulen,by simpa [Cross,prepend_drop b u une] using ucross⟩

theorem word_cut (h : ℕ) (pos : 0 < h) (order : Word → ℕ)
    (inj : ∀ x y : Word, x.length ≤ h → y.length ≤ h → order x = order y → x = y) :
    ∃ j C, h+1 ≤ C.card ∧ Good order h j C := by
  induction h generalizing order with
  | zero => omega
  | succ h ih =>
    cases h with
    | zero => exact star order inj
    | succ h =>
      apply branch_step
      intro i
      apply ih (by omega) (fun w => order (i::w))
      intro x y hx hy eq
      exact (List.cons.inj (inj _ _ (by simpa using hx) (by simpa using hy) eq)).2

def code (w : Word) : ℕ := w.foldl (fun n i => 3*n+i.val+1) 0

@[simp] theorem code_nil : code [] = 0 := rfl

@[simp] theorem code_push (w : Word) (i : Fin 3) : code (w++[i]) = 3*code w+i.val+1 := by
  simp [code,List.foldl_append]

theorem code_inj : Function.Injective code := by
  intro x
  induction x using List.reverseRecOn with
  | nil =>
    intro y
    induction y using List.reverseRecOn with
    | nil => simp
    | append_singleton _ _ _ => simp
  | append_singleton x a ih =>
    intro y
    induction y using List.reverseRecOn with
    | nil => simp
    | append_singleton y b _ =>
      intro same
      simp only [code_push] at same
      have id : a = b := Fin.ext (by have := a.isLt; have := b.isLt; omega)
      have eq : x = y := ih (by have := a.isLt; have := b.isLt; omega)
      rw [id,eq]

theorem code_bound (w : Word) : 2 * code w + 3 ≤ 3^(w.length+1) := by
  induction w using List.reverseRecOn with
  | nil => decide
  | append_singleton w i ih =>
    rw [code_push]
    simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add]
    rw [pow_succ (3:ℕ) (w.length+1)]
    have := i.isLt
    omega

def size (h : ℕ) : ℕ := (3^(h+1)-1)/2

theorem code_lt {w : Word} {h : ℕ} (le : w.length ≤ h) : code w < size h := by
  have pow : (3:ℕ)^(w.length+1) ≤ 3^(h+1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have bound := code_bound w
  unfold size
  omega

theorem code_parent (w : Word) (nonempty : 0 < w.length) :
    0 < code w ∧ code w.dropLast = (code w - 1)/3 := by
  induction w using List.reverseRecOn with
  | nil => simp at nonempty
  | append_singleton w i _ =>
    simp only [code_push,List.dropLast_append_of_ne_nil (by simp : [i] ≠ []),
      List.dropLast_singleton,List.append_nil]
    have := i.isLt
    omega

def parent {q : ℕ} (b : Fin q) : Fin q := ⟨(b.val-1)/3,by have := b.isLt; omega⟩

def crossing {q : ℕ} (order : Equiv.Perm (Fin q)) (j : ℕ) : Finset (Fin q) :=
  Finset.univ.filter (fun b => 0 < b.val ∧ ¬ ((order b).val < j ↔ (order (parent b)).val < j))

theorem tree_cut (h : ℕ) (pos : 0 < h) (order : Equiv.Perm (Fin (size h))) :
    ∃ j : ℕ, 0 < j ∧ j < size h ∧ h+1 ≤ (crossing order j).card := by
  classical
  have qp : 0 < size h := by simpa using (code_lt (w := []) (h := h) (by simp))
  let bank (w : Word) : Fin (size h) := ⟨code w % size h,Nat.mod_lt _ qp⟩
  have bank_val {w : Word} (l : w.length ≤ h) : (bank w).val = code w :=
    Nat.mod_eq_of_lt (code_lt l)
  have inj {x y : Word} (hx : x.length ≤ h) (hy : y.length ≤ h) (eq : bank x = bank y) : x = y := by
    apply code_inj
    simpa only [bank_val hx,bank_val hy] using congrArg Fin.val eq
  let ranks (w : Word) := (order (bank w)).val
  obtain ⟨j,C,count,good⟩ := word_cut h pos ranks (by
    intro x y hx hy eq
    exact inj hx hy (order.injective (Fin.ext eq)))
  have n : C.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨⟨x,_,low⟩,⟨y,_,high⟩⟩ := two_sides n good
  have top := (order (bank y)).isLt
  change j ≤ (order (bank y)).val at high
  refine ⟨j,by omega,by omega,count.trans (Finset.card_le_card_of_injOn bank ?_ ?_)⟩
  · intro w hw
    obtain ⟨nonempty,len,cross⟩ := good w hw
    obtain ⟨p,eq⟩ := code_parent w nonempty
    have pl : w.dropLast.length ≤ h := by simp only [List.length_dropLast]; omega
    have par : parent (bank w) = bank w.dropLast := by
      apply Fin.ext
      change ((bank w).val-1)/3 = (bank w.dropLast).val
      rw [bank_val len,bank_val pl,eq]
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _,bank_val len ▸ p,by simpa only [par,Cross,ranks] using cross⟩
  · intro x hx y hy eq
    exact inj (good x hx).2.1 (good y hy).2.1 eq

end PathTreeCut3097

namespace PathTreeArcs3097

open PathTreeCut3097
open scoped Classical
noncomputable section

abbrev Arcs (q : ℕ) := Fin (2*(q-1))

def arc {q : ℕ} (i : Fin (q-1)) (down : Bool) : Arcs q :=
  finProdFinEquiv ((if down then 1 else 0 : Fin 2),i)

def child {q : ℕ} (i : Fin (q-1)) : Fin q := ⟨i.val+1, by have := i.isLt; omega⟩
def edgeOf {q : ℕ} (v : Fin q) (h : 0 < v.val) : Fin (q-1) :=
  ⟨v.val-1,by have := v.isLt; omega⟩

@[simp] theorem child_edgeOf {q : ℕ} (v : Fin q) (h : 0 < v.val) : child (edgeOf v h) = v :=
  Fin.ext (by dsimp [child,edgeOf]; omega)

def src {q : ℕ} (a : Arcs q) : Fin q :=
  let z := finProdFinEquiv.symm a
  if z.1 = (0:Fin 2) then child z.2 else parent (child z.2)
def dst {q : ℕ} (a : Arcs q) : Fin q :=
  let z := finProdFinEquiv.symm a
  if z.1 = (0:Fin 2) then parent (child z.2) else child z.2

@[simp] theorem src_arc {q : ℕ} (i : Fin (q-1)) (b : Bool) :
    src (arc i b) = if b then parent (child i) else child i := by cases b <;> simp [src,arc]
@[simp] theorem dst_arc {q : ℕ} (i : Fin (q-1)) (b : Bool) :
    dst (arc i b) = if b then child i else parent (child i) := by cases b <;> simp [dst,arc]

theorem arc_index {q : ℕ} (i j : Fin (q-1)) (s t : Bool) (eq : arc i s = arc j t) : i = j :=
  congrArg Prod.snd (finProdFinEquiv.injective eq)

theorem child_iff {q : ℕ} (v u : Fin q) :
    (3*v.val+1 ≤ u.val ∧ u.val ≤ 3*v.val+3) ↔ 0<u.val ∧ parent u = v := by
  change _ ↔ 0<u.val ∧ (⟨(u.val-1)/3,_⟩ : Fin q)=v
  rw [Fin.ext_iff]; dsimp; omega

/-- From a cut of the undirected tree, orient exactly `h+1` edges in both
    directions, with their permutation and query endpoints on opposite sides. -/
theorem select {h : ℕ} (hp : 0<h) (order : Equiv.Perm (Fin (size h))) :
    ∃ j, 0<j ∧ j<size h ∧ ∃ (C : Finset (Fin (size h)))
      (fwd rev : C → Arcs (size h)), C.card=h+1 ∧ Function.Injective fwd ∧ Function.Injective rev ∧
      (∀ i z, fwd i ≠ rev z) ∧ ∀ i,
        (order (src (fwd i))).val < j ∧ j ≤ (order (dst (fwd i))).val ∧
        j ≤ (order (src (rev i))).val ∧ (order (dst (rev i))).val < j := by
  classical
  obtain ⟨j,hj,jq,hc⟩ := tree_cut h hp order
  obtain ⟨C,sub,card⟩ := Finset.exists_subset_card_eq hc
  have spec (i : C) := (Finset.mem_filter.mp (sub i.property)).2
  let number (i : C) := edgeOf i.val (spec i).1
  let dir (i : C) := decide (j ≤ (order i.val).val)
  let fwd (i : C) := arc (number i) (dir i)
  let rev (i : C) := arc (number i) (!(dir i))
  have injN : Function.Injective number := by
    intro i z eq
    exact Subtype.ext (by simpa [number] using congrArg child eq)
  refine ⟨j,hj,jq,C,fwd,rev,card,fun i z eq => injN (arc_index _ _ _ _ eq),
    fun i z eq => injN (arc_index _ _ _ _ eq),?_,?_⟩
  · intro i z eq
    have iz := injN (arc_index _ _ _ _ eq)
    subst z
    have dirs := congrArg Prod.fst (finProdFinEquiv.injective eq)
    cases hd : dir i <;> simp [fwd,rev,arc,hd] at dirs
  · intro i
    have separate := (spec i).2
    by_cases early : (order i.val).val < j
    · have late : j ≤ (order (parent i.val)).val := by by_contra! no; exact separate (iff_of_true early no)
      simp [fwd,rev,number,dir,early,late, Nat.not_le_of_gt early]
    · have other : (order (parent i.val)).val < j := by by_contra no; exact separate (iff_of_false early no)
      simp [fwd,rev,number,dir,Nat.le_of_not_gt early,other]

end
end PathTreeArcs3097

namespace PathTreeFamily3097

open TreeSource3090 TreeSource3090.Protocol Finset Equiv
open scoped BigOperators Classical
noncomputable section

variable {E : Type} [Fintype E] [DecidableEq E] {q g k : ℕ}
variable {src dst : Fin g → Fin q} {bank : E → Fin q} {F : Finset (Finset E)} {good : Finset E → Prop}

abbrev Mask (bank : E → Fin q) (b : Fin q) (D : Finset E) := D.filter (fun e => bank e = b)

theorem decode (M : Model (full g k) src dst bank F good) :
    ∃ (getP : Fin g → Finset E → Perm (Fin k)) (getQ : Fin g → Finset E → PairQuery (Fin k)),
    (∀ a i, getP i (Mask bank (src i) (M.encode a)) = (a.1 i).val) ∧
    (∀ a i, getQ i (Mask bank (dst i) (M.encode a)) = a.2 i) ∧
      ∀ D ∈ (univ.map M.encode), good D ↔
        (∏ i, querySign (getP i (Mask bank (src i) D)) (getQ i (Mask bank (dst i) D)).1
          (getQ i (Mask bank (dst i) D)).2) = -1 := by
  classical
  let getP (i : Fin g) (Z : Finset E) := if h : ∃ a, Mask bank (src i) (M.encode a) = Z then (h.choose.1 i).val else 1
  let getQ (i : Fin g) (Z : Finset E) := if h : ∃ a, Mask bank (dst i) (M.encode a) = Z then h.choose.2 i else (fun _ => false,fun _ => false)
  have p (a : Inputs (full g k)) (i : Fin g) : getP i (Mask bank (src i) (M.encode a)) = (a.1 i).val := by
    let z := Mask bank (src i) (M.encode a)
    have hb : ∃ v, Mask bank (src i) (M.encode v) = z := ⟨a,rfl⟩
    exact (dite_eq_left hb).trans (congrArg Subtype.val (M.sender hb.choose a i hb.choose_spec))
  have v (a : Inputs (full g k)) (i : Fin g) : getQ i (Mask bank (dst i) (M.encode a)) = a.2 i := by
    let z := Mask bank (dst i) (M.encode a)
    have hb : ∃ x, Mask bank (dst i) (M.encode x) = z := ⟨a,rfl⟩
    exact (dite_eq_left hb).trans (M.receiver hb.choose a i hb.choose_spec)
  refine ⟨getP,getQ,p,v,?_⟩
  intro D hD
  obtain ⟨a,_,rfl⟩ := mem_map.mp hD
  simp only [p,v,(M.fit a).2]
  change signBit (score a) = true ↔ score a = -1
  simp [signBit]

theorem family_card (M : Model (full g k) src dst bank F good) :
    (univ.map M.encode).card = (4^k*k.factorial)^g := by
  rw [card_map,card_univ,inputs_card]
  simp [full, Fintype.card_perm, mul_comm]

theorem exists_member (M : Model (full g k) src dst bank F good) : (univ.map M.encode).Nonempty := by
  let a : Inputs (full g k) := (fun _ => ⟨1,mem_univ _⟩,fun _ => (fun _ => false, fun _ => false))
  exact ⟨M.encode a,mem_map.mpr ⟨a,mem_univ _,rfl⟩⟩

end
end PathTreeFamily3097

namespace PathTreeApprox3097

open Finset Equiv TreeSource3090 TreeSource3090.Protocol
open scoped Classical
noncomputable section

variable {E : Type} [Fintype E] [DecidableEq E] {g k q h seeds : ℕ}
variable {P : Fin g → Finset (Perm (Fin k))}

def View (encode : Inputs P ↪ Finset E) (bank : E → Fin q) (src dst : Fin g → Fin q) :=
  ∀ (c : Fin q → Prop) [DecidablePred c] (a b : Inputs P),
    (∀ i, c (src i) → a.1 i = b.1 i) → (∀ i, c (dst i) → a.2 i = b.2 i) →
    (encode a).filter (fun e => c (bank e)) = (encode b).filter (fun e => c (bank e))

def side (bank : E → Fin q) (seen : Fin q → Prop) [DecidablePred seen] : Finset E :=
  univ.filter (fun e => seen (bank e))

def guess (encode : Inputs P ↪ Finset E) (S : Finset E)
    (msg : Fin seeds → Finset E → Fin h) (out : Fin seeds → Finset E → Fin h → Bool)
    (s : Fin seeds) (a : Inputs P) : Bool := out s (encode a \ S) (msg s (encode a ∩ S))

lemma prefix_fuse (encode : Inputs P ↪ Finset E) (bank : E → Fin q) (src dst : Fin g → Fin q)
    (view : View encode bank src dst) (seen : Fin q → Prop) [DecidablePred seen]
    (W : Finset (Fin g)) (late : ∀ i ∈ W, ¬ seen (dst i))
    (z : Frozen P W) (a : PermTuple P W) (b c : LocalQueries W k) :
    encode (fuse W z a b) ∩ side bank seen = encode (fuse W z a c) ∩ side bank seen := by
  have same (x : Inputs P) : encode x ∩ side bank seen =
      (encode x).filter (fun e => seen (bank e)) := by ext; simp [side]
  rw [same,same]
  apply view seen _ _
  · intro i _; rfl
  · intro i hi
    have no : i ∉ W := fun hw => late i hw hi
    simp only [fuse,splitFn,Equiv.symm_mk,Equiv.coe_fn_mk,dite_eq_right no]

lemma suffix_fuse (encode : Inputs P ↪ Finset E) (bank : E → Fin q) (src dst : Fin g → Fin q)
    (view : View encode bank src dst) (seen : Fin q → Prop) [DecidablePred seen]
    (W : Finset (Fin g)) (early : ∀ i ∈ W, seen (src i))
    (z : Frozen P W) (a c : PermTuple P W) (b : LocalQueries W k) :
    encode (fuse W z a b) \ side bank seen = encode (fuse W z c b) \ side bank seen := by
  have same (x : Inputs P) : encode x \ side bank seen =
      (encode x).filter (fun e => ¬seen (bank e)) := by ext; simp [side]
  rw [same,same]
  apply view (fun v => ¬seen v) _ _
  · intro i hi
    have no : i ∉ W := fun hw => hi (early i hw)
    simp only [fuse,splitFn,Equiv.symm_mk,Equiv.coe_fn_mk,dite_eq_right no]
  · intro i _; rfl

/-- This proof adapts devtrf's L-lib-3090 Walsh-slice aggregation to an arbitrary
subfamily of directed blocks crossing the cut. -/
theorem bias (encode : Inputs P ↪ Finset E) (bank : E → Fin q) (src dst : Fin g → Fin q)
    (view : View encode bank src dst) (seen : Fin q → Prop) [DecidablePred seen]
    (W : Finset (Fin g)) (early : ∀ i ∈ W, seen (src i)) (late : ∀ i ∈ W, ¬seen (dst i))
    (base : ∀ i, ↥(P i)) (sp : 0 < seeds)
    (msg : Fin seeds → Finset E → Fin h) (out : Fin seeds → Finset E → Fin h → Bool)
    (d : ℕ) (dp : 1 ≤ d) :
    ((2*probability (guess encode (side bank seen) msg out)-1)^2-1/(2:ℝ)^d)*(cap P W:ℝ) ≤
      (h:ℝ)*(1+(W.card:ℝ)*(k:ℝ)^2)^(d-1) := by
  classical
  let A := PermTuple P W
  let B := LocalQueries W k
  let T := Fin seeds × Frozen P W
  let a₀ : A := fun i=>base i
  let b₀ : B := fun _=>zeroQuery k
  let : Nonempty A := ⟨a₀⟩
  let : Nonempty (Inputs P) := ⟨base,fun _=>zeroQuery k⟩
  let : Nonempty T := ⟨⟨0,sp⟩,fun i=>base i,fun _=>zeroQuery k⟩
  let send (t : T) (a : A) := msg t.1 (encode (fuse W t.2 a b₀) ∩ side bank seen)
  let recv (t : T) (u : Fin h) (b : B) :=
    bitSign (out t.1 (encode (fuse W t.2 a₀ b) \ side bank seen) u) * frozenScore W t.2
  let μ (t : T) := (∑ a : A, ∑ b : B, allSign (tuplePlace W a) b * recv t (send t a) b) /
    ((Fintype.card A:ℝ)*(Fintype.card B:ℝ))
  let N : ℕ := (1+W.card*k^2)^(d-1)
  have unit (t : T) (u : Fin h) (b : B) : (recv t u b)^2=1 := by
    dsimp only [recv]
    rw [mul_pow,bitSign_square,one_mul,←sq_abs,frozen_abs,one_pow]
  have per (t : T) : ((μ t)^2-1/(2:ℝ)^d)*(Fintype.card A:ℝ) ≤ (h:ℝ)*(N:ℝ) := by
    simpa only [A,B,Fintype.card_fin,Fintype.card_coe,N] using
      permutationBias (tuplePlace (P:=P) W) (send t) (recv t) (unit t) d dp
  have pos : 0<(Fintype.card A:ℝ) := by exact_mod_cast Fintype.card_pos (α:=A)
  have agg := meanPreservesSquare μ (Fintype.card A:ℝ) (1/(2:ℝ)^d) ((h:ℝ)*N) pos per
  have part (t : T) (a : A) (b : B) :
      allSign (tuplePlace W a) b * recv t (send t a) b =
      score (fuse W t.2 a b) * bitSign (guess encode (side bank seen) msg out t.1 (fuse W t.2 a b)) := by
    rw [score_fuse]
    dsimp only [recv,send,guess]
    rw [prefix_fuse encode bank src dst view seen W late t.2 a b b₀,
      suffix_fuse encode bank src dst view seen W early t.2 a a₀ b]
    ring
  have reindex :
      (∑ t : T, ∑ a : A, ∑ b : B, allSign (tuplePlace W a) b * recv t (send t a) b) =
      ∑ u : Fin seeds, ∑ x : Inputs P, score x * bitSign (guess encode (side bank seen) msg out u x) := by
    simp_rw [part]
    rw [←Fintype.sum_prod_type',←Fintype.sum_prod_type',←Fintype.sum_prod_type']
    apply Fintype.sum_equiv ((Equiv.prodAssoc T A B).trans (slices (P:=P) (seeds:=seeds) W).symm)
    intro v
    rfl
  have cardEq : seeds*Fintype.card (Inputs P) =
      Fintype.card T*(Fintype.card A*Fintype.card B) := by
    simpa only [A,B,T,Fintype.card_prod,Fintype.card_fin] using
      Fintype.card_congr (slices (P:=P) (seeds:=seeds) W)
  have average : ((∑ t, μ t)/(Fintype.card T:ℝ)) =
      2*probability (guess encode (side bank seen) msg out)-1 := by
    unfold μ
    have eqD : ((seeds*Fintype.card (Inputs P):ℕ):ℝ) =
        (Fintype.card A:ℝ)*(Fintype.card B:ℝ)*(Fintype.card T:ℝ) := by
      rw [cardEq]; push_cast; ac_rfl
    rw [←Finset.sum_div,reindex,div_div,←eqD]
    exact probabilityBias sp (guess encode (side bank seen) msg out)
  dsimp only at agg
  rw [average,card_permTuple] at agg
  simpa only [N,Nat.cast_pow,Nat.cast_mul,Nat.cast_add,Nat.cast_one] using agg

omit [Fintype E] in
theorem graph_hits (encode : Inputs P ↪ Finset E) (S : Finset E) (good : Finset E → Prop)
    (target : ∀ a, signBit (score a) = true ↔ good (encode a))
    (msg : Fin seeds → Finset E → Fin h) (out : Fin seeds → Finset E → Fin h → Bool) :
    (∑ s : Fin seeds, ((univ.map encode).filter (fun D =>
      out s (D \ S) (msg s (D ∩ S)) = true ↔ good D)).card) =
      hits (guess encode S msg out) := by
  classical
  apply sum_congr rfl
  intro s _
  rw [filter_map,card_map]
  congr 1
  apply filter_congr
  intro a _
  change (guess encode S msg out s a = true ↔ good (encode a)) ↔
    guess encode S msg out s a = signBit (score a)
  rw [←target]
  exact Bool.eq_iff_iff.symm

abbrev full (g k : ℕ) : Fin g → Finset (Perm (Fin k)) := fun _ => univ

theorem approximate (encode : Inputs (full g k) ↪ Finset E) (bank : E → Fin q) (src dst : Fin g → Fin q)
    (view : View encode bank src dst) (seen : Fin q → Prop) [DecidablePred seen]
    (W : Finset (Fin g)) (early : ∀ i ∈ W, seen (src i)) (late : ∀ i ∈ W, ¬seen (dst i))
    (good : Finset E → Prop) (target : ∀ a, signBit (score a) = true ↔ good (encode a))
    (sp : 0 < seeds) (msg : Fin seeds → Finset E → Fin h) (out : Fin seeds → Finset E → Fin h → Bool) :
    let H := univ.map encode
    let S := side bank seen
    let count := ∑ s : Fin seeds, (H.filter (fun D =>
      out s (D \ S) (msg s (D ∩ S)) = true ↔ good D)).card
    3 * (seeds * H.card) ≤ 4 * count → k.factorial^W.card ≤ 8*h*(1+W.card*k^2)^2 := by
  classical
  dsimp only
  intro enough
  rw [graph_hits encode _ good target msg out,card_map,card_univ] at enough
  let base : ∀ i, ↥(full g k i) := fun _ => ⟨1,mem_univ _⟩
  let : Nonempty (Inputs (full g k)) := ⟨base,fun _=>zeroQuery k⟩
  let p := probability (guess encode (side bank seen) msg out)
  have denom : 0 < seeds * Fintype.card (Inputs (full g k)) := Nat.mul_pos sp Fintype.card_pos
  have hp : (3:ℝ)/4 ≤ p := by
    change (3:ℝ)/4 ≤ _ / _
    apply (le_div_iff₀ (show (0:ℝ) < ((seeds * Fintype.card (Inputs (full g k)) : ℕ) : ℝ) by exact_mod_cast denom)).mpr
    have lifted : (3:ℝ) * ((seeds * Fintype.card (Inputs (full g k)) : ℕ) : ℝ) ≤
        4 * (hits (guess encode (side bank seen) msg out) : ℝ) := by exact_mod_cast enough
    linarith
  have sq : (1:ℝ)/4 ≤ (2*p-1)^2 := by
    calc
      _ = ((1:ℝ)/2)^2 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith) _
  have hh := bias encode bank src dst view seen W early late base sp msg out 3 (by decide)
  have size : cap (full g k) W = k.factorial^W.card := by simp [cap,full,Fintype.card_perm]
  rw [size] at hh
  change ((2*p-1)^2-1/(2:ℝ)^3)*((k.factorial^W.card:ℕ):ℝ) ≤
    (h:ℝ)*(1+(W.card:ℝ)*(k:ℝ)^2)^2 at hh
  have coef : (1:ℝ)/8 ≤ (2*p-1)^2 - 1/(2:ℝ)^3 := by norm_num; linarith
  have prod := mul_le_mul_of_nonneg_right coef (show 0 ≤ ((k.factorial^W.card:ℕ):ℝ) by positivity)
  have result : ((k.factorial^W.card:ℕ):ℝ) ≤ 8*(h:ℝ)*(1+(W.card:ℝ)*(k:ℝ)^2)^2 := by linarith
  exact_mod_cast result

end
end PathTreeApprox3097

namespace PathTreeAccuracy3097

open Finset
open scoped BigOperators Classical
noncomputable section

theorem seed_perfect {E : Type} {seeds : ℕ} (H : Finset E) (works : Fin seeds → E → Prop)
    (hs : 0 < seeds) (hits : (∑ u : Fin seeds, (H.filter (works u)).card) = seeds * H.card) :
    ∃ u, ∀ D ∈ H, works u D := by
  let u : Fin seeds := ⟨0,hs⟩
  refine ⟨u,?_⟩
  refine Finset.card_filter_eq_iff.mp (show (H.filter (works u)).card = H.card from ?_)
  by_contra neq
  have lower : (∑ v : Fin seeds, (H.filter (works v)).card) < ∑ _v : Fin seeds, H.card := by
    exact Finset.sum_lt_sum (fun v _ => Finset.card_filter_le ..)
      ⟨u,mem_univ _,lt_of_le_of_ne (Finset.card_filter_le ..) neq⟩
  simpa [hits] using lower

end
end PathTreeAccuracy3097

namespace PathTreeJoin3097

open Finset TreeSource3090 TreeSource3090.Protocol TreeSource3090.PathFrame
open PathTreeFamily3097 PathTreeCut3097 PathTreeArcs3097
open scoped BigOperators Classical
noncomputable section

variable {E : Type} [Fintype E] [DecidableEq E] {t k n : ℕ}

def Upper {q : ℕ} (bank : E → Fin q) (H : Finset (Finset E)) (good : Finset E → Prop) (k : ℕ) :=
  ∃ (root : Fin q) (state : Fin q → Finset E → ℕ) (combine : Fin q → Finset E → (Fin q → ℕ) → ℕ) (read : ℕ → Bool),
    root.val=0 ∧ (∀ v, ∀ D ∈ H, state v D < 2*(k.factorial*(1+(2^(k-1)-1)^2))) ∧
    (∀ v, ∀ D ∈ H, state v D=combine v (Mask bank v D)
      (fun u => if 3*v.val+1 ≤ u.val ∧ u.val ≤ 3*v.val+3 then state u D else 0)) ∧
    ∀ D ∈ H, read (state root D)=true ↔ good D

def Exact {q : ℕ} (bank : E → Fin q) (H : Finset (Finset E)) (good : Finset E → Prop) (k : ℕ) :=
  ∀ (order : Equiv.Perm (Fin q)) (j : ℕ) (C : Finset (Fin q)) (fwd rev : C → Arcs q),
    Function.Injective fwd → Function.Injective rev → (∀ i z, fwd i ≠ rev z) →
    (∀ i, (order (src (fwd i))).val < j ∧ j ≤ (order (dst (fwd i))).val ∧
      j ≤ (order (src (rev i))).val ∧ (order (dst (rev i))).val < j) →
    ∀ (_pivot : C) (h : ℕ) (msg : Finset E → Fin h) (out : Finset E → Fin h → Bool),
    let side := univ.filter (fun e : E => (order (bank e)).val < j)
    (∀ D ∈ H, out (D \ side) (msg (D ∩ side)) = true ↔ good D) →
      2*(k.factorial*(1+(2^(k-1)-1)^2))^(Fintype.card C) ≤ h

theorem assemble (F : Finset (Finset E)) (good : Finset E → Prop) (bank : E → Fin (size t))
    (M : Model (full (2*(size t-1)) k) src dst bank F good) (ht : 0<t)
    (dense : ∀ v, n*n ≤ 2*(size t)*(univ.filter (fun z : E => bank z=v)).card)
    (up : Upper bank (univ.map M.encode) good k) (ex : Exact bank (univ.map M.encode) good k) :
    PathTreeGoal3097.Goal F good n (size t) t k := by
  classical
  let H := univ.map M.encode
  have sub : H ⊆ F := by
    intro D hD
    obtain ⟨a,_,rfl⟩ := mem_map.mp hD
    exact (M.fit a).1
  refine ⟨bank,H,dense,exists_member M,sub,family_card M,up,?_⟩
  intro order
  obtain ⟨j,hj,jq,C,fwd,rev,cc,fi,ri,dis,split⟩ := PathTreeArcs3097.select ht order
  refine ⟨j,hj,jq,?_⟩
  intro side h seeds _ hs msg out hits total
  let W := (univ : Finset C).map ⟨fwd,fi⟩
  have wc : W.card = t+1 := by simp [W,cc]
  let seen (v : Fin (size t)) := (order v).val < j
  have early : ∀ i ∈ W, seen (src i) := by rintro _ hi; obtain ⟨z,_,rfl⟩ := mem_map.mp hi; exact (split z).1
  have late : ∀ i ∈ W, ¬seen (dst i) := by rintro _ hi; obtain ⟨z,_,rfl⟩ := mem_map.mp hi; exact Nat.not_lt.mpr (split z).2.1
  constructor
  · intro perfect
    have pp : (∑ u : Fin seeds, (H.filter (fun D => out u (D \ side) (msg u (D ∩ side)) = true ↔ good D)).card) = seeds * H.card := by
      convert! perfect using 1 <;> congr! (config := .unfoldSameFun) <;> first | exact Subsingleton.elim _ _ | funext <;> exact Subsingleton.elim _ _
    obtain ⟨u,ok⟩ := PathTreeAccuracy3097.seed_perfect H (fun z D => out z (D \ side) (msg z (D ∩ side)) = true ↔ good D) hs (by
      convert! pp using 1 <;> congr! (config := .unfoldSameFun) <;> first | exact Subsingleton.elim _ _ | funext <;> exact Subsingleton.elim _ _)
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (by omega : 0<C.card)
    have le := ex order j C fwd rev fi ri dis split ⟨i,hi⟩ h (msg u) (out u) ok
    simpa only [Fintype.card_coe,cc] using le
  · intro enough
    have le := PathTreeApprox3097.approximate M.encode bank src dst M.view seen W early late
      good (fun x => (M.fit x).2.symm) hs msg out enough
    simpa only [wc] using le

end
end PathTreeJoin3097

namespace PathTreeUpper3097

open scoped BigOperators
noncomputable section

abbrev B (q : ℕ) := Fin q
abbrev Bit := ZMod 2

def child {q : ℕ} (v u : B q) : Prop := 3*v.val+1 ≤ u.val ∧ u.val ≤ 3*v.val+3
instance {q : ℕ} (v u : B q) : Decidable (child v u) := by unfold child; infer_instance

def root {q : ℕ} (hq : 0 < q) : B q := ⟨0,hq⟩
def parent {q : ℕ} (u : B q) : B q := ⟨(u.val-1)/3,by have := u.isLt; omega⟩

theorem parent_child {q : ℕ} (u : B q) (h : 0 < u.val) : child (parent u) u := by
  simp only [child,parent]
  omega

theorem parent_unique {q : ℕ} {u v : B q} (h : child v u) : v = parent u := by
  apply Fin.ext
  change v.val = (u.val-1)/3
  unfold child at h
  omega

def subtotal {q : ℕ} (w : B q → Bit) (v : B q) : Bit :=
  w v + ∑ u : B q, if _h : child v u then subtotal w u else 0
termination_by q-v.val
decreasing_by
  have _hu := u.isLt
  unfold child at _h
  omega

theorem subtotal_step {q : ℕ} (w : B q → Bit) (v : B q) :
    subtotal w v = w v + ∑ u : B q, if child v u then subtotal w u else 0 := by
  rw [subtotal]
  apply congrArg (_ + ·)
  apply Finset.sum_congr rfl
  intro u _
  by_cases h : child v u <;> simp [h]

theorem child_sum {q : ℕ} (hq : 0<q) (f : B q → Bit) :
    (∑ v : B q, ∑ u : B q, if child v u then f u else 0) + f (root hq) = ∑ u, f u := by
  classical
  rw [Finset.sum_comm]
  have each (u : B q) : (∑ v : B q, if child v u then f u else 0) =
      if u ≠ root hq then f u else 0 := by
    by_cases h : u = root hq
    · subst u
      simp [child,root]
    · have pos : 0 < u.val := by
        by_contra! hn
        exact h (Fin.ext (by dsimp [root]; omega))
      rw [ite_eq_left h,Finset.sum_eq_single (parent u)]
      · simp [parent_child u pos]
      · intro v _ ne
        have hn : ¬ child v u := fun hch => ne (parent_unique hch)
        simp [hn]
      · simp
  simp_rw [each]
  rw [← Finset.sum_filter]
  have erased : (Finset.univ.filter (fun u : B q => u ≠ root hq)) = Finset.univ.erase (root hq) := by
    ext; simp
  rw [erased]
  exact Finset.sum_erase_add _ _ (Finset.mem_univ _)

theorem subtotal_root {q : ℕ} (hq : 0 < q) (w : B q → Bit) : subtotal w (root hq) = ∑ v, w v := by
  have all : (∑ v : B q, subtotal w v) = ∑ v, w v +
      (∑ v : B q, ∑ u : B q, if child v u then subtotal w u else 0) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => subtotal_step w v
  have desc := child_sum hq (subtotal w)
  linear_combination all + desc

variable {P C Z X : Type*} {q : ℕ}

/-- The ordinary query at each child consists of its normalized class and
the sign at the identity. The parent evaluates the class on its permutation
and evaluates its own opposite-direction query on the child's permutation. -/
structure Local (P C Z : Type*) (q : ℕ) where
  perm : B q → Z → P
  query : B q → Z → C
  offset : B q → Z → Bit
  pair : B q → B q → Z → P → C → Bit

def weight (data : Local P C Z q) (mask : B q → X → Z) (D : X) (v : B q) : Bit :=
  data.offset v (mask v D) + ∑ u : B q, if child v u then
    data.pair v u (mask v D) (data.perm u (mask u D)) (data.query u (mask u D)) else 0

variable [Fintype P] [Fintype C] [Inhabited P] [Inhabited C]

abbrev Msg (P C : Type*) := P × C × Bit

def code (m : Msg P C) : ℕ := (Fintype.equivFin (Msg P C) m).val
def decode (n : ℕ) : Msg P C := if h : n < Fintype.card (Msg P C)
  then (Fintype.equivFin (Msg P C)).symm ⟨n,h⟩ else default

@[simp] theorem decode_code (m : Msg P C) : decode (code m) = m := by
  unfold decode code
  rw [dite_eq_left (Fintype.equivFin (Msg P C) m).isLt]
  exact Equiv.symm_apply_apply _ _

theorem protocol (data : Local P C Z q) (mask : B q → X → Z) (H : Finset X)
    (good : X → Prop) (hq : 0 < q) {alph : ℕ} (cap : Fintype.card P * Fintype.card C ≤ alph)
    (truth : ∀ D ∈ H, good D ↔ (∑ v : B q, weight data mask D v) = 1) :
    ∃ (rt : B q) (state : B q → X → ℕ) (combine : B q → Z → (B q → ℕ) → ℕ) (read : ℕ → Bool),
      rt.val=0 ∧ (∀ v, ∀ D ∈ H, state v D < 2*alph) ∧
      (∀ v, ∀ D ∈ H, state v D = combine v (mask v D)
        (fun u => if child v u then state u D else 0)) ∧
      ∀ D ∈ H, read (state rt D) = true ↔ good D := by
  classical
  let message (v : B q) (D : X) : Msg P C :=
    (data.perm v (mask v D),data.query v (mask v D),subtotal (weight data mask D) v)
  let state (v : B q) (D : X) := code (message v D)
  let combine (v : B q) (z : Z) (sub : B q → ℕ) := code (data.perm v z,data.query v z,
    data.offset v z + ∑ u : B q, if child v u then
      let c : Msg P C := decode (sub u)
      data.pair v u z c.1 c.2.1 + c.2.2 else 0)
  let read (s : ℕ) := decide ( (decode s : Msg P C).2.2 = 1)
  refine ⟨root hq,state,combine,read,rfl,?_,?_,?_⟩
  · intro v D _
    apply ((Fintype.equivFin (Msg P C) (message v D)).isLt).trans_le
    simp only [Msg,Fintype.card_prod,ZMod.card]
    simpa only [mul_assoc,mul_left_comm,mul_comm] using Nat.mul_le_mul_left 2 cap
  · intro v D _
    apply congrArg code
    apply congrArg (fun b : Bit => (data.perm v (mask v D),data.query v (mask v D),b))
    rw [subtotal_step]
    unfold weight
    rw [add_assoc, ← Finset.sum_add_distrib]
    apply congrArg (_ + ·)
    apply Finset.sum_congr rfl
    intro u _
    by_cases h : child v u <;> simp [h,state,message]
    rfl
  · intro D hd
    simpa [read,state,message,subtotal_root hq] using (truth D hd).symm

end
end PathTreeUpper3097

/- Query classification from flixen5, open-goat/pequalnp-proofs PR #67042, commit bb982083a0c0d88afd52f354e76b2246e203401c, Apache-2.0. -/

namespace PermutationQueries3096

def bitFn {k : ℕ} (z : Finset (Fin k) × Finset (Fin k)) (π : Equiv.Perm (Fin k)) : Bool :=
  decide ((z.1.image π ∩ z.2).card % 2 = 1)

def normFn {k : ℕ} (z : Finset (Fin k) × Finset (Fin k)) (π : Equiv.Perm (Fin k)) : Bool :=
  xor (bitFn z π) (bitFn z 1)

def isTriv {k : ℕ} (z : Finset (Fin k) × Finset (Fin k)) : Prop :=
  z.1 = ∅ ∨ z.1 = Finset.univ ∨ z.2 = ∅ ∨ z.2 = Finset.univ

def isSame {k : ℕ} (x y : Finset (Fin k)) : Prop :=
  y = x ∨ y = xᶜ

lemma card_image_inter_eq_filter {k : ℕ} (X Y : Finset (Fin k)) (π : Equiv.Perm (Fin k)) :
    (X.image π ∩ Y).card = (X.filter (fun x => π x ∈ Y)).card := by
  symm
  apply Finset.card_bij (fun x _ => π x)
  · intro x hx
    rw [Finset.mem_filter] at hx
    exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ hx.1, hx.2⟩
  · intro x1 _ x2 _ h; exact π.injective h
  · intro y hy
    rw [Finset.mem_inter] at hy
    obtain ⟨x, hxX, rfl⟩ := Finset.mem_image.mp hy.1
    exact ⟨x, Finset.mem_filter.mpr ⟨hxX, hy.2⟩, rfl⟩

lemma swap_parity_iff {k : ℕ} (z : Finset (Fin k) × Finset (Fin k))
    (π : Equiv.Perm (Fin k)) {a b : Fin k} (hab : a ≠ b) :
    bitFn z (π * Equiv.swap a b) ≠ bitFn z π ↔
      ((a ∈ z.1) ≠ (b ∈ z.1)) ∧ ((π a ∈ z.2) ≠ (π b ∈ z.2)) := by
  let S1 := z.1.filter (fun x => π x ∈ z.2)
  let S2 := z.1.filter (fun x => (π * Equiv.swap a b) x ∈ z.2)
  have h1 : (z.1.image π ∩ z.2).card = S1.card := card_image_inter_eq_filter z.1 z.2 π
  have h2 : (z.1.image (π * Equiv.swap a b) ∩ z.2).card = S2.card :=
    card_image_inter_eq_filter z.1 z.2 (π * Equiv.swap a b)
  let Rest1 := S1.filter (fun x => x ≠ a ∧ x ≠ b)
  let Rest2 := S2.filter (fun x => x ≠ a ∧ x ≠ b)
  have hRest_eq : Rest1 = Rest2 := by
    ext x
    dsimp only [Rest1, Rest2, S1, S2]
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hx1, hx2⟩, hxa, hxb⟩
      refine ⟨⟨hx1, ?_⟩, hxa, hxb⟩
      change π (Equiv.swap a b x) ∈ z.2
      rwa [Equiv.swap_apply_of_ne_of_ne hxa hxb]
    · rintro ⟨⟨hx1, hx2⟩, hxa, hxb⟩
      refine ⟨⟨hx1, ?_⟩, hxa, hxb⟩
      change π (Equiv.swap a b x) ∈ z.2 at hx2
      rwa [Equiv.swap_apply_of_ne_of_ne hxa hxb] at hx2
  have hsplit : ∀ S : Finset (Fin k),
      S.card = (S.filter (fun x => x ≠ a ∧ x ≠ b)).card +
        (if a ∈ S then 1 else 0) + (if b ∈ S then 1 else 0) := by
    intro S
    have hpart := Finset.card_filter_add_card_filter_not (s := S) (fun x => x ≠ a ∧ x ≠ b)
    have hrem : (S.filter (fun x => ¬(x ≠ a ∧ x ≠ b))).card =
        (if a ∈ S then 1 else 0) + (if b ∈ S then 1 else 0) := by
      have heq : S.filter (fun x => ¬(x ≠ a ∧ x ≠ b)) =
          (if a ∈ S then {a} else ∅) ∪ (if b ∈ S then {b} else ∅) := by
        ext x
        by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;>
          by_cases hxa : x = a <;> by_cases hxb : x = b <;> simp_all
      rw [heq]
      by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp [ha, hb, hab]
    omega
  have hs1 := hsplit S1
  have hs2 := hsplit S2
  have ha1 : a ∈ S1 ↔ a ∈ z.1 ∧ π a ∈ z.2 := by simp [S1]
  have hb1 : b ∈ S1 ↔ b ∈ z.1 ∧ π b ∈ z.2 := by simp [S1]
  have ha2 : a ∈ S2 ↔ a ∈ z.1 ∧ π b ∈ z.2 := by
    dsimp only [S2]; rw [Finset.mem_filter]; simp [Equiv.Perm.coe_mul, Equiv.swap_apply_left]
  have hb2 : b ∈ S2 ↔ b ∈ z.1 ∧ π a ∈ z.2 := by
    dsimp only [S2]; rw [Finset.mem_filter]; simp [Equiv.Perm.coe_mul, Equiv.swap_apply_right]
  have hdiff : bitFn z (π * Equiv.swap a b) ≠ bitFn z π ↔ S2.card % 2 ≠ S1.card % 2 := by
    simp only [bitFn, h1, h2, ne_eq, decide_eq_decide]
    omega
  rw [hdiff, hs1, hs2]
  change (Rest2.card + (if a ∈ S2 then 1 else 0) + (if b ∈ S2 then 1 else 0)) % 2 ≠
      (Rest1.card + (if a ∈ S1 then 1 else 0) + (if b ∈ S1 then 1 else 0)) % 2 ↔ _
  rw [hRest_eq]
  simp only [ha1, hb1, ha2, hb2]
  by_cases hax : a ∈ z.1 <;> by_cases hbx : b ∈ z.1 <;>
    by_cases hay : π a ∈ z.2 <;> by_cases hby : π b ∈ z.2 <;>
    simp [hax, hbx, hay, hby] <;> omega

lemma exists_perm_map_two {k : ℕ} {a b u v : Fin k} (hab : a ≠ b) (huv : u ≠ v) :
    ∃ π : Equiv.Perm (Fin k), π a = u ∧ π b = v := by
  let s1 := Equiv.swap a u
  let b' := s1 b
  have hb'u : b' ≠ u := by
    intro h
    have : s1 b = s1 a := by simp [s1, b', h]
    exact hab (s1.injective this).symm
  let s2 := Equiv.swap b' v
  refine ⟨s2 * s1, ?_, ?_⟩
  · simp only [Equiv.Perm.coe_mul, Function.comp_apply, s1, Equiv.swap_apply_left, s2]
    exact Equiv.swap_apply_of_ne_of_ne hb'u.symm huv
  · simp [s2, b']

lemma bit_compl_left {k : ℕ} (X Y : Finset (Fin k)) (π : Equiv.Perm (Fin k)) :
    bitFn (Xᶜ, Y) π = xor (bitFn (X, Y) π) (decide (Y.card % 2 = 1)) := by
  have hdisj : Disjoint (Xᶜ.image π ∩ Y) (X.image π ∩ Y) := by
    rw [Finset.disjoint_left]
    intro y h1 h2
    obtain ⟨x1, hx1, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp h1).1
    obtain ⟨x2, hx2, heq⟩ := Finset.mem_image.mp (Finset.mem_inter.mp h2).1
    have := π.injective heq
    subst this
    exact (Finset.mem_compl.mp hx1) hx2
  have hunion : (Xᶜ.image π ∩ Y) ∪ (X.image π ∩ Y) = Y := by
    ext y
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_image, Finset.mem_compl]
    constructor
    · rintro (⟨_, hy⟩ | ⟨_, hy⟩) <;> exact hy
    · intro hy
      by_cases hx : π.symm y ∈ X
      · exact Or.inr ⟨⟨π.symm y, hx, π.apply_symm_apply y⟩, hy⟩
      · exact Or.inl ⟨⟨π.symm y, hx, π.apply_symm_apply y⟩, hy⟩
  have hsum : (Xᶜ.image π ∩ Y).card + (X.image π ∩ Y).card = Y.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  simp only [bitFn]
  by_cases h1 : (X.image π ∩ Y).card % 2 = 1 <;> by_cases h2 : Y.card % 2 = 1
  · have h3 : (Xᶜ.image π ∩ Y).card % 2 ≠ 1 := by omega
    simp [h1, h2, h3]
  · have h3 : (Xᶜ.image π ∩ Y).card % 2 = 1 := by omega
    simp [h1, h2, h3]
  · have h3 : (Xᶜ.image π ∩ Y).card % 2 = 1 := by omega
    simp [h1, h2, h3]
  · have h3 : (Xᶜ.image π ∩ Y).card % 2 ≠ 1 := by omega
    simp [h1, h2, h3]

lemma bit_compl_right {k : ℕ} (X Y : Finset (Fin k)) (π : Equiv.Perm (Fin k)) :
    bitFn (X, Yᶜ) π = xor (bitFn (X, Y) π) (decide (X.card % 2 = 1)) := by
  have hdisj : Disjoint (X.image π ∩ Yᶜ) (X.image π ∩ Y) := by
    rw [Finset.disjoint_left]
    intro y h1 h2
    exact (Finset.mem_compl.mp (Finset.mem_inter.mp h1).2) (Finset.mem_inter.mp h2).2
  have hunion : (X.image π ∩ Yᶜ) ∪ (X.image π ∩ Y) = X.image π := by
    ext y; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]; tauto
  have hsum : (X.image π ∩ Yᶜ).card + (X.image π ∩ Y).card = X.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_image_of_injective _ π.injective]
  simp only [bitFn]
  by_cases h1 : (X.image π ∩ Y).card % 2 = 1 <;> by_cases h2 : X.card % 2 = 1
  · have h3 : (X.image π ∩ Yᶜ).card % 2 ≠ 1 := by omega
    simp [h1, h2, h3]
  · have h3 : (X.image π ∩ Yᶜ).card % 2 = 1 := by omega
    simp [h1, h2, h3]
  · have h3 : (X.image π ∩ Yᶜ).card % 2 = 1 := by omega
    simp [h1, h2, h3]
  · have h3 : (X.image π ∩ Yᶜ).card % 2 ≠ 1 := by omega
    simp [h1, h2, h3]

lemma compl_eq_empty_imp {k : ℕ} {A : Finset (Fin k)} (h : Aᶜ = ∅) : A = Finset.univ := by
  ext x; simp only [Finset.mem_univ, iff_true]
  by_contra hnx
  have : x ∈ Aᶜ := Finset.mem_compl.mpr hnx
  rw [h] at this; exact Finset.notMem_empty x this

lemma compl_eq_univ_imp {k : ℕ} {A : Finset (Fin k)} (h : Aᶜ = Finset.univ) : A = ∅ := by
  ext x; simp only [Finset.notMem_empty, iff_false]
  intro hx
  have : x ∈ Aᶜ := by rw [h]; exact Finset.mem_univ x
  exact (Finset.mem_compl.mp this) hx

lemma xor_ne_iff (a b c d e f : Bool) (h1 : xor a c = xor d f) (h2 : xor b c = xor e f) :
    (a ≠ b ↔ d ≠ e) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> simp_all

lemma norm_compl_left {k : ℕ} (X Y : Finset (Fin k)) :
    normFn (Xᶜ, Y) = normFn (X, Y) := by
  funext π
  simp only [normFn, bit_compl_left]
  cases bitFn (X, Y) π <;> cases bitFn (X, Y) 1 <;> cases decide (Y.card % 2 = 1) <;> rfl

lemma norm_compl_right {k : ℕ} (X Y : Finset (Fin k)) :
    normFn (X, Yᶜ) = normFn (X, Y) := by
  funext π
  simp only [normFn, bit_compl_right]
  cases bitFn (X, Y) π <;> cases bitFn (X, Y) 1 <;> cases decide (X.card % 2 = 1) <;> rfl

lemma norm_eq_false_iff {k : ℕ} (z : Finset (Fin k) × Finset (Fin k)) :
    (normFn z = fun _ => false) ↔ isTriv z := by
  constructor
  · intro h
    by_contra hnt
    simp only [isTriv, not_or] at hnt
    obtain ⟨h1e, h1u, h2e, h2u⟩ := hnt
    obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr h1e
    have h1c : z.1ᶜ.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro hc; exact h1u (compl_eq_empty_imp hc)
    obtain ⟨b, hb⟩ := h1c
    have hbn : b ∉ z.1 := Finset.mem_compl.mp hb
    have hab : a ≠ b := fun heq => hbn (heq ▸ ha)
    obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.mpr h2e
    have h2c : z.2ᶜ.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro hc; exact h2u (compl_eq_empty_imp hc)
    obtain ⟨v, hv⟩ := h2c
    have hvn : v ∉ z.2 := Finset.mem_compl.mp hv
    have huv : u ≠ v := fun heq => hvn (heq ▸ hu)
    obtain ⟨π, hpa, hpb⟩ := exists_perm_map_two hab huv
    have hne : bitFn z (π * Equiv.swap a b) ≠ bitFn z π := by
      rw [swap_parity_iff z π hab, hpa, hpb]
      simp [ha, hbn, hu, hvn]
    have h1 := congrFun h (π * Equiv.swap a b)
    have h2 := congrFun h π
    dsimp [normFn] at h1 h2
    apply hne
    cases hb1 : bitFn z (π * Equiv.swap a b) <;> cases hb2 : bitFn z π <;> cases hb3 : bitFn z 1 <;>
      simp_all
  · intro ht
    funext π
    dsimp [normFn]
    have hconst : bitFn z π = bitFn z 1 := by
      rcases ht with h1 | h1 | h2 | h2
      · simp [bitFn, h1]
      · simp only [bitFn, h1]
        have himg : ∀ σ : Equiv.Perm (Fin k), (Finset.univ : Finset (Fin k)).image σ = Finset.univ := by
          intro σ; ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
          exact ⟨σ.symm y, σ.apply_symm_apply y⟩
        rw [himg π, himg 1]
      · simp [bitFn, h2]
      · simp only [bitFn, h2, Finset.inter_univ, Finset.card_image_of_injective _ π.injective,
          Finset.card_image_of_injective _ (1 : Equiv.Perm (Fin k)).injective]
    rw [hconst]; cases bitFn z 1 <;> rfl

lemma norm_eq_iff {k : ℕ} (z w : Finset (Fin k) × Finset (Fin k)) :
    normFn z = normFn w ↔ (isTriv z ∧ isTriv w) ∨ (isSame z.1 w.1 ∧ isSame z.2 w.2) := by
  constructor
  · intro heq
    by_cases htz : isTriv z
    · left
      refine ⟨htz, ?_⟩
      rw [← norm_eq_false_iff, ← heq, norm_eq_false_iff]
      exact htz
    · have htw : ¬ isTriv w := by
        intro h; apply htz; rw [← norm_eq_false_iff, heq, norm_eq_false_iff]; exact h
      right
      simp only [isTriv, not_or] at htz
      obtain ⟨h1e, h1u, h2e, h2u⟩ := htz
      obtain ⟨a0, ha0⟩ := Finset.nonempty_iff_ne_empty.mpr h1e
      obtain ⟨b0, hb0c⟩ := Finset.nonempty_iff_ne_empty.mpr (show z.1ᶜ ≠ ∅ from fun hc => h1u (compl_eq_empty_imp hc))
      have hb0 : b0 ∉ z.1 := Finset.mem_compl.mp hb0c
      have hab0 : a0 ≠ b0 := fun h => hb0 (h ▸ ha0)
      obtain ⟨u0, hu0⟩ := Finset.nonempty_iff_ne_empty.mpr h2e
      obtain ⟨v0, hv0c⟩ := Finset.nonempty_iff_ne_empty.mpr (show z.2ᶜ ≠ ∅ from fun hc => h2u (compl_eq_empty_imp hc))
      have hv0 : v0 ∉ z.2 := Finset.mem_compl.mp hv0c
      have huv0 : u0 ≠ v0 := fun h => hv0 (h ▸ hu0)
      have hswap_eq : ∀ (π : Equiv.Perm (Fin k)) {a b : Fin k}, a ≠ b →
          (((a ∈ z.1) ≠ (b ∈ z.1)) ∧ ((π a ∈ z.2) ≠ (π b ∈ z.2)) ↔
           ((a ∈ w.1) ≠ (b ∈ w.1)) ∧ ((π a ∈ w.2) ≠ (π b ∈ w.2))) := by
        intro π a b hab
        rw [← swap_parity_iff z π hab, ← swap_parity_iff w π hab]
        exact xor_ne_iff _ _ _ _ _ _ (congrFun heq (π * Equiv.swap a b)) (congrFun heq π)
      obtain ⟨π0, hpa0, hpb0⟩ := exists_perm_map_two hab0 huv0
      have hw0 := (hswap_eq π0 hab0).mp (by rw [hpa0, hpb0]; simp [ha0, hb0, hu0, hv0])
      rw [hpa0, hpb0] at hw0
      have h1_diff : ∀ a b : Fin k, a ≠ b → ((a ∈ z.1) ≠ (b ∈ z.1) ↔ (a ∈ w.1) ≠ (b ∈ w.1)) := by
        intro a b hab
        obtain ⟨π, hpa, hpb⟩ := exists_perm_map_two hab huv0
        have hs := hswap_eq π hab
        rw [hpa, hpb] at hs
        have hzy : (u0 ∈ z.2) ≠ (v0 ∈ z.2) := by simp [hu0, hv0]
        have hwy : (u0 ∈ w.2) ≠ (v0 ∈ w.2) := hw0.2
        exact ⟨fun h => (hs.mp ⟨h, hzy⟩).1, fun h => (hs.mpr ⟨h, hwy⟩).1⟩
      have h2_diff : ∀ u v : Fin k, u ≠ v → ((u ∈ z.2) ≠ (v ∈ z.2) ↔ (u ∈ w.2) ≠ (v ∈ w.2)) := by
        intro u v huv
        obtain ⟨π, hpa, hpb⟩ := exists_perm_map_two hab0 huv
        have hs := hswap_eq π hab0
        rw [hpa, hpb] at hs
        have hzx : (a0 ∈ z.1) ≠ (b0 ∈ z.1) := by simp [ha0, hb0]
        have hwx : (a0 ∈ w.1) ≠ (b0 ∈ w.1) := hw0.1
        exact ⟨fun h => (hs.mp ⟨hzx, h⟩).2, fun h => (hs.mpr ⟨hwx, h⟩).2⟩
      constructor
      · by_cases hsame0 : a0 ∈ w.1
        · left; ext x
          by_cases hxa : x = a0
          · subst hxa; simp [ha0, hsame0]
          · have hd := h1_diff x a0 hxa
            by_cases hxz : x ∈ z.1 <;> by_cases hxw : x ∈ w.1 <;> simp_all
        · right; ext x
          rw [Finset.mem_compl]
          by_cases hxa : x = a0
          · subst hxa; simp [ha0, hsame0]
          · have hd := h1_diff x a0 hxa
            by_cases hxz : x ∈ z.1 <;> by_cases hxw : x ∈ w.1 <;> simp_all
      · by_cases hsame0 : u0 ∈ w.2
        · left; ext y
          by_cases hyu : y = u0
          · subst hyu; simp [hu0, hsame0]
          · have hd := h2_diff y u0 hyu
            by_cases hyz : y ∈ z.2 <;> by_cases hyw : y ∈ w.2 <;> simp_all
        · right; ext y
          rw [Finset.mem_compl]
          by_cases hyu : y = u0
          · subst hyu; simp [hu0, hsame0]
          · have hd := h2_diff y u0 hyu
            by_cases hyz : y ∈ z.2 <;> by_cases hyw : y ∈ w.2 <;> simp_all
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rw [(norm_eq_false_iff z).mpr h1, (norm_eq_false_iff w).mpr h2]
    · rcases z with ⟨X1, Y1⟩; rcases w with ⟨X2, Y2⟩
      dsimp [isSame] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · rfl
      · exact (norm_compl_right _ _).symm
      · exact (norm_compl_left _ _).symm
      · rw [norm_compl_right, norm_compl_left]

lemma card_good_subsets (k : ℕ) (hk : 2 ≤ k) :
    (Finset.univ.filter (fun A : Finset (Fin k) => (⟨0, by omega⟩ : Fin k) ∈ A ∧ A ≠ Finset.univ)).card =
      2 ^ (k - 1) - 1 := by
  let z0 : Fin k := ⟨0, by omega⟩
  let S_with : Finset (Finset (Fin k)) := Finset.univ.filter (fun A => z0 ∈ A)
  have hS_with : S_with.card = 2 ^ (k - 1) := by
    let Rest : Finset (Fin k) := Finset.univ.erase z0
    have hRest : Rest.card = k - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have hbij : S_with.card = Rest.powerset.card := by
      apply Finset.card_bij (fun A _ => A.erase z0)
      · intro A _
        rw [Finset.mem_powerset]
        intro x hx
        exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ _⟩
      · intro A1 hA1 A2 hA2 heq
        have h1 : z0 ∈ A1 := (Finset.mem_filter.mp hA1).2
        have h2 : z0 ∈ A2 := (Finset.mem_filter.mp hA2).2
        rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, heq]
      · intro B hB
        have hsub : B ⊆ Rest := Finset.mem_powerset.mp hB
        have hnot : z0 ∉ B := fun h => (Finset.mem_erase.mp (hsub h)).1 rfl
        refine ⟨insert z0 B, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _⟩, ?_⟩
        exact Finset.erase_insert hnot
    rw [hbij, Finset.card_powerset, hRest]
  have heq : Finset.univ.filter (fun A : Finset (Fin k) => z0 ∈ A ∧ A ≠ Finset.univ) =
      S_with.erase Finset.univ := by
    ext A; simp [S_with]; tauto
  have huniv_in : (Finset.univ : Finset (Fin k)) ∈ S_with :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩
  rw [heq, Finset.card_erase_of_mem huniv_in, hS_with]

lemma card_even_good_subsets (k : ℕ) (hk : 2 ≤ k) (heven : k % 2 = 0) :
    (Finset.univ.filter (fun A : Finset (Fin k) =>
      (⟨0, by omega⟩ : Fin k) ∈ A ∧ A ≠ Finset.univ ∧ A.card % 2 = 0)).card =
      2 ^ (k - 2) - 1 := by
  let z0 : Fin k := ⟨0, by omega⟩
  let z1 : Fin k := ⟨1, by omega⟩
  have hz01 : z0 ≠ z1 := by intro h; have := congrArg Fin.val h; simp [z0, z1] at this
  let S_with : Finset (Finset (Fin k)) := Finset.univ.filter (fun A => z0 ∈ A)
  let S_even : Finset (Finset (Fin k)) := S_with.filter (fun A => A.card % 2 = 0)
  let S_odd : Finset (Finset (Fin k)) := S_with.filter (fun A => A.card % 2 ≠ 0)
  have hS_with : S_with.card = 2 ^ (k - 1) := by
    let Rest : Finset (Fin k) := Finset.univ.erase z0
    have hRest : Rest.card = k - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have hbij : S_with.card = Rest.powerset.card := by
      apply Finset.card_bij (fun A _ => A.erase z0)
      · intro A _; rw [Finset.mem_powerset]; intro x hx
        exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ _⟩
      · intro A1 hA1 A2 hA2 heq
        rw [← Finset.insert_erase (Finset.mem_filter.mp hA1).2,
          ← Finset.insert_erase (Finset.mem_filter.mp hA2).2, heq]
      · intro B hB
        have hnot : z0 ∉ B := fun h => (Finset.mem_erase.mp ((Finset.mem_powerset.mp hB) h)).1 rfl
        exact ⟨insert z0 B, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _⟩,
          Finset.erase_insert hnot⟩
    rw [hbij, Finset.card_powerset, hRest]
  let toggle (A : Finset (Fin k)) : Finset (Fin k) :=
    if z1 ∈ A then A.erase z1 else insert z1 A
  have htoggle_invol : ∀ A, toggle (toggle A) = A := by
    intro A; dsimp [toggle]
    by_cases h : z1 ∈ A
    · rw [ite_eq_left h, ite_eq_right (Finset.notMem_erase z1 A), Finset.insert_erase h]
    · rw [ite_eq_right h, ite_eq_left (Finset.mem_insert_self z1 A), Finset.erase_insert h]
  have htoggle_z0 : ∀ A, z0 ∈ toggle A ↔ z0 ∈ A := by
    intro A; dsimp [toggle]
    by_cases h : z1 ∈ A
    · rw [ite_eq_left h]; simp [hz01]
    · rw [ite_eq_right h]; simp [hz01]
  have htoggle_card : ∀ A, (toggle A).card % 2 ≠ A.card % 2 := by
    intro A; dsimp [toggle]
    by_cases h : z1 ∈ A
    · rw [ite_eq_left h]; have := Finset.card_erase_add_one h; omega
    · rw [ite_eq_right h, Finset.card_insert_of_notMem h]; omega
  have heq_eo : S_even.card = S_odd.card := by
    apply Finset.card_bij (fun A _ => toggle A)
    · intro A hA
      have h1 : z0 ∈ A := (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).2
      have h2 : A.card % 2 = 0 := (Finset.mem_filter.mp hA).2
      have h3 := htoggle_card A
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (htoggle_z0 A).mpr h1⟩, by omega⟩
    · intro A1 _ A2 _ h
      have := congrArg toggle h
      rwa [htoggle_invol, htoggle_invol] at this
    · intro B hB
      have h1 : z0 ∈ B := (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).2
      have h2 : B.card % 2 ≠ 0 := (Finset.mem_filter.mp hB).2
      have h3 := htoggle_card B
      refine ⟨toggle B, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (htoggle_z0 B).mpr h1⟩, by omega⟩, htoggle_invol B⟩
  have hsum_eo : S_even.card + S_odd.card = S_with.card :=
    Finset.card_filter_add_card_filter_not (s := S_with) (fun A => A.card % 2 = 0)
  have hpow : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by
    have h1 : k - 1 = (k - 2) + 1 := by omega
    rw [h1, pow_succ, mul_comm]
  have hS_even : S_even.card = 2 ^ (k - 2) := by omega
  have heq : Finset.univ.filter (fun A : Finset (Fin k) => z0 ∈ A ∧ A ≠ Finset.univ ∧ A.card % 2 = 0) =
      S_even.erase Finset.univ := by
    ext A; simp [S_even, S_with]; tauto
  have huniv_in : (Finset.univ : Finset (Fin k)) ∈ S_even := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_⟩
    rw [Finset.card_univ, Fintype.card_fin]; exact heven
  rw [heq, Finset.card_erase_of_mem huniv_in, hS_even]

theorem main_proof (k : ℕ) (hk : 2 ≤ k) :
    let I := Fin k
    let Z := Finset I × Finset I
    let classes := Finset.univ.image (normFn (k := k))
    (∀ z : Z, (normFn z = fun _ => false) ↔ isTriv z) ∧
    (∀ z w : Z, normFn z = normFn w ↔
      (isTriv z ∧ isTriv w) ∨ (isSame z.1 w.1 ∧ isSame z.2 w.2)) ∧
    classes.card = 1 + (2 ^ (k - 1) - 1) ^ 2 ∧
    (classes.filter (fun f => ∀ z w : Z, normFn z = f → normFn w = f →
      bitFn z 1 = bitFn w 1)).card = (if k % 2 = 1 then 0 else (2 ^ (k - 2) - 1) ^ 2) := by
  classical
  intro I Z classes
  refine ⟨norm_eq_false_iff, norm_eq_iff, ?_, ?_⟩
  · let z0 : I := ⟨0, by omega⟩
    let Good : Finset (Finset I) := Finset.univ.filter (fun A => z0 ∈ A ∧ A ≠ Finset.univ)
    have hGood_card : Good.card = 2 ^ (k - 1) - 1 := card_good_subsets k hk
    have hGood_nt : ∀ A ∈ Good, A ≠ ∅ ∧ A ≠ Finset.univ := by
      intro A hA
      have h0 : z0 ∈ A := (Finset.mem_filter.mp hA).2.1
      have hu : A ≠ Finset.univ := (Finset.mem_filter.mp hA).2.2
      exact ⟨Finset.nonempty_iff_ne_empty.mp ⟨z0, h0⟩, hu⟩
    have hclasses_eq : classes = insert (fun _ => false) ((Good ×ˢ Good).image normFn) := by
      ext f
      simp only [classes, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_product]
      constructor
      · rintro ⟨z, rfl⟩
        by_cases htz : isTriv z
        · exact Or.inl ((norm_eq_false_iff z).mpr htz)
        · right
          simp only [isTriv, not_or] at htz
          let A' := if z0 ∈ z.1 then z.1 else z.1ᶜ
          let B' := if z0 ∈ z.2 then z.2 else z.2ᶜ
          have hA' : A' ∈ Good := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
            · dsimp [A']; by_cases h : z0 ∈ z.1 <;> simp [h]
            · dsimp [A']; by_cases h : z0 ∈ z.1
              · rw [ite_eq_left h]; exact htz.2.1
              · rw [ite_eq_right h]; intro hc; exact htz.1 (compl_eq_univ_imp hc)
          have hB' : B' ∈ Good := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
            · dsimp [B']; by_cases h : z0 ∈ z.2 <;> simp [h]
            · dsimp [B']; by_cases h : z0 ∈ z.2
              · rw [ite_eq_left h]; exact htz.2.2.2
              · rw [ite_eq_right h]; intro hc; exact htz.2.2.1 (compl_eq_univ_imp hc)
          refine ⟨(A', B'), ⟨hA', hB'⟩, ?_⟩
          rw [norm_eq_iff]; right
          constructor
          · dsimp [A', isSame]; by_cases h : z0 ∈ z.1
            · rw [ite_eq_left h]; exact Or.inl rfl
            · rw [ite_eq_right h]; exact Or.inr (by simp)
          · dsimp [B', isSame]; by_cases h : z0 ∈ z.2
            · rw [ite_eq_left h]; exact Or.inl rfl
            · rw [ite_eq_right h]; exact Or.inr (by simp)
      · rintro (rfl | ⟨z, _, rfl⟩)
        · exact ⟨(∅, ∅), (norm_eq_false_iff (∅, ∅)).mpr (Or.inl rfl)⟩
        · exact ⟨z, rfl⟩
    have hfalse_not : (fun _ => false) ∉ (Good ×ˢ Good).image normFn := by
      intro hmem
      obtain ⟨z, hz, heq⟩ := Finset.mem_image.mp hmem
      have htz := (norm_eq_false_iff z).mp heq
      have h1 := hGood_nt z.1 (Finset.mem_product.mp hz).1
      have h2 := hGood_nt z.2 (Finset.mem_product.mp hz).2
      rcases htz with h | h | h | h
      · exact h1.1 h
      · exact h1.2 h
      · exact h2.1 h
      · exact h2.2 h
    have hinj : Set.InjOn normFn ((Good ×ˢ Good : Finset Z) : Set Z) := by
      intro z1 hz1 z2 hz2 heq
      have h1a := hGood_nt z1.1 (Finset.mem_product.mp hz1).1
      have h1b := hGood_nt z1.2 (Finset.mem_product.mp hz1).2
      have hnt1 : ¬ isTriv z1 := by simp [isTriv, h1a.1, h1a.2, h1b.1, h1b.2]
      have hiff := (norm_eq_iff z1 z2).mp heq
      rcases hiff with ⟨ht1, _⟩ | ⟨hs1, hs2⟩
      · exact absurd ht1 hnt1
      · have h01a : z0 ∈ z1.1 := (Finset.mem_filter.mp (Finset.mem_product.mp hz1).1).2.1
        have h02a : z0 ∈ z2.1 := (Finset.mem_filter.mp (Finset.mem_product.mp hz2).1).2.1
        have h01b : z0 ∈ z1.2 := (Finset.mem_filter.mp (Finset.mem_product.mp hz1).2).2.1
        have h02b : z0 ∈ z2.2 := (Finset.mem_filter.mp (Finset.mem_product.mp hz2).2).2.1
        have heq1 : z1.1 = z2.1 := by
          rcases hs1 with h | h
          · exact h.symm
          · rw [h] at h02a; exact absurd h01a (Finset.mem_compl.mp h02a)
        have heq2 : z1.2 = z2.2 := by
          rcases hs2 with h | h
          · exact h.symm
          · rw [h] at h02b; exact absurd h01b (Finset.mem_compl.mp h02b)
        exact Prod.ext heq1 heq2
    rw [hclasses_eq, Finset.card_insert_of_notMem hfalse_not,
      Finset.card_image_of_injOn hinj, Finset.card_product, hGood_card, sq]
    omega
  · let z0 : I := ⟨0, by omega⟩
    let Good : Finset (Finset I) := Finset.univ.filter (fun A => z0 ∈ A ∧ A ≠ Finset.univ)
    let EvenGood : Finset (Finset I) := Finset.univ.filter (fun A => z0 ∈ A ∧ A ≠ Finset.univ ∧ A.card % 2 = 0)
    have hGood_nt : ∀ A ∈ Good, A ≠ ∅ ∧ A ≠ Finset.univ := by
      intro A hA
      exact ⟨Finset.nonempty_iff_ne_empty.mp ⟨z0, (Finset.mem_filter.mp hA).2.1⟩, (Finset.mem_filter.mp hA).2.2⟩
    let constProp (f : Equiv.Perm I → Bool) : Prop :=
      ∀ z w : Z, normFn z = f → normFn w = f → bitFn z 1 = bitFn w 1
    have hfalse_not_const : ¬ constProp (fun _ => false) := by
      intro hc
      have h1 : normFn ((∅ : Finset I), (∅ : Finset I)) = fun _ => false :=
        (norm_eq_false_iff _).mpr (Or.inl rfl)
      have h2 : normFn (Finset.univ, ({z0} : Finset I)) = fun _ => false :=
        (norm_eq_false_iff _).mpr (Or.inr (Or.inl rfl))
      have heq := hc ((∅ : Finset I), (∅ : Finset I)) (Finset.univ, {z0}) h1 h2
      have hb1 : bitFn ((∅ : Finset I), (∅ : Finset I)) 1 = false := by simp [bitFn]
      have hb2 : bitFn (Finset.univ, ({z0} : Finset I)) 1 = true := by
        simp [bitFn]
      rw [hb1, hb2] at heq; cases heq
    have hnt_const_iff : ∀ z : Z, ¬ isTriv z →
        (constProp (normFn z) ↔ z.1.card % 2 = 0 ∧ z.2.card % 2 = 0 ∧ k % 2 = 0) := by
      intro z hnt
      constructor
      · intro hc
        have h1 := hc z (z.1ᶜ, z.2) rfl (norm_compl_left z.1 z.2)
        have h2 := hc z (z.1, z.2ᶜ) rfl (norm_compl_right z.1 z.2)
        have h3 := hc z (z.1ᶜ, z.2ᶜ) rfl (by rw [norm_compl_right, norm_compl_left])
        rw [bit_compl_left] at h1
        rw [bit_compl_right] at h2
        rw [bit_compl_right, bit_compl_left] at h3
        have hy0 : z.2.card % 2 = 0 := by
          by_contra hy1
          have hyt : decide (z.2.card % 2 = 1) = true := by simp; omega
          rw [hyt] at h1; cases bitFn z 1 <;> simp at h1
        have hx0 : z.1.card % 2 = 0 := by
          by_contra hx1
          have hxt : decide (z.1.card % 2 = 1) = true := by simp; omega
          rw [hxt] at h2; cases bitFn z 1 <;> simp at h2
        have hk0 : k % 2 = 0 := by
          have hxc : z.1ᶜ.card = k - z.1.card := by
            rw [Finset.card_compl, Fintype.card_fin]
          have hle : z.1.card ≤ k := by simpa [I, Fintype.card_fin] using Finset.card_le_univ z.1
          have hyf : decide (z.2.card % 2 = 1) = false := by simp; omega
          rw [hyf] at h3
          by_contra hk1
          have hxt : decide (z.1ᶜ.card % 2 = 1) = true := by simp; omega
          rw [hxt] at h3; cases bitFn z 1 <;> simp at h3
        exact ⟨hx0, hy0, hk0⟩
      · rintro ⟨hx0, hy0, hk0⟩ u v hu hv
        have hzu := (norm_eq_iff z u).mp hu.symm
        have hzv := (norm_eq_iff z v).mp hv.symm
        have hbit_eq : ∀ w : Z, isSame z.1 w.1 ∧ isSame z.2 w.2 → bitFn w 1 = bitFn z 1 := by
          intro w ⟨hs1, hs2⟩
          have hxc : z.1ᶜ.card % 2 = 0 := by
            rw [Finset.card_compl, Fintype.card_fin]
            have hle : z.1.card ≤ k := by simpa [I, Fintype.card_fin] using Finset.card_le_univ z.1
            omega
          rcases w with ⟨wx, wy⟩
          dsimp [isSame] at hs1 hs2
          rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl
          · rfl
          · rw [bit_compl_right]; have : decide (z.1.card % 2 = 1) = false := by simp; omega
            rw [this]; cases bitFn z 1 <;> rfl
          · rw [bit_compl_left]; have : decide (z.2.card % 2 = 1) = false := by simp; omega
            rw [this]; cases bitFn z 1 <;> rfl
          · rw [bit_compl_right, bit_compl_left]
            have h1 : decide (z.2.card % 2 = 1) = false := by simp; omega
            have h2 : decide (z.1ᶜ.card % 2 = 1) = false := by simp; omega
            rw [h1, h2]; cases bitFn z 1 <;> rfl
        rcases hzu with ⟨htz, _⟩ | hsu
        · exact absurd htz hnt
        · rcases hzv with ⟨htz, _⟩ | hsv
          · exact absurd htz hnt
          · rw [hbit_eq u hsu, hbit_eq v hsv]
    by_cases hodd : k % 2 = 1
    · rw [ite_eq_left hodd]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro f hf hc
      obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hf
      by_cases htz : isTriv z
      · rw [(norm_eq_false_iff z).mpr htz] at hc
        exact hfalse_not_const hc
      · have h3 := (hnt_const_iff z htz).mp hc
        omega
    · rw [ite_eq_right hodd]
      have heven : k % 2 = 0 := by omega
      have hfilt_eq : classes.filter constProp = (EvenGood ×ˢ EvenGood).image normFn := by
        ext f
        simp only [classes, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_product]
        constructor
        · rintro ⟨⟨z, rfl⟩, hc⟩
          have hnt : ¬ isTriv z := by
            intro htz; rw [(norm_eq_false_iff z).mpr htz] at hc; exact hfalse_not_const hc
          obtain ⟨hx0, hy0, _⟩ := (hnt_const_iff z hnt).mp hc
          simp only [isTriv, not_or] at hnt
          let A' := if z0 ∈ z.1 then z.1 else z.1ᶜ
          let B' := if z0 ∈ z.2 then z.2 else z.2ᶜ
          have hle1 : z.1.card ≤ k := by simpa [I, Fintype.card_fin] using Finset.card_le_univ z.1
          have hle2 : z.2.card ≤ k := by simpa [I, Fintype.card_fin] using Finset.card_le_univ z.2
          have hA' : A' ∈ EvenGood := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
            · dsimp [A']; by_cases h : z0 ∈ z.1 <;> simp [h]
            · dsimp [A']; by_cases h : z0 ∈ z.1
              · rw [ite_eq_left h]; exact hnt.2.1
              · rw [ite_eq_right h]; intro hc'; exact hnt.1 (compl_eq_univ_imp hc')
            · dsimp [A']; by_cases h : z0 ∈ z.1
              · rw [ite_eq_left h]; exact hx0
              · rw [ite_eq_right h, Finset.card_compl, Fintype.card_fin]; omega
          have hB' : B' ∈ EvenGood := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
            · dsimp [B']; by_cases h : z0 ∈ z.2 <;> simp [h]
            · dsimp [B']; by_cases h : z0 ∈ z.2
              · rw [ite_eq_left h]; exact hnt.2.2.2
              · rw [ite_eq_right h]; intro hc'; exact hnt.2.2.1 (compl_eq_univ_imp hc')
            · dsimp [B']; by_cases h : z0 ∈ z.2
              · rw [ite_eq_left h]; exact hy0
              · rw [ite_eq_right h, Finset.card_compl, Fintype.card_fin]; omega
          refine ⟨(A', B'), ⟨hA', hB'⟩, ?_⟩
          rw [norm_eq_iff]; right
          constructor
          · dsimp [A', isSame]; by_cases h : z0 ∈ z.1
            · rw [ite_eq_left h]; exact Or.inl rfl
            · rw [ite_eq_right h]; exact Or.inr (by simp)
          · dsimp [B', isSame]; by_cases h : z0 ∈ z.2
            · rw [ite_eq_left h]; exact Or.inl rfl
            · rw [ite_eq_right h]; exact Or.inr (by simp)
        · rintro ⟨z, ⟨hz1, hz2⟩, rfl⟩
          refine ⟨⟨z, rfl⟩, ?_⟩
          have hz1m := (Finset.mem_filter.mp hz1).2
          have hz2m := (Finset.mem_filter.mp hz2).2
          have hnt : ¬ isTriv z := by
            simp only [isTriv, not_or]
            exact ⟨Finset.nonempty_iff_ne_empty.mp ⟨z0, hz1m.1⟩, hz1m.2.1,
              Finset.nonempty_iff_ne_empty.mp ⟨z0, hz2m.1⟩, hz2m.2.1⟩
          exact (hnt_const_iff z hnt).mpr ⟨hz1m.2.2, hz2m.2.2, heven⟩
      have hinj : Set.InjOn normFn ((EvenGood ×ˢ EvenGood : Finset Z) : Set Z) := by
        intro z1 hz1 z2 hz2 heq
        have hz1a := (Finset.mem_filter.mp (Finset.mem_product.mp hz1).1).2
        have hz1b := (Finset.mem_filter.mp (Finset.mem_product.mp hz1).2).2
        have hz2a := (Finset.mem_filter.mp (Finset.mem_product.mp hz2).1).2
        have hz2b := (Finset.mem_filter.mp (Finset.mem_product.mp hz2).2).2
        have hnt1 : ¬ isTriv z1 := by
          simp only [isTriv, not_or]
          exact ⟨Finset.nonempty_iff_ne_empty.mp ⟨z0, hz1a.1⟩, hz1a.2.1,
            Finset.nonempty_iff_ne_empty.mp ⟨z0, hz1b.1⟩, hz1b.2.1⟩
        rcases (norm_eq_iff z1 z2).mp heq with ⟨ht1, _⟩ | ⟨hs1, hs2⟩
        · exact absurd ht1 hnt1
        · have heq1 : z1.1 = z2.1 := by
            rcases hs1 with h | h
            · exact h.symm
            · have h02 := hz2a.1; rw [h] at h02; exact absurd hz1a.1 (Finset.mem_compl.mp h02)
          have heq2 : z1.2 = z2.2 := by
            rcases hs2 with h | h
            · exact h.symm
            · have h02 := hz2b.1; rw [h] at h02; exact absurd hz1b.1 (Finset.mem_compl.mp h02)
          exact Prod.ext heq1 heq2
      rw [hfilt_eq, Finset.card_image_of_injOn hinj, Finset.card_product,
        card_even_good_subsets k hk heven, sq]

end PermutationQueries3096

namespace PathTreeProtocol3097
open PathTreeUpper3097
open scoped BigOperators Classical
noncomputable section

abbrev PermK (k : ℕ) := Equiv.Perm (Fin k)
abbrev Query (k : ℕ) := TreeSource3090.PairQuery (Fin k)
abbrev Arts := PathTreeArcs3097.Arcs
open PathTreeArcs3097 (arc src dst edgeOf)
open PermutationQueries3096 (bitFn normFn)

def bitVal (b : Bool) : Bit := if b then 1 else 0
def χ (b : Bit) : ℝ := if b=1 then -1 else 1

@[simp] theorem χ_bitVal (b : Bool) : χ (bitVal b) = TreeSource3090.bitSign b := by
  cases b <;> norm_num [χ,bitVal,TreeSource3090.bitSign]

theorem χ_add (a b : Bit) : χ (a+b) = χ a * χ b := by
  have zeroOne (x : Bit) : x=0 ∨ x=1 := by revert x; decide
  rcases zeroOne a with rfl|rfl <;> rcases zeroOne b with rfl|rfl <;>
    norm_num [χ,show (1:Bit)+1=0 by decide]
  decide

theorem χ_sum {ι : Type*} (s : Finset ι) (f : ι → Bit) : χ (∑ i ∈ s, f i) = ∏ i ∈ s, χ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => norm_num [χ]
  | insert i s hi ih => simp [hi,χ_add,ih]

def sets (z : Query k) : Finset (Fin k) × Finset (Fin k) :=
  (Finset.univ.filter (fun i => z.1 i = true),Finset.univ.filter (fun i => z.2 i = true))

def raw (p : PermK k) (z : Query k) : Bit := bitVal (bitFn (sets z) p)

theorem query_sign (p : PermK k) (z : Query k) : TreeSource3090.querySign p z.1 z.2 = χ (raw p z) := by
  let T := Finset.univ.filter (fun i => (z.1 i && z.2 (p i)) = true)
  have count : ((sets z).1.image p ∩ (sets z).2).card = T.card := by
    rw [PermutationQueries3096.card_image_inter_eq_filter]
    congr 1
    ext i
    simp [sets,T]
  have expand (i : Fin k) : TreeSource3090.bitSign (z.1 i && z.2 (p i)) =
      if (z.1 i && z.2 (p i)) = true then (-1:ℝ) else 1 := rfl
  rw [TreeSource3090.querySign]
  simp_rw [expand]
  rw [← Finset.prod_filter]
  change (∏ _i ∈ T, (-1:ℝ)) = _
  simp only [Finset.prod_const,raw,χ_bitVal,bitFn,count,TreeSource3090.bitSign,decide_eq_true_eq]
  simp only [neg_one_pow_eq_ite,Nat.even_iff]
  split <;> split <;> rename_i h t <;> first | rfl | omega

def classes (k : ℕ) := Finset.univ.image (normFn (k := k))
abbrev Cls (k : ℕ) := ↥(classes k)
def normalized (z : Query k) : Cls k :=
  ⟨normFn (sets z), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

instance {k : ℕ} : Inhabited (Cls k) := ⟨normalized (fun _ => false,fun _ => false)⟩

theorem classes_card (k : ℕ) (hk : 2 ≤ k) : Fintype.card (Cls k) = 1+(2^(k-1)-1)^2 := by
  rw [Fintype.card_coe]
  exact (PermutationQueries3096.main_proof k hk).2.2.1

theorem normalized_raw (p : PermK k) (z : Query k) :
    raw 1 z + bitVal ((normalized z).val p) = raw p z := by
  change bitVal (bitFn (sets z) 1) + bitVal (xor (bitFn (sets z) p) (bitFn (sets z) 1)) =
    bitVal (bitFn (sets z) p)
  cases bitFn (sets z) p <;> cases bitFn (sets z) 1 <;> decide

def liftEdge {q : ℕ} {T : Type*} (rootVal : T) (f : Fin (q-1) → T) (v : B q) : T :=
  if h : 0<v.val then f (edgeOf v h) else rootVal

@[simp] theorem lift_root {q : ℕ} {T : Type*} (hq : 0<q) (c : T) (f : Fin (q-1) → T) :
    liftEdge c f (root hq) = c := by simp [liftEdge,root]

@[simp] theorem lift_child {q : ℕ} {T : Type*} (c : T) (f : Fin (q-1) → T) (e : Fin (q-1)) :
    liftEdge c f (PathTreeArcs3097.child e) = f e := by
  simp [liftEdge,PathTreeArcs3097.child,edgeOf]

theorem sum_vertices {q : ℕ} (hq : 0<q) (f : B q → Bit) :
    (∑ v, f v) = f (root hq) + ∑ e : Fin (q-1), f (PathTreeArcs3097.child e) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q≠0)
  change (∑ v : Fin (n+1), f v) = f 0 + ∑ i : Fin n, f i.succ
  exact Fin.sum_univ_succ f

theorem sum_axes {q : ℕ} (w : Arts q → Bit) :
    (∑ a, w a) = ∑ e : Fin (q-1), (w (arc e false) + w (arc e true)) := by
  rw [← finProdFinEquiv.sum_comp w,Fintype.sum_prod_type,Fin.sum_univ_two,Finset.sum_add_distrib]
  rfl

variable {q k : ℕ} {Z X : Type}

def treeData (getP : Arts q → Z → PermK k) (getQ : Arts q → Z → Query k) :
    Local (PermK k) (Cls k) Z q where
  perm v z := liftEdge 1 (fun i => getP (arc i false) z) v
  query v z := liftEdge default (fun i => normalized (getQ (arc i true) z)) v
  offset v z := liftEdge 0 (fun i => raw 1 (getQ (arc i true) z)) v
  pair _ u z p c := liftEdge 0 (fun i =>
    raw p (getQ (arc i false) z) + bitVal (c.val (getP (arc i true) z))) u

def edgeBit (getP : Arts q → Z → PermK k) (getQ : Arts q → Z → Query k)
    (mask : B q → X → Z) (D : X) (a : Arts q) : Bit :=
  raw (getP a (mask (src a) D)) (getQ a (mask (dst a) D))

theorem weight_sum (hq : 0<q) (getP : Arts q → Z → PermK k) (getQ : Arts q → Z → Query k)
    (mask : B q → X → Z) (D : X) :
    (∑ v, weight (treeData getP getQ) mask D v) = ∑ a, edgeBit getP getQ mask D a := by
  let data := treeData getP getQ
  let off (v : B q) := data.offset v (mask v D)
  let inside (u : B q) := data.pair (parent u) u (mask (parent u) D)
    (data.perm u (mask u D)) (data.query u (mask u D))
  have expr (v : B q) : weight data mask D v = off v +
      ∑ u, if child v u then inside u else 0 := by
    unfold weight
    apply congrArg (_ + ·)
    apply Finset.sum_congr rfl
    intro u _
    by_cases h : child v u
    · simpa only [ite_eq_left h,inside] using congrArg (fun b : B q =>
        data.pair b u (mask b D) (data.perm u (mask u D)) (data.query u (mask u D))) (parent_unique h)
    · simp [h]
  have iz : inside (root hq) = 0 := by simp [inside,data,treeData]
  have scattered := child_sum hq inside
  rw [iz,add_zero] at scattered
  change (∑ v, weight data mask D v) = _
  simp_rw [expr]
  rw [Finset.sum_add_distrib,scattered,← Finset.sum_add_distrib,sum_vertices hq,sum_axes]
  have oz : off (root hq)=0 := by simp [off,data,treeData]
  simp only [oz,iz,add_zero,zero_add]
  apply Finset.sum_congr rfl
  intro e _
  simp only [off,inside,data,treeData,lift_child,edgeBit,PathTreeArcs3097.src_arc,
    PathTreeArcs3097.dst_arc,Bool.false_eq_true,ite_false,ite_true]
  rw [add_left_comm,normalized_raw]
  rfl

theorem tree_protocol (hq : 0<q) (hk : 2≤k)
    (getP : Arts q → Z → PermK k) (getQ : Arts q → Z → Query k)
    (mask : B q → X → Z) (H : Finset X) (good : X → Prop)
    (truth : ∀ D ∈ H, good D ↔
      (∏ a, TreeSource3090.querySign (getP a (mask (src a) D))
        (getQ a (mask (dst a) D)).1 (getQ a (mask (dst a) D)).2) = -1) :
    ∃ (rt : B q) (state : B q → X → ℕ) (combine : B q → Z → (B q → ℕ) → ℕ) (read : ℕ → Bool),
      rt.val=0 ∧ (∀ v, ∀ D ∈ H, state v D < 2*(k.factorial*(1+(2^(k-1)-1)^2))) ∧
      (∀ v, ∀ D ∈ H, state v D = combine v (mask v D)
        (fun u => if child v u then state u D else 0)) ∧
      ∀ D ∈ H, read (state rt D) = true ↔ good D := by
  apply protocol (treeData getP getQ) mask H good hq
  · simp [classes_card k hk,PermK,Fintype.card_perm]
  · intro D hd
    rw [truth D hd,weight_sum hq]
    have eq (a : Arts q) := query_sign (getP a (mask (src a) D)) (getQ a (mask (dst a) D))
    simp_rw [eq]
    change ((∏ a, χ (edgeBit getP getQ mask D a)) = _) ↔ _
    rw [← χ_sum]
    unfold χ
    split <;> simp_all <;> norm_num

end
end PathTreeProtocol3097

namespace PathTreeExact3097
open PermutationQueries3096
open scoped Classical BigOperators
noncomputable section

abbrev P (k : ℕ) := Equiv.Perm (Fin k)
abbrev Z (k : ℕ) := Finset (Fin k) × Finset (Fin k)
def classes (k : ℕ) := (Finset.univ : Finset (Z k)).image normFn
abbrev Letter (k : ℕ) := P k × ↥(classes k)
abbrev Right (k : ℕ) := Z k × P k
abbrev Bit := ZMod 2

def bit (b : Bool) : Bit := if b then 1 else 0
theorem bit_inj : Function.Injective bit := by decide +kernel

theorem at_one {k : ℕ} (c : ↥(classes k)) : c.val 1 = false := by
  obtain ⟨z,_,hz⟩ := Finset.mem_image.mp c.property
  rw [←hz]
  simp [normFn]

theorem class_card {k : ℕ} (hk : 2 ≤ k) :
    (classes k).card = 1+(2^(k-1)-1)^2 := (main_proof k hk).2.2.1

theorem realizes {k : ℕ} (hk : 2 ≤ k) (odd : k % 2=1) (c : ↥(classes k)) (b : Bool) :
    ∃ z : Z k, normFn z = c.val ∧ bitFn z 1 = b := by
  classical
  have zero := (main_proof k hk).2.2.2
  rw [ite_eq_left odd,Finset.card_eq_zero] at zero
  by_contra! no
  have mem : c.val ∈ (classes k).filter (fun f => ∀ z w : Z k, normFn z = f →
      normFn w = f → bitFn z 1 = bitFn w 1) := by
    apply Finset.mem_filter.mpr
    refine ⟨c.property, ?_⟩
    intro z w hz hw
    have nz := no z hz
    have nw := no w hw
    cases b <;> cases zz : bitFn z 1 <;> cases ww : bitFn w 1 <;> simp_all
  rw [show (classes k).filter (fun f => ∀ z w : Z k, normFn z = f →
      normFn w = f → bitFn z 1 = bitFn w 1) = ∅ from zero] at mem
  simp at mem

def zeroRight (k : ℕ) : Right k := ((∅,∅),1)
def factor {k : ℕ} (a : Letter k) (b : Right k) : Bit :=
  bit (bitFn b.1 a.1) + bit (a.2.val b.2)

theorem factor_zero {k : ℕ} (a : Letter k) : factor a (zeroRight k) = 0 := by
  simp [factor,zeroRight,bit,bitFn,at_one]

theorem singleton_bit {k : ℕ} (p : P k) (i j : Fin k) :
    bitFn ({i},{j}) p = decide (p i = j) := by
  by_cases eq : p i = j <;> simp [bitFn,eq]

theorem factor_injective {k : ℕ} : Function.Injective (factor (k:=k)) := by
  intro a b eq
  apply Prod.ext
  · apply Equiv.ext
    intro i
    have sample := congrFun eq (({i},{a.1 i}),1)
    symm
    simpa [factor,at_one,bit,singleton_bit] using sample
  · apply Subtype.ext
    funext p
    have sample := congrFun eq ((∅,∅),p)
    apply bit_inj
    simpa [factor,bitFn] using sample

def residual {k : ℕ} {I : Type*} [Fintype I] (a : Bit × (I → Letter k)) (b : I → Right k) : Bit :=
  a.1 + ∑ i, factor (a.2 i) (b i)

theorem residual_injective {k : ℕ} {I : Type*} [Fintype I] :
    Function.Injective (residual (I:=I) (k:=k)) := by
  classical
  intro a b eq
  have const := congrFun eq (fun _ => zeroRight k)
  simp only [residual,factor_zero,Finset.sum_const_zero,add_zero] at const
  apply Prod.ext const
  funext i
  apply factor_injective
  funext v
  let one := Function.update (fun _ : I => zeroRight k) i v
  have evalOne (a : Bit × (I → Letter k)) : residual a one = a.1 + factor (a.2 i) v := by
    unfold residual
    congr 1
    rw [Finset.sum_eq_single i]
    · simp [one]
    · intro j _ ne
      simp [one, Function.update_of_ne ne,factor_zero]
    · simp
  have act := congrFun eq one
  rw [evalOne,evalOne,const] at act
  exact add_left_cancel act

theorem exact_messages {k h : ℕ} (hk : 2 ≤ k) (I : Type*) [Fintype I]
    (msg : Bit × (I → Letter k) → Fin h) (read : (I → Right k) → Fin h → Bit)
    (correct : ∀ a b, read b (msg a) = residual a b) :
    2*(k.factorial*(1+(2^(k-1)-1)^2))^(Fintype.card I) ≤ h := by
  have inj : Function.Injective msg := by
    intro a b same
    apply residual_injective
    funext x
    rw [←correct, ←correct, same]
  have count := Fintype.card_le_of_injective msg inj
  simpa [Letter,P,Fintype.card_prod,Fintype.card_perm,ZMod.card,class_card hk] using count

end
end PathTreeExact3097

namespace PathTreeExactInputs3097
open PathTreeExact3097 TreeSource3090 TreeSource3090.Protocol PathTreeFamily3097
open PermutationQueries3096
open scoped Classical BigOperators
noncomputable section

variable {I J A : Type} {k g : ℕ}

def pack (f r : I → J) (d : A) (x y : I → A) (j : J) :=
  if h : ∃ i, f i = j then x h.choose else if h : ∃ i, r i = j then y h.choose else d

theorem pack_f (f r : I → J) (fi : Function.Injective f) (d : A) (x y : I → A) (i : I) :
    pack f r d x y (f i) = x i := by
  have ex : ∃ z, f z = f i := ⟨i,rfl⟩
  unfold pack
  rw [dite_eq_left ex,fi ex.choose_spec]

theorem pack_r (f r : I → J) (ri : Function.Injective r) (sep : ∀ i z, f i ≠ r z)
    (d : A) (x y : I → A) (i : I) : pack f r d x y (r i) = y i := by
  have no : ¬∃ z, f z = r i := fun ⟨z,h⟩ => sep z i h
  have ex : ∃ z, r z = r i := ⟨i,rfl⟩
  unfold pack
  rw [dite_eq_right no,dite_eq_left ex,ri ex.choose_spec]

theorem off (f r : I → J) (d : A) (x y : I → A) (j : J)
    (nf : ¬∃ i, f i = j) (nr : ¬∃ i, r i = j) : pack f r d x y j = d := by
  simp [pack,nf,nr]

theorem sum_sides [Fintype I] [Fintype J] (f r : I → J) (fi : Function.Injective f)
    (ri : Function.Injective r) (sep : ∀ i z, f i ≠ r z) (v : J → Bit)
    (zero : ∀ j, (¬∃ i, f i = j) → (¬∃ i, r i = j) → v j = 0) :
    ∑ j, v j = (∑ i, v (f i)) + ∑ i, v (r i) := by
  classical
  let F := Finset.univ.image f
  let R := Finset.univ.image r
  have sub : F ∪ R ⊆ Finset.univ := Finset.subset_univ _
  have apart : Disjoint F R := by
    apply Finset.disjoint_left.mpr
    rintro j hf hr
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨z,_,eq⟩ := Finset.mem_image.mp hr
    exact sep i z eq.symm
  rw [←Finset.sum_subset sub,Finset.sum_union apart]
  · simp [F,R,Finset.sum_image fi.injOn,Finset.sum_image ri.injOn]
  · intro j _ miss
    apply zero
    · rintro ⟨i,rfl⟩; exact miss (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    · rintro ⟨i,rfl⟩; exact miss (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))

def flag (b : Bit) := decide (b=1)
def sg (b : Bit) : ℝ := bitSign (flag b)

theorem bit_flag (x : Bit) : bit (flag x) = x := by revert x; decide +kernel
theorem flag_bit (x : Bool) : flag (bit x) = x := by cases x <;> decide +kernel
theorem bit_xor : ∀ a b : Bool, bit (a ^^ b) = bit a + bit b := by decide +kernel
theorem sg_add (x y : Bit) : sg (x+y) = sg x * sg y := by
  have swap : ∀ a b : Bit, flag (a+b) = (flag a ^^ flag b) := by decide +kernel
  exact (congrArg bitSign (swap x y)).trans (sign_xor _ _)
theorem sg_sum {I : Type} (s : Finset I) (d : I → Bit) :
    sg (∑ i ∈ s, d i) = ∏ i ∈ s, sg (d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => norm_num [sg,flag,bitSign]
  | insert i s hi ih => rw [Finset.sum_insert hi,Finset.prod_insert hi,sg_add,ih]

def pair (z : Z k) : PairQuery (Fin k) := (fun i => decide (i∈z.1),fun i => decide (i∈z.2))

theorem query_bridge (π : P k) (z : Z k) :
    querySign π (pair z).1 (pair z).2 = sg (bit (bitFn z π)) := by
  classical
  rw [sg,flag_bit]
  let S := z.1.filter (fun i => π i ∈ z.2)
  have inS (i : Fin k) : i ∈ S ↔ i∈z.1 ∧ π i∈z.2 := Finset.mem_filter
  have localEq (i : Fin k) : bitSign ((pair z).1 i && (pair z).2 (π i)) =
      if i∈S then (-1:ℝ) else 1 := by
    by_cases a : i∈z.1 <;> by_cases b : π i∈z.2 <;> simp [pair,bitSign,inS,a,b]
  have pop : (∏ i, if i∈S then (-1:ℝ) else 1) = (-1:ℝ)^S.card := by
    rw [←Finset.prod_filter]
    simp
  rw [querySign]
  simp_rw [localEq]
  rw [pop,bitFn,card_image_inter_eq_filter]
  change (-1:ℝ)^S.card = bitSign (decide (S.card % 2=1))
  rcases Nat.even_or_odd S.card with he|ho
  · rw [he.neg_one_pow]
    have hz := Nat.even_iff.mp he
    simp [hz,bitSign]
  · rw [ho.neg_one_pow]
    have hz := Nat.odd_iff.mp ho
    simp [hz,bitSign]

def representative (hk : 2 ≤ k) (odd : k % 2=1) (c : ↥(classes k)) (b : Bool) : Z k :=
  (realizes hk odd c b).choose

theorem represent_bit (hk : 2 ≤ k) (odd : k % 2=1) (c : ↥(classes k)) (b : Bool) (p : P k) :
    bit (bitFn (representative hk odd c b) p) = bit (c.val p) + bit b := by
  obtain ⟨hn,hb⟩ := (realizes hk odd c b).choose_spec
  have eq := congrFun hn p
  change (bitFn (representative hk odd c b) p ^^ bitFn (representative hk odd c b) 1) = c.val p at eq
  change bitFn (representative hk odd c b) 1 = b at hb
  rw [hb] at eq
  have h := congrArg bit eq
  rw [bit_xor] at h
  rw [←h]
  have twice : bit b + bit b = 0 := by cases b <;> decide +kernel
  simp [add_assoc,twice]

def seedBit [DecidableEq I] (pivot : I) (z : Bit) (i : I) := if i = pivot then flag z else false

def perms (f r : I → Fin g) (a : Bit × (I → Letter k)) (b : I → Right k) :=
  pack f r 1 (fun i => (a.2 i).1) (fun i => (b i).2)

def queries [DecidableEq I] (hk : 2 ≤ k) (odd : k % 2=1) (f r : I → Fin g) (pivot : I)
    (a : Bit × (I → Letter k)) (b : I → Right k) :=
  pack f r (∅,∅) (fun i => (b i).1)
    (fun i => representative hk odd (a.2 i).2 (seedBit pivot a.1 i))

def mixed [DecidableEq I] (hk : 2 ≤ k) (odd : k % 2=1) (f r : I → Fin g) (pivot : I)
    (a : Bit × (I → Letter k)) (b : I → Right k) : Inputs (full g k) :=
  (fun j => ⟨perms f r a b j,Finset.mem_univ _⟩,fun j => pair (queries hk odd f r pivot a b j))

theorem mixed_score [DecidableEq I] [Fintype I] (hk : 2 ≤ k) (odd : k % 2=1)
    (f r : I → Fin g) (fi : Function.Injective f) (ri : Function.Injective r)
    (sep : ∀ i z, f i ≠ r z) (pivot : I) (a : Bit × (I → Letter k)) (b : I → Right k) :
    score (mixed hk odd f r pivot a b) = sg (residual a b) := by
  classical
  let v (j : Fin g) := bit (bitFn (queries hk odd f r pivot a b j) (perms f r a b j))
  have field (j : Fin g) : blockScore (mixed hk odd f r pivot a b) j = sg (v j) := query_bridge _ _
  have atF (i : I) : v (f i) = bit (bitFn (b i).1 (a.2 i).1) := by
    simp only [v,queries,perms,pack_f _ _ fi]
  have atR (i : I) : v (r i) = bit ((a.2 i).2.val (b i).2) + bit (seedBit pivot a.1 i) := by
    simp only [v,queries,perms,pack_r _ _ ri sep,represent_bit]
  have gone (j : Fin g) (nf : ¬∃ i, f i=j) (nr : ¬∃ i, r i=j) : v j=0 := by
    simp [v,queries,perms,off _ _ _ _ _ _ nf nr,bit,bitFn]
  have signs : (∑ i, bit (seedBit pivot a.1 i)) = a.1 := by
    rw [Finset.sum_eq_single pivot]
    · simp [seedBit,bit_flag]
    · intro j _ neq; simp [seedBit,neq,bit]
    · simp
  unfold score
  simp_rw [field]
  rw [←sg_sum]
  apply congrArg sg
  rw [sum_sides f r fi ri sep v gone]
  simp only [atF,atR,Finset.sum_add_distrib,signs,PathTreeExact3097.residual,PathTreeExact3097.factor]
  abel

private theorem pack_view (f r : I → J) (pred : J → Prop) (j : J) (hj : pred j)
    (d : A) (x x' y y' : I → A) (hx : ∀ i, pred (f i) → x i=x' i)
    (hy : ∀ i, pred (r i) → y i=y' i) : pack f r d x y j = pack f r d x' y' j := by
  unfold pack
  split <;> rename_i h
  · exact hx h.choose (by simpa only [h.choose_spec] using hj)
  · split <;> rename_i hr
    · exact hy hr.choose (by simpa only [hr.choose_spec] using hj)
    · rfl

theorem model_exact {E : Type} [Fintype E] [DecidableEq E] {q h : ℕ}
    {src dst : Fin g → Fin q} {bank : E → Fin q} {F : Finset (Finset E)} {good : Finset E → Prop}
    [Fintype I] (M : Model (full g k) src dst bank F good) (order : Equiv.Perm (Fin q))
    (j : ℕ) (f r : I → Fin g) (fi : Function.Injective f) (ri : Function.Injective r)
    (sep : ∀ i z, f i ≠ r z)
    (splitCut : ∀ i, (order (src (f i))).val < j ∧ j ≤ (order (dst (f i))).val ∧
      j ≤ (order (src (r i))).val ∧ (order (dst (r i))).val < j)
    (hk : 2 ≤ k) (odd : k % 2=1) (pivot : I)
    (msg : Finset E → Fin h) (out : Finset E → Fin h → Bool)
    (perfect : let side := Finset.univ.filter (fun e : E => (order (bank e)).val < j)
      ∀ D ∈ Finset.univ.map M.encode, out (D \ side) (msg (D ∩ side)) = true ↔ good D) :
    2*(k.factorial*(1+(2^(k-1)-1)^2))^(Fintype.card I) ≤ h := by
  classical
  let early (v : Fin q) := (order v).val < j
  let side := Finset.univ.filter (fun e : E => early (bank e))
  let mix := mixed hk odd f r pivot
  let enc (a : Bit × (I → Letter k)) (b : I → Right k) := M.encode (mix a b)
  have pre (a : Bit × (I → Letter k)) (b b' : I → Right k) : enc a b ∩ side = enc a b' ∩ side := by
    have canon (D : Finset E) : D ∩ side = D.filter (fun e => early (bank e)) := by
      ext e; simp [side]
    rw [canon,canon]
    apply M.view early
    · intro i hi
      apply Subtype.ext
      change perms f r a b i = perms f r a b' i
      unfold perms
      exact pack_view f r (fun w => early (src w)) i hi _ _ _ _ _
        (fun _ _ => rfl) (fun z hz => False.elim ((Nat.not_lt.mpr (splitCut z).2.2.1) hz))
    · intro i hi
      apply congrArg pair
      exact pack_view f r (fun w => early (dst w)) i hi _ _ _ _ _
        (fun z hz => False.elim ((Nat.not_lt.mpr (splitCut z).2.1) hz)) (fun _ _ => rfl)
  have post (a a' : Bit × (I → Letter k)) (b : I → Right k) : enc a b \ side = enc a' b \ side := by
    have canon (D : Finset E) : D \ side = D.filter (fun e => ¬early (bank e)) := by
      ext e; simp [side]
    rw [canon,canon]
    apply M.view (fun v => ¬early v)
    · intro i hi
      apply Subtype.ext
      change perms f r a b i = perms f r a' b i
      unfold perms
      exact pack_view f r (fun w => ¬early (src w)) i hi _ _ _ _ _
        (fun z hz => False.elim (hz (splitCut z).1)) (fun _ _ => rfl)
    · intro i hi
      apply congrArg pair
      exact pack_view f r (fun w => ¬early (dst w)) i hi _ _ _ _ _
        (fun _ _ => rfl) (fun z hz => False.elim (hz (splitCut z).2.2.2))
  let z0 : Z k := (∅,∅)
  let c0 : ↥(classes k) := ⟨normFn z0,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  let a0 : Bit × (I → Letter k) := (0,fun _ => (1,c0))
  let b0 : I → Right k := fun _ => zeroRight k
  apply exact_messages hk I (fun a => msg (enc a b0 ∩ side))
    (fun b m => bit (out (enc a0 b \ side) m))
  intro a b
  rw [pre a b0 b,post a0 a b]
  have hd : enc a b ∈ Finset.univ.map M.encode := Finset.mem_map_of_mem _ (Finset.mem_univ _)
  have corr : out (enc a b \ side) (msg (enc a b ∩ side)) = signBit (score (mix a b)) :=
    Bool.eq_iff_iff.mpr ((perfect _ hd).trans (M.fit (mix a b)).2)
  rw [corr]
  change bit (signBit (score (mixed hk odd f r pivot a b))) = residual a b
  rw [mixed_score hk odd f r fi ri sep,sg,signBit_right,bit_flag]

end
end PathTreeExactInputs3097

namespace PathTreeFinal3097

open PathTreeFamily3097 PathTreeArcs3097 TreeSource3090.PathFrame PathTreeCut3097
open scoped BigOperators Classical
noncomputable section

theorem prove (m : ℕ) (s l t r : Vm m) (sl : s ≠ l) (tr : t ≠ r) (height k : ℕ)
    (pos : 0<height) (hk : 3≤k) (odd : k % 2 = 1) (large : 1024*(size height)*k ≤ 2*m+2) :
    PathTreeGoal3097.Goal (family s l t r) (Good s t) (2*m+2) (size height) height k := by
  classical
  have q2 : 2 ≤ size height := by
    have p := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 2 ≤ height+1)
    change 2 ≤ (3^(height+1)-1)/2
    norm_num at p
    omega
  obtain ⟨bank,dense,⟨M⟩⟩ := model m (size height) k src dst s l t r sl tr q2 (by omega) large
  refine PathTreeJoin3097.assemble _ _ bank M pos dense ?_ ?_
  · obtain ⟨getP,getQ,_,_,truth⟩ := decode M
    exact PathTreeProtocol3097.tree_protocol (by omega) (by omega) getP getQ (Mask bank)
      (Finset.univ.map M.encode) (Good s t) truth
  · intro order j C fwd rev fi ri dis split pivot h msg out side perfect
    exact PathTreeExactInputs3097.model_exact M order j fwd rev fi ri dis split (by omega) odd pivot msg out perfect

end
end PathTreeFinal3097

end PEqualNP.Outside.L_lib_3097_aux

open PEqualNP.Outside.L_lib_3097_aux in
set_option maxHeartbeats 4500000 in
theorem PEqualNP.Outside.L_lib_3097 : letI : ∀ Z : Prop, Decidable Z := Classical.propDecidable
∀ m : ℕ,
  let len := 2*m+1
  let n := len+1
  let V := Fin n
  let E := V × V
  ∀ s l t r : V, s ≠ l → t ≠ r →
  let F := Finset.univ.filter (fun D : Finset E =>
    D.card = 2*len ∧ ∃ f : (Fin 2 × Fin (len+1)) ≃ (V ⊕ V),
      f (0,0) = Sum.inl s ∧ f (1,0) = Sum.inl l ∧
      ((f (0,Fin.last len) = Sum.inr t ∧ f (1,Fin.last len) = Sum.inr r) ∨
       (f (0,Fin.last len) = Sum.inr r ∧ f (1,Fin.last len) = Sum.inr t)) ∧
      ∀ (j : Fin 2) (i : Fin len), ∃ e ∈ D,
        (f (j,i.castSucc) = Sum.inl e.1 ∧ f (j,i.succ) = Sum.inr e.2) ∨
        (f (j,i.castSucc) = Sum.inr e.2 ∧ f (j,i.succ) = Sum.inl e.1))
  let good := fun D : Finset E =>
    ∃ (c p : Fin 3) (left right : V → Fin 3), c ≠ p ∧ left s ≠ p ∧ right t ≠ p ∧
      (∀ i, left i ≠ c ∧ right i ≠ c) ∧ ∀ e ∈ D, left e.1 ≠ right e.2
  ∀ tH k : ℕ, 0 < tH → 3 ≤ k → k % 2 = 1 →
    let q := (3^(tH+1)-1)/2
    1024*q*k ≤ n →
    let B := Fin q
    let alph := k.factorial*(1+(2^(k-1)-1)^2)
    let child := fun (v u : B) => 3*v.val+1 ≤ u.val ∧ u.val ≤ 3*v.val+3
    ∃ (bank : E → B) (H : Finset (Finset E)),
      (∀ v, n*n ≤ 2*q*(Finset.univ.filter (fun e : E => bank e = v)).card) ∧
      H.Nonempty ∧ H ⊆ F ∧ H.card = (4^k*k.factorial)^(2*(q-1)) ∧
      (∃ (root : B) (state : B → Finset E → ℕ)
        (combine : B → Finset E → (B → ℕ) → ℕ) (read : ℕ → Bool),
        root.val = 0 ∧ (∀ v, ∀ D ∈ H, state v D < 2*alph) ∧
        (∀ v, ∀ D ∈ H, state v D = combine v (D.filter (fun e => bank e = v))
          (fun u => if child v u then state u D else 0)) ∧
        (∀ D ∈ H, read (state root D) = true ↔ good D)) ∧
      ∀ order : Equiv.Perm B, ∃ j : ℕ, 0 < j ∧ j < q ∧
        let side := Finset.univ.filter (fun e : E => (order (bank e)).val < j)
        ∀ h seeds : ℕ, 0 < h → 0 < seeds →
          ∀ (msg : Fin seeds → Finset E → Fin h)
            (out : Fin seeds → Finset E → Fin h → Bool),
            let hits := ∑ u : Fin seeds, (H.filter (fun D =>
              out u (D \ side) (msg u (D ∩ side)) = true ↔ good D)).card
            let total := seeds*H.card
            (hits = total → 2*alph^(tH+1) ≤ h) ∧
              (3*total ≤ 4*hits → k.factorial^(tH+1) ≤ 8*h*(1+(tH+1)*k^2)^2) := by
  intro m len n V E s l t r sl tr F good ht k pos hk odd q large
  classical
  have family_eq : F = PathTreeFamily3097.family s l t r := by
    ext D
    simp only [F, PathTreeFamily3097.family, Finset.mem_filter, Finset.mem_univ, true_and]
    apply Iff.of_eq
    congr! (config := .unfoldSameFun) <;> first | exact Subsingleton.elim _ _ | funext <;> exact Subsingleton.elim _ _
  rw [family_eq]
  obtain ⟨bank,H,dense,nonempty,sub,card,⟨root,state,combine,read,rt,small,step,ans⟩,lower⟩ :=
    PathTreeFinal3097.prove m s l t r sl tr ht k pos hk odd large
  refine ⟨bank,H,?_,nonempty,sub,card,⟨root,state,combine,read,rt,small,?_,ans⟩,?_⟩
  · intro v
    convert! dense v using 1 <;> congr! (config := .unfoldSameFun) <;> first | exact Subsingleton.elim _ _ | funext <;> exact Subsingleton.elim _ _
  · intro v D hD
    convert! step v D hD using 1 <;> congr! (config := .unfoldSameFun) <;> first | exact Subsingleton.elim _ _ | funext <;> exact Subsingleton.elim _ _
  · intro order
    obtain ⟨j,pos,lt,h⟩ := lower order
    refine ⟨j,pos,lt,?_⟩
    intro side hsize seeds hs hp msg out hits total
    have estimate := h hsize seeds hs hp msg out
    dsimp only at estimate
    convert! estimate using 1 <;> congr! (config := .unfoldSameFun) <;> first | exact Subsingleton.elim _ _ | funext <;> exact Subsingleton.elim _ _

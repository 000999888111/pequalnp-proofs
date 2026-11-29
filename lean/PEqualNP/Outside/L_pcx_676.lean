import PEqualNP.Defs

open scoped BigOperators

namespace PEqualNP.Outside.L_pcx_676_aux

section Rational

variable {I W : Type} [Fintype I] [Fintype W]

def lin (p : I→W→ℚ) (c : I→ℚ) (x : W) : ℚ := ∑ i, c i*p i x

def Certificate (p : I→W→ℚ) (T : W→Prop) : Prop :=
  ∃ c : I→ℚ, ∀ x, (T x→0<lin p c x) ∧ (¬T x→lin p c x=0)

def Failure (p : I→W→ℚ) (T : W→Prop) : Prop :=
  ∃ y : W→ℚ, (∀ x, T x → 0≤y x) ∧ (∃ x, T x ∧ 0<y x) ∧
    ∀ i, ∑ x, y x*p i x=0

theorem sumInterchange (p : I→W→ℚ) (c : I→ℚ) (f : W→ℚ) :
    (∑ x, f x*lin p c x) = ∑ i, c i*∑ x, f x*p i x := by
  unfold lin
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro x hx
  ring

theorem positiveWeighted (T : W→Prop) (a b : W→ℚ)
    (ha : ∀ x, T x→0≤a x) (hb : ∀ x, (T x→0<b x) ∧ (¬T x→b x=0))
    (hit : ∃ x, T x ∧ 0<a x) : 0 < ∑ x, a x*b x := by
  classical
  have ge (x : W) : 0≤a x*b x := by
    by_cases h : T x
    · exact mul_nonneg (ha x h) ((hb x).1 h).le
    · rw [(hb x).2 h,mul_zero]
  obtain ⟨x,hx,ax⟩ := hit
  exact (mul_pos ax ((hb x).1 hx)).trans_le
    (Finset.single_le_sum (fun y _ => ge y) (Finset.mem_univ x))

theorem failureExcludes (p : I→W→ℚ) (T : W→Prop) (f : Failure p T) :
    ¬Certificate p T := by
  obtain ⟨y,h,n,hz⟩ := f
  rintro ⟨c,hc⟩
  have q := positiveWeighted T y (lin p c) h hc n
  rw [sumInterchange] at q
  simp [hz] at q

structure Row (I : Type) where
  vec : I→ℚ
  rhs : ℚ

def dot (u v : I→ℚ) : ℚ := ∑ i, u i*v i

def Feasible (R : List (Row I)) : Prop :=
  ∃ c : I→ℚ, ∀ r∈R, r.rhs≤dot r.vec c

def Contradict (R : List (Row I)) : Prop :=
  ∃ S : List (ℚ×Row I), (∀ a∈S, 0≤a.1 ∧ a.2∈R) ∧
    (∀ i, (S.map (fun a => a.1*a.2.vec i)).sum=0) ∧
    0 < (S.map (fun a => a.1*a.2.rhs)).sum

theorem noVars [IsEmpty I] (R : List (Row I)) : Feasible R ∨ Contradict R := by
  classical
  by_cases h : ∀ r∈R, r.rhs≤0
  · exact Or.inl ⟨0,fun r hr => by simpa [dot] using h r hr⟩
  · push Not at h
    obtain ⟨r,hr,hpos⟩ := h
    exact Or.inr ⟨[(1,r)],by simp [hr],isEmptyElim,by simpa using hpos⟩

def restrict {n : Nat} (a : Row (Fin (n+1))) : Row (Fin n) :=
  ⟨a.vec ∘ Fin.succ,a.rhs⟩

def eliminate {n : Nat} (p q : Row (Fin (n+1))) : Row (Fin n) :=
  ⟨fun i => -(q.vec 0)*p.vec i.succ+p.vec 0*q.vec i.succ,
    -(q.vec 0)*p.rhs+p.vec 0*q.rhs⟩

noncomputable def RowsNext {n : Nat} (R : List (Row (Fin (n+1)))) : List (Row (Fin n)) :=
  ((R.filter (fun a => decide (a.vec 0=0))).map restrict) ++
  R.flatMap (fun p => (R.filter (fun q => decide (0<p.vec 0 ∧ q.vec 0<0))).map (eliminate p))

theorem nextMem {n : Nat} {R : List (Row (Fin (n+1)))} {r : Row (Fin n)} :
    r∈RowsNext R ↔
      (∃ a∈R, a.vec 0=0 ∧ r=restrict a) ∨
      ∃ p∈R, ∃ q∈R, 0<p.vec 0 ∧ q.vec 0<0 ∧ r=eliminate p q := by
  simp only [RowsNext,List.mem_append,List.mem_map,List.mem_flatMap,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro (⟨a,⟨ha,h⟩,rfl⟩|⟨p,hp,q,⟨hq,hp',hq'⟩,rfl⟩)
    · exact Or.inl ⟨a,ha,h,rfl⟩
    · exact Or.inr ⟨p,hp,q,hq,hp',hq',rfl⟩
  · rintro (⟨a,ha,h,rfl⟩|⟨p,hp,q,hq,hp',hq',rfl⟩)
    · exact Or.inl ⟨a,⟨ha,h⟩,rfl⟩
    · exact Or.inr ⟨p,hp,q,⟨hq,hp',hq'⟩,rfl⟩

theorem elimDot {n : Nat} (p q : Row (Fin (n+1))) (c : Fin n→ℚ) :
    dot (eliminate p q).vec c = -(q.vec 0)*dot (restrict p).vec c+p.vec 0*dot (restrict q).vec c := by
  unfold dot eliminate restrict
  simp only [Function.comp_apply,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem finiteInterval (P Q : Finset ℚ) (ok : ∀ p∈P,∀ q∈Q,p≤q) :
    ∃ r : ℚ, (∀ p∈P,p≤r) ∧ (∀ q∈Q,r≤q) := by
  classical
  by_cases e : P.Nonempty
  · exact ⟨P.max' e,fun p hp=>Finset.le_max' _ _ hp,fun q hq=>ok _ (Finset.max'_mem _ _) q hq⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp e]
    by_cases f : Q.Nonempty
    · exact ⟨Q.min' f,by simp,fun q hq=>Finset.min'_le _ _ hq⟩
    · exact ⟨0,by simp,by simp [Finset.not_nonempty_iff_eq_empty.mp f]⟩

theorem feasibleLift {n : Nat} (R : List (Row (Fin (n+1)))) (ok : Feasible (RowsNext R)) :
    Feasible R := by
  classical
  obtain ⟨c,hc⟩ := ok
  let lower (a : Row (Fin (n+1))) := (a.rhs-dot (restrict a).vec c)/a.vec 0
  let P := ((R.filter (fun a => decide (0<a.vec 0))).map lower).toFinset
  let Q := ((R.filter (fun a => decide (a.vec 0<0))).map lower).toFinset
  have order (p : ℚ) (hp : p∈P) (q : ℚ) (hq : q∈Q) : p≤q := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq)
    simp only [List.mem_filter,decide_eq_true_eq] at ha hb
    have h := hc _ (nextMem.mpr (Or.inr ⟨a,ha.1,b,hb.1,ha.2,hb.2,rfl⟩))
    rw [elimDot] at h
    change -(b.vec 0)*a.rhs+a.vec 0*b.rhs≤_ at h
    have hb' : 0< -(b.vec 0) := neg_pos.mpr hb.2
    unfold lower
    rw [show (b.rhs-dot (restrict b).vec c)/b.vec 0 =
      (-(b.rhs-dot (restrict b).vec c))/(-(b.vec 0)) from by
        rw [neg_div,div_neg,neg_neg]]
    apply (div_le_div_iff₀ ha.2 hb').mpr
    linarith
  obtain ⟨v,hp,hq⟩ := finiteInterval P Q order
  refine ⟨Fin.cases v c,fun r hr => ?_⟩
  have e : dot r.vec (Fin.cases v c) = r.vec 0*v+dot (restrict r).vec c := by
    unfold dot
    rw [Fin.sum_univ_succ]
    rfl
  rw [e]
  rcases lt_trichotomy (r.vec 0) 0 with lt|eq|gt
  · have h : lower r∈Q := List.mem_toFinset.mpr (List.mem_map.mpr ⟨r,by simp [hr,lt],rfl⟩)
    have dz := (le_div_iff_of_neg lt).mp (hq _ h)
    linarith
  · have h := hc _ (nextMem.mpr (Or.inl ⟨r,hr,eq,rfl⟩))
    rw [eq,zero_mul,zero_add]
    exact h
  · have h : lower r∈P := List.mem_toFinset.mpr (List.mem_map.mpr ⟨r,by simp [hr,gt],rfl⟩)
    have dz := (div_le_iff₀ gt).mp (hp _ h)
    linarith

theorem rowLift {n : Nat} {R : List (Row (Fin (n+1)))} {r : Row (Fin n)}
    (hr : r∈RowsNext R) (u : ℚ) (hu : 0≤u) :
    ∃ l : List (ℚ×Row (Fin (n+1))),
      (∀ a∈l,0≤a.1 ∧ a.2∈R) ∧
      (l.map (fun a=>a.1*a.2.vec 0)).sum=0 ∧
      (∀ i : Fin n,(l.map (fun a=>a.1*a.2.vec i.succ)).sum=u*r.vec i) ∧
      (l.map (fun a=>a.1*a.2.rhs)).sum=u*r.rhs := by
  rcases nextMem.mp hr with ⟨a,ha,h,rfl⟩|⟨p,hp,q,hq,hp',hq',rfl⟩
  · refine ⟨[(u,a)],by simp [hu,ha],by simp [h],?_,by simp [restrict]⟩
    intro i
    simp [restrict]
  · refine ⟨[(u*(-q.vec 0),p),(u*p.vec 0,q)],?_,?_,?_,?_⟩
    · intro a ha
      rw [List.mem_cons,List.mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact ⟨mul_nonneg hu (neg_nonneg.mpr hq'.le),hp⟩
      · exact ⟨mul_nonneg hu hp'.le,hq⟩
    · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
      ring
    · intro i
      simp only [eliminate,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
      ring
    · simp only [eliminate,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
      ring

theorem sumLift {n : Nat} (R : List (Row (Fin (n+1)))) (S : List (ℚ×Row (Fin n)))
    (mem : ∀ a∈S,0≤a.1 ∧ a.2∈RowsNext R) :
    ∃ l : List (ℚ×Row (Fin (n+1))),
      (∀ a∈l,0≤a.1 ∧ a.2∈R) ∧
      (l.map (fun a=>a.1*a.2.vec 0)).sum=0 ∧
      (∀ i : Fin n,(l.map (fun a=>a.1*a.2.vec i.succ)).sum=(S.map (fun a=>a.1*a.2.vec i)).sum) ∧
      (l.map (fun a=>a.1*a.2.rhs)).sum=(S.map (fun a=>a.1*a.2.rhs)).sum := by
  induction S with
  | nil => exact ⟨[],by simp,by simp,by simp,by simp⟩
  | cons a S ih =>
    have h := mem a List.mem_cons_self
    obtain ⟨l,hl,l₀,l₁,l₂⟩ := rowLift h.2 a.1 h.1
    obtain ⟨k,hk,k₀,k₁,k₂⟩ := ih (fun a ha=>mem a (List.mem_cons_of_mem _ ha))
    refine ⟨l++k,fun r hr => (List.mem_append.mp hr).elim (hl r) (hk r),?_,?_,?_⟩
    · simp only [List.map_append,List.sum_append,l₀,k₀,add_zero]
    · intro i
      simp only [List.map_append,List.sum_append,l₁,k₁,List.map_cons,List.sum_cons]
    · simp only [List.map_append,List.sum_append,l₂,k₂,List.map_cons,List.sum_cons]

theorem impossibleLift {n : Nat} (R : List (Row (Fin (n+1)))) (no : Contradict (RowsNext R)) :
    Contradict R := by
  obtain ⟨S,hS,z,p⟩ := no
  obtain ⟨l,hl,l₀,l₁,l₂⟩ := sumLift R S hS
  refine ⟨l,hl,fun i => ?_,l₂.symm ▸ p⟩
  refine Fin.cases l₀ (fun i => (l₁ i).trans (z i)) i

theorem rationalDichotomy (n : Nat) (R : List (Row (Fin n))) : Feasible R ∨ Contradict R := by
  induction n with
  | zero => exact noVars R
  | succ n ih =>
    exact (ih (RowsNext R)).elim (fun h => Or.inl (feasibleLift R h)) (fun h => Or.inr (impossibleLift R h))

omit [Fintype W] in
theorem listLinear (S : List W) (f g : W→ℚ) :
    (S.map (fun x => f x+g x)).sum=(S.map f).sum+(S.map g).sum := by
  induction S with
  | nil => simp
  | cons a t ih => simp only [List.map_cons,List.sum_cons,ih]; ring

omit [Fintype W] in
theorem listScale (S : List W) (f : W→ℚ) (c : ℚ) :
    (S.map (fun x => f x*c)).sum=(S.map f).sum*c := by
  induction S with
  | nil => simp
  | cons a t ih => simp only [List.map_cons,List.sum_cons,ih,add_mul]

omit [Fintype W] in
theorem listSumNonneg (S : List W) (f : W→ℚ) (h : ∀ a∈S,0≤f a) :
    0≤(S.map f).sum := by
  induction S with
  | nil => simp
  | cons a t ih => exact add_nonneg (h a List.mem_cons_self) (ih (fun a ha=>h a (List.mem_cons_of_mem _ ha)))

theorem listReindex [DecidableEq W] (S : List (ℚ×W)) (g : W→ℚ) :
    (S.map (fun a => a.1*g a.2)).sum =
      ∑ x, ((S.map (fun a => if a.2=x then a.1 else 0)).sum)*g x := by
  induction S with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons,List.sum_cons,add_mul,Finset.sum_add_distrib,← ih]
    have eq (x : W) : (if a.2=x then a.1 else 0)*g x =
        if a.2=x then a.1*g x else 0 := by split <;> simp
    rw [show (∑ x, (if a.2=x then a.1 else 0)*g x) =
        ∑ x, if a.2=x then a.1*g x else 0 from Finset.sum_congr rfl fun x _ => eq x,
      Finset.sum_ite_eq,ite_eq_left (Finset.mem_univ _)]

def SignedRow (p : Fin n→W→ℚ) (T : W→Prop) (val : W×Bool)
    [DecidablePred T] : Row (Fin n) :=
  ⟨fun i => (if val.2 then 1 else -1)*p i val.1,if T val.1 then 1 else 0⟩

noncomputable def SystemRows (p : Fin n→W→ℚ) (T : W→Prop) : List (Row (Fin n)) := by
  classical
  exact ((Finset.univ : Finset (W×Bool)).filter (fun a => a.2=true ∨ ¬T a.1)).toList.map
    (fun a => @SignedRow _ _ p T a (fun x => Classical.propDecidable (T x)))

theorem signedMem (p : Fin n→W→ℚ) (T : W→Prop) (r : Row (Fin n)) :
    r ∈ SystemRows p T ↔ ∃ a : W×Bool, (a.2=true ∨ ¬T a.1) ∧
      r=@SignedRow _ _ p T a (fun x => Classical.propDecidable (T x)) := by
  simp only [SystemRows,List.mem_map,Finset.mem_toList,Finset.mem_filter,Finset.mem_univ,true_and]
  exact exists_congr fun a => and_congr_right fun _ => eq_comm

theorem rowOK (p : Fin n→W→ℚ) (T : W→Prop) (yes : Feasible (SystemRows p T)) :
    Certificate p T := by
  obtain ⟨c,hc⟩ := yes
  have f (x : W) (v : Bool) (hx : v=true ∨ ¬T x) :=
    hc _ ((signedMem p T _).mpr ⟨(x,v),hx,rfl⟩)
  refine ⟨c,fun x => ⟨?_,?_⟩⟩
  · intro hx
    have h := f x true (Or.inl rfl)
    have hs : (∑ i, p i x*c i) = lin p c x := by
      unfold lin
      apply Finset.sum_congr rfl
      intro i _
      ring
    simp only [SignedRow,ite_eq_left hx,dot,ite_true,one_mul,hs] at h
    linarith
  · intro hx
    have h := f x true (Or.inl rfl)
    have h' := f x false (Or.inr hx)
    have hs : (∑ i, p i x*c i) = lin p c x := by
      unfold lin
      apply Finset.sum_congr rfl
      intro i _
      ring
    simp only [SignedRow,ite_eq_right hx,dot,ite_true,one_mul,hs] at h
    have h'' : 0 ≤ -lin p c x := by
      unfold SignedRow at h'
      simp only [ite_eq_right hx,Bool.false_eq_true,ite_false] at h'
      change (0:ℚ)≤∑ i, ((-1:ℚ)*p i x)*c i at h'
      simpa only [neg_one_mul,neg_mul,Finset.sum_neg_distrib,one_mul,hs] using h'
    linarith [h'']

theorem rowBad (p : Fin n→W→ℚ) (T : W→Prop) (no : Contradict (SystemRows p T)) :
    Failure p T := by
  classical
  obtain ⟨S,hs,hz,hp⟩ := no
  have lift (S : List (ℚ×Row (Fin n)))
      (hs : ∀ a∈S,0≤a.1 ∧ a.2∈SystemRows p T) :
    ∃ B : List (ℚ×(W×Bool)), (∀ b∈B,0≤b.1 ∧ (b.2.2=true ∨ ¬T b.2.1)) ∧
      (∀ i, (B.map (fun z => z.1*((if z.2.2 then 1 else -1)*p i z.2.1))).sum =
        (S.map (fun a=>a.1*a.2.vec i)).sum) ∧
      (B.map (fun z => z.1*(if T z.2.1 then 1 else 0))).sum =
        (S.map (fun a=>a.1*a.2.rhs)).sum := by
    induction S with
    | nil => exact ⟨[],by simp,by simp,rfl⟩
    | cons a t ih =>
      have h := hs a List.mem_cons_self
      obtain ⟨b,hb,hb'⟩ := (signedMem p T a.2).mp h.2
      obtain ⟨B,hB,zB,pB⟩ := ih (fun z hz => hs z (List.mem_cons_of_mem _ hz))
      refine ⟨(a.1,b)::B,?_,?_,?_⟩
      · intro w hw
        rcases List.mem_cons.mp hw with rfl|hw
        · exact ⟨h.1,hb⟩
        · exact hB w hw
      · intro i
        simp only [List.map_cons,List.sum_cons,zB,hb',SignedRow]
      · simp only [List.map_cons,List.sum_cons,pB,hb',SignedRow]
  obtain ⟨B,hB,zB,pB⟩ := lift S hs
  let S' := B.map (fun a => (a.1*(if a.2.2 then 1 else -1),a.2.1))
  let y (x : W) : ℚ := (S'.map (fun a => if a.2=x then a.1 else 0)).sum
  have hy (x : W) (h : T x) : 0≤y x := by
    apply listSumNonneg
    intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    by_cases q : b.2.1=x
    · have h' : b.2.2=true := (hB b hb).2.resolve_right (fun nt=>nt (q.symm ▸ h))
      simp [q,h',(hB b hb).1]
    · simp [q]
  have hline (i : Fin n) : ∑ x,y x*p i x=0 := by
    rw [← listReindex S' (p i)]
    have q := (zB i).trans (hz i)
    unfold S'
    rw [List.map_map]
    simpa [Function.comp_def,mul_assoc] using q
  have targetSum : (∑ x,y x*(if T x then 1 else 0))>0 := by
    rw [← listReindex S' (fun x => if T x then 1 else 0)]
    have eq : (S'.map (fun a => a.1*(if T a.2 then 1 else 0))).sum =
        (B.map (fun a => a.1*(if T a.2.1 then 1 else 0))).sum := by
      unfold S'
      simp only [List.map_map]
      apply congrArg List.sum
      apply List.map_congr_left
      intro a ha
      by_cases h : T a.2.1
      · have ht := (hB a ha).2.resolve_right (not_not_intro h)
        simp [h,ht]
      · simp [h]
    rw [eq,pB]
    exact hp
  refine ⟨y,hy,?_,hline⟩
  by_contra! h
  have z : (∑ x,y x*(if T x then 1 else 0))=0 := by
    apply Finset.sum_eq_zero
    intro x hx
    by_cases t : T x
    · simp [t,le_antisymm (h x t) (hy x t)]
    · simp [t]
  rw [z] at targetSum
  exact (lt_irrefl _ targetSum)

theorem failOfNoCert (p : Fin n→W→ℚ) (T : W→Prop) (no : ¬Certificate p T) :
    Failure p T :=
  (rationalDichotomy n (SystemRows p T)).elim
    (fun h => (no (rowOK p T h)).elim) (rowBad p T)

end Rational

section Integerize

variable {W : Type} [Fintype W]

noncomputable def denominator (x : W→ℚ) : ℕ := ∏ w, (x w).den

theorem denominatorPos (x : W→ℚ) : 0<denominator x :=
  Finset.prod_pos fun w _ => (x w).den_pos

noncomputable def integral (x : W→ℚ) (w : W) : ℤ :=
  (x w).num * ((denominator x/(x w).den : Nat):ℤ)

theorem integralEq (x : W→ℚ) (w : W) :
    (integral x w : ℚ) = (denominator x:ℚ)*x w := by
  have d : (x w).den ∣ denominator x := Finset.dvd_prod_of_mem _ (Finset.mem_univ _)
  have dh : (x w).den≠0 := (x w).den_pos.ne'
  have z : ((x w).den:ℚ)≠0 := by exact_mod_cast dh
  unfold integral
  simp only [Int.cast_mul,Int.cast_natCast,Nat.cast_div d z]
  nth_rw 3 [← Rat.num_div_den (x w)]
  ring

def posPart (z : ℤ) := z.toNat
def negPart (z : ℤ) := (-z).toNat

theorem intParts (z : ℤ) : (posPart z:ℤ)-(negPart z:ℤ)=z := by
  unfold posPart negPart
  omega

theorem integerFailure {I : Type} [Fintype I] (p : I→W→ℚ) (T : W→Prop) (h : Failure p T) :
    ∃ G H : W→Nat, (∀ i, ∑ x, (G x:ℚ)*p i x = ∑ x, (H x:ℚ)*p i x) ∧
      (∃ x, T x ∧ 0<G x) ∧ ∀ x,T x→H x=0 := by
  obtain ⟨y,y0,⟨w,tw,yw⟩,orth⟩ := h
  let a := integral y
  have hd : (0:ℚ)<(denominator y:ℚ) := by exact_mod_cast denominatorPos y
  have wpos : 0<a w := by
    have hq : (0:ℚ)<(a w:ℚ) := by rw [integralEq]; exact mul_pos hd yw
    exact_mod_cast hq
  have all (x : W) (hx : T x) : 0≤a x := by
    have hq : (0:ℚ)≤(a x:ℚ) := by rw [integralEq]; exact mul_nonneg hd.le (y0 x hx)
    exact_mod_cast hq
  refine ⟨posPart ∘ a,negPart ∘ a,fun i => ?_,⟨w,tw,by change 0<(a w).toNat; omega⟩,fun x hx=>?_⟩
  · apply sub_eq_zero.mp
    rw [← Finset.sum_sub_distrib]
    have h (x : W) : ((posPart (a x):Nat):ℚ)-((negPart (a x):Nat):ℚ) =
        (denominator y:ℚ)*y x := by
      have h := congrArg (fun z : ℤ => (z:ℚ)) (intParts (a x))
      push_cast at h
      rwa [integralEq] at h
    calc
      _ = ∑ x, (denominator y:ℚ)*(y x*p i x) := by
        apply Finset.sum_congr rfl
        intro j hj
        change (posPart (a j):ℚ)*p i j - (negPart (a j):ℚ)*p i j = _
        rw [← sub_mul,h]
        ring
      _ = 0 := by rw [← Finset.mul_sum,orth,mul_zero]
  · change (-a x).toNat=0
    have h := all x hx
    omega

end Integerize

section Graphs

abbrev C3 := ZMod 3
abbrev Word (t : Nat) := Fin t→C3
abbrev Core (t : Nat) := Fin t⊕Fin 3

def label {t : Nat} (a : C3) : Core t := Sum.inr ⟨a.val,ZMod.val_lt a⟩

def decode (a : Fin 3) : C3 := a

theorem decodeLabel {t : Nat} {a : C3} : label (t:=t) a = Sum.inr (show Fin 3 from a) := by
  have h : (show Fin 3 from a).val = a.val := rfl
  exact congrArg Sum.inr (Fin.ext h.symm)

theorem labelInj {t : Nat} : Function.Injective (label (t:=t)) := by
  intro a b h
  rw [decodeLabel,decodeLabel] at h
  exact Sum.inr.inj h

def Gate (a b c : C3) (y : Fin 5→C3) : Prop :=
  y 0 ≠ y 4 ∧ y 1 ≠ y 4 ∧ y 2 ≠ y 3 ∧ y 3 ≠ y 4 ∧
  y 0 ≠ a ∧ y 1 ≠ a ∧ y 1 ≠ b ∧ y 2 ≠ a ∧ y 2 ≠ b ∧
  y 3 ≠ a ∧ y 3 ≠ c ∧ y 4 ≠ b ∧ y 4 ≠ c

instance gateDec (a b c : C3) (y : Fin 5→C3) : Decidable (Gate a b c y) := by unfold Gate; infer_instance

def Ways (a b c : C3) : Finset (Fin 5→C3) := Finset.univ.filter (Gate a b c)

theorem waysMem {a b c : C3} {y : Fin 5→C3} : y∈Ways a b c ↔ Gate a b c y := by simp [Ways]

theorem cases3 (a : C3) : a=0 ∨ a=1 ∨ a=2 := by
  have h := ZMod.val_lt a
  interval_cases he : a.val
  · exact Or.inl (ZMod.val_injective 3 (show a.val=0 from he))
  · exact Or.inr (Or.inl (ZMod.val_injective 3 (show a.val=1 from he)))
  · exact Or.inr (Or.inr (ZMod.val_injective 3 (show a.val=2 from he)))

set_option maxHeartbeats 1500000 in
theorem gateSize (a b c : C3) : (Ways a b c).card = if a+b+c=0 then 2 else 0 := by
  rcases cases3 a with rfl|rfl|rfl <;> rcases cases3 b with rfl|rfl|rfl <;>
    rcases cases3 c with rfl|rfl|rfl <;> decide +kernel

theorem gateImpl {a b c : C3} {y : Fin 5→C3} (h : Gate a b c y) : a+b+c=0 := by
  have e := Finset.card_pos.mpr (show (Ways a b c).Nonempty from ⟨y,waysMem.mpr h⟩)
  rw [gateSize] at e
  by_contra hn
  simp [hn] at e

def LogicNOT (a : C3) := 1-a

def bcolor (b : Bool) : C3 := if b then 1 else 0

theorem boolGate (f c : C3) :
    (c≠2 ∧ c≠f ∧ c≠-f) ↔ c=(if f=0 then (1:C3) else 0) := by
  rcases cases3 f with rfl|rfl|rfl <;> rcases cases3 c with rfl|rfl|rfl <;> decide +kernel

theorem andColor (a b : Bool) :
    (if 1+bcolor a+bcolor b=0 then (1:C3) else 0)=bcolor (a&&b) := by
  cases a <;> cases b <;> decide +kernel

theorem complement (x : C3) (a : Bool) (hc : x=bcolor a) :
    LogicNOT x=bcolor (!a) := by subst x; cases a <;> decide

def GateEdges {A : Type} (u v w : A) (p : Fin 5→A) : List (A×A) :=
  [(p 0,p 4),(p 1,p 4),(p 2,p 3),(p 3,p 4),
   (p 0,u),(p 1,u),(p 1,v),(p 2,u),(p 2,v),(p 3,u),(p 3,w),(p 4,v),(p 4,w)]

def Proper {A : Type} (L : List (A×A)) (f : A→C3) : Prop :=
  ∀ e∈L, f e.1≠f e.2

def LoopFree {A : Type} (L : List (A×A)) : Prop := ∀ e∈L, e.1≠e.2

theorem gateSpec {A : Type} (u v w : A) (p : Fin 5→A) (f : A→C3) :
    Proper (GateEdges u v w p) f ↔ Gate (f u) (f v) (f w) (f ∘ p) := by
  unfold Proper GateEdges Gate
  simp only [List.mem_cons,List.mem_nil_iff,or_false,forall_eq_or_imp,Function.comp_apply]
  simp

theorem gateLoop {A : Type} (u v w : A) (p : Fin 5→A) (inj : Function.Injective p)
    (a : ∀ i, p i≠u) (b : ∀ i, p i≠v) (c : ∀ i, p i≠w) :
    LoopFree (GateEdges u v w p) := by
  intro e he
  simp only [GateEdges,List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fun h => (by decide : (0:Fin 5)≠4) (inj h)
  · exact fun h => (by decide : (1:Fin 5)≠4) (inj h)
  · exact fun h => (by decide : (2:Fin 5)≠3) (inj h)
  · exact fun h => (by decide : (3:Fin 5)≠4) (inj h)
  all_goals first | exact a _ | exact b _ | exact c _

def Relabel {A B : Type} (f : A→B) (L : List (A×A)) : List (B×B) :=
  L.map (Prod.map f f)

theorem relabelProper {A B : Type} (e : A→B) (L : List (A×A)) (f : B→C3) :
    Proper (Relabel e L) f ↔ Proper L (f ∘ e) := by
  simp only [Proper,Relabel]
  constructor
  · intro h uv huv
    exact h _ (List.mem_map.mpr ⟨_,huv,rfl⟩)
  · intro h uv huv
    obtain ⟨xy,he,rfl⟩ := List.mem_map.mp huv
    exact h _ he

theorem labelLoop {A B : Type} {e : A→B} (inj : Function.Injective e)
    {L : List (A×A)} (h : LoopFree L) : LoopFree (Relabel e L) := by
  rintro xy hp he
  obtain ⟨uv,hu,rfl⟩ := List.mem_map.mp hp
  exact h uv hu (inj he)

theorem properAppend {A : Type} (L R : List (A×A)) (f : A→C3) :
    Proper (L++R) f ↔ Proper L f ∧ Proper R f := by
  simp only [Proper,List.mem_append,or_imp,forall_and]

theorem loopAppend {A : Type} {L R : List (A×A)} (hL : LoopFree L) (hR : LoopFree R) :
    LoopFree (L++R) := by
  intro e he
  exact (List.mem_append.mp he).elim (hL e) (hR e)

def Palette {A : Type} (p : C3→A) (x : A→C3) : Prop := ∀ i, x (p i)=i

abbrev Fibre {A I : Type} (L : List ((A⊕I)×(A⊕I))) (x : A→C3) :=
  { y : I→C3 // Proper L (Sum.elim x y) }

structure Net (A : Type) (p : C3→A) where
  I : Type
  finite : Fintype I
  edges : List ((A⊕I)×(A⊕I))
  loop : LoopFree edges
  count : Nat
  pos : 0<count
  spec : ∀ x, Palette p x → Nat.card (Fibre edges x)=count

def Known {A : Type} {p : C3→A} (N : Net A p) (v : A⊕N.I) (f : (A→C3)→C3) : Prop :=
  ∀ x, Palette p x → ∀ y : Fibre N.edges x, Sum.elim x y.val v=f x

theorem knownInput {A : Type} {p : C3→A} (N : Net A p) (a : A) :
    Known N (Sum.inl a) (fun x => x a) := by intro x hp y; rfl

theorem knownPal {A : Type} {p : C3→A} (N : Net A p) (a : C3) :
    Known N (Sum.inl (p a)) (fun _=>a) := by intro x hp y; exact hp a

theorem oneEmpty {A : Type} (x : A→C3) :
    Nat.card (Fibre (I:=Fin 0) [] x)=1 := by
  classical
  let e : (Fin 0→C3) ≃ Fibre (I:=Fin 0) [] x :=
    { toFun := fun y => ⟨y,by simp [Proper]⟩, invFun := Subtype.val
      left_inv := fun _=>rfl, right_inv := fun _=>by apply Subtype.ext; rfl }
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun,Fintype.card_fin,pow_zero]

def netEmpty {A : Type} (p : C3→A) : Net A p :=
  ⟨Fin 0,inferInstance,[],by simp [LoopFree],1,by decide,fun x _ => oneEmpty x⟩

def old {A I J : Type} : A⊕I → A⊕(I⊕J) :=
  Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)

def new {A I J : Type} (i : J) : A⊕(I⊕J) := Sum.inr (Sum.inr i)

theorem oldInj {A I J : Type} : Function.Injective (@old A I J) := by
  intro x y h
  cases x <;> cases y <;> simp_all [old]

theorem oldNew {A I J : Type} (x : A⊕I) (j : J) : old x ≠ new j := by
  cases x <;> simp [old,new]

def boardFn {A I J : Type} (x : A→C3) (y : I→C3) (z : J→C3) :
    A⊕(I⊕J)→C3 := Sum.elim x (Sum.elim y z)

theorem oldEval {A I J : Type} (x : A→C3) (y : I→C3) (z : J→C3) (v : A⊕I) :
    boardFn x y z (old v)=Sum.elim x y v := by cases v <;> rfl

theorem appendRight {A I J : Type} (L : List ((A⊕I)×(A⊕I))) (R : List ((A⊕(I⊕J))×(A⊕(I⊕J))))
    (x : A→C3) (y : I→C3) (z : J→C3) :
    Proper (Relabel old L ++ R) (boardFn x y z) ↔
      Proper L (Sum.elim x y) ∧ Proper R (boardFn x y z) := by
  rw [properAppend,relabelProper]
  have h : boardFn x y z ∘ old = Sum.elim x y := funext (oldEval x y z)
  rw [h]

theorem rightFibre {A I J : Type} (L : List ((A⊕I)×(A⊕I))) (R : List ((A⊕(I⊕J))×(A⊕(I⊕J))))
    (x : A→C3) :
    Nonempty (Fibre (Relabel old L ++ R) x ≃
      Σ y : Fibre L x, {z : J→C3 // Proper R (boardFn x y.val z)}) := by
  classical
  let f := fun w : Fibre (Relabel old L ++ R) x =>
    let a := w.val ∘ Sum.inl
    let b := w.val ∘ Sum.inr
    let h : Proper (Relabel old L ++ R) (boardFn x a b) := by
      convert w.property using 1
      funext v
      rcases v with v|v <;> try rfl
      rcases v with v|v <;> rfl
    let ok := (appendRight L R x a b).mp h
    (⟨⟨a,ok.1⟩,⟨b,ok.2⟩⟩ : Σ y : Fibre L x, {z : J→C3 // Proper R (boardFn x y.val z)})
  let g := fun w : Σ y : Fibre L x, {z : J→C3 // Proper R (boardFn x y.val z)} =>
    (⟨Sum.elim w.1.val w.2.val,(appendRight L R x w.1.val w.2.val).mpr ⟨w.1.property,w.2.property⟩⟩ :
      Fibre (Relabel old L ++ R) x)
  refine ⟨{ toFun:=f,invFun:=g,left_inv:=?_,right_inv:=?_ }⟩
  · intro w
    apply Subtype.ext
    funext j
    cases j <;> rfl
  · rintro ⟨⟨u,hu⟩,⟨v,hv⟩⟩
    rfl

noncomputable def addPart {A : Type} {p : C3→A} (N : Net A p) (J : Type) [Fintype J]
    (R : List ((A⊕(N.I⊕J))×(A⊕(N.I⊕J)))) (loop : LoopFree R)
    (m : Nat) (mpos : 0<m)
    (mh : ∀ x, Palette p x → ∀ y : Fibre N.edges x,
      Nat.card {z : J→C3 // Proper R (boardFn x y.val z)}=m) : Net A p := by
  classical
  letI : Fintype N.I := N.finite
  refine ⟨N.I⊕J,inferInstance,Relabel old N.edges++R,loopAppend (labelLoop oldInj N.loop) loop,
    N.count*m,Nat.mul_pos N.pos mpos,?_⟩
  intro x hx
  obtain ⟨e⟩ := rightFibre N.edges R x
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_sigma]
  calc
    _ = ∑ _ : Fibre N.edges x,m := by
      apply Finset.sum_congr rfl
      intro y hy
      rw [← Nat.card_eq_fintype_card]
      exact mh x hx y
    _ = N.count*m := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,← Nat.card_eq_fintype_card,N.spec x hx]

theorem addPreserve {A : Type} {p : C3→A} (N : Net A p) (J : Type) [Fintype J]
    (R : List ((A⊕(N.I⊕J))×(A⊕(N.I⊕J)))) (loop : LoopFree R)
    (m : Nat) (mpos : 0<m)
    (mh : ∀ x, Palette p x → ∀ y : Fibre N.edges x,
      Nat.card {z : J→C3 // Proper R (boardFn x y.val z)}=m)
    (v : A⊕N.I) {f} (h : Known N v f) :
    Known (addPart N J R loop m mpos mh) (old v) f := by
  intro x hx y
  let a := y.val ∘ Sum.inl
  let b := y.val ∘ Sum.inr
  have hh : Proper (Relabel old N.edges++R) (boardFn x a b) := by
    have eq : boardFn x a b=Sum.elim x y.val := by
      funext j
      rcases j with j|j <;> try rfl
      rcases j with j|j <;> rfl
    rw [eq]
    exact y.property
  have ok := (appendRight N.edges R x a b).mp hh
  change Sum.elim x y.val (old v) = f x
  have eq : Sum.elim x y.val (old v)=Sum.elim x a v := by
    cases v <;> rfl
  rw [eq]
  exact h x hx ⟨a,ok.1⟩

theorem fiberCard {A : Type} [Fintype A] (P : A→Prop) (s : Finset A)
    (h : ∀ a,a∈s↔P a) : Nat.card {a // P a}=s.card := by
  let e : ↥s ≃ {a // P a} := Equiv.subtypeEquivRight h
  rw [Nat.card_congr e.symm,Nat.card_eq_fintype_card,Fintype.card_coe]

theorem extendSpec {A : Type} {p : C3→A} (N : Net A p) (J : Type) [Fintype J]
    (R : List ((A⊕(N.I⊕J))×(A⊕(N.I⊕J)))) (loop : LoopFree R)
    (m : Nat) (mpos : 0<m)
    (mh : ∀ x, Palette p x → ∀ y : Fibre N.edges x,
      Nat.card {z : J→C3 // Proper R (boardFn x y.val z)}=m)
    (v : J) {f} (h : ∀ x, Palette p x → ∀ y : Fibre N.edges x, ∀ z,
      Proper R (boardFn x y.val z) → z v=f x) :
    Known (addPart N J R loop m mpos mh) (new v) f := by
  intro x hx y
  let a := y.val ∘ Sum.inl
  let b := y.val ∘ Sum.inr
  have pc : Proper (Relabel old N.edges++R) (boardFn x a b) := by
    have eq : boardFn x a b=Sum.elim x y.val := by
      funext j
      rcases j with j|v <;> try rfl
      rcases v with v|v <;> rfl
    rw [eq]
    exact y.property
  obtain ⟨ok₁,ok₂⟩ := (appendRight N.edges R x a b).mp pc
  exact h x hx ⟨a,ok₁⟩ b ok₂

theorem localGateCount (a b : C3) :
    Nat.card {y : (Fin 5⊕Unit)→C3 // Gate a b (y (Sum.inr ())) (y ∘ Sum.inl)}=2 := by
  classical
  let c := -(a+b)
  let w := Ways a b c
  have mk (v : w) : Gate a b c v.val := waysMem.mp v.property
  let e : ↥w ≃ {y : (Fin 5⊕Unit)→C3 // Gate a b (y (Sum.inr ())) (y ∘ Sum.inl)} :=
    { toFun := fun v => ⟨Sum.elim v.val (fun _=>c),mk v⟩
      invFun := fun q => ⟨q.val ∘ Sum.inl,waysMem.mpr (by
        have h := gateImpl q.property
        have eq : q.val (Sum.inr ())=c := by dsimp [c]; linear_combination h
        rw [← eq]
        exact q.property)⟩
      left_inv := fun _ => rfl
      right_inv := fun q => by
        apply Subtype.ext
        funext i
        rcases i with i|i
        · rfl
        · cases i
          change c=q.val (Sum.inr ())
          have h := gateImpl q.property
          dsimp [c]
          linear_combination -h }
  rw [Nat.card_congr e.symm,Nat.card_eq_fintype_card,Fintype.card_coe]
  change (Ways a b c).card=2
  rw [gateSize,ite_eq_left (show a+b+c=0 by simp [c])]

def gatePiece {A I : Type} (u v : A⊕I) : List ((A⊕(I⊕(Fin 5⊕Unit)))×(A⊕(I⊕(Fin 5⊕Unit)))) :=
  GateEdges (old u) (old v) (new (Sum.inr ())) (new ∘ Sum.inl)

theorem gatePieceLoop {A I : Type} (u v : A⊕I) : LoopFree (gatePiece u v) :=
  gateLoop _ _ _ _ (by intro a b h; simpa [new] using h)
    (fun i => (oldNew u _).symm) (fun i => (oldNew v _).symm) (by intro i; simp [new])

theorem gatePieceCard {A I : Type} (u v : A⊕I) (x : A→C3) (y : I→C3) :
    Nat.card {z : (Fin 5⊕Unit)→C3 // Proper (gatePiece u v) (boardFn x y z)}=2 := by
  have hh (z : (Fin 5⊕Unit)→C3) :
      Proper (gatePiece u v) (boardFn x y z) ↔
        Gate (Sum.elim x y u) (Sum.elim x y v) (z (Sum.inr ())) (z ∘ Sum.inl) := by
    rw [gatePiece,gateSpec,oldEval,oldEval]
    rfl
  rw [Nat.card_congr (Equiv.subtypeEquivRight hh),localGateCount]

noncomputable def addGate {A : Type} {p : C3→A} (N : Net A p) (u v : A⊕N.I) : Net A p :=
  addPart N (Fin 5⊕Unit) (gatePiece u v) (gatePieceLoop u v) 2 (by decide)
    (fun x _ y=>gatePieceCard u v x y.val)

theorem gateKeep {A : Type} {p : C3→A} (N : Net A p) (u v w : A⊕N.I) {f}
    (h : Known N w f) : Known (addGate N u v) (old w) f :=
  addPreserve N _ _ _ _ _ _ w h

theorem gateKnown {A : Type} {p : C3→A} (N : Net A p) (u v : A⊕N.I) {f g}
    (hu : Known N u f) (hv : Known N v g) :
    Known (addGate N u v) (new (Sum.inr ())) (fun x=> -(f x+g x)) := by
  apply extendSpec
  intro x hx y z ok
  have h := (gateSpec _ _ _ _ _).mp ok
  rw [oldEval,oldEval,hu x hx y,hv x hx y] at h
  have eq := gateImpl h
  change f x+g x+z (Sum.inr ())=0 at eq
  linear_combination eq

def testPiece {A I : Type} (u v w : A⊕I) : List ((A⊕(I⊕Unit))×(A⊕(I⊕Unit))) :=
  [(new (),old u),(new (),old v),(new (),old w)]

theorem testLoop {A I : Type} (u v w : A⊕I) : LoopFree (testPiece u v w) := by
  intro e h
  simp only [testPiece,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with rfl|rfl|rfl <;> exact (oldNew _ _).symm

theorem testProper {A I : Type} (u v w : A⊕I) (x : A→C3) (y : I→C3) (z : Unit→C3) :
    Proper (testPiece u v w) (boardFn x y z) ↔
      z ()≠Sum.elim x y u ∧ z ()≠Sum.elim x y v ∧ z ()≠Sum.elim x y w := by
  have f (i : A⊕I) : boardFn x y z (new ())≠boardFn x y z (old i) ↔ z ()≠Sum.elim x y i := by
    rw [oldEval]; rfl
  constructor
  · intro h
    exact ⟨(f u).mp (h (new (),old u) (by simp [testPiece])),
      (f v).mp (h (new (),old v) (by simp [testPiece])),
      (f w).mp (h (new (),old w) (by simp [testPiece]))⟩
  · rintro ⟨a,b,c⟩ e he
    simp only [testPiece,List.mem_cons,List.mem_nil_iff,or_false] at he
    rcases he with rfl|rfl|rfl
    exact (f u).mpr a
    exact (f v).mpr b
    exact (f w).mpr c

theorem testSingleton (f : C3) :
    Nat.card { z : Unit→C3 // z ()≠2 ∧ z ()≠f ∧ z ()≠-f }=1 := by
  let a := if f=0 then (1:C3) else 0
  let x : { z : Unit→C3 // z ()≠2 ∧ z ()≠f ∧ z ()≠-f } :=
    ⟨fun _=>a,(boolGate f a).mpr rfl⟩
  let e : Unit ≃ { z : Unit→C3 // z ()≠2 ∧ z ()≠f ∧ z ()≠-f } :=
    { toFun := fun _ => x
      invFun := fun _ => ()
      left_inv := fun _ => rfl
      right_inv := fun z => by
        apply Subtype.ext
        funext u
        cases u
        exact ((boolGate f (z.val ())).mp z.property).symm }
  rw [← Nat.card_congr e]
  rw [Nat.card_eq_fintype_card]
  rfl

noncomputable def addTest {A : Type} {p : C3→A} (N : Net A p) (u v : A⊕N.I)
    (f : (A→C3)→C3) (hu : Known N u f) (hv : Known N v (fun x => -f x)) : Net A p :=
  addPart N Unit (testPiece (Sum.inl (p 2)) u v) (testLoop _ _ _) 1 (by decide)
    (fun x hx y => by
      have e (z : Unit→C3) : Proper (testPiece (Sum.inl (p 2)) u v) (boardFn x y.val z) ↔
          z ()≠2 ∧ z ()≠f x ∧ z ()≠-f x := by
        rw [testProper,hu x hx y,hv x hx y]
        change (z ()≠x (p 2) ∧ _) ↔ _
        rw [hx 2]
      rw [Nat.card_congr (Equiv.subtypeEquivRight e),testSingleton])

theorem testKnown {A : Type} {p : C3→A} (N : Net A p) (u v : A⊕N.I)
    (f : (A→C3)→C3) (hu : Known N u f) (hv : Known N v (fun x => -f x)) :
    Known (addTest N u v f hu hv) (new ()) (fun x=>if f x=0 then 1 else 0) := by
  apply extendSpec
  intro x hx y z h
  have a := (testProper _ _ _ _ _ _).mp h
  rw [hu x hx y,hv x hx y] at a
  have h : z ()≠x (p 2) := a.1
  rw [hx 2] at h
  exact (boolGate _ _).mp ⟨h,a.2⟩

theorem testKeep {A : Type} {p : C3→A} (N : Net A p) (u v w : A⊕N.I)
    {f g} (hu : Known N u f) (hv : Known N v (fun x => -f x))
    (hw : Known N w g) : Known (addTest N u v f hu hv) (old w) g :=
  addPreserve N _ _ _ _ _ _ w hw

def GateHere {A I : Type} : A⊕(I⊕(Fin 5⊕Unit)) := new (Sum.inr ())

structure Appended {A : Type} {p : C3→A} (N : Net A p) (f : (A→C3)→C3) where
  M : Net A p
  embed : A⊕N.I → A⊕M.I
  site : A⊕M.I
  keep : ∀ v g, Known N v g → Known M (embed v) g
  known : Known M site f

def sameNet {A : Type} {p : C3→A} (N : Net A p) (v : A⊕N.I) {f}
    (h : Known N v f) : Appended N f :=
  ⟨N,id,v,fun _ _ h=>h,h⟩

noncomputable def gateAppend {A : Type} {p : C3→A} (N : Net A p) (u v : A⊕N.I) {f g}
    (hu : Known N u f) (hv : Known N v g) : Appended N (fun x=> -(f x+g x)) :=
  ⟨addGate N u v,old,GateHere,fun w _ h=>gateKeep N u v w h,gateKnown N u v hu hv⟩

noncomputable def testAppend {A : Type} {p : C3→A} (N : Net A p) (u v : A⊕N.I)
    {f} (hu : Known N u f) (hv : Known N v (fun x=>-f x)) :
    Appended N (fun x=> if f x=0 then (1:C3) else 0) :=
  ⟨addTest N u v f hu hv,old,new (),fun w _ h=>testKeep N u v w hu hv h,
    testKnown N u v f hu hv⟩

def Appended.modify {A : Type} {p : C3→A} {N : Net A p} {F G : (A→C3)→C3}
    (D : Appended N F) (e : ∀ x,F x=G x) : Appended N G :=
  ⟨D.M,D.embed,D.site,D.keep,fun x hx y => (D.known x hx y).trans (e x)⟩

def Appended.chain {A : Type} {p : C3→A} {N : Net A p} {F G : (A→C3)→C3}
    (D : Appended N F) (E : Appended D.M G) : Appended N G :=
  ⟨E.M,E.embed ∘ D.embed,E.site,fun v g h=> E.keep _ _ (D.keep v g h),E.known⟩

noncomputable def runEq {A : Type} {p : C3→A} (N : Net A p) (u v : A⊕N.I) {f g}
    (hu : Known N u f) (hv : Known N v g) : Appended N (fun x=>if f x=g x then 1 else 0) := by
  let D := gateAppend N v (Sum.inl (p 0)) hv (knownPal N 0)
  let E := gateAppend D.M (D.embed u) D.site (D.keep _ _ hu) D.known
  let R := gateAppend E.M E.site (Sum.inl (p 0)) E.known (knownPal E.M 0)
  have hr : Known R.M R.site (fun x => f x-g x) := by
    intro x h y
    rw [R.known x h y]
    ring
  have he : Known E.M E.site (fun x=> -(f x-g x)) := by
    intro x h y
    rw [E.known x h y]
    ring
  let V := testAppend R.M R.site (R.embed E.site) hr (R.keep _ _ he)
  refine (D.chain (E.chain (R.chain V))).modify ?_
  intro x
  by_cases h : f x=g x
  · rw [ite_eq_left h,ite_eq_left (sub_eq_zero.mpr h)]
  · rw [ite_eq_right h,ite_eq_right (sub_ne_zero.mpr h)]

noncomputable def runNot {A : Type} {p : C3→A} (N : Net A p) (u : A⊕N.I)
    {F : (A→C3)→Bool} (h : Known N u (fun x => bcolor (F x))) :
    Appended N (fun x => bcolor (!(F x))) := by
  let D := gateAppend N u (Sum.inl (p 2)) h (knownPal N 2)
  refine D.modify ?_
  intro x
  cases F x <;> decide

noncomputable def runAnd {A : Type} {p : C3→A} (N : Net A p) (u v : A⊕N.I)
    {F G : (A→C3)→Bool} (hu : Known N u (fun x => bcolor (F x))) (hv : Known N v (fun x => bcolor (G x))) :
    Appended N (fun x => bcolor (F x && G x)) := by
  let D := gateAppend N u v hu hv
  let E := gateAppend D.M D.site (Sum.inl (p 2)) D.known (knownPal D.M 2)
  let R := gateAppend E.M E.site (Sum.inl (p 0)) E.known (knownPal E.M 0)
  have he : Known E.M E.site (fun x=>1+bcolor (F x)+bcolor (G x)) := by
    intro x h y
    rw [E.known x h y]
    have e : (2:C3)=-1 := by decide
    rw [e]
    ring
  have hr : Known R.M R.site (fun x=> -(1+bcolor (F x)+bcolor (G x))) := by
    intro x hx y
    rw [R.known x hx y]
    have e : (2:C3)=-1 := by decide
    rw [e]
    ring
  let V := testAppend R.M (R.embed E.site) R.site (R.keep _ _ he) hr
  exact (D.chain (E.chain (R.chain V))).modify (fun x=>andColor (F x) (G x))

inductive Expr (A : Type) where
  | const (a : Bool)
  | atom (a : A) (v : C3)
  | neg (a : Expr A)
  | both (a b : Expr A)

def Expr.eval {A : Type} (x : A→C3) : Expr A→Bool
  | .const a => a
  | .atom a v => decide (x a=v)
  | .neg a => !(a.eval x)
  | .both a b => a.eval x && b.eval x

noncomputable def buildExpr {A : Type} {p : C3→A} (N : Net A p) :
    (e : Expr A) → Appended N (fun x => bcolor (e.eval x))
  | .const a => sameNet N (Sum.inl (p (bcolor a))) (knownPal N _)
  | .atom a v => (runEq N (Sum.inl a) (Sum.inl (p v)) (knownInput N a) (knownPal N v)).modify
      (fun x => by
        by_cases h : x a=v
        · rw [ite_eq_left h]; simp [Expr.eval,bcolor,h]
        · rw [ite_eq_right h]; simp [Expr.eval,bcolor,h])
  | .neg a =>
      let D := buildExpr N a
      D.chain (runNot D.M D.site D.known)
  | .both a b =>
      let D := buildExpr N a
      let E := buildExpr D.M b
      D.chain (E.chain (runAnd E.M (E.embed D.site) E.site (E.keep _ _ D.known) E.known))

def Expr.all {A : Type} (l : List (Expr A)) : Expr A := l.foldr Expr.both (Expr.const true)

def Expr.any {A : Type} (l : List (Expr A)) : Expr A := Expr.neg (Expr.all (l.map Expr.neg))

theorem allEval {A : Type} (l : List (Expr A)) (x : A→C3) :
    (Expr.all l).eval x=true ↔ ∀ e∈l,e.eval x=true := by
  induction l with
  | nil => simp [Expr.all,Expr.eval]
  | cons a t ih =>
    change (a.eval x && (Expr.all t).eval x)=true ↔ _
    simp only [Bool.and_eq_true,ih,List.mem_cons,forall_eq_or_imp]

theorem anyEval {A : Type} (l : List (Expr A)) (x : A→C3) :
    (Expr.any l).eval x=true ↔ ∃ e∈l,e.eval x=true := by
  classical
  unfold Expr.any
  change (!(Expr.all (l.map Expr.neg)).eval x)=true ↔ _
  have e (b : Bool) : (!b)=true ↔ ¬b=true := by cases b <;> decide
  rw [e,allEval]
  simp only [List.mem_map,forall_exists_index,and_imp]
  constructor
  · intro hn
    by_contra! h
    apply hn
    rintro b a ha rfl
    exact (e _).mpr (h a ha)
  · rintro ⟨a,ha,ha'⟩ h
    exact (e _).mp (h (Expr.neg a) a ha rfl) ha'

abbrev Inputs (t K L : Nat) := Core t ⊕ (Fin K ⊕ Fin L)
abbrev Selector (K L : Nat) := Fin K ⊕ Fin L

def baseEq {t K L : Nat} (x : Word t) : Expr (Inputs t K L) :=
  Expr.all ((List.finRange t).map fun i => .atom (Sum.inl (Sum.inl i)) (x i))

theorem eqEval {t K L : Nat} (x : Word t) (z : Inputs t K L→C3) :
    (baseEq (K:=K) (L:=L) x).eval z=true ↔ ∀ i,z (Sum.inl (Sum.inl i))=x i := by
  unfold baseEq
  rw [allEval]
  simp [Expr.eval]

def markFin {K L : Nat} (u v : Selector K L) : C3 := if u=v then 1 else 0

noncomputable def picked {t K L : Nat} (x : Word t) (u : Selector K L) : Expr (Inputs t K L) :=
  (baseEq x).both (Expr.all ((Finset.univ : Finset (Selector K L)).toList.map
    (fun v => Expr.atom (Sum.inr v) (markFin u v))))

theorem pickedEval {t K L : Nat} (x : Word t) (u : Selector K L) (z : Inputs t K L→C3) :
    (picked x u).eval z=true ↔
      (∀ i,z (Sum.inl (Sum.inl i))=x i) ∧ ∀ j,z (Sum.inr j)=markFin u j := by
  classical
  unfold picked
  simp only [Expr.eval,Bool.and_eq_true,eqEval,allEval,List.mem_map,forall_exists_index,and_imp,
    Finset.mem_toList,Finset.mem_univ,true_implies]
  refine and_congr_right (fun _=>?_ )
  constructor
  · intro h j
    exact of_decide_eq_true (h _ _ rfl)
  · intro h e j he
    subst e
    exact decide_eq_true (h j)

noncomputable def testTable {t K L : Nat} (F : Word t→Nat) (u : Selector K L) (j : Nat) :
    List (Expr (Inputs t K L)) := by
  classical
  exact (((Finset.univ : Finset (Word t)).filter (fun x => j<F x)).toList.map (fun x => picked x u))

theorem tableEval {t K L : Nat} (F : Word t→Nat) (u : Selector K L) (j : Nat) (z : Inputs t K L→C3) :
    (Expr.any (testTable F u j)).eval z=true ↔
      j<F (fun i => z (Sum.inl (Sum.inl i))) ∧ ∀ v,z (Sum.inr v)=markFin u v := by
  classical
  rw [anyEval]
  constructor
  · rintro ⟨e,he,h⟩
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp he
    obtain ⟨a,b⟩ := (pickedEval x u z).mp h
    have f : (fun i => z (Sum.inl (Sum.inl i)))=x := funext a
    rw [f]
    exact ⟨(Finset.mem_filter.mp (Finset.mem_toList.mp hx)).2,b⟩
  · rintro ⟨hp,hq⟩
    let x := fun i => z (Sum.inl (Sum.inl i))
    exact ⟨picked x u,List.mem_map.mpr ⟨x,Finset.mem_toList.mpr
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩),rfl⟩,
      (pickedEval x u z).mpr ⟨fun _ => rfl,hq⟩⟩

def weight {t K L : Nat} (F G : Word t→Nat) (u : Selector K L) (x : Word t) : Nat :=
  match u with | Sum.inl _ => F x | Sum.inr _ => G x

noncomputable def Table {t K L : Nat} (F G : Word t→Nat) : Expr (Inputs t K L) :=
  Expr.any (((Finset.univ : Finset (Selector K L)).toList).flatMap (fun u =>
    (testTable (weight F G u) u (u.elim Fin.val Fin.val))))

theorem tableSpec {t K L : Nat} (F G : Word t→Nat) (z : Inputs t K L→C3) :
    (Table F G).eval z=true ↔ ∃ u : Selector K L,
      u.elim Fin.val Fin.val < weight F G u (fun i => z (Sum.inl (Sum.inl i))) ∧
      ∀ v,z (Sum.inr v)=markFin u v := by
  unfold Table
  rw [anyEval]
  constructor
  · rintro ⟨e,he,e'⟩
    obtain ⟨u,hu,hm⟩ := List.mem_flatMap.mp he
    exact ⟨u,(tableEval _ _ _ _).mp ((anyEval _ _).mpr ⟨e,hm,e'⟩)⟩
  · rintro ⟨u,hu⟩
    obtain ⟨e,he,e'⟩ := (anyEval _ _).mp ((tableEval _ _ _ _).mpr hu)
    exact ⟨e,List.mem_flatMap.mpr ⟨u,Finset.mem_toList.mpr (Finset.mem_univ _),he⟩,e'⟩

def whichRight {t K L : Nat} : Expr (Inputs t K L) :=
  Expr.any ((List.finRange L).map fun i => Expr.atom (Sum.inr (Sum.inr i)) 1)

theorem rightEval {t K L : Nat} {u : Selector K L} {z : Inputs t K L→C3}
    (eq : ∀ v,z (Sum.inr v)=markFin u v) :
    (whichRight (t:=t) (K:=K) (L:=L)).eval z = u.elim (fun _=>false) (fun _=>true) := by
  classical
  have h : (whichRight (t:=t) (K:=K) (L:=L)).eval z=true ↔ ∃ i : Fin L,u=Sum.inr i := by
    unfold whichRight
    rw [anyEval]
    constructor
    · rintro ⟨e,he,h⟩
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
      have a : z (Sum.inr (Sum.inr i))=1 := of_decide_eq_true h
      rw [eq] at a
      by_cases h : u=Sum.inr i
      · exact ⟨i,h⟩
      · simp [markFin,h] at a
    · rintro ⟨i,rfl⟩
      refine ⟨_,List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩,?_⟩
      apply decide_eq_true
      rw [eq]
      simp [markFin]
  cases u with
  | inl u =>
    apply Bool.eq_false_iff.mpr
    rintro h'
    obtain ⟨i,hi⟩ := h.mp h'
    cases hi
  | inr u => exact h.mpr ⟨u,rfl⟩

def inputPal {t K L : Nat} (a : C3) : Inputs t K L := Sum.inl (label a)

def CopyEd {A : Type} (a b u v : A) : List (A×A) :=
  [(u,v),(u,a),(v,a),(u,b),(v,b)]

def CopyWays (a : C3) : Finset (C3×C3) :=
  Finset.univ.filter (fun x => x.1≠x.2 ∧ x.1≠a ∧ x.2≠a)

theorem copySize (a : C3) : (CopyWays a).card=2 := by
  rcases cases3 a with rfl|rfl|rfl <;> decide +kernel

theorem copyConstraint (a b u v : C3) :
    (u≠v ∧ u≠a ∧ v≠a ∧ u≠b ∧ v≠b) ↔ a=b ∧ (u,v)∈CopyWays a := by
  have f : ∀ a b u v : C3, (u≠v ∧ u≠a ∧ v≠a ∧ u≠b ∧ v≠b) ↔
      a=b ∧ (u,v)∈CopyWays a := by
    intro a b u v
    rcases cases3 a with rfl|rfl|rfl <;> rcases cases3 b with rfl|rfl|rfl <;>
      rcases cases3 u with rfl|rfl|rfl <;> rcases cases3 v with rfl|rfl|rfl <;> decide +kernel
  exact f a b u v

theorem copyProper {A : Type} (a b u v : A) (z : A→C3) :
    Proper (CopyEd a b u v) z ↔ z a=z b ∧ (z u,z v)∈CopyWays (z a) := by
  rw [← copyConstraint]
  unfold Proper CopyEd
  simp

def copyPiece {A I : Type} (u : A⊕I) : List ((A⊕(I⊕Fin 3))×(A⊕(I⊕Fin 3))) :=
  CopyEd (old u) (new 0) (new 1) (new 2)

theorem copyLoop {A I : Type} (u : A⊕I) : LoopFree (copyPiece u) := by
  intro e h
  simp only [copyPiece,CopyEd,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · simp [new]
  · exact (oldNew u _).symm
  · exact (oldNew u _).symm
  · simp [new]
  · simp [new]

theorem copyLocal (a : C3) :
    Nat.card {z : Fin 3→C3 // z 0=a ∧ (z 1,z 2)∈CopyWays a}=2 := by
  let e : ↥(CopyWays a) ≃ {z : Fin 3→C3 // z 0=a ∧ (z 1,z 2)∈CopyWays a} :=
    { toFun := fun u => ⟨(fun i => if i=0 then a else if i=1 then u.val.1 else u.val.2),⟨rfl,u.property⟩⟩
      invFun := fun z => ⟨(z.val 1,z.val 2),z.property.2⟩
      left_inv := fun _=>rfl
      right_inv := fun z=>by
        apply Subtype.ext
        funext i
        fin_cases i
        · exact z.property.1.symm
        · rfl
        · rfl }
  rw [Nat.card_congr e.symm,Nat.card_eq_fintype_card,Fintype.card_coe,copySize]

theorem copyPieceCount {A I : Type} (u : A⊕I) (x : A→C3) (y : I→C3) :
    Nat.card {z : Fin 3→C3 // Proper (copyPiece u) (boardFn x y z)}=2 := by
  have h (z : Fin 3→C3) : Proper (copyPiece u) (boardFn x y z) ↔
      z 0=(Sum.elim x y) u ∧ (z 1,z 2)∈CopyWays ((Sum.elim x y) u) := by
    rw [copyPiece,copyProper,oldEval,eq_comm]
    rfl
  rw [Nat.card_congr (Equiv.subtypeEquivRight h),copyLocal]

noncomputable def addCopy {A : Type} {p : C3→A} (N : Net A p) (u : A⊕N.I) : Net A p :=
  addPart N (Fin 3) (copyPiece u) (copyLoop u) 2 (by decide)
    (fun x _ y=>copyPieceCount u x y.val)

theorem copyKeep {A : Type} {p : C3→A} (N : Net A p) (u v : A⊕N.I) {f}
    (h : Known N v f) : Known (addCopy N u) (old v) f :=
  addPreserve N _ _ _ _ _ _ v h

theorem copyKnown {A : Type} {p : C3→A} (N : Net A p) (u : A⊕N.I) {f}
    (h : Known N u f) : Known (addCopy N u) (new (0:Fin 3)) f := by
  apply extendSpec
  intro x hx y z hh
  have e := (copyProper _ _ _ _ _).mp hh
  rw [oldEval,h x hx y] at e
  exact e.1.symm

theorem touches {A : Type} {a b u v : A} {e : A×A} (h : e∈CopyEd a b u v) :
    e.1=u ∨ e.1=v := by
  simp only [CopyEd,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl <;> simp

abbrev CoreBoard (t K L : Nat) (I : Type) := Core t ⊕ (Selector K L⊕I)

def reorg {t K L : Nat} {I : Type} : Inputs t K L ⊕ I ≃ CoreBoard t K L I :=
  Equiv.sumAssoc _ _ _

def rawCore {t K L : Nat} {I : Type} (a : Core t) : CoreBoard t K L I := Sum.inl a

def attachWord {t K L : Nat} (x : Core t→C3) (y : Selector K L→C3) : Inputs t K L→C3 := Sum.elim x y

theorem countAttach {t K L : Nat} {I : Type} (E : List ((Inputs t K L⊕I)×(Inputs t K L⊕I)))
    (R : List ((CoreBoard t K L I)×(CoreBoard t K L I))) (x : Core t→C3) :
    Nonempty (Fibre (Relabel reorg E++R) x ≃
      Σ y : Selector K L→C3,
        {z : Fibre E (attachWord x y) // Proper R (Sum.elim x (Sum.elim y z.val))}) := by
  classical
  have basis (y : Selector K L→C3) (z : I→C3) :
      ((Sum.elim x (Sum.elim y z)) ∘ (reorg : Inputs t K L⊕I→CoreBoard t K L I)) =
        Sum.elim (attachWord x y) z := by
    funext a
    rcases a with (a|a)|a <;> rfl
  have eq (y : Selector K L→C3) (z : I→C3) :
      Proper (Relabel reorg E++R) (Sum.elim x (Sum.elim y z)) ↔
        Proper E (Sum.elim (attachWord x y) z) ∧ Proper R (Sum.elim x (Sum.elim y z)) := by
    rw [properAppend,relabelProper,basis]
  let f := fun a : Fibre (Relabel reorg E++R) x =>
    let y := a.val ∘ Sum.inl
    let z := a.val ∘ Sum.inr
    let p : Proper (Relabel reorg E++R) (Sum.elim x (Sum.elim y z)) := by
      have h : Sum.elim y z=a.val := by
        funext v
        cases v <;> rfl
      rw [h]
      exact a.property
    let pp := (eq y z).mp p
    (⟨y,⟨⟨z,pp.1⟩,pp.2⟩⟩ : Σ y : Selector K L→C3,
      {z : Fibre E (attachWord x y) // Proper R (Sum.elim x (Sum.elim y z.val))})
  let g := fun a : Σ y : Selector K L→C3,
      {z : Fibre E (attachWord x y) // Proper R (Sum.elim x (Sum.elim y z.val))} =>
    (⟨Sum.elim a.1 a.2.val.val,(eq _ _).mpr ⟨a.2.val.property,a.2.property⟩⟩ : Fibre (Relabel reorg E++R) x)
  refine ⟨{ toFun:=f, invFun:=g, left_inv:=?_,right_inv:=?_ }⟩
  · intro a
    apply Subtype.ext
    funext v
    cases v <;> rfl
  · rintro ⟨y,⟨⟨z,hz⟩,hr⟩⟩
    rfl

theorem cardRestrict {A : Type} [Finite A] (P : A→Prop) (s : Prop) [Decidable s] (h : ∀ a,P a↔s) :
    Nat.card {a // P a}=if s then Nat.card A else 0 := by
  classical
  by_cases hs : s
  · rw [ite_eq_left hs]
    let e : A ≃ {a//P a} :=
      { toFun:=fun a=>⟨a,(h a).mpr hs⟩,invFun:=Subtype.val,
        left_inv:=fun _=>rfl,right_inv:=fun a=>by apply Subtype.ext; rfl }
    exact Nat.card_congr e.symm
  · rw [ite_eq_right hs]
    have : IsEmpty {a // P a} := ⟨fun a => hs ((h a.val).mp a.property)⟩
    rw [Nat.card_congr (Equiv.equivOfIsEmpty _ (Fin 0)),Nat.card_fin]

abbrev EndType := (Fin 3⊕Fin 3)⊕(Fin 3⊕Fin 3)

def EndPack {A I : Type} (u v w z : A⊕I) :
    List ((A⊕(I⊕EndType))×(A⊕(I⊕EndType))) :=
  CopyEd (old u) (new (Sum.inl (Sum.inl 0))) (new (Sum.inl (Sum.inl 1))) (new (Sum.inl (Sum.inl 2))) ++
  CopyEd (old v) (new (Sum.inl (Sum.inr 0))) (new (Sum.inl (Sum.inr 1))) (new (Sum.inl (Sum.inr 2))) ++
  CopyEd (old w) (new (Sum.inr (Sum.inl 0))) (new (Sum.inr (Sum.inl 1))) (new (Sum.inr (Sum.inl 2))) ++
  CopyEd (old z) (new (Sum.inr (Sum.inr 0))) (new (Sum.inr (Sum.inr 1))) (new (Sum.inr (Sum.inr 2)))

def PairPack {A I : Type} (u v : A⊕I) :
    List ((A⊕(I⊕(Fin 3⊕Fin 3)))×(A⊕(I⊕(Fin 3⊕Fin 3)))) :=
  CopyEd (old u) (new (Sum.inl 0)) (new (Sum.inl 1)) (new (Sum.inl 2)) ++
  CopyEd (old v) (new (Sum.inr 0)) (new (Sum.inr 1)) (new (Sum.inr 2))

theorem endPackLoop {A I : Type} (u v w z : A⊕I) : LoopFree (EndPack u v w z) := by
  unfold EndPack
  refine loopAppend (loopAppend (loopAppend ?_ ?_) ?_) ?_
  all_goals
    intro a h
    simp only [CopyEd,List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl
    · simp [new]
    · exact (oldNew _ _).symm
    · exact (oldNew _ _).symm
    · simp [new]
    · simp [new]

theorem pairPackCount {A I : Type} (u v : A⊕I) (x : A→C3) (y : I→C3) :
    Nat.card {z : (Fin 3⊕Fin 3)→C3 // Proper (PairPack u v) (boardFn x y z)}=4 := by
  classical
  let a := Sum.elim x y u
  let b := Sum.elim x y v
  let P (a : C3) (z : Fin 3→C3) := z 0=a ∧ (z 1,z 2)∈CopyWays a
  have f (z : (Fin 3⊕Fin 3)→C3) :
      Proper (PairPack u v) (boardFn x y z) ↔ P a (z ∘ Sum.inl) ∧ P b (z ∘ Sum.inr) := by
    rw [PairPack,properAppend,copyProper,copyProper,oldEval,oldEval]
    exact and_congr (and_congr_left (fun _=>eq_comm)) (and_congr_left (fun _=>eq_comm))
  let e : {z : (Fin 3⊕Fin 3)→C3 // Proper (PairPack u v) (boardFn x y z)} ≃
      {z // P a z} × {z // P b z} :=
    { toFun := fun z => ⟨⟨z.val ∘ Sum.inl,((f z.val).mp z.property).1⟩,
                         ⟨z.val ∘ Sum.inr,((f z.val).mp z.property).2⟩⟩
      invFun := fun z => ⟨Sum.elim z.1.val z.2.val,(f _).mpr ⟨z.1.property,z.2.property⟩⟩
      left_inv := fun z=>by apply Subtype.ext; funext j; cases j <;> rfl
      right_inv := fun z=>rfl }
  rw [Nat.card_congr e,Nat.card_prod]
  change Nat.card {z : Fin 3→C3 // z 0=a ∧ (z 1,z 2)∈CopyWays a} *
      Nat.card {z : Fin 3→C3 // z 0=b ∧ (z 1,z 2)∈CopyWays b}=4
  rw [copyLocal,copyLocal]

theorem endPackCount {A I : Type} (u v w z : A⊕I) (x : A→C3) (y : I→C3) :
    Nat.card {f : EndType→C3 // Proper (EndPack u v w z) (boardFn x y f)}=16 := by
  classical
  let P (f : (Fin 3⊕Fin 3)→C3) := Proper (PairPack u v) (boardFn x y f)
  let Q (f : (Fin 3⊕Fin 3)→C3) := Proper (PairPack w z) (boardFn x y f)
  have h (f : EndType→C3) : Proper (EndPack u v w z) (boardFn x y f) ↔
      P (f ∘ Sum.inl) ∧ Q (f ∘ Sum.inr) := by
    simp only [EndPack,PairPack,P,Q,properAppend,copyProper,oldEval]
    simp only [boardFn,new,Function.comp_apply,Sum.elim_inr]
    tauto
  let e : {f : EndType→C3 // Proper (EndPack u v w z) (boardFn x y f)} ≃
      {f // P f} × {f // Q f} :=
    { toFun := fun f => ⟨⟨f.val ∘ Sum.inl,((h f.val).mp f.property).1⟩,
                         ⟨f.val ∘ Sum.inr,((h f.val).mp f.property).2⟩⟩
      invFun := fun f => ⟨Sum.elim f.1.val f.2.val,(h _).mpr ⟨f.1.property,f.2.property⟩⟩
      left_inv := fun f=>by apply Subtype.ext; funext j; cases j <;> rfl
      right_inv := fun f=>rfl }
  rw [Nat.card_congr e,Nat.card_prod,pairPackCount u v x y,pairPackCount w z x y]

noncomputable def addEnds {A : Type} {p : C3→A} (N : Net A p) (u v w z : A⊕N.I) : Net A p :=
  addPart N EndType (EndPack u v w z) (endPackLoop u v w z) 16 (by decide)
    (fun x _ y=>endPackCount u v w z x y.val)

def endIdx (i : Fin 4) : EndType :=
  if i=0 then Sum.inl (Sum.inl 0) else if i=1 then Sum.inl (Sum.inr 0)
  else if i=2 then Sum.inr (Sum.inl 0) else Sum.inr (Sum.inr 0)

theorem endIdxInj : Function.Injective endIdx := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [endIdx] at h ⊢

theorem endValues {A : Type} {p : C3→A} (N : Net A p) (u v w z : A⊕N.I)
    (x : A→C3) (y : N.I→C3) (f : EndType→C3) (hf : Proper (EndPack u v w z) (boardFn x y f)) :
    f (endIdx 0)=Sum.elim x y u ∧ f (endIdx 1)=Sum.elim x y v ∧
      f (endIdx 2)=Sum.elim x y w ∧ f (endIdx 3)=Sum.elim x y z := by
  simp only [EndPack,properAppend,copyProper,oldEval] at hf
  exact ⟨hf.1.1.1.1.symm,hf.1.1.2.1.symm,hf.1.2.1.symm,hf.2.1.symm⟩

theorem endKnown {A : Type} {p : C3→A} (N : Net A p) (u v w z : A⊕N.I)
    (s : Fin 4) (f : (A→C3)→C3)
    (h : Known N (if s=0 then u else if s=1 then v else if s=2 then w else z) f) :
    Known (addEnds N u v w z) (new (endIdx s)) f := by
  apply extendSpec
  intro x hx y f' e
  have g := endValues N u v w z x y.val f' e
  fin_cases s
  · exact g.1.trans (h x hx y)
  · exact g.2.1.trans (h x hx y)
  · exact g.2.2.1.trans (h x hx y)
  · exact g.2.2.2.trans (h x hx y)

theorem avoidsEnd {A I : Type} (u v w z : A⊕I) (i j : Fin 4) :
    ((new (endIdx i),new (endIdx j)): (A⊕(I⊕EndType))×_)∉EndPack u v w z := by
  intro e
  simp only [EndPack,List.mem_append] at e
  rcases e with ((e|e)|e)|e <;> have h := touches e <;> fin_cases i <;> simp [new,endIdx] at h

structure Blueprint (t K L : Nat) (F G : Word t→Nat) where
  N : Net (Inputs t K L) inputPal
  permit : Inputs t K L⊕N.I
  side : Inputs t K L⊕N.I
  test : Known N permit (fun z=>bcolor ((Table F G).eval z))
  which : Known N side (fun z=>bcolor (whichRight.eval z))
  separate : permit ≠ Sum.inl (inputPal 0)

noncomputable def blueprint {t K L : Nat} (F G : Word t→Nat) : Blueprint t K L F G := by
  let D := buildExpr (netEmpty (inputPal (t:=t) (K:=K) (L:=L))) (Table F G)
  let E := buildExpr D.M whichRight
  let u := E.embed D.site
  exact ⟨addCopy E.M u,new (0:Fin 3),old E.site,copyKnown E.M u (E.keep _ _ D.known),
    copyKeep E.M u E.site E.known,by intro h; cases h⟩

theorem selectorsCard {t K L : Nat} (F G : Word t→Nat) (x : Core t→C3)
    (right : Bool) (boundF : ∀ w,F w≤K) (boundG : ∀ w,G w≤L) :
    Nat.card {y : Selector K L→C3 //
      (Table F G).eval (attachWord x y)=true ∧ (whichRight.eval (attachWord x y)=true ↔ right=true)} =
        if right then G (x ∘ Sum.inl) else F (x ∘ Sum.inl) := by
  classical
  let w := x ∘ Sum.inl
  let n := if right then G w else F w
  have ncap : n≤(if right then L else K) := by cases right <;> simp [n,boundF,boundG]
  let embed (i : Fin n) : Selector K L := if hr : right then Sum.inr ⟨i.val,by simp [hr] at ncap; omega⟩
    else Sum.inl ⟨i.val,by simp [hr] at ncap; omega⟩
  have inj : Function.Injective embed := by
    intro a b h
    apply Fin.ext
    cases right <;> simpa [embed,Fin.ext_iff] using h
  have em (i : Fin n) :
      (embed i).elim Fin.val Fin.val < weight F G (embed i) w ∧
      (embed i).elim (fun _=>false) (fun _=>true)=right := by
    cases right <;> simpa [embed,weight,n] using i.isLt
  have yep (u : Selector K L) (hu : u.elim Fin.val Fin.val < weight F G u w)
      (hs : u.elim (fun _=>false) (fun _=>true)=right) : ∃ i : Fin n,embed i=u := by
    cases u with
    | inl i =>
      have e : right=false := hs.symm
      exact ⟨⟨i.val,by simpa [n,e,weight] using hu⟩,by simp [embed,e]⟩
    | inr i =>
      have e : right=true := hs.symm
      exact ⟨⟨i.val,by simpa [n,e,weight] using hu⟩,by simp [embed,e]⟩
  let Cond (y : Selector K L→C3) :=
    (Table F G).eval (attachWord x y)=true ∧ (whichRight.eval (attachWord x y)=true ↔ right=true)
  have hmark (u : Selector K L) : whichRight.eval (attachWord x (markFin u)) =
      u.elim (fun _=>false) (fun _=>true) := rightEval (fun _=>rfl)
  have Fwd (i : Fin n) : Cond (markFin (embed i)) := by
    have h := em i
    exact ⟨(tableSpec _ _ _).mpr ⟨embed i,h.1,fun _=>rfl⟩,by rw [hmark,h.2]⟩
  let J : Fin n→{y // Cond y} := fun i=>⟨markFin (embed i),Fwd i⟩
  have hi : Function.Injective J := by
    intro i j h
    apply inj
    have eq := congrFun (congrArg Subtype.val h) (embed i)
    by_contra hn
    have he : embed j≠embed i := fun e => hn e.symm
    have h' : (1:C3)=0 := by simpa [J,markFin,he] using eq
    exact (by decide : (1:C3)≠0) h'
  have hs : Function.Surjective J := by
    rintro ⟨y,hy⟩
    obtain ⟨u,hu,uy⟩ := (tableSpec _ _ _).mp hy.1
    have hy' : y=markFin u := funext uy
    subst y
    have e : u.elim (fun _=>false) (fun _=>true)=right := by
      have h := hy.2
      rw [hmark] at h
      cases u <;> cases right <;> simp_all
    obtain ⟨i,hi⟩ := yep u hu e
    exact ⟨i,Subtype.ext (congrArg markFin hi)⟩
  rw [← Nat.card_congr (Equiv.ofBijective J ⟨hi,hs⟩),Nat.card_eq_fintype_card,Fintype.card_fin]

def SwitchEnd {t K L : Nat} {I : Type} (i : Fin 4) : CoreBoard t K L (I⊕EndType) :=
  reorg (new (endIdx i))

def Common {t K L : Nat} {I : Type} (root : Inputs t K L⊕I)
    (base : List ((Inputs t K L⊕(I⊕EndType))×(Inputs t K L⊕(I⊕EndType)))) :
    List ((CoreBoard t K L (I⊕EndType))×(CoreBoard t K L (I⊕EndType))) :=
  Relabel reorg base ++
  [(reorg (old root),Sum.inl (label 0)),
   (Sum.inl (label 0),Sum.inl (label 1)),(Sum.inl (label 0),Sum.inl (label 2)),
   (Sum.inl (label 1),Sum.inl (label 2))]

def Pal3 {A : Type} (p : C3→A) (x : A→C3) : Prop :=
  x (p 0)≠x (p 1) ∧ x (p 0)≠x (p 2) ∧ x (p 1)≠x (p 2)

theorem palIff {A : Type} (p : C3→A) (x : A→C3) :
    Pal3 p x ↔ Function.Injective (x ∘ p) := by
  constructor
  · intro h a b e
    rcases cases3 a with e'|e'|e' <;> rcases cases3 b with ep|ep|ep <;> subst a <;> subst b
    all_goals first | rfl | exact (h.1 e).elim | exact (h.2.1 e).elim | exact (h.2.2 e).elim |
      exact (h.1 e.symm).elim | exact (h.2.1 e.symm).elim | exact (h.2.2 e.symm).elim
  · intro h
    exact ⟨fun e => (by decide : (0:C3)≠1) (h e),
      fun e => (by decide : (0:C3)≠2) (h e),fun e => (by decide : (1:C3)≠2) (h e)⟩

def terminal {t K L : Nat} {I : Type} (root : Inputs t K L⊕I) (right : Bool) :
    List ((CoreBoard t K L (I⊕EndType))×(CoreBoard t K L (I⊕EndType))) :=
  [(reorg (old root),Sum.inl (label 0)),(Sum.inl (label 0),Sum.inl (label 1)),
   (Sum.inl (label 0),Sum.inl (label 2)),(Sum.inl (label 1),Sum.inl (label 2))] ++
  if right then [(SwitchEnd 2,SwitchEnd 3)] else [(SwitchEnd 0,SwitchEnd 1)]

def finishNet {t K L : Nat} {I : Type} (root : Inputs t K L⊕I)
    (base : List ((Inputs t K L⊕(I⊕EndType))×(Inputs t K L⊕(I⊕EndType)))) (right : Bool) :=
  Relabel reorg base ++ terminal root right

theorem singleProper {A : Type} (u v : A) (f : A→C3) :
    Proper [(u,v)] f ↔ f u≠f v := by
  constructor
  · exact fun h => h _ (List.mem_singleton_self _)
  · intro h e he
    obtain rfl := List.mem_singleton.mp he
    exact h

noncomputable def matrixNet {t K L : Nat} {F G : Word t→Nat} (B : Blueprint t K L F G) :
    Net (Inputs t K L) inputPal :=
  addEnds B.N B.side (Sum.inl (inputPal 1)) B.side (Sum.inl (inputPal 0))

noncomputable def matrixEdges {t K L : Nat} {F G : Word t→Nat} (B : Blueprint t K L F G) :
    List ((Inputs t K L⊕(B.N.I⊕EndType))×(Inputs t K L⊕(B.N.I⊕EndType))) :=
  (matrixNet B).edges

theorem endpointKnow {t K L : Nat} {F G : Word t→Nat} (B : Blueprint t K L F G)
    (i : Fin 4) :
    Known (matrixNet B) (new (endIdx i))
      (fun z=>if i=1 then 1 else if i=3 then 0 else bcolor (whichRight.eval z)) := by
  apply endKnown
  fin_cases i
  · exact B.which
  · exact knownPal _ 1
  · exact B.which
  · exact knownPal _ 0

theorem permitKnow {t K L : Nat} {F G : Word t→Nat} (B : Blueprint t K L F G) :
    Known (matrixNet B) (old B.permit) (fun z=>bcolor ((Table F G).eval z)) :=
  addPreserve B.N EndType (EndPack B.side (Sum.inl (inputPal 1)) B.side (Sum.inl (inputPal 0)))
    (endPackLoop _ _ _ _) 16 (by decide) (fun x _ y=>endPackCount _ _ _ _ x y.val) _ B.test

theorem terminalSpec {t K L : Nat} {F G : Word t→Nat} (B : Blueprint t K L F G)
    (x : Core t→C3) (y : Selector K L→C3) (right : Bool) (hp : Palette label x)
    (z : Fibre (matrixEdges B) (attachWord x y)) :
    Proper (terminal B.permit right) (Sum.elim x (Sum.elim y z.val)) ↔
      (Table F G).eval (attachWord x y)=true ∧ (whichRight.eval (attachWord x y)=true ↔ right=true) := by
  let c : CoreBoard t K L (B.N.I⊕EndType)→C3 := Sum.elim x (Sum.elim y z.val)
  have on (v : Inputs t K L⊕(B.N.I⊕EndType)) : c (reorg v)=Sum.elim (attachWord x y) z.val v := by
    rcases v with (v|v)|v <;> rfl
  have p' : Palette inputPal (attachWord x y) := hp
  have hv := permitKnow B (attachWord x y) p' z
  have hk (i : Fin 4) := endpointKnow B i (attachWord x y) p' z
  have eqBool (p : Bool) : bcolor p≠0 ↔ p=true := by cases p <;> decide
  have eqFalse (p : Bool) : bcolor p≠1 ↔ ¬p=true := by cases p <;> decide
  change Proper (terminal B.permit right) c ↔ _
  have eqAppend :=
    properAppend [(reorg (old B.permit),Sum.inl (label 0)),
      (Sum.inl (label 0),Sum.inl (label 1)),(Sum.inl (label 0),Sum.inl (label 2)),
      (Sum.inl (label 1),Sum.inl (label 2))]
      (if right then [(SwitchEnd 2,SwitchEnd 3)] else [(SwitchEnd 0,SwitchEnd 1)]) c
  refine eqAppend.trans ?_
  have h₀ : Proper [(reorg (old B.permit),Sum.inl (label 0)),
      (Sum.inl (label 0),Sum.inl (label 1)),(Sum.inl (label 0),Sum.inl (label 2)),
      (Sum.inl (label 1),Sum.inl (label 2))] c ↔ (Table F G).eval (attachWord x y)=true := by
    have a (i : C3) : c (Sum.inl (label i))=i := hp i
    have b : c (reorg (old B.permit))=bcolor ((Table F G).eval (attachWord x y)) := (on _).trans hv
    have firstEdge :
        c (reorg (old B.permit)) ≠ c (Sum.inl (label 0)) ↔ (Table F G).eval (attachWord x y)=true := by
      rw [b,a 0,eqBool]
    constructor
    · intro h
      exact firstEdge.mp (h (reorg (old B.permit),Sum.inl (label 0)) List.mem_cons_self)
    · intro h e he
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
      rcases he with rfl|rfl|rfl|rfl
      · exact firstEdge.mpr h
      · exact fun he => (by decide : (0:C3)≠1) ((a 0).symm.trans (he.trans (a 1)))
      · exact fun he => (by decide : (0:C3)≠2) ((a 0).symm.trans (he.trans (a 2)))
      · exact fun he => (by decide : (1:C3)≠2) ((a 1).symm.trans (he.trans (a 2)))
  rw [h₀]
  apply and_congr_right
  intro _
  cases right
  · change Proper [(SwitchEnd 0,SwitchEnd 1)] c ↔ _
    rw [singleProper,SwitchEnd,SwitchEnd,on,on]
    change Sum.elim (attachWord x y) z.val (new (endIdx 0)) ≠
      Sum.elim (attachWord x y) z.val (new (endIdx 1)) ↔ _
    have h₀ : Sum.elim (attachWord x y) z.val (new (endIdx 0)) =
        bcolor (whichRight.eval (attachWord x y)) := hk 0
    have h₁ : Sum.elim (attachWord x y) z.val (new (endIdx 1)) = 1 := hk 1
    rw [h₀,h₁]
    change bcolor (whichRight.eval (attachWord x y))≠1 ↔ _
    rw [eqFalse]
    simp
  · change Proper [(SwitchEnd 2,SwitchEnd 3)] c ↔ _
    rw [singleProper,SwitchEnd,SwitchEnd,on,on]
    change Sum.elim (attachWord x y) z.val (new (endIdx 2)) ≠
      Sum.elim (attachWord x y) z.val (new (endIdx 3)) ↔ _
    have h₂ : Sum.elim (attachWord x y) z.val (new (endIdx 2)) =
        bcolor (whichRight.eval (attachWord x y)) := hk 2
    have h₃ : Sum.elim (attachWord x y) z.val (new (endIdx 3)) = 0 := hk 3
    rw [h₂,h₃]
    change bcolor (whichRight.eval (attachWord x y))≠0 ↔ _
    rw [eqBool]
    simp

theorem matrixCount {t K L : Nat} {F G : Word t→Nat} (B : Blueprint t K L F G)
    (x : Core t→C3) (hp : Palette label x) (right : Bool)
    (bF : ∀ w,F w≤K) (bG : ∀ w,G w≤L) :
    Nat.card (Fibre (finishNet B.permit (matrixEdges B) right) x) =
      (matrixNet B).count*(if right then G (x ∘ Sum.inl) else F (x ∘ Sum.inl)) := by
  classical
  let M := matrixNet B
  letI : Fintype B.N.I := B.N.finite
  let P (y : Selector K L→C3) :=
    (Table F G).eval (attachWord x y)=true ∧ (whichRight.eval (attachWord x y)=true ↔ right=true)
  obtain ⟨e⟩ := countAttach (matrixEdges B) (terminal B.permit right) x
  unfold finishNet
  rw [Nat.card_congr e,Nat.card_sigma]
  have q (y : Selector K L→C3) :
      Nat.card {z : Fibre (matrixEdges B) (attachWord x y) //
        Proper (terminal B.permit right) (Sum.elim x (Sum.elim y z.val))} = if P y then M.count else 0 := by
    rw [cardRestrict _ (P y) (terminalSpec B x y right hp)]
    have eq : Nat.card (Fibre (matrixEdges B) (attachWord x y))=M.count := M.spec (attachWord x y) hp
    rw [eq]
  calc
    _ = ∑ y : Selector K L→C3, if P y then M.count else 0 := by
      apply Finset.sum_congr rfl
      intro y hy
      exact q y
    _ = M.count * Nat.card {y // P y} := by
      rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,mul_comm]
      rw [fiberCard P (Finset.univ.filter P) (fun y=>by simp)]
    _ = _ := by rw [selectorsCard F G x right bF bG]

def graphOf {A : Type} (L : List (A×A)) (h : LoopFree L) : SimpleGraph A where
  Adj x y := (x,y)∈L ∨ (y,x)∈L
  symm := ⟨fun _ _ h=>h.symm⟩
  loopless := ⟨fun x p=>p.elim (fun h' => h (x,x) h' rfl) (fun h' => h (x,x) h' rfl)⟩

theorem graphColor {A : Type} (L : List (A×A)) (h : LoopFree L) (c : A→C3) :
    (∀ a b, (graphOf L h).Adj a b→c a≠c b) ↔ Proper L c := by
  constructor
  · intro h e he
    exact h _ _ (Or.inl he)
  · intro hh a b h
    exact h.elim (hh (a,b)) (fun h => (hh (b,a) h).symm)

def Pull {A B : Type} (e : A→B) (G : SimpleGraph B) : SimpleGraph A where
  Adj x y := G.Adj (e x) (e y)
  symm := ⟨fun _ _ h => G.symm.symm _ _ h⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h⟩

noncomputable def Cnt {t h : Nat} (G : SimpleGraph (Fin t⊕Fin h)) (x : Word t) :=
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  (Finset.univ.filter (fun y : Fin h→C3 => ∀ a b, G.Adj a b→(Sum.elim x y) a≠(Sum.elim x y) b)).card

theorem cntAsCard {t h : Nat} (G : SimpleGraph (Fin t⊕Fin h)) (x : Word t) :
    Cnt G x=Nat.card {y : Fin h→C3 // ∀ a b,G.Adj a b→(Sum.elim x y) a≠(Sum.elim x y) b} := by
  classical
  unfold Cnt
  rw [← fiberCard]
  intro y
  simp

def closedBoard {t K L : Nat} {I : Type} : CoreBoard t K L I ≃ Fin t⊕(Fin 3⊕(Selector K L⊕I)) :=
  Equiv.sumAssoc _ _ _

def actualBoard {t K L h : Nat} {I : Type} (e : Fin h ≃ Fin 3⊕(Selector K L⊕I)) :
    Fin t⊕Fin h ≃ CoreBoard t K L I :=
  (Equiv.sumCongr (Equiv.refl _) e).trans closedBoard.symm

theorem relabelCount {t K L h : Nat} {I : Type} (e : Fin h ≃ Fin 3⊕(Selector K L⊕I))
    (L' : List ((CoreBoard t K L I)×(CoreBoard t K L I))) (nl : LoopFree L') (x : Word t) :
    Cnt (Pull (actualBoard e) (graphOf L' nl)) x =
      Nat.card (Fibre (Relabel closedBoard L') x) := by
  classical
  rw [cntAsCard]
  apply Nat.card_congr
  let f : (Fin h→C3) ≃ ((Fin 3⊕(Selector K L⊕I))→C3) := Equiv.arrowCongr e (Equiv.refl _)
  refine Equiv.subtypeEquiv f (fun w=>?_ )
  rw [relabelProper]
  rw [← graphColor L' nl]
  have val (a : Fin t⊕Fin h) : (Sum.elim x (f w) ∘ closedBoard) (actualBoard e a)=Sum.elim x w a := by
    cases a with
    | inl a => rfl
    | inr b => simp [f,actualBoard]
  constructor
  · intro h a b ab
    obtain ⟨i,rfl⟩ := (actualBoard e).surjective a
    obtain ⟨j,rfl⟩ := (actualBoard e).surjective b
    rw [val,val]
    exact h _ _ ab
  · intro h a b ab
    rw [← val a,← val b]
    exact h _ _ ab

theorem palNormalize {t : Nat} (z : Core t→C3) :
    Palette label z ↔ ∀ (i : C3), z (Sum.inr (show Fin 3 from i))=i := by
  constructor <;> intro h i
  · rw [← decodeLabel]
    exact h i
  · rw [decodeLabel]
    exact h i

theorem relabelCompose {A B C : Type} (e : A→B) (f : B→C) (L : List (A×A)) :
    Relabel f (Relabel e L)=Relabel (f ∘ e) L := by
  unfold Relabel
  rw [List.map_map]
  rfl

theorem countPalette {t K L : Nat} {I : Type} (E : List ((CoreBoard t K L I)×(CoreBoard t K L I)))
    (x : Word t) :
    Nonempty (Fibre (Relabel closedBoard E) x ≃
      Σ y : Fin 3→C3, Fibre E (Sum.elim x y)) := by
  classical
  let forward := fun z : Fibre (Relabel closedBoard E) x =>
    let p : Fin 3→C3 := z.val ∘ Sum.inl
    let f : Selector K L⊕I→C3 := z.val ∘ Sum.inr
    let h : Proper E (Sum.elim (Sum.elim x p) f) := by
      have hh := (relabelProper _ _ _).mp z.property
      have e : ((Sum.elim x z.val) ∘ (closedBoard : CoreBoard t K L I→_)) =
          Sum.elim (Sum.elim x p) f := by funext a; rcases a with (a|a)|a <;> rfl
      rwa [e] at hh
    (⟨p,⟨f,h⟩⟩ : Σ y : Fin 3→C3, Fibre E (Sum.elim x y))
  let backward := fun z : Σ y : Fin 3→C3, Fibre E (Sum.elim x y) =>
    (⟨Sum.elim z.1 z.2.val,(relabelProper _ _ _).mpr (by
      have e : (Sum.elim x (Sum.elim z.1 z.2.val) ∘ (closedBoard : CoreBoard t K L I→_)) =
          Sum.elim (Sum.elim x z.1) z.2.val := by funext a; rcases a with (a|a)|a <;> rfl
      rw [e]; exact z.2.property)⟩ : Fibre (Relabel closedBoard E) x)
  refine ⟨{ toFun:=forward,invFun:=backward,left_inv:=?_,right_inv:=?_ }⟩
  · intro z; apply Subtype.ext; funext j; cases j <;> rfl
  · rintro ⟨p,⟨f,h⟩⟩; rfl

theorem colorChange {A I : Type} (E : List ((A⊕I)×(A⊕I))) (a : A→C3)
    (σ : Equiv.Perm C3) : Nat.card (Fibre E a) = Nat.card (Fibre E (σ ∘ a)) := by
  have proper (c : A⊕I→C3) : Proper E (σ ∘ c) ↔ Proper E c := by
    constructor
    · intro h e he h'
      exact h e he (congrArg σ h')
    · intro h e he h'
      exact h e he (σ.injective h')
  let f := Equiv.arrowCongr (Equiv.refl I) σ
  apply Nat.card_congr
  refine Equiv.subtypeEquiv f (fun y=>?_ )
  have e : Sum.elim (σ ∘ a) (f y)=σ ∘ Sum.elim a y := by funext v; cases v <;> rfl
  rw [e,proper]

def symTable {t : Nat} (F : Word t→Nat) (w : Word t) := ∑ σ : Equiv.Perm C3, F (σ ∘ w)

theorem noPal {t K L : Nat} {F G : Word t→Nat} (B : Blueprint t K L F G)
    (x : Core t→C3) (h : ¬Pal3 label x) (right : Bool) :
    Nat.card (Fibre (finishNet B.permit (matrixEdges B) right) x)=0 := by
  have f : IsEmpty (Fibre (finishNet B.permit (matrixEdges B) right) x) := by
    refine ⟨fun y=>h ?_⟩
    have last := (properAppend _ _ _).mp y.property |>.2
    have mem : ∀ a b : C3, ((a=0 ∧ b=1) ∨ (a=0∧b=2) ∨ (a=1∧b=2)) →
        (Sum.inl (label a),Sum.inl (label b))∈terminal B.permit right := by
      intro a b h
      apply List.mem_append.mpr
      left
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
    exact ⟨last _ (mem 0 1 (by decide)),last _ (mem 0 2 (by decide)),last _ (mem 1 2 (by decide))⟩
  rw [Nat.card_congr (Equiv.equivOfIsEmpty _ (Fin 0)),Nat.card_fin]

theorem wholeCount {t K L : Nat} {F G : Word t→Nat} (B : Blueprint t K L F G)
    (x : Word t) (right : Bool) (hb : ∀ w,F w≤K) (hg : ∀ w,G w≤L) :
    let E := finishNet B.permit (matrixEdges B) right
    Nat.card (Fibre (Relabel closedBoard E) x) =
      (matrixNet B).count*(if right then symTable G x else symTable F x) := by
  classical
  intro E
  let M := matrixNet B
  letI : Fintype B.N.I := B.N.finite
  let P (y : Fin 3→C3) := Pal3 (label (t:=t)) (Sum.elim x y)
  obtain ⟨e⟩ := countPalette E x
  rw [Nat.card_congr e,Nat.card_sigma]
  have value (f : Fin 3→C3) (hf : P f) :
      ∃ σ : Equiv.Perm C3, (∀ a : C3, σ (f (show Fin 3 from a))=a) ∧
        Nat.card (Fibre E (Sum.elim x f)) =
          M.count*(if right then G (σ ∘ x) else F (σ ∘ x)) := by
    let k : C3→C3 := fun a=> f (show Fin 3 from a)
    have hk : Function.Injective k := by
      have h := (palIff _ _).mp hf
      intro a b e
      apply h
      change (Sum.elim x f) (label a)=(Sum.elim x f) (label b)
      rw [decodeLabel,decodeLabel]
      exact e
    let σ := (Equiv.ofBijective k ⟨hk,Finite.surjective_of_injective hk⟩).symm
    have he (a : C3) : σ (f (show Fin 3 from a))=a :=
      (Equiv.ofBijective k ⟨hk,Finite.surjective_of_injective hk⟩).symm_apply_apply _
    refine ⟨σ,he,?_⟩
    have hp : Palette label (σ ∘ Sum.elim x f) := by
      apply (palNormalize _).mpr
      exact he
    have h := matrixCount B (σ ∘ Sum.elim x f) hp right hb hg
    exact (colorChange E _ σ).trans h
  let f (σ : Equiv.Perm C3) : Fin 3→C3 := fun a=>σ.symm (decode a)
  have pf (σ : Equiv.Perm C3) : P (f σ) := by
    apply (palIff _ _).mpr
    intro a b h
    change (Sum.elim x (f σ) (label a))=(Sum.elim x (f σ) (label b)) at h
    rw [decodeLabel,decodeLabel] at h
    exact σ.symm.injective h
  have count (σ : Equiv.Perm C3) :
      Nat.card (Fibre E (Sum.elim x (f σ))) = M.count*(if right then G (σ ∘ x) else F (σ ∘ x)) := by
    obtain ⟨τ,hτ,hh⟩ := value (f σ) (pf σ)
    have eq : τ=σ := by
      ext a
      have h := hτ (σ a)
      change τ (σ.symm (σ a))=σ a at h
      simpa only [σ.symm_apply_apply] using h
    rwa [eq] at hh
  have bad (y : Fin 3→C3) (h : ¬P y) : Nat.card (Fibre E (Sum.elim x y))=0 := noPal B _ h right
  have s : (∑ y : Fin 3→C3,Nat.card (Fibre E (Sum.elim x y))) =
      ∑ y ∈ (Finset.univ : Finset (Fin 3→C3)).filter P, Nat.card (Fibre E (Sum.elim x y)) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro y hy
    by_cases h : P y
    · rw [ite_eq_left h]
    · rw [ite_eq_right h,bad y h]
  rw [s]
  have eq :
      (∑ y ∈ (Finset.univ : Finset (Fin 3→C3)).filter P, Nat.card (Fibre E (Sum.elim x y))) =
        ∑ σ : Equiv.Perm C3, M.count*(if right then G (σ ∘ x) else F (σ ∘ x)) := by
    symm
    apply Finset.sum_bij (fun σ _=>f σ)
    · exact fun σ _=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,pf σ⟩
    · intro σ _ τ _ e
      have eq : σ.symm=τ.symm := by ext a; exact congrFun e (show Fin 3 from a)
      exact congrArg Equiv.symm eq
    · intro y hy
      obtain ⟨σ,hσ,hh⟩ := value y (Finset.mem_filter.mp hy).2
      refine ⟨σ,Finset.mem_univ _,funext fun a=>?_⟩
      exact σ.injective ((σ.apply_symm_apply (decode a)).trans (hσ (decode a)).symm)
    · exact fun σ _=>(count σ).symm
  rw [eq,← Finset.mul_sum]
  cases right <;> rfl

theorem oldSwitch {t K L : Nat} {I : Type} (a : Inputs t K L⊕I) (i : Fin 4) :
    reorg (old a) ≠ (SwitchEnd i : CoreBoard t K L (I⊕EndType)) :=
  fun h => oldNew _ _ (reorg.injective h)

theorem switchDistinct {t K L : Nat} {I : Type} :
    Function.Injective (SwitchEnd (t:=t) (K:=K) (L:=L) (I:=I)) := by
  intro i j h
  have h := reorg.injective h
  exact endIdxInj (Sum.inr.inj (Sum.inr.inj h))

theorem relabelPort {t K L : Nat} {I : Type} {E : List ((Inputs t K L⊕I)×(Inputs t K L⊕I))}
    (u v w z : Inputs t K L⊕I) (i j : Fin 4) :
    (SwitchEnd i,SwitchEnd j)∉Relabel reorg (Relabel old E++EndPack u v w z) := by
  intro h
  obtain ⟨a,ha,eq⟩ := List.mem_map.mp h
  have f₁ : a.1=new (endIdx i) := reorg.injective (congrArg Prod.fst eq)
  have f₂ : a.2=new (endIdx j) := reorg.injective (congrArg Prod.snd eq)
  have e : a=(new (endIdx i),new (endIdx j)) := Prod.ext f₁ f₂
  rw [e] at ha
  rcases List.mem_append.mp ha with h|h
  · obtain ⟨b,hb,be⟩ := List.mem_map.mp h
    exact oldNew _ _ (congrArg Prod.fst be)
  · exact avoidsEnd u v w z i j h

theorem commonNoPort {t K L : Nat} {F G : Word t→Nat} (B : Blueprint t K L F G)
    (i j : Fin 4) : (SwitchEnd i,SwitchEnd j)∉Common B.permit (matrixEdges B) := by
  intro h
  unfold Common at h
  rcases List.mem_append.mp h with h|h
  · exact relabelPort _ _ _ _ i j h
  · simp only [List.mem_cons,List.mem_nil_iff,or_false,Prod.mk.injEq] at h
    rcases h with h|h|h|h
    · exact oldSwitch B.permit i h.1.symm
    · exact oldSwitch (Sum.inl (inputPal 0)) i h.1.symm
    · exact oldSwitch (Sum.inl (inputPal 0)) i h.1.symm
    · exact oldSwitch (Sum.inl (inputPal 1)) i h.1.symm

theorem finishAppend {t K L : Nat} {I : Type} (p : Inputs t K L⊕I)
    (E : List ((Inputs t K L⊕(I⊕EndType))×(Inputs t K L⊕(I⊕EndType)))) (right : Bool) :
    finishNet p E right = Common p E ++
      if right then [(SwitchEnd 2,SwitchEnd 3)] else [(SwitchEnd 0,SwitchEnd 1)] := by
  unfold finishNet terminal Common
  rw [List.append_assoc]

theorem finishLoop {t K L : Nat} {F G : Word t→Nat} (B : Blueprint t K L F G) (right : Bool) :
    LoopFree (finishNet B.permit (matrixEdges B) right) := by
  rw [finishAppend]
  refine loopAppend (loopAppend (labelLoop reorg.injective (matrixNet B).loop) ?_) ?_
  · intro a ha
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl
    · intro e
      have h := reorg.injective (show reorg (old B.permit)=reorg (old (Sum.inl (inputPal 0))) from e)
      exact B.separate (oldInj h)
    · exact fun e => (by decide : (0:C3)≠1) (labelInj (Sum.inl.inj e))
    · exact fun e => (by decide : (0:C3)≠2) (labelInj (Sum.inl.inj e))
    · exact fun e => (by decide : (1:C3)≠2) (labelInj (Sum.inl.inj e))
  · intro a ha
    cases right
    · obtain rfl := List.mem_singleton.mp ha
      exact fun he => (by decide : (0:Fin 4)≠1) (switchDistinct he)
    · obtain rfl := List.mem_singleton.mp ha
      exact fun he => (by decide : (2:Fin 4)≠3) (switchDistinct he)

def Edge {A : Type} (a b x y : A) :=
  (x=a ∧ y=b) ∨ (x=b ∧ y=a)

def Swap {t h : Nat} (G H : SimpleGraph (Fin t⊕Fin h)) : Prop :=
  ∃ e : Fin 4↪Fin h, ∀ u v,
    ((G.Adj u v ∧ ¬H.Adj u v) ↔ Edge (Sum.inr (e 0)) (Sum.inr (e 1)) u v) ∧
    ((H.Adj u v ∧ ¬G.Adj u v) ↔ Edge (Sum.inr (e 2)) (Sum.inr (e 3)) u v)

theorem graphAdj {t K L : Nat} {F G : Word t→Nat} (B : Blueprint t K L F G)
    (right : Bool) (x y : CoreBoard t K L (B.N.I⊕EndType)) :
    (graphOf (finishNet B.permit (matrixEdges B) right) (finishLoop B right)).Adj x y ↔
      ((x,y)∈Common B.permit (matrixEdges B) ∨ (y,x)∈Common B.permit (matrixEdges B)) ∨
      if right then Edge (SwitchEnd 2) (SwitchEnd 3) x y else Edge (SwitchEnd 0) (SwitchEnd 1) x y := by
  change ((x,y)∈finishNet _ _ _ ∨ (y,x)∈finishNet _ _ _) ↔ _
  rw [finishAppend]
  cases right <;> simp only [Bool.false_eq_true,ite_true,ite_false,List.mem_append,List.mem_singleton,
    Prod.mk.injEq,Edge] <;> tauto

theorem graphSwap {t K L : Nat} {F G : Word t→Nat} (B : Blueprint t K L F G)
    (x y : CoreBoard t K L (B.N.I⊕EndType)) :
    let g := graphOf (finishNet B.permit (matrixEdges B) false) (finishLoop B false)
    let h := graphOf (finishNet B.permit (matrixEdges B) true) (finishLoop B true)
    ((g.Adj x y ∧ ¬h.Adj x y) ↔ Edge (SwitchEnd 0) (SwitchEnd 1) x y) ∧
      ((h.Adj x y ∧ ¬g.Adj x y) ↔ Edge (SwitchEnd 2) (SwitchEnd 3) x y) := by
  dsimp only
  rw [graphAdj,graphAdj]
  simp only [Bool.false_eq_true,ite_false,ite_true]
  have p (i j : Fin 4) : Edge (SwitchEnd i) (SwitchEnd j) x y →
      ¬((x,y)∈Common B.permit (matrixEdges B) ∨ (y,x)∈Common B.permit (matrixEdges B)) := by
    rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) (h|h)
    · exact commonNoPort B _ _ h
    · exact commonNoPort B _ _ h
    · exact commonNoPort B _ _ h
    · exact commonNoPort B _ _ h
  have h : ¬(Edge (SwitchEnd 0) (SwitchEnd 1) x y ∧ Edge (SwitchEnd 2) (SwitchEnd 3) x y) := by
    rintro ⟨⟨rfl,rfl⟩|⟨rfl,rfl⟩,⟨e,_⟩|⟨e,_⟩⟩ <;> have he := switchDistinct e <;> contradiction
  constructor
  · constructor
    · rintro ⟨a|a,b⟩
      · exact (b (Or.inl a)).elim
      · exact a
    · intro a
      exact ⟨Or.inr a,fun hb=>hb.elim (p _ _ a) (fun hb=>h ⟨a,hb⟩)⟩
  · constructor
    · rintro ⟨a|a,b⟩
      · exact (b (Or.inl a)).elim
      · exact a
    · intro a
      exact ⟨Or.inr a,fun hb=>hb.elim (p _ _ a) (fun hb=>h ⟨hb,a⟩)⟩

theorem realize {t : Nat} (F G : Word t→Nat) :
    ∃ (h : Nat) (g j : SimpleGraph (Fin t⊕Fin h)) (m : Nat), 0<m ∧ Swap g j ∧
      (∀ x,Cnt g x=m*symTable F x) ∧ (∀ x,Cnt j x=m*symTable G x) := by
  classical
  let K := ∑ x, F x
  let L := ∑ x, G x
  have f (x : Word t) : F x≤K := Finset.single_le_sum (fun _ _=>Nat.zero_le _) (Finset.mem_univ x)
  have g (x : Word t) : G x≤L := Finset.single_le_sum (fun _ _=>Nat.zero_le _) (Finset.mem_univ x)
  let B : Blueprint t K L F G := blueprint F G
  letI : Fintype B.N.I := B.N.finite
  let A := Fin 3⊕(Selector K L⊕(B.N.I⊕EndType))
  let h := Fintype.card A
  let e : Fin h ≃ A := (Fintype.equivFin A).symm
  let graph (r : Bool) : SimpleGraph (Fin t⊕Fin h) :=
    Pull (actualBoard e) (graphOf (finishNet B.permit (matrixEdges B) r) (finishLoop B r))
  let p : Fin 4↪Fin h :=
    ⟨fun i=>e.symm (Sum.inr (Sum.inr (Sum.inr (endIdx i)))),
     fun _ _ he=>endIdxInj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (e.symm.injective he))))⟩
  have same (r : Bool) (x : Word t) :
      Cnt (graph r) x = (matrixNet B).count*(if r then symTable G x else symTable F x) :=
    (relabelCount e _ _ x).trans (wholeCount B x r f g)
  refine ⟨h,graph false,graph true,(matrixNet B).count,(matrixNet B).pos,
    ⟨p,?_⟩,same false,same true⟩
  have port (i : Fin 4) : actualBoard (t:=t) e (Sum.inr (p i)) = SwitchEnd i := by
    change closedBoard.symm (Sum.inr (e (e.symm (Sum.inr (Sum.inr (Sum.inr (endIdx i))))))) = _
    rw [e.apply_symm_apply]
    rfl
  intro u v
  have mapEdge (i j : Fin 4) : Edge (SwitchEnd i) (SwitchEnd j) (actualBoard e u) (actualBoard e v) ↔
      Edge (Sum.inr (p i)) (Sum.inr (p j)) u v := by
    rw [← port i,← port j]
    simp only [Edge,Equiv.apply_eq_iff_eq]
  obtain ⟨a,b⟩ := graphSwap B (actualBoard e u) (actualBoard e v)
  exact ⟨a.trans (mapEdge 0 1),b.trans (mapEdge 2 3)⟩

theorem cntInvariant {t h : Nat} (G : SimpleGraph (Fin t⊕Fin h)) (x : Word t)
    (σ : Equiv.Perm C3) : Cnt G (σ ∘ x)=Cnt G x := by
  rw [cntAsCard,cntAsCard]
  symm
  apply Nat.card_congr
  let f := Equiv.arrowCongr (Equiv.refl (Fin h)) σ
  refine Equiv.subtypeEquiv f (fun y=>?_ )
  have eq : Sum.elim (σ ∘ x) (f y)=σ ∘ Sum.elim x y := by funext a; cases a <;> rfl
  rw [eq]
  exact ⟨fun h a b ab eq=>h a b ab (σ.injective eq),fun h a b ab eq=>h a b ab (congrArg σ eq)⟩

def SymProbe {t q : Nat} (p : Fin q→Word t→ℚ) (i : Fin q) (x : Word t) :=
  ∑ σ : Equiv.Perm C3, p i (σ ∘ x)

noncomputable def Obs {t h q : Nat} (p : Fin q→Word t→ℚ) (g : SimpleGraph (Fin t⊕Fin h)) (i : Fin q) :=
  ∑ x, (Cnt g x:ℚ)*p i x

def Accepts {t h : Nat} (T : Word t→Prop) (g : SimpleGraph (Fin t⊕Fin h)) : Prop :=
  ∃ x,T x ∧ 0<Cnt g x

theorem symExchange {t : Nat} (a : Word t→Nat) (p : Word t→ℚ) :
    (∑ x,(symTable a x:ℚ)*p x) = ∑ x,(a x:ℚ)*∑ σ : Equiv.Perm C3,p (σ ∘ x) := by
  let inv : Equiv.Perm C3 ≃ Equiv.Perm C3 :=
    ⟨Equiv.symm,Equiv.symm,Equiv.symm_symm,Equiv.symm_symm⟩
  calc
    _ = ∑ σ : Equiv.Perm C3,∑ x,(a (σ ∘ x):ℚ)*p x := by
      simp only [symTable,Nat.cast_sum,Finset.sum_mul]
      exact Finset.sum_comm
    _ = ∑ σ : Equiv.Perm C3,∑ x,(a x:ℚ)*p (σ.symm ∘ x) := by
      apply Finset.sum_congr rfl
      intro σ _
      let e := Equiv.arrowCongr (Equiv.refl (Fin t)) σ.symm
      rw [← Equiv.sum_comp e (fun x=>(a (σ ∘ x):ℚ)*p x)]
      apply Finset.sum_congr rfl
      intro x _
      change (a (σ ∘ (σ.symm ∘ x)):ℚ)*p (σ.symm ∘ x) = _
      rw [show σ ∘ (σ.symm ∘ x)=x from funext (fun z=>σ.apply_symm_apply (x z))]
    _ = ∑ σ : Equiv.Perm C3,∑ x,(a x:ℚ)*p (σ ∘ x) :=
      Equiv.sum_comp inv (fun σ=>∑ x,(a x:ℚ)*p (σ ∘ x))
    _ = _ := by simp only [Finset.mul_sum]; exact Finset.sum_comm

theorem obsSym {t h q : Nat} (p : Fin q→Word t→ℚ) (g : SimpleGraph (Fin t⊕Fin h)) (i : Fin q) :
    (∑ x,(Cnt g x:ℚ)*SymProbe p i x) = (Fintype.card (Equiv.Perm C3):ℚ)*Obs p g i := by
  unfold SymProbe Obs
  rw [← symExchange,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp only [symTable,cntInvariant,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,
    Nat.cast_mul,mul_assoc]

theorem certPositive {t h q : Nat} (p : Fin q→Word t→ℚ) (T : Word t→Prop)
    (g : SimpleGraph (Fin t⊕Fin h)) (c : Fin q→ℚ)
    (cert : ∀ x,(T x→0<lin (SymProbe p) c x) ∧ (¬T x→lin (SymProbe p) c x=0)) :
    Accepts T g ↔ 0<∑ x,(Cnt g x:ℚ)*lin (SymProbe p) c x := by
  classical
  constructor
  · rintro ⟨x,xt,xc⟩
    apply positiveWeighted T _ _ (fun y _=>Nat.cast_nonneg (Cnt g y)) cert
    exact ⟨x,xt,by exact_mod_cast xc⟩
  · intro h
    by_contra hn
    have eq : (∑ x,(Cnt g x:ℚ)*lin (SymProbe p) c x)=0 := by
      apply Finset.sum_eq_zero
      intro x _
      by_cases tx : T x
      · have no : ¬0<Cnt g x := fun yes=>hn ⟨x,tx,yes⟩
        simp [Nat.eq_zero_of_not_pos no]
      · rw [(cert x).2 tx,mul_zero]
    rw [eq] at h
    exact (lt_irrefl _ h)

theorem certComparison {t h k q : Nat} (p : Fin q→Word t→ℚ) (T : Word t→Prop)
    (g : SimpleGraph (Fin t⊕Fin h)) (j : SimpleGraph (Fin t⊕Fin k))
    (eq : Obs p g=Obs p j) (cert : Certificate (SymProbe p) T) :
    Accepts T g ↔ Accepts T j := by
  obtain ⟨c,hc⟩ := cert
  rw [certPositive p T g c hc,certPositive p T j c hc,sumInterchange,sumInterchange]
  simp only [obsSym,eq]

theorem obsOfTable {t h q : Nat} (p : Fin q→Word t→ℚ) (g : SimpleGraph (Fin t⊕Fin h))
    (F : Word t→Nat) (m : Nat) (counts : ∀ x,Cnt g x=m*symTable F x) (i : Fin q) :
    Obs p g i = (m:ℚ)*∑ x,(F x:ℚ)*SymProbe p i x := by
  unfold Obs SymProbe
  simp only [counts,Nat.cast_mul,mul_assoc]
  rw [← Finset.mul_sum,symExchange]

theorem counterexample {t q : Nat} (p : Fin q→Word t→ℚ) (T : Word t→Prop)
    (inv : ∀ (σ : Equiv.Perm C3) x, T (σ ∘ x) ↔ T x)
    (no : ¬Certificate (SymProbe p) T) :
    ∃ (h : Nat) (g j : SimpleGraph (Fin t⊕Fin h)), Swap g j ∧ Obs p g=Obs p j ∧
      Accepts T g ∧ ¬Accepts T j := by
  obtain ⟨F,G,obs,⟨x,tx,fx⟩,gz⟩ := integerFailure _ T (failOfNoCert _ T no)
  obtain ⟨h,g,j,m,mp,sw,fg,fj⟩ := realize F G
  refine ⟨h,g,j,sw,funext (fun i=>?_ ),⟨x,tx,?_⟩,?_⟩
  · rw [obsOfTable p g F m fg,obsOfTable p j G m fj,obs i]
  · rw [fg]
    apply Nat.mul_pos mp
    have le : F ((Equiv.refl C3) ∘ x) ≤ symTable F x := by
      unfold symTable
      exact Finset.single_le_sum (s:=Finset.univ) (f:=fun σ : Equiv.Perm C3=>F (σ ∘ x))
        (fun _ _=>Nat.zero_le _) (Finset.mem_univ (Equiv.refl C3))
    exact fx.trans_le le
  · rintro ⟨y,ty,yc⟩
    have z : symTable G y=0 := by
      apply Finset.sum_eq_zero
      intro σ _
      exact gz _ ((inv σ y).mpr ty)
    rw [fj,z,mul_zero] at yc
    exact (lt_irrefl _ yc)

theorem boundary {t q : Nat} (p : Fin q→Word t→ℚ) (T : Word t→Prop)
    (inv : ∀ (σ : Equiv.Perm C3) x, T (σ ∘ x) ↔ T x) :
    ((∀ (h k : Nat) (g : SimpleGraph (Fin t⊕Fin h)) (j : SimpleGraph (Fin t⊕Fin k)),
        Obs p g=Obs p j → (Accepts T g ↔ Accepts T j)) ↔ Certificate (SymProbe p) T) ∧
    ((∀ (h : Nat) (g j : SimpleGraph (Fin t⊕Fin h)),
        Swap g j → Obs p g=Obs p j → (Accepts T g ↔ Accepts T j)) ↔ Certificate (SymProbe p) T) := by
  classical
  have back (good : ∀ (h : Nat) (g j : SimpleGraph (Fin t⊕Fin h)),
      Swap g j → Obs p g=Obs p j → (Accepts T g ↔ Accepts T j)) : Certificate (SymProbe p) T := by
    by_contra n
    obtain ⟨h,g,j,sw,obs,yes,no⟩ := counterexample p T inv n
    exact no ((good h g j sw obs).mp yes)
  exact ⟨⟨fun good=>back (fun h g j _ obs=>good h h g j obs),
    fun c _ _ g j obs=>certComparison p T g j obs c⟩,
    ⟨back,fun c _ g j _ obs=>certComparison p T g j obs c⟩⟩

end Graphs

theorem sameUniv {A : Type} (i j : Fintype A) : @Finset.univ A i = @Finset.univ A j :=
  congrArg (fun k : Fintype A => @Finset.univ A k) (Subsingleton.elim i j)

theorem certValueCongr (P : Prop) {a b : ℚ} (e : a=b) :
    ((P→0<a) ∧ (¬P→a=0)) ↔ ((P→0<b) ∧ (¬P→b=0)) :=
  e ▸ Iff.rfl

end PEqualNP.Outside.L_pcx_676_aux

open PEqualNP.Outside.L_pcx_676_aux in
set_option maxHeartbeats 500000 in
theorem PEqualNP.Outside.L_pcx_676 :
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  ∀ t q : ℕ,
    let V := Fin t
    let Word := V → Fin 3
    let rename := fun (σ : Equiv.Perm (Fin 3)) (x : Word) (v : V) => σ (x v)
    let cnt := fun (h : ℕ) (G : SimpleGraph (V ⊕ Fin h)) (x : Word) =>
      (Finset.univ.filter (fun y : Fin h → Fin 3 =>
        let c : V ⊕ Fin h → Fin 3 := Sum.elim x y
        ∀ v w, G.Adj v w → c v ≠ c w)).card
    let swap := fun (h : ℕ) (G H : SimpleGraph (V ⊕ Fin h)) =>
      ∃ p : Fin 4 ↪ Fin h,
        let edge := fun (i j : Fin 4) (v w : V ⊕ Fin h) =>
          (v = Sum.inr (p i) ∧ w = Sum.inr (p j)) ∨
          (v = Sum.inr (p j) ∧ w = Sum.inr (p i))
        ∀ v w, ((G.Adj v w ∧ ¬ H.Adj v w) ↔ edge 0 1 v w) ∧
          ((H.Adj v w ∧ ¬ G.Adj v w) ↔ edge 2 3 v w)
    ∀ (p : Fin q → Word → ℚ) (T : Word → Prop),
      (∀ σ x, T (rename σ x) ↔ T x) →
      let obs := fun (h : ℕ) (G : SimpleGraph (V ⊕ Fin h)) (i : Fin q) =>
        Finset.univ.sum (fun x => (cnt h G x : ℚ) * p i x)
      let accepts := fun (h : ℕ) (G : SimpleGraph (V ⊕ Fin h)) =>
        ∃ x, T x ∧ 0 < cnt h G x
      let certificate := ∃ c : Fin q → ℚ, ∀ x : Word,
        let v := Finset.univ.sum (fun i => c i *
          Finset.univ.sum (fun σ : Equiv.Perm (Fin 3) => p i (rename σ x)))
        (T x → 0 < v) ∧ (¬ T x → v = 0)
      ((∀ (h k : ℕ) (G : SimpleGraph (V ⊕ Fin h)) (H : SimpleGraph (V ⊕ Fin k)),
        obs h G = obs k H → (accepts h G ↔ accepts k H)) ↔ certificate) ∧
      ((∀ (h : ℕ) (G H : SimpleGraph (V ⊕ Fin h)),
        swap h G H → obs h G = obs h H → (accepts h G ↔ accepts h H)) ↔ certificate) := by
  intro t q V W rename cnt swap p T inv obs accepts certificate
  have counts (h : Nat) (g : SimpleGraph (Fin t⊕Fin h)) (x : W) : cnt h g x = Cnt g x := by
    first
    | rfl
    | unfold cnt Cnt
      apply congrArg Finset.card
      apply Finset.ext
      intro y
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  have observations (h : Nat) (g : SimpleGraph (Fin t⊕Fin h)) : obs h g = Obs p g := by
    funext i
    unfold obs Obs
    exact Finset.sum_congr (sameUniv _ _) (fun x _=>
      congrArg (fun n : Nat=>(n:ℚ)*p i x) (counts h g x))
  have decisions (h : Nat) (g : SimpleGraph (Fin t⊕Fin h)) : accepts h g = Accepts T g := by
    apply propext
    unfold accepts Accepts
    exact exists_congr (fun x=>and_congr_right (fun _=>by rw [counts h g x]))
  have swaps (h : Nat) (g j : SimpleGraph (Fin t⊕Fin h)) : swap h g j = Swap g j := rfl
  have evidence : certificate = Certificate (SymProbe p) T := by
    apply propext
    unfold certificate Certificate lin SymProbe
    refine exists_congr (fun c=>forall_congr' (fun x=>?_))
    refine certValueCongr (T x) ?_
    apply Finset.sum_congr (sameUniv _ _)
    intro i _
    exact congrArg (fun b : ℚ => c i*b)
      (Finset.sum_congr (sameUniv _ _) (fun σ _=>rfl))
  simp only [observations,decisions,swaps,evidence]
  exact boundary p T inv

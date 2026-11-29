import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3198_aux

namespace PairBlocks3198
open Finset
noncomputable section
abbrev pairs (k : ℕ) := univ.filter (fun ij : Fin k × Fin k => ij.1 < ij.2)
def fiber {k : ℕ} (lab : Fin k → Fin k) (z : Fin k) :=
  univ.filter (fun i => lab i = z)
def cuts {k : ℕ} (lab : Fin k → Fin k) := (pairs k).filter (fun ij => lab ij.1 ≠ lab ij.2)
def oriented {k : ℕ} (lab : Fin k → Fin k) :=
  univ.filter (fun ij : Fin k × Fin k => lab ij.1 ≠ lab ij.2)

theorem double_count {k : ℕ} (lab : Fin k → Fin k) :
    (oriented lab).card = 2*(cuts lab).card := by
  let O := oriented lab
  let lo (ij : Fin k × Fin k) := ij.1 < ij.2
  have order : O.filter lo = cuts lab := by ext p; simp [O,lo,cuts,oriented,pairs,and_comm]
  have flip : (O.filter (fun ij => ¬lo ij)).card = (cuts lab).card := by
    apply Finset.card_equiv (Equiv.prodComm _ _)
    rintro ⟨i,j⟩
    simp only [lo,O,oriented,cuts,pairs,mem_filter,mem_univ,true_and,Equiv.prodComm_apply,Prod.swap_prod_mk]
    by_cases eq : lab i = lab j
    · simp [eq]
    · have ne : i≠j := fun e => eq (congrArg lab e)
      constructor
      · rintro ⟨_,hle⟩; exact ⟨lt_of_le_of_ne (le_of_not_gt hle) ne.symm,Ne.symm eq⟩
      · rintro ⟨hl,_⟩; exact ⟨eq,not_lt_of_gt hl⟩
  have sum := card_filter_add_card_filter_not (s:=O) lo
  rw [order,flip] at sum
  change O.card = _
  omega

theorem count_by_first {k : ℕ} (lab : Fin k → Fin k) :
    (oriented lab).card = ∑ i, (k-(fiber lab (lab i)).card) := by
  simp only [oriented,Finset.card_filter,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  have eq : ((fiber lab (lab i))ᶜ).card = k - (fiber lab (lab i)).card := by
    rw [Finset.card_compl,Fintype.card_fin]
  rw [←eq]
  have same : (fiber lab (lab i))ᶜ = univ.filter (fun j => lab i ≠ lab j) := by
    ext j
    simp [fiber,eq_comm]
  rw [same,Finset.card_filter]

theorem outside_class {k : ℕ} (lab : Fin k → Fin k) (z : Fin k) :
    (fiber lab z).card * (k-(fiber lab z).card) ≤ (cuts lab).card := by
  let S := fiber lab z
  let F := S ×ˢ Sᶜ
  let G := Sᶜ ×ˢ S
  have both : F ∪ G ⊆ oriented lab := by
    rintro ⟨i,j⟩ hij
    have mem (u : Fin k) : u ∈ S ↔ lab u=z := by simp [S,fiber]
    simp only [F,G,mem_union,mem_product,mem_compl,mem] at hij
    apply mem_filter.mpr
    exact ⟨mem_univ _,by rcases hij with h|h <;> grind⟩
  have disj : Disjoint F G := by
    apply Finset.disjoint_left.mpr
    rintro ⟨i,j⟩ hi hj
    exact (Finset.mem_compl.mp (Finset.mem_product.mp hj).1) (Finset.mem_product.mp hi).1
  have le := Finset.card_le_card both
  rw [Finset.card_union_of_disjoint disj] at le
  simp only [F,G,card_product,card_compl,Fintype.card_fin] at le
  rw [double_count] at le
  change S.card*(k-S.card) ≤ _
  nlinarith [Nat.mul_comm S.card (k-S.card)]

theorem lower {k A B : ℕ} (hk : 0<k) (sum : k=A+B) (sorted : B≤A)
    (lab : Fin k → Fin k) (cap : ∀ z, (fiber lab z).card ≤ A+1) :
    (A+1)*(B-1) ≤ (cuts lab).card := by
  let i0 : Fin k := ⟨0,hk⟩
  obtain ⟨z,_,maximal⟩ := Finset.exists_max_image univ (fun i => (fiber lab i).card)
    ⟨i0,mem_univ _⟩
  let M := (fiber lab z).card
  have maxle : M ≤ A+1 := cap z
  have atmost : M ≤ k := by simpa [M] using card_le_univ (fiber lab z)
  by_cases bz : B=0
  · simp [bz]
  have part : k = (A+1)+(B-1) := by omega
  by_cases big : B-1 ≤ M
  · have cut : M*(k-M) ≤ (cuts lab).card := outside_class lab z
    have h1 : M + (A+1-M) = A+1 := by omega
    have h2 : (B-1) + (M-(B-1)) = M := by omega
    have h3 : M + (k-M) = k := by omega
    nlinarith [Nat.zero_le ((A+1-M)*(M-(B-1))),
      congrArg (fun t => t*M) h3,congrArg (fun t => t*(B-1)) h1,
      congrArg (fun t => t*(A+1-M)) h2,
      congrArg (fun t => M*t) part,congrArg (fun t => M*t) h1]
  · have large : k*(A+1) ≤ (oriented lab).card := by
      rw [count_by_first]
      calc
        k*(A+1) = ∑ _ : Fin k, (A+1) := by simp
        _ ≤ _ := by
          apply sum_le_sum
          intro i _
          have bound : (fiber lab (lab i)).card ≤ M := maximal _ (mem_univ _)
          omega
    rw [double_count] at large
    have times := Nat.mul_le_mul_right (A+1) (show 2*(B-1) ≤ k by omega)
    nlinarith

end
end PairBlocks3198

namespace SwapSums3198
open Finset PairBlocks3198
noncomputable section

variable {k : ℕ} {O : Type*} [Nonempty O]
abbrev Perm (k : ℕ) := Equiv.Perm (Fin k)
def swapOf (ij : Fin k × Fin k) : Perm k := Equiv.swap ij.1 ij.2

theorem count_sum (bad : Perm k → Prop) [DecidablePred bad] (cost : ℕ) :
    cost * ((pairs k).filter (fun ij => bad (swapOf ij))).card =
      ∑ ij ∈ pairs k, (if bad (swapOf ij) then cost else 0) := by
  rw [←Finset.sum_filter]
  simp [mul_comm]

theorem combine (bad : Perm k → Prop) [DecidablePred bad] (cost : ℕ)
    (err : Perm k → O → ℕ)
    (lower : ∀ ij ∈ pairs k, ∀ o, bad (swapOf ij) → cost ≤ 4*err (swapOf ij) o)
    (upper : ∀ ij ∈ pairs k, ∃ o, (if bad (swapOf ij) then cost else 0) = 4*err (swapOf ij) o) :
    (∀ out : Perm k → O, cost * ((pairs k).filter (fun ij => bad (swapOf ij))).card ≤
       4*∑ ij ∈ pairs k, err (swapOf ij) (out (swapOf ij))) ∧
    ∃ out : Perm k → O, cost * ((pairs k).filter (fun ij => bad (swapOf ij))).card =
       4*∑ ij ∈ pairs k, err (swapOf ij) (out (swapOf ij)) := by
  classical
  constructor
  · intro out
    rw [count_sum,Finset.mul_sum]
    apply sum_le_sum
    intro ij hij
    by_cases h : bad (swapOf ij)
    · simpa only [if_pos h] using lower ij hij (out _) h
    · simp [h]
  · have point (π : Perm k) : ∃ o : O, ∀ ij ∈ pairs k, swapOf ij = π →
        (if bad π then cost else 0) = 4*err π o := by
      by_cases h : ∃ ij ∈ pairs k, swapOf ij = π
      · obtain ⟨ij,hij,rfl⟩ := h
        obtain ⟨o,eq⟩ := upper ij hij
        exact ⟨o,fun _ _ _ => eq⟩
      · exact ⟨Classical.arbitrary O,fun ij hij e => (h ⟨ij,hij,e⟩).elim⟩
    choose out valid using point
    refine ⟨out,?_⟩
    rw [count_sum,Finset.mul_sum]
    exact sum_congr rfl (fun ij hij => valid _ ij hij rfl)

end
end SwapSums3198

namespace SwapGraphTransfer3198
open Finset PairBlocks3198
noncomputable section
abbrev W (k : ℕ) := Fin k → Bool
abbrev P (k : ℕ) := Equiv.Perm (Fin k)
abbrev Code (a : ℕ) := Fin (2^a)
abbrev Ans (k b : ℕ) := W k → Code b → Bool
abbrev Out (k : ℕ) (D : Type*) (b : ℕ) := P k → D → Code b → Bool

variable {k a b : ℕ} {D : Type*}

def WordExact (target : P k → W k → W k → Bool) (L : W k → Code a) (R : W k → Code b)
    (π : P k) := ∃ (p : Ans k b) (q : Ans k a),
      ∀ x y, xor (p x (R y)) (q y (L x)) = target π x y

def correct (X Y : W k → D) (test : P k → W k → W k → Prop) (L : D → Code a) (R : D → Code b)
    (p : Out k D b) (q : Out k D a) (π : P k) (x y : W k) :=
    (xor (p π (X x) (R (Y y))) (q π (Y y) (L (X x))) = true ↔ test π x y)

def GraphExact (X Y : W k → D) (test : P k → W k → W k → Prop) (L : D → Code a) (R : D → Code b)
    (π : P k) := ∃ (p : Out k D b) (q : Out k D a), ∀ x y, correct X Y test L R p q π x y

def pull (X : W k → D) {b : ℕ} (p : Out k D b) (π : P k) : Ans k b := fun x => p π (X x)
def push (X : W k → D) {b : ℕ} (p : P k → Ans k b) : Out k D b :=
  fun π z => p π (Function.invFun X z)

theorem pull_push (X : W k → D) (hx : Function.Injective X) (p : P k → Ans k b) (π : P k) :
    pull X (push X p) π = p π := by
  funext x m
  simp [pull,push,Function.leftInverse_invFun hx x]

theorem agrees (X Y : W k → D) (test : P k → W k → W k → Prop) (target : P k → W k → W k → Bool)
    (hm : ∀ π x y, test π x y ↔ target π x y = true) (L : D → Code a) (R : D → Code b)
    (p : Out k D b) (q : Out k D a) (π : P k) (x y : W k) :
    correct X Y test L R p q π x y ↔
      xor (pull X p π x ((R ∘ Y) y)) (pull Y q π y ((L ∘ X) x)) = target π x y := by
  unfold correct
  rw [hm]
  exact Bool.eq_iff_iff.symm

theorem exact_iff (X Y : W k → D) (hx : Function.Injective X) (hy : Function.Injective Y)
    (test : P k → W k → W k → Prop) (target : P k → W k → W k → Bool)
    (hm : ∀ π x y, test π x y ↔ target π x y = true) (L : D → Code a) (R : D → Code b) (π : P k) :
    GraphExact X Y test L R π ↔ WordExact target (L ∘ X) (R ∘ Y) π := by
  constructor
  · rintro ⟨p,q,ok⟩
    exact ⟨pull X p π,pull Y q π,fun x y => (agrees X Y test target hm L R p q π x y).1 (ok x y)⟩
  · rintro ⟨p,q,ok⟩
    let p' := push X (fun _ => p)
    let q' := push Y (fun _ => q)
    refine ⟨p',q',fun x y => (agrees X Y test target hm L R p' q' π x y).2 ?_⟩
    simpa only [p',q',pull_push X hx,pull_push Y hy] using ok x y

def wordErr (target : P k → W k → W k → Bool) (L : W k → Code a) (R : W k → Code b)
    (π : P k) (p : Ans k b) (q : Ans k a) :=
  (univ.filter (fun xy : W k × W k => xor (p xy.1 (R xy.2)) (q xy.2 (L xy.1)) ≠ target π xy.1 xy.2)).card

def errors (X Y : W k → D) (test : P k → W k → W k → Prop) (L : D → Code a) (R : D → Code b)
    (p : Out k D b) (q : Out k D a) := by
  classical
  exact ∑ ij ∈ pairs k, (univ.filter (fun xy : W k × W k =>
    ¬correct X Y test L R p q (SwapSums3198.swapOf ij) xy.1 xy.2)).card

theorem errors_eq (X Y : W k → D) (test : P k → W k → W k → Prop) (target : P k → W k → W k → Bool)
    (hm : ∀ π x y, test π x y ↔ target π x y = true) (L : D → Code a) (R : D → Code b)
    (p : Out k D b) (q : Out k D a) :
    errors X Y test L R p q = ∑ ij ∈ pairs k, wordErr target (L ∘ X) (R ∘ Y)
      (SwapSums3198.swapOf ij) (pull X p (SwapSums3198.swapOf ij)) (pull Y q (SwapSums3198.swapOf ij)) := by
  classical
  apply sum_congr rfl
  intro ij _
  unfold wordErr
  apply congrArg Finset.card
  ext xy
  simp only [mem_filter,mem_univ,true_and,agrees X Y test target hm]

end
end SwapGraphTransfer3198

namespace SwapCombine3198
open Finset PairBlocks3198 SwapGraphTransfer3198
open SwapSums3198 (swapOf)
noncomputable section
open scoped Classical
variable {k a b : ℕ} {D : Type*}

def wordBad (target : P k → W k → W k → Bool) (L : W k → Code a) (R : W k → Code b) :=
  ((pairs k).filter (fun ij => ¬WordExact target L R (swapOf ij))).card
def graphBad (X Y : W k → D) (test : P k → W k → W k → Prop) (L : D → Code a) (R : D → Code b) :=
  ((pairs k).filter (fun ij => ¬GraphExact X Y test L R (swapOf ij))).card

theorem bad_eq (X Y : W k → D) (hx : Function.Injective X) (hy : Function.Injective Y)
    (test : P k → W k → W k → Prop) (target : P k → W k → W k → Bool)
    (hm : ∀ π x y, test π x y ↔ target π x y = true) (L : D → Code a) (R : D → Code b) :
    graphBad X Y test L R = wordBad target (L ∘ X) (R ∘ Y) := by
  unfold graphBad wordBad
  apply congrArg Finset.card
  ext ij
  simp only [mem_filter,exact_iff X Y hx hy test target hm]

theorem error_exact (target : P k → W k → W k → Bool) (L : W k → Code a) (R : W k → Code b)
    (π : P k) (h : WordExact target L R π) :
    ∃ (p : Ans k b) (q : Ans k a), wordErr target L R π p q = 0 := by
  obtain ⟨p,q,ok⟩ := h
  exact ⟨p,q,by simp [wordErr,ok]⟩

theorem fixed_errors (X Y : W k → D) (hx : Function.Injective X) (hy : Function.Injective Y)
    (test : P k → W k → W k → Prop) (target : P k → W k → W k → Bool)
    (hm : ∀ π x y, test π x y ↔ target π x y = true) (L : D → Code a) (R : D → Code b)
    (low : ∀ ij ∈ pairs k, ¬WordExact target (L ∘ X) (R ∘ Y) (swapOf ij) →
      ∀ p q, 4^k ≤ 4 * wordErr target (L ∘ X) (R ∘ Y) (swapOf ij) p q)
    (high : ∀ ij ∈ pairs k, ¬WordExact target (L ∘ X) (R ∘ Y) (swapOf ij) →
      ∃ p q, 4^k = 4 * wordErr target (L ∘ X) (R ∘ Y) (swapOf ij) p q) :
    (∀ p q, 4^k * graphBad X Y test L R ≤ 4 * errors X Y test L R p q) ∧
    (∃ p q, 4^k * graphBad X Y test L R = 4 * errors X Y test L R p q) := by
  let bad := fun π => ¬WordExact target (L ∘ X) (R ∘ Y) π
  let err := fun π (o : Ans k b × Ans k a) => wordErr target (L ∘ X) (R ∘ Y) π o.1 o.2
  have lower : ∀ ij ∈ pairs k, ∀ o, bad (swapOf ij) → 4^k ≤ 4*err (swapOf ij) o :=
    fun ij hi o fail => low ij hi fail o.1 o.2
  have upper : ∀ ij ∈ pairs k, ∃ o, (if bad (swapOf ij) then 4^k else 0) = 4*err (swapOf ij) o := by
    intro ij hi
    by_cases hb : bad (swapOf ij)
    · obtain ⟨p,q,eq⟩ := high ij hi hb
      exact ⟨(p,q),by simpa only [ite_eq_left hb] using eq⟩
    · obtain ⟨p,q,eq⟩ := error_exact target _ _ _ (not_not.mp hb)
      exact ⟨(p,q),by simp [hb,err,eq]⟩
  obtain ⟨bound,optimal⟩ := SwapSums3198.combine bad (4^k) err lower upper
  rw [bad_eq X Y hx hy test target hm]
  constructor
  · intro p q
    rw [errors_eq X Y test target hm]
    exact bound (fun π => (pull X p π,pull Y q π))
  · obtain ⟨o,eq⟩ := optimal
    refine ⟨push X (fun π => (o π).1),push Y (fun π => (o π).2),?_⟩
    rw [errors_eq X Y test target hm]
    simp only [pull_push X hx,pull_push Y hy]
    exact eq

theorem fixed_blocks (X Y : W k → D) (hx : Function.Injective X) (hy : Function.Injective Y)
    (test : P k → W k → W k → Prop) (target : P k → W k → W k → Bool)
    (hm : ∀ π x y, test π x y ↔ target π x y = true) (L : D → Code a) (R : D → Code b)
    (hk : 0<k) (budget : a+b=k) (label : Fin k → Fin k)
    (cl : ∀ i j, WordExact target (L ∘ X) (R ∘ Y) (Equiv.swap i j) ↔ label i=label j)
    (cap : ∀ z, (fiber label z).card ≤ max a b+1) :
    (∀ i j, GraphExact X Y test L R (Equiv.swap i j) ↔ label i=label j) ∧
    (max a b+1)*(min a b-1) ≤ graphBad X Y test L R := by
  refine ⟨fun i j => (exact_iff X Y hx hy test target hm L R _).trans (cl i j),?_⟩
  rw [bad_eq X Y hx hy test target hm]
  have eq : wordBad target (L ∘ X) (R ∘ Y) = (cuts label).card := by
    unfold wordBad cuts
    apply congrArg Finset.card
    ext ij
    simp only [mem_filter,swapOf,cl]
  rw [eq]
  exact lower hk (by omega) (by omega) label cap

theorem attain (X Y : W k → D) (hx : Function.Injective X) (hy : Function.Injective Y)
    (test : P k → W k → W k → Prop) (target : P k → W k → W k → Bool)
    (hm : ∀ π x y, test π x y ↔ target π x y = true)
    (existsWords : ∃ (l : W k → Code a) (r : W k → Code b),
      WordExact target l r 1 ∧ wordBad target l r = (max a b+1)*(min a b-1)) :
    ∃ (L : D → Code a) (R : D → Code b), GraphExact X Y test L R 1 ∧
      graphBad X Y test L R = (max a b+1)*(min a b-1) := by
  obtain ⟨l,r,he,hb⟩ := existsWords
  let L := l ∘ Function.invFun X
  let R := r ∘ Function.invFun Y
  have hl : L ∘ X = l := by funext x; simp [L,Function.leftInverse_invFun hx x]
  have hr : R ∘ Y = r := by funext y; simp [R,Function.leftInverse_invFun hy y]
  refine ⟨L,R,(exact_iff X Y hx hy test target hm _ _ _).2 (by rwa [hl,hr]),?_⟩
  rwa [bad_eq X Y hx hy test target hm,hl,hr]

end
end SwapCombine3198

namespace SwapCriterion3198
open Finset PairBlocks3198 SwapGraphTransfer3198 SwapCombine3198
open scoped Classical
noncomputable section

theorem solve {k a b : ℕ} {D : Type*} (hk : 0<k) (budget : a+b=k)
    (X Y : W k → D) (hx : Function.Injective X) (hy : Function.Injective Y)
    (test : P k → W k → W k → Prop) (target : P k → W k → W k → Bool)
    (hm : ∀ π x y, test π x y ↔ target π x y = true)
    (classes : ∀ (L : W k → Code a) (R : W k → Code b), WordExact target L R 1 →
      ∃ label : Fin k → Fin k,
        (∀ i j, WordExact target L R (Equiv.swap i j) ↔ label i=label j) ∧
        ∀ z, (fiber label z).card ≤ max a b+1)
    (low : ∀ (L : W k → Code a) (R : W k → Code b), WordExact target L R 1 →
      ∀ i j, ¬WordExact target L R (Equiv.swap i j) →
      ∀ p q, 4^k ≤ 4*wordErr target L R (Equiv.swap i j) p q)
    (high : ∀ (L : W k → Code a) (R : W k → Code b), WordExact target L R 1 →
      ∀ i j, ¬WordExact target L R (Equiv.swap i j) →
      ∃ p q, 4^k = 4*wordErr target L R (Equiv.swap i j) p q)
    (witness : ∃ (L : W k → Code a) (R : W k → Code b), WordExact target L R 1 ∧
      wordBad target L R = (max a b+1)*(min a b-1)) :
    (∀ (L : D → Code a) (R : D → Code b), GraphExact X Y test L R 1 →
      (∃ label : Fin k → Fin k, (∀ i j, GraphExact X Y test L R (Equiv.swap i j) ↔ label i=label j) ∧
         ∀ z, (fiber label z).card ≤ max a b+1) ∧
      (max a b+1)*(min a b-1) ≤ graphBad X Y test L R ∧
      (∀ p q, 4^k * graphBad X Y test L R ≤ 4*errors X Y test L R p q) ∧
      (∃ p q, 4^k * graphBad X Y test L R = 4*errors X Y test L R p q)) ∧
    ∃ (L : D → Code a) (R : D → Code b), GraphExact X Y test L R 1 ∧
      graphBad X Y test L R = (max a b+1)*(min a b-1) := by
  refine ⟨?_,attain X Y hx hy test target hm witness⟩
  intro L R ok
  have ident := (exact_iff X Y hx hy test target hm L R 1).1 ok
  obtain ⟨lab,cl,cap⟩ := classes _ _ ident
  obtain ⟨criterion,bound⟩ := fixed_blocks X Y hx hy test target hm L R hk budget lab cl cap
  refine ⟨⟨lab,criterion,cap⟩,bound,?_⟩
  apply fixed_errors X Y hx hy test target hm L R
  · exact fun ij _ => low _ _ ident ij.1 ij.2
  · exact fun ij _ => high _ _ ident ij.1 ij.2

end
end SwapCriterion3198

namespace CyclicMessages3182

open scoped BigOperators
noncomputable section

abbrev F := ZMod 2
abbrev Vec (k : ℕ) := Fin k → F

def differences {k : ℕ} {A : Type} (L : Vec k → A) : Set (Vec k) :=
  {z | ∃ x x', L x = L x' ∧ z = x-x'}

def hidden {k : ℕ} {A : Type} (L : Vec k → A) : Submodule F (Vec k) :=
  Submodule.span F (differences L)

theorem sub_mem {k : ℕ} {A : Type} (L : Vec k → A) (x y : Vec k) (h : L x = L y) :
    x-y ∈ hidden L := Submodule.subset_span ⟨x,y,h,rfl⟩

def FieldExact {k : ℕ} {A B : Type} (L : Vec k → A) (R : Vec k → B)
    (f : Vec k →ₗ[F] Vec k →ₗ[F] F) : Prop :=
  ∃ (p : Vec k → B → F) (q : Vec k → A → F), ∀ x y, p x (R y) + q y (L x) = f x y

/-- Exact local outputs on message fibres are equivalent to joint annihilation
    of their two difference spans. The bilinear form may be chosen after messaging. -/
theorem field_exact_iff {k : ℕ} {A B : Type} (L : Vec k → A) (R : Vec k → B)
    (f : Vec k →ₗ[F] Vec k →ₗ[F] F) :
    FieldExact L R f ↔ ∀ x ∈ hidden L, ∀ y ∈ hidden R, f x y = 0 := by
  classical
  constructor
  · rintro ⟨p,q,eq⟩
    have corners {x x' y y' : Vec k} (hl : L x = L x') (hr : R y = R y') :
        f (x-x') (y-y') = 0 := by
      simp only [map_sub,LinearMap.sub_apply,←eq,hl,hr]
      ring
    have one {y : Vec k} (hy : y ∈ differences R) :
        hidden L ≤ LinearMap.ker (f.flip y) := by
      apply Submodule.span_le.mpr
      rintro z ⟨x,x',hl,rfl⟩
      obtain ⟨v,v',hr,rfl⟩ := hy
      exact corners hl hr
    intro x hx
    have two : hidden R ≤ LinearMap.ker (f x) := by
      apply Submodule.span_le.mpr
      intro y hy
      exact one hy hx
    exact fun y hy => two hy
  · intro ortho
    let l := Function.invFun L
    let r := Function.invFun R
    have ll (x : Vec k) : L x = L (l (L x)) := Function.apply_invFun_apply.symm
    have rr (y : Vec k) : R y = R (r (R y)) := Function.apply_invFun_apply.symm
    refine ⟨fun x m => f x (r m),fun y m => f (l m) y - f (l m) (r (R y)),?_⟩
    intro x y
    have zero := ortho (x-l (L x)) (sub_mem L _ _ (ll x)) (y-r (R y)) (sub_mem R _ _ (rr y))
    simp only [map_sub,LinearMap.sub_apply] at zero
    linear_combination -zero

private theorem quot_card {k : ℕ} (U : Submodule F (Vec k)) [Fintype (Vec k ⧸ U)] :
    Fintype.card (Vec k ⧸ U) = 2^Module.finrank F (Vec k ⧸ U) := by
  simpa [F,ZMod.card] using (Module.card_eq_pow_finrank (K := F) (V := Vec k ⧸ U))

theorem dim_hidden {k a : ℕ} (L : Vec k → Fin (2^a)) : k ≤ a + Module.finrank F (hidden L) := by
  classical
  let U := hidden L
  let _ := Fintype.ofFinite (Vec k ⧸ U)
  let g (m : Fin (2^a)) := U.mkQ (Function.invFun L m)
  have surj : Function.Surjective g := by
    intro z
    obtain ⟨x,rfl⟩ := U.mkQ_surjective z
    refine ⟨L x,?_⟩
    exact (Submodule.Quotient.eq U).mpr (sub_mem L _ _ Function.apply_invFun_apply)
  have card := Fintype.card_le_of_surjective g surj
  rw [quot_card,Fintype.card_fin] at card
  have le : Module.finrank F (Vec k ⧸ U) ≤ a := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp card
  have dim := U.finrank_quotient_add_finrank
  have dk : Module.finrank F (Vec k) = k := by simp [Vec]
  change k ≤ a + Module.finrank F U
  omega

theorem labels {k a : ℕ} (U : Submodule F (Vec k)) (h : k ≤ a + Module.finrank F U) :
    ∃ L : Vec k → Fin (2^a), hidden L = U := by
  classical
  let _ := Fintype.ofFinite (Vec k ⧸ U)
  have dk : Module.finrank F (Vec k) = k := by simp [Vec]
  have dim := U.finrank_quotient_add_finrank
  have small : Fintype.card (Vec k ⧸ U) ≤ 2^a := by
    rw [quot_card]
    apply Nat.pow_le_pow_right (by decide)
    omega
  let enc := (Fintype.equivFin (Vec k ⧸ U)).toEmbedding.trans (Fin.castLEEmb small)
  let L (x : Vec k) := enc (U.mkQ x)
  refine ⟨L,le_antisymm ?_ ?_⟩
  · apply Submodule.span_le.mpr
    rintro z ⟨x,y,eq,rfl⟩
    exact (Submodule.Quotient.eq U).mp (enc.injective eq)
  · intro x hx
    have eq : L x = L 0 := by
      apply congrArg enc
      exact (Submodule.Quotient.eq U).mpr (by simpa using hx)
    simpa using sub_mem L x 0 eq

end
end CyclicMessages3182

namespace CyclicCoord3182
open scoped Classical
noncomputable section

abbrev Word (k : ℕ) := Fin k → Bool

def hits {k : ℕ} (t : ℕ) (x y : Word k) : Finset (Fin k) :=
  Finset.univ.filter (fun i => x i = true ∧ y ((finRotate k ^ t) i) = true)

def target {k : ℕ} (t : ℕ) (x y : Word k) := decide ((hits t x y).card % 2 = 1)

def Exact {k a b : ℕ} (L : Word k → Fin (2^a)) (R : Word k → Fin (2^b)) (t : ℕ) :=
  ∃ (p : Word k → Fin (2^b) → Bool) (q : Word k → Fin (2^a) → Bool),
    ∀ x y, xor (p x (R y)) (q y (L x)) = target t x y

def pack (a : ℕ) : Word a ≃ Fin (2^a) := Fintype.equivOfCardEq (by simp [Word])

def sendL (k a : ℕ) (x : Word k) := pack a (fun j =>
  if h : k-a+j.val < k then x ⟨k-a+j.val,h⟩ else false)

def sendR (k b : ℕ) (y : Word k) := pack b (fun j =>
  if h : j.val < k then y ⟨j.val,h⟩ else false)

def readL {k a : ℕ} (m : Fin (2^a)) (i : Fin k) : Bool :=
  if h : i.val-(k-a) < a then (pack a).symm m ⟨i.val-(k-a),h⟩ else false
def readR {k b : ℕ} (m : Fin (2^b)) (i : Fin k) : Bool :=
  if h : i.val < b then (pack b).symm m ⟨i.val,h⟩ else false

theorem read_left {k a : ℕ} (x : Word k) (i : Fin k) (hi : k-a ≤ i.val) :
    readL (sendL k a x) i = x i := by
  have ht : i.val-(k-a) < a := by have := i.isLt; omega
  have he : k-a+(i.val-(k-a)) = i.val := by omega
  simp [readL,sendL,ht,he,i.isLt]

theorem read_right {k b : ℕ} (y : Word k) (i : Fin k) (hi : i.val < b) :
    readR (sendR k b y) i = y i := by simp [readR,sendR,hi,i.isLt]

theorem rot_val {k : ℕ} (i : Fin k) (t : ℕ) (small : i.val+t < k) :
    ((finRotate k ^ t) i).val = i.val+t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have old := ih (by omega)
    have ne : ((finRotate k ^ t) i).val + 1 < k := by omega
    rw [pow_succ',Equiv.Perm.mul_apply,finRotate_apply,Fin.val_add_one_of_lt' ne,old]
    omega

def testSide {k : ℕ} (S : Finset (Fin k)) (t : ℕ) (x y : Word k) :=
  decide (((hits t x y) ∩ S).card % 2 = 1)

theorem parity {k : ℕ} (d : Finset (Fin k)) (t : ℕ) (x y : Word k) :
    xor (testSide d t x y) (testSide dᶜ t x y) = target t x y := by
  let H := hits t x y
  have ea : H ∩ d = H.filter (· ∈ d) := by ext i; simp
  have eb : H ∩ dᶜ = H.filter (· ∉ d) := by ext i; simp
  change xor (decide ((H ∩ d).card % 2 = 1)) (decide ((H ∩ dᶜ).card % 2 = 1)) = decide (H.card % 2 = 1)
  rw [ea,eb,←Finset.card_filter_add_card_filter_not (s:=H) (fun i => i ∈ d)]
  generalize (H.filter (· ∈ d)).card = u
  generalize (H.filter (· ∉ d)).card = v
  by_cases hu : u % 2 = 1 <;> by_cases hv : v % 2 = 1 <;> simp [hu,hv] <;> omega

theorem safe {k a b t : ℕ}
    (covered : ∀ i : Fin k, i.val < k-a → ((finRotate k ^ t) i).val < b) :
    Exact (sendL k a) (sendR k b) t := by
  let D := Finset.univ.filter (fun i : Fin k => i.val < k-a)
  refine ⟨fun x v => testSide D t x (readR v),fun y u => testSide Dᶜ t (readL u) y,?_⟩
  intro x y
  have left : hits t x (readR (sendR k b y)) ∩ D = hits t x y ∩ D := by
    ext i
    by_cases hi : i.val < k-a
    · simp [hits,D,hi,read_right y _ (covered i hi)]
    · simp [D,hi]
  have right : hits t (readL (sendL k a x)) y ∩ Dᶜ = hits t x y ∩ Dᶜ := by
    ext i
    by_cases hi : i.val < k-a
    · have hn : ¬ k ≤ i.val + a := by omega
      simp [D,hn]
    · simp [hits,D,read_left (a:=a) x i (by omega)]
  simpa only [testSide,left,right] using parity D t x y

theorem exact_prefix {k a b h : ℕ} (budget : k+h ≤ a+b+1) :
    ∀ t < h, Exact (sendL k a) (sendR k b) t := by
  intro t ht
  apply safe
  intro i hi
  by_cases big : k ≤ b
  · exact lt_of_lt_of_le ((finRotate k ^ t) i).isLt big
  have small : i.val+t < k := by omega
  rw [rot_val i t small]
  omega

def spike {k : ℕ} (i : Fin k) : Word k := fun l => decide (l=i)

theorem sharp {k a b : ℕ} (ha : a<k) (hb : b<k) (hab : k≤a+b) :
    let h := a+b+1-k
    (∀ t<h, Exact (sendL k a) (sendR k b) t) ∧ ¬Exact (sendL k a) (sendR k b) h := by
  let h := a+b+1-k
  let i : Fin k := ⟨k-a-1,by omega⟩
  let j : Fin k := ⟨b,hb⟩
  have hi : i.val = k-a-1 := rfl
  have hj : j.val = b := rfl
  have eqj : i.val+h = j.val := by dsimp [h,i,j]; omega
  have turn : (finRotate k ^ h) i = j := Fin.ext ((rot_val i h (by omega)).trans eqj)
  let z : Word k := fun _ => false
  have hl : sendL k a (spike i) = sendL k a z := by
    apply (pack a).congr_arg
    funext l
    split
    · rename_i hh
      have hn : (⟨k-a+l.val,hh⟩ : Fin k) ≠ i := by
        intro he
        have := congrArg Fin.val he
        dsimp at this
        omega
      simp [spike,z,hn]
    · rfl
  have hr : sendR k b (spike j) = sendR k b z := by
    apply (pack b).congr_arg
    funext l
    split
    · rename_i hh
      have hn : (⟨l.val,hh⟩ : Fin k) ≠ j := by
        intro he
        have := congrArg Fin.val he
        dsimp at this
        have := l.isLt
        omega
      simp [spike,z,hn]
    · rfl
  have single : hits h (spike i) (spike j) = {i} := by
    ext l
    by_cases e : l=i <;> simp [hits,spike,e,turn]
  refine ⟨exact_prefix (by omega),?_⟩
  intro ⟨p,q,good⟩
  have e00 := good z z
  have e01 := good z (spike j)
  have e10 := good (spike i) z
  have e11 := good (spike i) (spike j)
  rw [hl,hr] at e11
  rw [hl] at e10
  rw [hr] at e01
  change _ = target h (spike i) (spike j) at e11
  rw [target,single] at e11
  rw [Finset.card_singleton] at e11
  simp [target,hits,z] at e00 e01 e10
  revert e00 e01 e10 e11
  cases p z (sendR k b z) <;> cases p (spike i) (sendR k b z) <;>
    cases q z (sendL k a z) <;> cases q (spike j) (sendL k a z) <;> decide

end
end CyclicCoord3182

namespace CyclicMessages3182
open scoped BigOperators
noncomputable section

def bit : Bool ≃ F where
  toFun b := if b then 1 else 0
  invFun z := z == 1
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def word {k : ℕ} : (Fin k → Bool) ≃ Vec k := Equiv.piCongrRight (fun _ => bit)

theorem xor_bit (a b : Bool) : bit (xor a b) = bit a + bit b := by
  cases a <;> cases b <;> decide +kernel

def twist {k : ℕ} (π : Equiv.Perm (Fin k)) : Vec k →ₗ[F] Vec k →ₗ[F] F where
  toFun x :=
    { toFun := fun y => ∑ i, x i * y (π i)
      map_add' := fun y z => by simp [Pi.add_apply,mul_add,Finset.sum_add_distrib]
      map_smul' := fun c y => by
        change (∑ i, x i * (c * y (π i))) = c * ∑ i, x i * y (π i)
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ => by ring) }
  map_add' x z := by
    apply LinearMap.ext
    intro y
    change (∑ i, (x i+z i)*y (π i)) = (∑ i, x i * y (π i)) + ∑ i, z i*y (π i)
    simp [add_mul,Finset.sum_add_distrib]
  map_smul' c x := by
    apply LinearMap.ext
    intro y
    change (∑ i, (c*x i)*y (π i)) = c * ∑ i, x i*y (π i)
    simp [Finset.mul_sum,mul_assoc]

theorem bit_target {k : ℕ} (t : ℕ) (x y : Fin k → Bool) :
    bit (CyclicCoord3182.target t x y) = twist (finRotate k ^ t) (word x) (word y) := by
  let H := CyclicCoord3182.hits t x y
  have count (n : ℕ) : bit (decide (n % 2=1)) = (n : F) := by
    rw [← ZMod.natCast_mod n 2]
    rcases (show n % 2=0 ∨ n % 2=1 by omega) with h|h <;> simp [h,bit]
  change bit (decide (H.card % 2=1)) = ∑ i, bit (x i)*bit (y ((finRotate k ^ t) i))
  rw [count]
  change ((Finset.univ.filter (fun i => x i = true ∧ y ((finRotate k ^ t) i) = true)).card : F) = _
  rw [Finset.natCast_card_filter]
  apply Finset.sum_congr rfl
  intro i _
  cases x i <;> cases y ((finRotate k ^ t) i) <;> simp [bit]

/-- The exact public-rotation condition on Boolean words is precisely
    perpendicularity for the hidden spans in binary vector space. -/
theorem bits_exact_iff {k a b : ℕ} (L : (Fin k → Bool) → Fin (2^a)) (R : (Fin k → Bool) → Fin (2^b)) (t : ℕ) :
    CyclicCoord3182.Exact L R t ↔
      ∀ u ∈ hidden (L ∘ word.symm), ∀ v ∈ hidden (R ∘ word.symm),
        (∑ i, u i * v ((finRotate k ^ t) i)) = 0 := by
  let π := finRotate k ^ t
  change _ ↔ ∀ u ∈ hidden (L ∘ word.symm), ∀ v ∈ hidden (R ∘ word.symm), twist π u v = 0
  rw [← field_exact_iff]
  constructor
  · rintro ⟨p,q,correct⟩
    refine ⟨fun x m => bit (p (word.symm x) m),fun y m => bit (q (word.symm y) m),?_⟩
    intro x y
    have h := congrArg bit (correct (word.symm x) (word.symm y))
    simpa only [xor_bit,bit_target,Equiv.apply_symm_apply,Function.comp_apply,π] using h
  · rintro ⟨p,q,correct⟩
    refine ⟨fun x m => bit.symm (p (word x) m),fun y m => bit.symm (q (word y) m),?_⟩
    intro x y
    apply bit.injective
    rw [xor_bit,bit_target,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    simpa only [Function.comp_apply,Equiv.symm_apply_apply,π] using correct (word x) (word y)

theorem bool_labels {k a : ℕ} (U : Submodule F (Vec k)) (h : k ≤ a + Module.finrank F U) :
    ∃ L : (Fin k → Bool) → Fin (2^a), hidden (L ∘ word.symm) = U := by
  obtain ⟨f,eq⟩ := labels U h
  refine ⟨f ∘ word,?_⟩
  have same : (f ∘ word) ∘ word.symm = f := by funext x; simp
  rw [same,eq]

end
end CyclicMessages3182

namespace CyclicOrth3182
noncomputable section
abbrev K := ZMod 2
abbrev Vec (k : ℕ) := Fin k → K
abbrev Space (k : ℕ) := Submodule K (Vec k)

def perp {k : ℕ} (S : Space k) : Space k :=
  S.dualAnnihilator.comap (Pi.basisFun K (Fin k)).toDualEquiv.toLinearMap

theorem pair {k : ℕ} (x y : Vec k) :
    (Pi.basisFun K (Fin k)).toDualEquiv x y = ∑ i, x i * y i := by
  let b := Pi.basisFun K (Fin k)
  change (b.toDual x) y = _
  conv_lhs => rw [← b.sum_repr y]
  simp only [map_sum,map_smul,b.toDual_apply_left,smul_eq_mul]
  simp [b,mul_comm]

theorem mem_perp {k : ℕ} (S : Space k) (x : Vec k) :
    x ∈ perp S ↔ ∀ y ∈ S, ∑ i, x i * y i = 0 := by
  change (Pi.basisFun K (Fin k)).toDualEquiv x ∈ S.dualAnnihilator ↔ _
  simp only [Submodule.mem_dualAnnihilator,pair]

theorem dim_perp {k : ℕ} (S : Space k) :
    Module.finrank K S + Module.finrank K (perp S) = k := by
  let e := (Pi.basisFun K (Fin k)).toDualEquiv
  have hd := (e.submoduleMap (perp S)).finrank_eq
  have he : (perp S).map e.toLinearMap = S.dualAnnihilator := by
    exact Submodule.map_comap_eq_of_surjective e.surjective _
  rw [he] at hd
  rw [hd]
  simpa [Vec] using Subspace.finrank_add_finrank_dualAnnihilator_eq S

end
end CyclicOrth3182

namespace PathSwapMenu

open scoped BigOperators

variable {I K : Type*} [Fintype I] [DecidableEq I] [Field K]

def dot (x y : I → K) : K := ∑ k, x k * y k

/-- A single coordinate transposition changes the dot product by one product. -/
theorem dot_sub_swap (x y : I → K) (i j : I) :
    dot x y - dot x (fun k => y (Equiv.swap i j k)) = (x i-x j)*(y i-y j) := by
  classical
  by_cases same : i=j
  · subst j; simp [dot]
  let f (k : I) := x k*y k - x k*y (Equiv.swap i j k)
  have support : (∑ k : I, f k) = ∑ k ∈ ({i,j} : Finset I), f k := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro k _ h
    have ki : k ≠ i := fun e => h (by simp [e])
    have kj : k ≠ j := fun e => h (by simp [e])
    simp [f,Equiv.swap_apply_of_ne_of_ne ki kj]
  rw [dot,dot,← Finset.sum_sub_distrib]
  change (∑ k : I, f k) = _
  rw [support]
  simp [same,f]
  ring

/-- A menu fixes the pairing of two arbitrary families of words if and only
    if its edges can be split into left-flat and right-flat edges. This applies
    in particular to the spans of equal-message differences over `ZMod 2`. -/
theorem split_swaps (G : Finset (I × I)) (U V : Set (I → K)) :
    (∀ e ∈ G, ∀ x ∈ U, ∀ y ∈ V, dot x y = dot x (fun k => y (Equiv.swap e.1 e.2 k))) ↔
      ∃ D ⊆ G, (∀ x ∈ U, ∀ e ∈ D, x e.1 = x e.2) ∧
        (∀ y ∈ V, ∀ e ∈ G \ D, y e.1 = y e.2) := by
  classical
  constructor
  · intro fixed
    let D := G.filter (fun e => ∀ x ∈ U, x e.1 = x e.2)
    refine ⟨D,Finset.filter_subset _ _,fun x hx e he => (Finset.mem_filter.mp he).2 x hx,?_⟩
    intro y hy e he
    obtain ⟨eg,ed⟩ := Finset.mem_sdiff.mp he
    by_contra neq
    apply ed
    refine Finset.mem_filter.mpr ⟨eg,?_⟩
    intro x hx
    have h := dot_sub_swap x y e.1 e.2
    rw [fixed e eg x hx y hy, sub_self] at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_right (sub_ne_zero.mpr neq))
  · rintro ⟨D,_,left,right⟩ e he x hx y hy
    apply sub_eq_zero.mp
    rw [dot_sub_swap]
    by_cases hd : e ∈ D
    · simp [left x hx e hd]
    · simp [right y hy e (Finset.mem_sdiff.mpr ⟨he,hd⟩)]

end PathSwapMenu

namespace SwapAlgebra3198
open CyclicMessages3182
open CyclicOrth3182 (perp mem_perp dim_perp)
open scoped BigOperators
noncomputable section

abbrev Word (k : ℕ) := Fin k → Bool
abbrev Space (k : ℕ) := Submodule F (Vec k)

def target {k : ℕ} (π : Equiv.Perm (Fin k)) (x y : Word k) : Bool :=
  decide (((Finset.univ.filter (fun i => x i = true ∧ y (π i) = true)).card % 2) = 1)

def Exact {k a b : ℕ} (L : Word k → Fin (2^a)) (R : Word k → Fin (2^b))
    (π : Equiv.Perm (Fin k)) : Prop :=
  ∃ (p : Word k → Fin (2^b) → Bool) (q : Word k → Fin (2^a) → Bool),
    ∀ x y, xor (p x (R y)) (q y (L x)) = target π x y

theorem target_bit {k : ℕ} (π : Equiv.Perm (Fin k)) (x y : Word k) :
    bit (target π x y) = twist π (word x) (word y) := by
  simpa [target,CyclicCoord3182.target,CyclicCoord3182.hits,twist,word]
    using bit_target 0 x (fun i => y (π i))

abbrev H {k : ℕ} {A : Type} (L : Word k → A) := hidden (L ∘ word.symm)

theorem exact_iff {k a b : ℕ} (L : Word k → Fin (2^a)) (R : Word k → Fin (2^b))
    (π : Equiv.Perm (Fin k)) :
    Exact L R π ↔ ∀ u ∈ H L, ∀ v ∈ H R, (∑ i, u i * v (π i)) = 0 := by
  change _ ↔ ∀ u ∈ H L, ∀ v ∈ H R, twist π u v = 0
  rw [← field_exact_iff]
  constructor
  · rintro ⟨p,q,ok⟩
    refine ⟨fun x m => bit (p (word.symm x) m),fun y m => bit (q (word.symm y) m),?_⟩
    intro x y
    have h := congrArg bit (ok (word.symm x) (word.symm y))
    simpa only [xor_bit,target_bit,Equiv.apply_symm_apply,Function.comp_apply] using h
  · rintro ⟨p,q,ok⟩
    refine ⟨fun x m => bit.symm (p (word x) m),fun y m => bit.symm (q (word y) m),?_⟩
    intro x y
    apply bit.injective
    rw [xor_bit,target_bit,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    simpa only [Function.comp_apply,Equiv.symm_apply_apply] using ok (word x) (word y)

theorem optimal {k a b : ℕ} (L : Word k → Fin (2^a)) (R : Word k → Fin (2^b))
    (budget : a+b=k) (base : Exact L R 1) :
    Module.finrank F (H L) = b ∧ Module.finrank F (H R) = a ∧
    H L = perp (H R) ∧ H R = perp (H L) := by
  have z := (exact_iff L R 1).1 base
  have hl : H L ≤ perp (H R) := fun x hx => (mem_perp _ _).2 (z x hx)
  have hr : H R ≤ perp (H L) := by
    intro y hy
    apply (mem_perp _ _).2
    intro x hx
    simpa only [mul_comm,Equiv.Perm.one_apply] using z x hx y hy
  have dL := dim_hidden (L ∘ word.symm)
  have dR := dim_hidden (R ∘ word.symm)
  change k ≤ a + Module.finrank F (H L) at dL
  change k ≤ b + Module.finrank F (H R) at dR
  have hl' := Submodule.finrank_mono hl
  have ldim : Module.finrank F (H R) + Module.finrank F (perp (H R)) = k := dim_perp _
  have rdim : Module.finrank F (H L) + Module.finrank F (perp (H L)) = k := dim_perp _
  have arith (u v pu pv : ℕ) (h₁ : k ≤ a+u) (h₂ : k ≤ b+v) (h₃ : u ≤ pv)
      (h₄ : v+pv=k) (h₅ : u+pu=k) : u=b ∧ v=a ∧ pv≤u ∧ pu≤v := by omega
  obtain ⟨ub,va,pv,pu⟩ := arith (Module.finrank F (H L)) (Module.finrank F (H R))
    (Module.finrank F (perp (H L))) (Module.finrank F (perp (H R))) dL dR hl' ldim rdim
  exact ⟨ub,va,Submodule.eq_of_le_of_finrank_le hl pv,Submodule.eq_of_le_of_finrank_le hr pu⟩

def rootVec {k : ℕ} (i j : Fin k) : Vec k := Pi.single i 1 - Pi.single j 1

theorem root_dot {k : ℕ} (i j : Fin k) (x : Vec k) :
    (∑ t, rootVec i j t * x t) = x i - x j := by
  simp only [rootVec,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]
  simp [Pi.single_apply]

theorem root_perp {k : ℕ} (S : Space k) (i j : Fin k) :
    rootVec i j ∈ perp S ↔ ∀ x ∈ S, x i = x j := by
  simp only [mem_perp,root_dot,sub_eq_zero]

theorem swap_exact {k a b : ℕ} (L : Word k → Fin (2^a)) (R : Word k → Fin (2^b))
    (budget : a+b=k) (base : Exact L R 1) (i j : Fin k) :
    Exact L R (Equiv.swap i j) ↔ rootVec i j ∈ H L ∨ rootVec i j ∈ H R := by
  obtain ⟨_,_,hl,hr⟩ := optimal L R budget base
  have rl : rootVec i j ∈ H L ↔ ∀ v ∈ H R, v i = v j := by rw [hl,root_perp]
  have rr : rootVec i j ∈ H R ↔ ∀ u ∈ H L, u i = u j := by rw [hr,root_perp]
  rw [rl,rr,exact_iff]
  have orig := (exact_iff L R 1).1 base
  have eq (u v : Vec k) (hu : u ∈ H L) (hv : v ∈ H R) :
      -(∑ t, u t * v (Equiv.swap i j t)) = (u i-u j)*(v i-v j) := by
    have h := PathSwapMenu.dot_sub_swap u v i j
    change (∑ t, u t*v t) - (∑ t, u t*v (Equiv.swap i j t)) = _ at h
    have z : (∑ t, u t * v t) = 0 := orig u hu v hv
    simpa only [z,zero_sub] using h
  constructor
  · intro zero
    by_cases flat : ∀ v ∈ H R, v i = v j
    · exact Or.inl flat
    · push Not at flat
      obtain ⟨v,hv,ne⟩ := flat
      right
      intro u hu
      have h := eq u v hu hv
      rw [zero u hu v hv,neg_zero] at h
      exact sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_right (sub_ne_zero.mpr ne))
  · intro flat u hu v hv
    have h := eq u v hu hv
    rcases flat with f|f
    · simpa [f v hv] using h
    · simpa [f u hu] using h

theorem target_swap {k : ℕ} (i j : Fin k) (x y : Word k) :
    target (Equiv.swap i j) x y = xor (target 1 x y)
      ((xor (x i) (x j)) && (xor (y i) (y j))) := by
  have band : ∀ a b : Bool, bit (a && b) = bit a * bit b := by decide +kernel
  have subeq : ∀ a b : F, a - b = a + b := by decide +kernel
  have undo : ∀ a b c : F, a-b=c → b=a+c := by decide +kernel
  apply bit.injective
  rw [xor_bit,band,xor_bit,xor_bit,target_bit,target_bit]
  apply undo
  have h := PathSwapMenu.dot_sub_swap (word x) (word y) i j
  simpa only [subeq,PathSwapMenu.dot,twist,word,Equiv.Perm.one_apply,Equiv.piCongrRight_apply,
    LinearMap.coe_mk,AddHom.coe_mk,Pi.map_apply] using h

end
end SwapAlgebra3198

namespace SwapProvider3198
open SwapGraphTransfer3198 SwapCombine3198 PairBlocks3198
open scoped Classical
noncomputable section

def ProtocolFacts (k a b : ℕ) :=
  (∀ (L : W k → Code a) (R : W k → Code b), WordExact SwapAlgebra3198.target L R 1 →
      ∃ label : Fin k → Fin k,
        (∀ i j, WordExact SwapAlgebra3198.target L R (Equiv.swap i j) ↔ label i=label j) ∧
        ∀ z, (fiber label z).card ≤ max a b+1) ∧
  (∀ (L : W k → Code a) (R : W k → Code b), WordExact SwapAlgebra3198.target L R 1 →
      ∀ i j, ¬WordExact SwapAlgebra3198.target L R (Equiv.swap i j) →
      ∀ p q, 4^k ≤ 4*wordErr SwapAlgebra3198.target L R (Equiv.swap i j) p q) ∧
  (∀ (L : W k → Code a) (R : W k → Code b), WordExact SwapAlgebra3198.target L R 1 →
      ∀ i j, ¬WordExact SwapAlgebra3198.target L R (Equiv.swap i j) →
      ∃ p q, 4^k = 4*wordErr SwapAlgebra3198.target L R (Equiv.swap i j) p q) ∧
  ∃ (L : W k → Code a) (R : W k → Code b), WordExact SwapAlgebra3198.target L R 1 ∧
    wordBad SwapAlgebra3198.target L R = (max a b+1)*(min a b-1)

end
end SwapProvider3198

namespace SwapAlgebra3198
open CyclicMessages3182
open CyclicOrth3182 (perp mem_perp)
open scoped BigOperators
noncomputable section

theorem root_flip {k : ℕ} (S : Space k) (i j : Fin k) :
    rootVec i j ∈ S ↔ rootVec j i ∈ S := by
  constructor <;> intro h <;> simpa only [rootVec,neg_sub] using S.neg_mem h

theorem root_next {k : ℕ} {S : Space k} {i j t : Fin k}
    (h : rootVec i j ∈ S) (g : rootVec j t ∈ S) : rootVec i t ∈ S := by
  simpa only [rootVec,sub_add_sub_cancel] using S.add_mem h g

theorem root_conflict {k : ℕ} {U V : Space k} (uv : U ≤ perp V)
    {i j t : Fin k} (ij : i ≠ j) (jt : j ≠ t) (it : i ≠ t)
    (h : rootVec i j ∈ U) (g : rootVec j t ∈ V) : False := by
  have bad := (root_perp V i j).mp (uv h) (rootVec j t) g
  simp [rootVec,Pi.single_apply,ij,ij.symm,jt,jt.symm,it,it.symm] at bad

def related {k : ℕ} (U V : Space k) (i j : Fin k) := rootVec i j ∈ U ∨ rootVec i j ∈ V

theorem related_refl {k : ℕ} (U V : Space k) (i : Fin k) : related U V i i :=
  Or.inl (by simp [rootVec])

theorem related_symm {k : ℕ} {U V : Space k} {i j : Fin k} (h : related U V i j) :
    related U V j i := h.imp (root_flip _ _ _).mp (root_flip _ _ _).mp

theorem related_trans {k : ℕ} {U V : Space k} (uv : U ≤ perp V) (vu : V ≤ perp U)
    {i j t : Fin k} (p : related U V i j) (q : related U V j t) : related U V i t := by
  by_cases ij : i = j
  · simpa [ij] using q
  by_cases jt : j = t
  · simpa [jt] using p
  by_cases it : i = t
  · simpa [it] using related_refl U V t
  rcases p with p|p <;> rcases q with q|q
  · exact Or.inl (root_next p q)
  · exact (root_conflict uv ij jt it p q).elim
  · exact (root_conflict vu ij jt it p q).elim
  · exact Or.inr (root_next p q)

theorem star_card {k : ℕ} (U : Space k) (D : Finset (Fin k)) (z : Fin k)
    (star : ∀ i ∈ D, rootVec i z ∈ U) : D.card ≤ Module.finrank F U + 1 := by
  classical
  let T := D.erase z
  let f (i : T) : U := ⟨rootVec i.val z,star i (Finset.mem_of_mem_erase i.property)⟩
  have lin : LinearIndependent F f := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    have eq := congrArg (fun v : U => v.val i.val) hc
    have ev : ∀ j : T, (f j).val i.val = if j=i then 1 else 0 := by
      intro j
      have iz : i.val ≠ z := (Finset.mem_erase.mp i.property).1
      by_cases ji : j = i
      · subst j; simp [f,rootVec,iz]
      · have diff : j.val ≠ i.val := fun same => ji (Subtype.ext same)
        simp [f,rootVec,ji,diff.symm,iz]
    simpa [Submodule.coe_sum,Finset.sum_apply,Pi.smul_apply,ev,mul_ite] using eq
  have size := lin.fintype_card_le_finrank
  rw [Fintype.card_coe] at size
  by_cases hz : z ∈ D
  · have rem := Finset.card_erase_add_one hz
    change (D.erase z).card ≤ Module.finrank F U at size
    omega
  · simpa [T,Finset.erase_eq_of_notMem hz] using size.trans (Nat.le_succ _)

theorem clique_bound {k : ℕ} (U V : Space k) (uv : U ≤ perp V)
    (D : Finset (Fin k)) (clique : ∀ i ∈ D, ∀ j ∈ D, related U V i j) :
    D.card ≤ max (Module.finrank F U) (Module.finrank F V) + 1 := by
  classical
  by_cases nz : D.Nonempty
  · obtain ⟨z,hz⟩ := nz
    by_cases all : ∀ i ∈ D, rootVec i z ∈ V
    · exact (star_card V D z all).trans (Nat.add_le_add_right (le_max_right ..) _)
    · push Not at all
      obtain ⟨p,hp,notV⟩ := all
      have inU : rootVec p z ∈ U := (clique p hp z hz).resolve_right notV
      have pz : p ≠ z := by rintro rfl; exact notV (by simp [rootVec])
      apply (star_card U D z ?_).trans (Nat.add_le_add_right (le_max_left ..) _)
      intro i hi
      by_cases pi : p = i
      · simpa [← pi] using inU
      by_cases zi : z = i
      · simp [← zi,rootVec]
      rcases clique i hi z hz with h|h
      · exact h
      · exact (root_conflict uv pz zi pi inU ((root_flip _ _ _).mp h)).elim
  · simp [Finset.not_nonempty_iff_eq_empty.mp nz]

theorem classes {k a b : ℕ} (L : Word k → Fin (2^a)) (R : Word k → Fin (2^b))
    (budget : a+b=k) (base : Exact L R 1) :
    ∃ label : Fin k → Fin k, (∀ i j, Exact L R (Equiv.swap i j) ↔ label i = label j) ∧
      ∀ z, (Finset.univ.filter (fun i : Fin k => label i = z)).card ≤ max a b + 1 := by
  classical
  obtain ⟨dl,dr,uv,vu⟩ := optimal L R budget base
  let s : Setoid (Fin k) := ⟨related (H L) (H R),
    ⟨related_refl _ _,fun p => related_symm p,fun p q => related_trans uv.le vu.le p q⟩⟩
  let label (i : Fin k) := (Quotient.mk s i).out
  have same (i j) : related (H L) (H R) i j ↔ label i = label j := by
    change s.r i j ↔ (Quotient.mk s i).out = (Quotient.mk s j).out
    exact ⟨fun h => congrArg Quotient.out (Quotient.sound h),
      fun h => Quotient.exact ((Quotient.out_eq _).symm.trans ((congrArg (Quotient.mk s) h).trans (Quotient.out_eq _)))⟩
  refine ⟨label,fun i j => (swap_exact L R budget base i j).trans (same i j),?_⟩
  intro z
  have card := clique_bound (H L) (H R) uv.le (Finset.univ.filter (fun i => label i = z)) (by
    intro i hi j hj
    exact (same i j).2 ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm))
  simpa only [dl,dr,max_comm b a] using card

end
end SwapAlgebra3198

namespace SwapErrors3198
open CyclicMessages3182 SwapAlgebra3198
open scoped BigOperators Classical
noncomputable section

def Err {k a b : ℕ} (L : Word k → Fin (2^a)) (R : Word k → Fin (2^b))
    (p : Word k → Fin (2^b) → Bool) (q : Word k → Fin (2^a) → Bool)
    (π : Equiv.Perm (Fin k)) :=
  (Finset.univ.filter (fun xy : Word k × Word k =>
    xor (p xy.1 (R xy.2)) (q xy.2 (L xy.1)) ≠ target π xy.1 xy.2)).card

private theorem saturated {k a : ℕ} (L : Vec k → Fin (2^a))
    (dim : a + Module.finrank F (hidden L) = k) {x y : Vec k} (diff : x-y ∈ hidden L) : L x = L y := by
  classical
  let U := hidden L
  let _ := Fintype.ofFinite (Vec k ⧸ U)
  let g (m : Fin (2^a)) := U.mkQ (Function.invFun L m)
  have point (v : Vec k) : g (L v) = U.mkQ v :=
    (Submodule.Quotient.eq U).mpr (sub_mem L _ _ Function.apply_invFun_apply)
  have sur : Function.Surjective g := by
    intro z
    obtain ⟨v,rfl⟩ := U.mkQ_surjective z
    exact ⟨L v,point v⟩
  have rank := U.finrank_quotient_add_finrank
  have norm : Module.finrank F (Vec k) = k := by simp [Vec]
  change a + Module.finrank F U = k at dim
  have D : Module.finrank F (Vec k ⧸ U) = a := by omega
  have size : Fintype.card (Fin (2^a)) = Fintype.card (Vec k ⧸ U) := by
    rw [Module.card_eq_pow_finrank (K:=F) (V:=Vec k ⧸ U),D]
    simp [F]
  apply ((Fintype.bijective_iff_surjective_and_card g).2 ⟨sur,size⟩).1
  rw [point,point]
  exact (Submodule.Quotient.eq U).mpr diff

private def parity {k : ℕ} (i j : Fin k) (x : Word k) := xor (x i) (x j)

private def slide {k : ℕ} (u : Vec k) : Equiv.Perm (Word k) :=
  word.trans ((Equiv.addRight u).trans word.symm)

private theorem slide_parity {k : ℕ} (i j : Fin k) (u : Vec k) (hne : u i ≠ u j) (x : Word k) :
    parity i j (slide u x) = !(parity i j x) := by
  have bits : ∀ (a b : Bool) (c d : F), c ≠ d →
      xor (bit.symm (bit a+c)) (bit.symm (bit b+d)) = !(xor a b) := by decide +kernel
  exact bits _ _ _ _ hne

private theorem slide_label {k a : ℕ} (L : Word k → Fin (2^a))
    (dim : a + Module.finrank F (H L) = k) (u : Vec k) (hu : u ∈ H L) (x : Word k) :
    L (slide u x) = L x := by
  have m : (word x + u) - word x ∈ H L := by simpa using hu
  have eq := saturated (L ∘ word.symm) dim m
  simpa [slide] using eq

private theorem moves {k a b : ℕ} (L : Word k → Fin (2^a)) (R : Word k → Fin (2^b))
    (budget : a+b=k) (base : Exact L R 1) (i j : Fin k) (bad : ¬ Exact L R (Equiv.swap i j)) :
    ∃ (l r : Equiv.Perm (Word k)),
      (∀ x, L (l x) = L x) ∧ (∀ y, R (r y) = R y) ∧
      (∀ x, parity i j (l x) = !(parity i j x)) ∧ (∀ y, parity i j (r y) = !(parity i j y)) := by
  obtain ⟨dl,dr,hl,hr⟩ := optimal L R budget base
  have nl : ¬ rootVec i j ∈ H L := fun h => bad ((swap_exact L R budget base i j).2 (Or.inl h))
  have nr : ¬ rootVec i j ∈ H R := fun h => bad ((swap_exact L R budget base i j).2 (Or.inr h))
  rw [hl,root_perp] at nl
  rw [hr,root_perp] at nr
  push Not at nr nl
  obtain ⟨u,hu,nu⟩ := nr
  obtain ⟨v,hv,nv⟩ := nl
  exact ⟨slide u,slide v,slide_label L (by omega) u hu,slide_label R (by omega) v hv,
    slide_parity i j u nu,slide_parity i j v nv⟩

private def loss (a b : Bool) : ℕ := if a ≠ b then 1 else 0

private theorem four_sums {X : Type} [Fintype X] (l r : Equiv.Perm X) (d : X → X → ℕ) :
    (∑ z : X × X, (d z.1 z.2 + d (l z.1) z.2 + d z.1 (r z.2) + d (l z.1) (r z.2))) =
      4*(∑ z : X × X, d z.1 z.2) := by
  let g (z : X × X) := d z.1 z.2
  have sl := (l.prodCongr (Equiv.refl X)).sum_comp g
  have sr := ((Equiv.refl X).prodCongr r).sum_comp g
  have sb := (l.prodCongr r).sum_comp g
  simp only [Finset.sum_add_distrib]
  change _ + (∑ z, g ((l.prodCongr (Equiv.refl X)) z)) +
    (∑ z, g (((Equiv.refl X).prodCongr r) z)) + (∑ z, g ((l.prodCongr r) z)) = 4 * ∑ z, g z
  rw [sl,sr,sb]
  ring

private theorem err_sum {k a b : ℕ} (L : Word k → Fin (2^a)) (R : Word k → Fin (2^b))
    (p : Word k → Fin (2^b) → Bool) (q : Word k → Fin (2^a) → Bool) (π : Equiv.Perm (Fin k)) :
    Err L R p q π = ∑ z : Word k × Word k,
      loss (xor (p z.1 (R z.2)) (q z.2 (L z.1))) (target π z.1 z.2) := by
  unfold Err loss
  rw [Finset.card_filter]

private theorem residual : ∀ (p q p₀ q₀ a b : Bool),
    loss (xor p q) (xor (xor p₀ q₀) (a && b)) = loss (xor (xor p p₀) (xor q q₀)) (a && b) := by
  decide +kernel

private theorem product_lower : ∀ (p p' q q' a b : Bool),
    1 ≤ loss (xor p q) (a && b) + loss (xor p' q) (!a && b) +
        loss (xor p q') (a && !b) + loss (xor p' q') (!a && !b) := by decide +kernel

private theorem product_eq : ∀ a b : Bool,
    1 = loss false (a && b) + loss false (!a && b) +
         loss false (a && !b) + loss false (!a && !b) := by decide +kernel

theorem lower {k a b : ℕ} (L : Word k → Fin (2^a)) (R : Word k → Fin (2^b))
    (budget : a+b=k) (base : Exact L R 1) (i j : Fin k) (bad : ¬ Exact L R (Equiv.swap i j))
    (p : Word k → Fin (2^b) → Bool) (q : Word k → Fin (2^a) → Bool) :
    4^k ≤ 4*Err L R p q (Equiv.swap i j) := by
  obtain ⟨l,r,hl,hr,el,er⟩ := moves L R budget base i j bad
  obtain ⟨p₀,q₀,h₀⟩ := base
  let π := Equiv.swap i j
  let d (x y : Word k) := loss (xor (p x (R y)) (q y (L x))) (target π x y)
  have eq (x y : Word k) : d x y = loss
      (xor (xor (p x (R y)) (p₀ x (R y))) (xor (q y (L x)) (q₀ y (L x)))) (parity i j x && parity i j y) := by
    unfold d π
    rw [target_swap,←h₀]
    exact residual ..
  have pts (x y : Word k) : 1 ≤ d x y + d (l x) y + d x (r y) + d (l x) (r y) := by
    simp only [eq,hl,hr,el,er]
    exact product_lower ..
  have total := Finset.sum_le_sum (s:=Finset.univ) fun (z : Word k × Word k) _ => pts z.1 z.2
  rw [four_sums] at total
  rw [err_sum]
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,
    Fintype.card_fin,nsmul_eq_mul,mul_one,←mul_pow,Nat.cast_id,show 2*2=4 by decide,d,π] using total

theorem attainable {k a b : ℕ} (L : Word k → Fin (2^a)) (R : Word k → Fin (2^b))
    (budget : a+b=k) (base : Exact L R 1) (i j : Fin k) (bad : ¬ Exact L R (Equiv.swap i j)) :
    ∃ p q, 4^k = 4*Err L R p q (Equiv.swap i j) := by
  obtain ⟨l,r,_,_,el,er⟩ := moves L R budget base i j bad
  obtain ⟨p,q,h₀⟩ := base
  refine ⟨p,q,?_⟩
  let d (x y : Word k) := loss false (parity i j x && parity i j y)
  have pts (x y : Word k) : 1 = d x y + d (l x) y + d x (r y) + d (l x) (r y) := by
    simp only [d,el,er]
    exact product_eq ..
  have total := Finset.sum_congr (s₁:=Finset.univ) rfl fun (z : Word k × Word k) _ => pts z.1 z.2
  rw [four_sums] at total
  have err : Err L R p q (Equiv.swap i j) = ∑ z : Word k × Word k, d z.1 z.2 := by
    rw [err_sum]
    apply Finset.sum_congr rfl
    intro z _
    rw [target_swap,←h₀,residual]
    simp [d,parity]
  rw [err]
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,
    Fintype.card_fin,nsmul_eq_mul,mul_one,←mul_pow,Nat.cast_id,show 2*2=4 by decide] using total

end
end SwapErrors3198

namespace SwapFlat3198

open Finset Module CyclicOrth3182
open scoped Classical
noncomputable section

abbrev Out {k : ℕ} (S : Finset (Fin k)) := ↥(Sᶜ)
abbrev Bucket {k : ℕ} (S : Finset (Fin k)) := Option (Out S)
def bucket {k : ℕ} (S : Finset (Fin k)) (i : Fin k) : Bucket S :=
  if hi : i ∈ S then none else some ⟨i,mem_compl.mpr hi⟩

def expand {k : ℕ} (S : Finset (Fin k)) : (Bucket S → K) →ₗ[K] Vec k where
  toFun f i := f (bucket S i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def flat {k : ℕ} (S : Finset (Fin k)) := LinearMap.range (expand S)

theorem dim_flat {k : ℕ} {S : Finset (Fin k)} (nonempty : S.Nonempty) :
    finrank K (flat S) = (k-S.card)+1 := by
  have onto : Function.Surjective (bucket S) := by
    intro v
    cases v with
    | none => obtain ⟨i,hi⟩ := nonempty; exact ⟨i,by simp [bucket,hi]⟩
    | some i => exact ⟨i.val,by simp [bucket,mem_compl.mp i.property]⟩
  have inj : Function.Injective (expand S) := by
    intro f g eq
    funext v
    obtain ⟨i,rfl⟩ := onto v
    exact congrFun eq i
  rw [flat,LinearMap.finrank_range_of_inj inj]
  simp [Bucket,Out]

def delta {k : ℕ} (i j : Fin k) : Vec k := Pi.single i 1-Pi.single j 1

theorem delta_dot {k : ℕ} (i j : Fin k) (x : Vec k) :
    (∑ t, delta i j t * x t) = x i - x j := by
  simp only [delta,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]
  simp [Pi.single_apply,ite_mul]

theorem delta_orth {k : ℕ} {S : Finset (Fin k)} {i j : Fin k} (hi : i∈S) (hj : j∈S) :
    delta i j ∈ perp (flat S) := by
  apply (mem_perp _ _).mpr
  rintro v ⟨f,rfl⟩
  rw [delta_dot]
  simp [expand,bucket,hi,hj]

theorem delta_flat {k : ℕ} {S : Finset (Fin k)} {i j : Fin k} (hi : i∉S) (hj : j∉S) :
    delta i j ∈ flat S := by
  refine ⟨fun b => b.elim 0 (fun o => delta i j o.val),?_⟩
  funext t
  by_cases ht : t∈S
  · have nti : t ≠ i := by rintro rfl; exact hi ht
    have ntj : t ≠ j := by rintro rfl; exact hj ht
    simp [expand,bucket,ht,delta,Pi.single_apply,nti,ntj]
  · simp [expand,bucket,ht]

theorem delta_not_orth {k : ℕ} {S : Finset (Fin k)} {i j : Fin k} (hi : i∈S) (hj : j∉S) :
    delta i j ∉ perp (flat S) := by
  intro h
  let f : Bucket S → K := fun b => b.elim 1 (fun _ => 0)
  have eq := (mem_perp _ _).mp h (expand S f) ⟨f,rfl⟩
  rw [delta_dot] at eq
  simp [expand,bucket,hi,hj,f] at eq

theorem delta_not_flat {k : ℕ} {S : Finset (Fin k)} (large : 2≤S.card)
    {i j : Fin k} (hi : i∈S) (hj : j∉S) : delta i j ∉ flat S := by
  obtain ⟨t,ht,ti⟩ := Finset.exists_mem_ne (s := S) (a := i) (by omega)
  have ij : i ≠ j := by rintro rfl; exact hj hi
  have tj : t ≠ j := by rintro rfl; exact hj ht
  rintro ⟨f,eq⟩
  have const : expand S f i = expand S f t := by simp [expand,bucket,hi,ht]
  rw [eq] at const
  simp [delta,ij,ti,tj] at const

theorem space_swap {k : ℕ} {S : Finset (Fin k)} (large : 2≤S.card) (i j : Fin k) :
    (delta i j ∈ flat S ∨ delta i j ∈ perp (flat S)) ↔ (i∈S ↔ j∈S) := by
  by_cases hi : i∈S <;> by_cases hj : j∈S
  · exact ⟨fun _ => iff_of_true hi hj,fun _ => Or.inr (delta_orth hi hj)⟩
  · simp [hi,hj,delta_not_flat large hi hj,delta_not_orth hi hj]
  · have neg : delta i j = -delta j i := by simp [delta]
    rw [neg]
    simp [hi,hj,delta_not_flat large hj hi,delta_not_orth hj hi]
  · exact ⟨fun _ => iff_of_false hi hj,fun _ => Or.inl (delta_flat hi hj)⟩

def low (k m : ℕ) : Finset (Fin k) := univ.filter (fun i => i.val < m)
@[simp] theorem mem_low {k m : ℕ} {i : Fin k} : i∈low k m ↔ i.val < m := by simp [low]

theorem card_low {k m : ℕ} (hm : m≤k) : (low k m).card = m := by
  let e : ↥(low k m) ≃ Fin m :=
    { toFun := fun i => ⟨i.val.val,mem_low.mp i.property⟩
      invFun := fun i => ⟨⟨i.val,i.isLt.trans_le hm⟩,mem_low.mpr i.isLt⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_congr e

theorem bad_low {k m : ℕ} (hm : m ≤ k) (exactSwap : Fin k → Fin k → Prop)
    (works : ∀ i j, exactSwap i j ↔ (i∈low k m ↔ j∈low k m)) :
    ((univ.filter (fun p : Fin k × Fin k => p.1 < p.2)).filter
      (fun p => ¬ exactSwap p.1 p.2)).card = m*(k-m) := by
  classical
  let S := low k m
  have eq : ((univ.filter (fun p : Fin k × Fin k => p.1<p.2)).filter
      (fun p => ¬exactSwap p.1 p.2)) = S ×ˢ Sᶜ := by
    ext ⟨i,j⟩
    simp only [mem_filter,mem_univ,true_and,mem_product,mem_compl,S,works,mem_low,Fin.lt_def]
    omega
  rw [eq,card_product,Finset.card_compl,card_low hm,Fintype.card_fin]

end
end SwapFlat3198

namespace SwapAttain3198

open Finset Module SwapAlgebra3198
open CyclicMessages3182 (bool_labels F)
open CyclicOrth3182 (perp mem_perp dim_perp)
open SwapFlat3198 (flat low)
open scoped Classical
noncomputable section

private abbrev Bad {k a b : ℕ} (L : Word k → Fin (2^a)) (R : Word k → Fin (2^b)) :=
  ((PairBlocks3198.pairs k).filter (fun ij => ¬Exact L R (Equiv.swap ij.1 ij.2))).card

private theorem realise {k a b m : ℕ} (budget : a+b=k) (small : m ≤ k)
    (U V : Space k) (leftSize : k ≤ a + finrank F U) (rightSize : k ≤ b + finrank F V)
    (orth : ∀ u ∈ U, ∀ v ∈ V, ∑ i, u i * v i = 0)
    (swaps : ∀ i j, (rootVec i j ∈ U ∨ rootVec i j ∈ V) ↔ (i∈low k m ↔ j∈low k m)) :
    ∃ (L : Word k → Fin (2^a)) (R : Word k → Fin (2^b)), Exact L R 1 ∧ Bad L R=m*(k-m) := by
  obtain ⟨L,hl⟩ := bool_labels U leftSize
  obtain ⟨R,hr⟩ := bool_labels V rightSize
  change H L = U at hl
  change H R = V at hr
  have id : Exact L R 1 := by
    apply (exact_iff L R 1).mpr
    rw [hl,hr]
    exact orth
  refine ⟨L,R,id,SwapFlat3198.bad_low small (fun i j => Exact L R (Equiv.swap i j)) ?_⟩
  intro i j
  rw [swap_exact L R budget id,hl,hr]
  exact swaps i j

private theorem complete {k a b : ℕ} (full : k ≤ a ∨ k ≤ b) :
    ∃ (L : Word k → Fin (2^a)) (R : Word k → Fin (2^b)), ∀ π, Exact L R π := by
  rcases full with left|right
  · obtain ⟨L,hl⟩ := bool_labels (a:=a) (⊥ : Space k) (by simpa using left)
    change H L = ⊥ at hl
    let R : Word k → Fin (2^b) := fun _ => ⟨0,by positivity⟩
    refine ⟨L,R,fun π => (exact_iff L R π).mpr ?_⟩
    rw [hl]
    intro u hu v _
    rw [(Submodule.mem_bot F).mp hu]
    simp
  · obtain ⟨R,hr⟩ := bool_labels (a:=b) (⊥ : Space k) (by simpa using right)
    change H R = ⊥ at hr
    let L : Word k → Fin (2^a) := fun _ => ⟨0,by positivity⟩
    refine ⟨L,R,fun π => (exact_iff L R π).mpr ?_⟩
    rw [hr]
    intro u _ v hv
    rw [(Submodule.mem_bot F).mp hv]
    simp

theorem attain {k : ℕ} (hk : 2 ≤ k) (a b : ℕ) (budget : a+b=k) :
    ∃ (L : Word k → Fin (2^a)) (R : Word k → Fin (2^b)), Exact L R 1 ∧
      ((PairBlocks3198.pairs k).filter (fun ij => ¬Exact L R (Equiv.swap ij.1 ij.2))).card =
        (max a b+1)*(min a b-1) := by
  by_cases z : min a b=0
  · obtain ⟨L,R,all⟩ := complete (k:=k) (a:=a) (b:=b) (by omega)
    exact ⟨L,R,all 1,by simp [all,z]⟩
  let m := max a b + 1
  let S := low k m
  have bound : m ≤ k := by dsimp [m]; omega
  have card : S.card=m := SwapFlat3198.card_low bound
  have num : 2 ≤ S.card := by dsimp [m] at card; omega
  have nonempty : S.Nonempty := Finset.card_pos.mp (by omega)
  have df : finrank F (flat S) = min a b := by
    have f : finrank F (flat S) = (k-S.card)+1 := SwapFlat3198.dim_flat nonempty
    dsimp [m] at card
    omega
  have dp : finrank F (perp (flat S)) = max a b := by
    have d : finrank F (flat S) + finrank F (perp (flat S)) = k := dim_perp (flat S)
    omega
  have shape : m*(k-m) = (max a b+1)*(min a b-1) := by
    dsimp [m]
    congr 1
    omega
  rw [←shape]
  rcases le_total b a with order|order
  · refine realise (a:=a) (b:=b) budget bound (flat S) (perp (flat S)) ?_ ?_ ?_ ?_
    · rw [df,min_eq_right order]; omega
    · rw [dp,max_eq_left order]; omega
    · intro u hu v hv
      simpa only [mul_comm] using (mem_perp _ _).mp hv u hu
    · exact SwapFlat3198.space_swap num
  · refine realise (a:=a) (b:=b) budget bound (perp (flat S)) (flat S) ?_ ?_ ?_ ?_
    · rw [dp,max_eq_right order]; omega
    · rw [df,min_eq_left order]; omega
    · intro u hu v hv
      exact (mem_perp _ _).mp hu v hv
    · intro i j
      rw [or_comm]
      exact SwapFlat3198.space_swap num i j

end
end SwapAttain3198

namespace SwapProof3198
noncomputable section

theorem provide (k a b : ℕ) (hk : 2≤k) (budget : a+b=k) : SwapProvider3198.ProtocolFacts k a b := by
  refine ⟨fun L R base => SwapAlgebra3198.classes L R budget base,?_,?_,?_⟩
  · exact fun L R base i j fail p q => SwapErrors3198.lower L R budget base i j fail p q
  · exact fun L R base i j fail => SwapErrors3198.attainable L R budget base i j fail
  · exact SwapAttain3198.attain hk a b budget

end
end SwapProof3198

-- Graph construction adapted from 0xbaylo, open-goat/pequalnp-proofs PR #67825.
-- https://github.com/open-goat/pequalnp-proofs/pull/67825
-- Source commit 1a8966ba4c00899ea558bc1c7f8745920fe10f99. Apache License 2.0.
-- This extract keeps the permutation construction and its bound on changed edges.

namespace GraphFamily3198.Layout

abbrev Lane := Fin 4

def a : Lane → Lane := ![0, 3, 2, 1]
def b : Lane → Lane := ![1, 0, 3, 2]
def j : Lane → Lane := ![2, 3, 0, 1]

def select (pick : Bool) (perm : Lane → Lane) (i : Lane) : Lane :=
  if pick then perm i else i

def block (x y : Bool) (i : Lane) : Lane :=
  select y b (select x a (select y b (select x a i)))

theorem block_eq : ∀ x y i, block x y i = select (x && y) j i := by decide

theorem j_inv : ∀ i, j (j i) = i := by decide

def shift (count : ℕ) (i : Lane) : Lane := if count % 2 = 0 then i else j i

theorem shift_add (m n : ℕ) (i : Lane) : shift m (shift n i) = shift (m+n) i := by
  unfold shift
  split <;> split <;> split <;> first | omega | rfl | exact j_inv i

theorem select_eq_shift (pick : Bool) (i : Lane) : select pick j i = shift pick.toNat i := by
  cases pick <;> rfl

def edge {V : Type*} (D : Finset (V × V)) (u v : V ⊕ V) : Prop :=
  ∃ e ∈ D, u = .inl e.1 ∧ v = .inr e.2

abbrev Connected {V : Type*} (D : Finset (V × V)) := Relation.EqvGen (edge D)

def Good {V : Type*} (D : Finset (V × V)) (s t : V) : Prop :=
  ∃ (c p : Fin 3) (l r : V → Fin 3), c ≠ p ∧ l s ≠ p ∧ r t ≠ p ∧
    (∀ i, l i ≠ c ∧ r i ≠ c) ∧ ∀ e ∈ D, l e.1 ≠ r e.2

private theorem opposite : ∀ (c p u v : Fin 3), c ≠ p → u ≠ c → v ≠ c →
    u ≠ v → (u = p ↔ v ≠ p) := by decide

theorem good_iff {V : Type*} (D : Finset (V × V)) (s t : V) :
    Good D s t ↔ ¬Connected D (.inl s) (.inr t) := by
  classical
  constructor
  · rintro ⟨c,p,l,r,hcp,hs,ht,hc,hd⟩ h
    let phase : V ⊕ V → Prop := Sum.elim (fun u => l u = p) (fun v => r v ≠ p)
    have preserves {u v} (hv : Connected D u v) : phase u ↔ phase v := by
      induction hv with
      | rel u v e =>
        obtain ⟨⟨i,j⟩, he, rfl, rfl⟩ := e
        exact opposite c p (l i) (r j) hcp (hc i).1 (hc j).2 (hd _ he)
      | refl => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂
    exact hs ((preserves h).mpr ht)
  · intro disconnected
    let reach := Connected D (.inl s)
    let l : V → Fin 3 := fun u => if reach (.inl u) then 2 else 1
    let r : V → Fin 3 := fun v => if reach (.inr v) then 1 else 2
    have here : reach (.inl s) := .refl _
    refine ⟨0, 1, l, r, by decide, by simp [l,here], by simp [r,reach,disconnected], ?_, ?_⟩
    · intro u
      constructor <;> simp [l,r] <;> split <;> decide
    · rintro ⟨i,j⟩ he
      have link : Connected D (.inl i) (.inr j) := .rel _ _ ⟨(i,j),he,rfl,rfl⟩
      have iff : reach (.inl i) ↔ reach (.inr j) :=
        ⟨fun h => .trans _ _ _ h link, fun h => .trans _ _ _ h (.symm _ _ link)⟩
      unfold l r
      by_cases h : reach (.inl i) <;> simp_all

section Paths

variable {V : Type*} {L : ℕ}

def Along (u v : V ⊕ V) (e : V × V) : Prop :=
  (u = .inl e.1 ∧ v = .inr e.2) ∨ (u = .inr e.2 ∧ v = .inl e.1)

structure Paths (V : Type*) (L : ℕ) where
  walk : Fin 2 × Fin (L+1) → V ⊕ V
  unique : Function.Injective walk
  step : Fin 2 × Fin L → V × V
  joins : ∀ (p : Fin 2) (i : Fin L), Along (walk (p,i.castSucc)) (walk (p,i.succ)) (step (p,i))

namespace Paths

variable (paths : Paths V L)

noncomputable def edges : Finset (V × V) := by
  classical exact Finset.univ.image paths.step

private theorem endpoints {u v u' v' : V ⊕ V} {e : V × V}
    (h : Along u v e) (h' : Along u' v' e) :
    (u = u' ∧ v = v') ∨ (u = v' ∧ v = u') := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases h' with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp

theorem step_injective : Function.Injective paths.step := by
  rintro ⟨p,i⟩ ⟨q,j⟩ h
  have h₁ := paths.joins p i
  rw [h] at h₁
  rcases endpoints h₁ (paths.joins q j) with ⟨l,r⟩ | ⟨l,r⟩
  · have eq := paths.unique l
    simp only [Prod.mk.injEq] at eq
    exact Prod.ext eq.1 (Fin.ext (congrArg (fun z : Fin (L+1) => z.val) eq.2))
  · have one := congrArg (fun z : Fin 2 × Fin (L+1) => z.2.val) (paths.unique l)
    have two := congrArg (fun z : Fin 2 × Fin (L+1) => z.2.val) (paths.unique r)
    simp at one two
    omega

theorem card_edges : paths.edges.card = 2 * L := by
  classical
  simp [edges, Finset.card_image_of_injective _ paths.step_injective]

theorem step_mem (p : Fin 2) (i : Fin L) : paths.step (p,i) ∈ paths.edges := by
  classical exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

theorem adjacent (p : Fin 2) (i : Fin L) :
    Connected paths.edges (paths.walk (p,i.castSucc)) (paths.walk (p,i.succ)) := by
  have link : Connected paths.edges (.inl (paths.step (p,i)).1) (.inr (paths.step (p,i)).2) :=
    .rel _ _ ⟨_,paths.step_mem p i,rfl,rfl⟩
  rcases paths.joins p i with ⟨h,k⟩ | ⟨h,k⟩ <;> rw [h,k]
  · exact link
  · exact .symm _ _ link

theorem path_connected (p : Fin 2) (i j : Fin (L+1)) :
    Connected paths.edges (paths.walk (p,i)) (paths.walk (p,j)) := by
  have from_zero (idx : Fin (L+1)) :
      Connected paths.edges (paths.walk (p,0)) (paths.walk (p,idx)) := by
    induction idx using Fin.induction with
    | zero => exact .refl _
    | succ j ih => exact .trans _ _ _ ih (paths.adjacent p j)
  exact .trans _ _ _ (.symm _ _ (from_zero i)) (from_zero j)

theorem connected_iff (p q : Fin 2) (i j : Fin (L+1)) :
    Connected paths.edges (paths.walk (p,i)) (paths.walk (q,j)) ↔ p = q := by
  constructor
  · intro h
    let onPath : V ⊕ V → Prop := fun u => ∃ z : Fin (L+1), paths.walk (p,z) = u
    have edge_preserves {v w} (hvw : edge paths.edges v w) : onPath v ↔ onPath w := by
      classical
      obtain ⟨e,he,rfl,rfl⟩ := hvw
      obtain ⟨⟨r,i⟩,_,rfl⟩ := Finset.mem_image.mp he
      have eqPath (a b : Fin (L+1)) : onPath (paths.walk (r,a)) ↔ onPath (paths.walk (r,b)) := by
        constructor <;> rintro ⟨z,hz⟩
        · have eq : p = r := congrArg Prod.fst (paths.unique hz)
          exact ⟨b, by rw [eq]⟩
        · have eq : p = r := congrArg Prod.fst (paths.unique hz)
          exact ⟨a, by rw [eq]⟩
      rcases paths.joins r i with ⟨ha,hb⟩ | ⟨ha,hb⟩
      · rw [← ha, ← hb]
        apply eqPath
      · rw [← ha, ← hb]
        apply eqPath
    have stable {u v} (h : Connected paths.edges u v) : onPath u ↔ onPath v := by
      induction h with
      | rel _ _ he => exact edge_preserves he
      | refl => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih jh => exact ih.trans jh
    obtain ⟨z,hz⟩ := (stable h).mp ⟨i,rfl⟩
    exact congrArg Prod.fst (paths.unique hz)
  · rintro rfl
    exact paths.path_connected p i j

theorem good_endpoints (s t : V) (p q : Fin 2) (i j : Fin (L+1))
    (hs : paths.walk (p,i) = .inl s) (ht : paths.walk (q,j) = .inr t) :
    Good paths.edges s t ↔ p ≠ q := by
  rw [good_iff, ← hs, ← ht, paths.connected_iff]

noncomputable def degree (D : Finset (V × V)) (v : V ⊕ V) : ℕ := by
  classical exact (D.filter fun e => Sum.inl e.1 = v ∨ Sum.inr e.2 = v).card

private theorem incident (q : Fin 2) (k : Fin L) (v : V ⊕ V) :
    (Sum.inl (paths.step (q,k)).1 = v ∨ Sum.inr (paths.step (q,k)).2 = v) ↔
    (paths.walk (q,k.castSucc) = v ∨ paths.walk (q,k.succ) = v) := by
  rcases paths.joins q k with ⟨h,h'⟩ | ⟨h,h'⟩ <;> simp [h,h',or_comm]

open scoped Classical in
theorem degree_indices (v : V ⊕ V) :
    degree paths.edges v = (Finset.univ.filter (fun z : Fin 2 × Fin L =>
      paths.walk (z.1,z.2.castSucc) = v ∨ paths.walk (z.1,z.2.succ) = v)).card := by
  classical
  unfold degree edges
  rw [Finset.filter_image, Finset.card_image_of_injective _ paths.step_injective]
  congr 1
  ext ⟨q,k⟩
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using paths.incident q k v

private theorem count_with (p : Fin 2) (i : Fin (L+1)) :
    (Finset.univ.filter fun z : Fin 2 × Fin L =>
      (z.1,z.2.castSucc) = (p,i) ∨ (z.1,z.2.succ) = (p,i)).card =
      (if i.val < L then 1 else 0) + (if 0 < i.val then 1 else 0) := by
  classical
  let start : Finset (Fin 2 × Fin L) := if h : i.val < L then {(p,⟨i.val,h⟩)} else ∅
  let stop : Finset (Fin 2 × Fin L) := if h : 0 < i.val then {(p,⟨i.val-1,by omega⟩)} else ∅
  have start_mem (q : Fin 2) (k : Fin L) : (q,k) ∈ start ↔ (q,k.castSucc) = (p,i) := by
    dsimp [start]
    split <;> simp only [Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff, Fin.val_castSucc, Finset.notMem_empty, false_iff]; omega
  have stop_mem (q : Fin 2) (k : Fin L) : (q,k) ∈ stop ↔ (q,k.succ) = (p,i) := by
    dsimp [stop]
    split <;> simp only [Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff, Fin.val_succ, Finset.notMem_empty, false_iff] <;> omega
  have total : (Finset.univ.filter fun z : Fin 2 × Fin L =>
      (z.1,z.2.castSucc) = (p,i) ∨ (z.1,z.2.succ) = (p,i)) = start ∪ stop := by
    ext ⟨q,k⟩
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union,start_mem,stop_mem]
  rw [total, Finset.card_union_of_disjoint]
  · dsimp [start,stop]; split <;> split <;> simp_all
  · rw [Finset.disjoint_left]
    rintro ⟨q,k⟩ ha hb
    have l := congrArg (fun z : Fin 2 × Fin (L+1) => z.2.val) ((start_mem q k).mp ha)
    have r := congrArg (fun z : Fin 2 × Fin (L+1) => z.2.val) ((stop_mem q k).mp hb)
    simp at l r
    omega

theorem degree_on (p : Fin 2) (i : Fin (L+1)) :
    degree paths.edges (paths.walk (p,i)) =
      (if i.val < L then 1 else 0) + (if 0 < i.val then 1 else 0) := by
  classical
  rw [paths.degree_indices, ← count_with p i]
  congr 1
  ext ⟨q,k⟩
  simp [paths.unique.eq_iff]

theorem degree_off (v : V ⊕ V) (h : v ∉ Set.range paths.walk) : degree paths.edges v = 0 := by
  classical
  rw [paths.degree_indices, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  rintro ⟨q,k⟩ he
  rcases (Finset.mem_filter.mp he).2 with d | d
  · exact h ⟨_,d⟩
  · exact h ⟨_,d⟩

end Paths

end Paths

section Layout

abbrev Venue (D : ℕ) := (Lane × Fin (D+1)) ⊕ (Bool ⊕ Fin (2*D+4))

def position (D : ℕ) (v : Venue D) : Fin 2 × ℕ :=
  match v with
  | .inl (p,r) => if p = 0 then (0,r.val) else if p = 1 then (0,2*D+2-r.val)
      else if p = 2 then (1,r.val) else (0,2*D+4+r.val)
  | .inr (.inl false) => (0,D+1)
  | .inr (.inl true) => (0,2*D+3)
  | .inr (.inr r) => (1,D+1+r.val)

def weave (D : ℕ) (z : Fin 2 × Fin (3*D+5)) : Venue D :=
  let t := z.2.val
  if z.1 = 0 then
    if h : t ≤ D then .inl (0,⟨t,by omega⟩)
    else if heq : t = D+1 then .inr (.inl false)
    else if h : t ≤ 2*D+2 then .inl (1,⟨2*D+2-t,by omega⟩)
    else if heq : t = 2*D+3 then .inr (.inl true)
    else .inl (3,⟨t-(2*D+4),by dsimp [t] at *; omega⟩)
  else if h : t ≤ D then .inl (2,⟨t,by omega⟩)
  else .inr (.inr ⟨t-D-1,by dsimp [t] at *; omega⟩)

theorem position_weave (D : ℕ) (z : Fin 2 × Fin (3*D+5)) :
    position D (weave D z) = (z.1,z.2.val) := by
  rcases z with ⟨q,t⟩
  fin_cases q <;> simp only [weave] <;> split_ifs <;>
    simp_all [position, Fin.isValue] <;> omega

theorem weave_injective (D : ℕ) : Function.Injective (weave D) := by
  intro z z' h
  have same := congrArg (position D) h
  rw [position_weave,position_weave] at same
  exact Prod.ext (congrArg (fun z : Fin 2 × ℕ => z.1) same) (Fin.ext (congrArg (fun z : Fin 2 × ℕ => z.2) same))

theorem weave_bijective (D : ℕ) : Function.Bijective (weave D) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨weave_injective D, ?_⟩
  simp [Venue, Lane, Fintype.card_sum, Fintype.card_prod]
  omega

theorem weave_long_start (D : ℕ) : weave D (0,0) = .inl (0,0) := by simp [weave]
theorem weave_short_start (D : ℕ) : weave D (1,0) = .inl (2,0) := by simp [weave]

theorem weave_long_end (D : ℕ) :
    weave D (0,Fin.last (3*D+4)) = .inl (3,Fin.last D) := by
  unfold weave
  simp only [Fin.val_last]
  split_ifs <;> simp_all [Fin.ext_iff] <;> omega

theorem weave_short_end (D : ℕ) :
    weave D (1,Fin.last (3*D+4)) = .inr (.inr (Fin.last (2*D+3))) := by
  unfold weave
  simp only [Fin.val_last]
  split_ifs <;> simp_all [Fin.ext_iff] <;> omega

end Layout

def run (σ : ℕ→Equiv.Perm Lane) : ℕ→Lane→Lane
  | 0,p => p
  | n+1,p => σ n (run σ n p)

structure Input (k : ℕ) where
  perm : ℕ→Equiv.Perm Lane
  count : ℕ
  endAt : ∀ p,run perm (k+1) p=shift count p

def switch {k : ℕ} (x _y : Input k) (n : ℕ) := x.perm n
def travel {k : ℕ} (x _y : Input k) (n : ℕ) := run x.perm n
theorem travel_bijective {k : ℕ} (x y : Input k) (t : ℕ) : Function.Bijective (travel x y t) := by
  induction t with
  | zero => exact Function.bijective_id
  | succ t ih => exact (x.perm t).bijective.comp ih
theorem travel_all {k : ℕ} (x y : Input k) (p : Lane) : travel x y (k+1) p=shift x.count p := x.endAt p
end GraphFamily3198.Layout

namespace GraphFamily3198.Layout

abbrev levels (k : ℕ) := k+1
abbrev dist (k : ℕ) := 2*levels k+1

inductive Port (k : ℕ)
  | wire (t : Fin (levels k)) (p : Lane)
  | terminal (p : Lane)
  | cap
  | tail (i : Fin (dist k+2))
  deriving DecidableEq, Fintype

abbrev Vertex (k : ℕ) := Port k ⊕ Port k
abbrev Cell (k : ℕ) := Port k × Port k

def rank {k : ℕ} : Vertex k → Venue (dist k)
  | .inl (.wire t p) => .inl (p,⟨2*t.val+2,by have := t.isLt; unfold dist; omega⟩)
  | .inr (.wire t p) => .inl (p,⟨2*t.val+1,by have := t.isLt; unfold dist; omega⟩)
  | .inl (.terminal p) => .inl (p,0)
  | .inr (.terminal p) => .inl (p,Fin.last _)
  | .inl .cap => .inr (.inl false)
  | .inr .cap => .inr (.inl true)
  | .inl (.tail i) => .inr (.inr ⟨2*i.val,by have := i.isLt; omega⟩)
  | .inr (.tail i) => .inr (.inr ⟨2*i.val+1,by have := i.isLt; omega⟩)

def unrank {k : ℕ} : Venue (dist k) → Vertex k
  | .inl (p,r) =>
    if h₀ : r.val = 0 then .inl (.terminal p)
    else if hD : r.val = dist k then .inr (.terminal p)
    else if h : r.val % 2=1 then .inr (.wire ⟨r.val/2,by have := r.isLt; unfold dist at *; omega⟩ p)
    else .inl (.wire ⟨(r.val-1)/2,by have := r.isLt; unfold dist at *; omega⟩ p)
  | .inr (.inl false) => .inl .cap
  | .inr (.inl true) => .inr .cap
  | .inr (.inr i) => if i.val % 2=0 then
      .inl (.tail ⟨i.val/2,by have := i.isLt; omega⟩)
    else .inr (.tail ⟨i.val/2,by have := i.isLt; omega⟩)

theorem rank_unrank {k : ℕ} (v : Venue (dist k)) : rank (unrank v) = v := by
  rcases v with ⟨p,r⟩ | (b | r)
  · simp only [unrank]; split_ifs <;> simp_all only [rank, Sum.inl.injEq, Prod.mk.injEq, Fin.ext_iff, Fin.val_zero, Fin.val_last, true_and] <;> omega
  · cases b <;> rfl
  · simp only [unrank]; split_ifs <;> simp_all only [rank, Sum.inr.injEq, Fin.ext_iff] <;> omega

theorem unrank_rank {k : ℕ} (v : Vertex k) : unrank (rank v) = v := by
  rcases v with v | v <;> cases v with
  | wire t p => have h := t.isLt; simp only [rank,unrank]; split_ifs <;> simp_all only [dist, Sum.inl.injEq, Sum.inr.injEq, Port.wire.injEq, and_true, Fin.ext_iff] <;> omega
  | terminal p => simp [rank,unrank,dist]
  | cap => rfl
  | tail i => first | (simp [rank,unrank,Fin.ext_iff]; done) | (simp [rank,unrank,Fin.ext_iff]; omega)

def startLane {k : ℕ} (x y : Input k) : Lane → Lane :=
  shift (x.count)

theorem shift_inv (n : ℕ) (p : Lane) : shift n (shift n p) = p := by
  unfold shift
  split <;> simp_all [j_inv]

theorem start_inj {k : ℕ} (x y : Input k) : Function.Injective (startLane x y) :=
  Function.LeftInverse.injective (g := startLane x y) fun p => shift_inv _ p

def moved {k : ℕ} (x y : Input k) : Venue (dist k) → Venue (dist k)
  | .inl (p,r) => .inl (travel x y (r.val/2) (startLane x y p),r)
  | .inr u => .inr u

theorem moved_inj {k : ℕ} (x y : Input k) : Function.Injective (moved x y) := by
  rintro (⟨p,r⟩ | u) (⟨q,z⟩ | v) h <;> simp only [moved,Sum.inl.injEq,Prod.mk.injEq,Sum.inr.injEq,reduceCtorEq] at h ⊢
  · obtain ⟨h,rfl⟩ := h
    exact ⟨start_inj x y ((travel_bijective x y _).1 h),rfl⟩
  assumption

def gridNode {k : ℕ} (x y : Input k) (v : Venue (dist k)) : Vertex k := unrank (moved x y v)

theorem gridNode_inj {k : ℕ} (x y : Input k) : Function.Injective (gridNode x y) :=
  (Function.LeftInverse.injective (fun v => rank_unrank v)).comp (moved_inj x y)

theorem moved_last {k : ℕ} (x y : Input k) (p : Lane) :
    gridNode x y (.inl (p,Fin.last _)) = .inr (.terminal p) := by
  have half : dist k / 2 = levels k := by unfold dist; omega
  simp [gridNode,moved,unrank,half,levels,travel_all,startLane,shift_inv,dist]

theorem moved_first {k : ℕ} (x y : Input k) (p : Lane) :
    gridNode x y (.inl (p,0)) = .inl (.terminal (startLane x y p)) := by
  simp [gridNode,moved,unrank,travel,run]

end GraphFamily3198.Layout

namespace GraphFamily3198.Layout

abbrev FixedIndex (k : ℕ) := Lane ⊕ ((Fin (levels k) × Lane) ⊕ (Lane ⊕ (Unit ⊕ (Fin (dist k+2) ⊕ Fin (dist k+1)))))

def exitPort {k : ℕ} (t : Fin (levels k)) (p : Lane) : Port k :=
  if h : t.val+1 < levels k then .wire ⟨t.val+1,h⟩ p else .terminal p

def fixedEdge {k : ℕ} : FixedIndex k → Cell k
  | .inl p => (.terminal p,.wire 0 p)
  | .inr (.inl (t,p)) => (.wire t p,exitPort t p)
  | .inr (.inr (.inl b)) =>
    ![(.cap,.terminal 0),(.cap,.terminal 1),(.terminal 1,.cap),(.terminal 3,.cap)] b
  | .inr (.inr (.inr (.inl _))) => (.tail 0,.terminal 2)
  | .inr (.inr (.inr (.inr (.inl i)))) => (.tail i,.tail i)
  | .inr (.inr (.inr (.inr (.inr i)))) => (.tail i.succ,.tail i.castSucc)

def fixed (k : ℕ) : Finset (Cell k) := Finset.univ.image fixedEdge

def dynamic {k : ℕ} (x y : Input k) (z : Fin (levels k) × Lane) : Cell k :=
  (.wire z.1 (switch x y z.1.val z.2),.wire z.1 z.2)

def raw {k : ℕ} (x y : Input k) : Finset (Cell k) := fixed k ∪ Finset.univ.image (dynamic x y)
theorem raw_eq {k : ℕ} (x y : Input k) : raw x y=fixed k ∪ Finset.univ.image (dynamic x y) := rfl
theorem raw_card_le {k : ℕ} (x y : Input k) : (raw x y).card ≤ 2*(3*dist k+4) := by
  rw [raw_eq]
  have bound := Finset.card_union_le (fixed k) (Finset.univ.image (dynamic x y))
  have left := Finset.card_image_le (s := (Finset.univ : Finset (FixedIndex k))) (f := fixedEdge)
  have right := Finset.card_image_le (s := Finset.univ) (f := dynamic x y)
  change (fixed k).card ≤ _ at left
  simp only [FixedIndex,Lane,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_unit,Finset.card_univ] at left right
  unfold dist at *
  omega

end GraphFamily3198.Layout

namespace GraphFamily3198.Layout

theorem position_inj (D : ℕ) : Function.Injective (position D) := by
  rintro v w eq
  obtain ⟨z,rfl⟩ := (weave_bijective D).2 v
  obtain ⟨u,rfl⟩ := (weave_bijective D).2 w
  rw [position_weave,position_weave] at eq
  congr 1
  exact Prod.ext (congrArg (fun z : Fin 2 × ℕ => z.1) eq) (Fin.ext (congrArg (fun z : Fin 2 × ℕ => z.2) eq))

set_option maxHeartbeats 1000000 in
theorem weave_adjacent {D : ℕ} (R : Venue D → Venue D → Prop) (sym : ∀ {a b}, R a b → R b a)
    (track : ∀ (p : Lane) (i : Fin D), R (.inl (p,i.castSucc)) (.inl (p,i.succ)))
    (cap0 : R (.inl (0,Fin.last D)) (.inr (.inl false)))
    (cap1 : R (.inl (1,Fin.last D)) (.inr (.inl false)))
    (capA : R (.inl (1,0)) (.inr (.inl true)))
    (capB : R (.inl (3,0)) (.inr (.inl true)))
    (tail0 : R (.inl (2,Fin.last D)) (.inr (.inr 0)))
    (tail : ∀ i : Fin (2*D+3), R (.inr (.inr i.castSucc)) (.inr (.inr i.succ)))
    (p : Fin 2) (i : Fin (3*D+4)) :
    R (weave D (p,i.castSucc)) (weave D (p,i.succ)) := by
  fin_cases p
  · by_cases ha : i.val < D
    · convert track 0 ⟨i.val,ha⟩ using 1 <;> (apply position_inj _; rw [position_weave]; norm_num [position,Fin.ext_iff])
    by_cases hb : i.val = D
    · convert cap0 using 1 <;> (apply position_inj _; rw [position_weave]; norm_num [position,Fin.ext_iff]; omega)
    by_cases hc : i.val = D+1
    · convert sym cap1 using 1 <;> (apply position_inj _; rw [position_weave]; norm_num [position,Fin.ext_iff]; omega)
    by_cases hd : i.val < 2*D+2
    · convert sym (track 1 ⟨2*D+1-i.val,by omega⟩) using 1 <;> (apply position_inj _; rw [position_weave]; norm_num [position,Fin.ext_iff]; omega)
    by_cases he : i.val = 2*D+2
    · convert capA using 1 <;> (apply position_inj _; rw [position_weave]; norm_num [position,Fin.ext_iff]; omega)
    by_cases hf : i.val = 2*D+3
    · convert sym capB using 1 <;> (apply position_inj _; rw [position_weave]; norm_num [position,Fin.ext_iff]; omega)
    convert track 3 ⟨i.val-(2*D+4),by have := i.isLt; omega⟩ using 1 <;> (apply position_inj _; rw [position_weave]; norm_num [position,Fin.ext_iff]; omega)
  · by_cases ha : i.val < D
    · convert track 2 ⟨i.val,ha⟩ using 1 <;> (apply position_inj _; rw [position_weave]; norm_num [position,Fin.ext_iff])
    by_cases hb : i.val = D
    · convert tail0 using 1 <;> (apply position_inj _; rw [position_weave]; norm_num [position,Fin.ext_iff]; omega)
    convert tail ⟨i.val-(D+1),by have := i.isLt; omega⟩ using 1 <;> (apply position_inj _; rw [position_weave]; norm_num [position,Fin.ext_iff]; omega)

end GraphFamily3198.Layout

namespace GraphFamily3198.Layout

def bankDegree {k : ℕ} (v : Vertex k) : ℕ :=
  if v = .inl (.terminal 0) ∨ v = .inl (.terminal 2) ∨ v = .inr (.terminal 3) ∨
     v = .inr (.tail (Fin.last (dist k+1))) then 1 else 2

theorem rank_inj {k : ℕ} : Function.Injective (@rank k) :=
  Function.LeftInverse.injective unrank_rank

theorem node_in {k : ℕ} (x y : Input k) (p : Lane) (r : Fin (dist k+1)) (t : Fin (levels k))
    (h : r.val = 2*t.val+1) :
    gridNode x y (.inl (p,r)) = .inr (.wire t (travel x y t.val (startLane x y p))) := by
  apply rank_inj
  unfold gridNode
  rw [rank_unrank]
  have hr : r.val/2=t.val := by omega
  simp only [moved,rank,hr, Sum.inl.injEq,Prod.mk.injEq, true_and]; exact Fin.ext h

theorem node_out {k : ℕ} (x y : Input k) (p : Lane) (r : Fin (dist k+1)) (t : Fin (levels k))
    (h : r.val = 2*t.val+2) :
    gridNode x y (.inl (p,r)) = .inl (.wire t (travel x y (t.val+1) (startLane x y p))) := by
  apply rank_inj
  unfold gridNode
  rw [rank_unrank]
  have hr : r.val/2=t.val+1 := by omega
  simp only [moved,rank,hr, Sum.inl.injEq,Prod.mk.injEq, true_and]; exact Fin.ext h

theorem tail_left {k : ℕ} (x y : Input k) (r : Fin (2*dist k+4)) (q : Fin (dist k+2))
    (h : r.val = 2*q.val) : gridNode x y (.inr (.inr r)) = .inl (.tail q) := by
  apply rank_inj; unfold gridNode; rw [rank_unrank]
  simp [moved,rank,Fin.ext_iff,h]

theorem tail_right {k : ℕ} (x y : Input k) (r : Fin (2*dist k+4)) (q : Fin (dist k+2))
    (h : r.val = 2*q.val+1) : gridNode x y (.inr (.inr r)) = .inr (.tail q) := by
  apply rank_inj; unfold gridNode; rw [rank_unrank]
  simp [moved,rank,Fin.ext_iff,h]

def touched {k : ℕ} (x y : Input k) (v w : Vertex k) : Prop :=
  ∃ e ∈ raw x y, Along v w e

theorem touch_sym {k : ℕ} {x y : Input k} {v w : Vertex k} (h : touched x y v w) : touched x y w v := by
  obtain ⟨e,he,h⟩ := h
  exact ⟨e,he,h.elim (fun a => Or.inr ⟨a.2,a.1⟩) (fun a => Or.inl ⟨a.2,a.1⟩)⟩

theorem touch_fixed {k : ℕ} (x y : Input k) (z : FixedIndex k) :
    touched x y (.inl (fixedEdge z).1) (.inr (fixedEdge z).2) := by
  refine ⟨_, ?_, Or.inl ⟨rfl,rfl⟩⟩
  rw [raw_eq]
  exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ z))

theorem touch_switch {k : ℕ} (x y : Input k) (t : Fin (levels k)) (p : Lane) :
    touched x y (.inr (.wire t p)) (.inl (.wire t (switch x y t.val p))) := by
  refine ⟨dynamic x y (t,p),?_,Or.inr ⟨rfl,rfl⟩⟩
  rw [raw_eq]
  exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (t,p)))

theorem touch_track {k : ℕ} (x y : Input k) (p : Lane) (i : Fin (dist k)) :
    touched x y (gridNode x y (.inl (p,i.castSucc))) (gridNode x y (.inl (p,i.succ))) := by
  by_cases zero : i.val=0
  · have hz : i.castSucc = 0 := Fin.ext zero
    rw [hz,moved_first,node_in x y p i.succ 0 (by simp [zero])]
    exact touch_fixed x y (.inl (startLane x y p))
  by_cases odd : i.val % 2=1
  · let t : Fin (levels k) := ⟨i.val/2,by have := i.isLt; unfold dist at *; omega⟩
    have h : i.val=2*t.val+1 := by dsimp [t]; omega
    rw [node_in x y p i.castSucc t h,node_out x y p i.succ t (by simp [h])]
    exact touch_switch x y t (travel x y t.val (startLane x y p))
  · let t : Fin (levels k) := ⟨(i.val-1)/2,by have := i.isLt; unfold dist at *; omega⟩
    have h : i.val=2*t.val+2 := by dsimp [t]; omega
    rw [node_out x y p i.castSucc t h]
    let lane := travel x y (t.val+1) (startLane x y p)
    have fixed := touch_fixed x y (.inr (.inl (t,lane)))
    change touched x y (.inl (.wire t lane)) (.inr (exitPort t lane)) at fixed
    by_cases after : t.val+1 < levels k
    · let n : Fin (levels k) := ⟨t.val+1,after⟩
      rw [node_in x y p i.succ n (by change i.val+1 = 2*(t.val+1)+1; omega)]
      simpa [exitPort,after,lane,n] using fixed
    · have endt : t.val+1=levels k := by have := t.isLt; omega
      have endi : i.succ=Fin.last (dist k) := by ext; simp [dist]; omega
      rw [endi,moved_last]
      have hlane : lane = p := by
        unfold lane; rw [endt,travel_all]; exact shift_inv _ p
      change touched x y (.inl (.wire t lane)) (.inr (.terminal p))
      simpa [exitPort,after,hlane] using fixed

theorem touch_tail {k : ℕ} (x y : Input k) (i : Fin (2*dist k+3)) :
    touched x y (gridNode x y (.inr (.inr i.castSucc))) (gridNode x y (.inr (.inr i.succ))) := by
  by_cases even : i.val % 2=0
  · let u : Fin (dist k+2) := ⟨i.val/2,by have := i.isLt; omega⟩
    have h : i.val=2*u.val := by dsimp [u]; omega
    rw [tail_left x y _ u h,tail_right x y _ u (by simp [h])]
    exact touch_fixed x y (.inr (.inr (.inr (.inr (.inl u)))))
  · let u : Fin (dist k+1) := ⟨i.val/2,by have := i.isLt; omega⟩
    have h : i.val=2*u.val+1 := by dsimp [u]; omega
    rw [tail_right x y _ u.castSucc h,tail_left x y _ u.succ (by simp only [Fin.val_succ]; omega)]
    exact touch_sym (touch_fixed x y (.inr (.inr (.inr (.inr (.inr u))))))

theorem touch_all {k : ℕ} (x y : Input k) (q : Fin 2) (i : Fin (3*dist k+4)) :
    touched x y (gridNode x y (weave (dist k) (q,i.castSucc))) (gridNode x y (weave (dist k) (q,i.succ))) := by
  apply weave_adjacent (fun u v => touched x y (gridNode x y u) (gridNode x y v)) (fun h => touch_sym h)
  · exact touch_track x y
  · rw [moved_last]; exact touch_sym (touch_fixed x y (.inr (.inr (.inl 0))))
  · rw [moved_last]; exact touch_sym (touch_fixed x y (.inr (.inr (.inl 1))))
  · rw [moved_first]
    by_cases par : (x.count) % 2=0
    · simp only [startLane,shift,par,ite_true]; exact (touch_fixed x y (.inr (.inr (.inl 2))))
    · simp only [startLane,shift,par,ite_false]; exact (touch_fixed x y (.inr (.inr (.inl 3))))
  · rw [moved_first]
    by_cases par : (x.count) % 2=0
    · simp only [startLane,shift,par,ite_true]; exact (touch_fixed x y (.inr (.inr (.inl 3))))
    · simp only [startLane,shift,par,ite_false]; exact (touch_fixed x y (.inr (.inr (.inl 2))))
  · rw [moved_last,tail_left x y _ 0 (by rfl)]
    exact touch_sym (touch_fixed x y (.inr (.inr (.inr (.inl ())))))
  · exact touch_tail x y

end GraphFamily3198.Layout

namespace GraphFamily3198.Layout

noncomputable def gridPaths {k : ℕ} (x y : Input k) : Paths (Port k) (3*dist k+4) where
  walk z := gridNode x y (weave _ z)
  unique := (gridNode_inj x y).comp (weave_injective _)
  step z := (touch_all x y z.1 z.2).choose
  joins q i := (touch_all x y q i).choose_spec.2

theorem path_mem_edges {V : Type*} {L : ℕ} (p : Paths V L) (e : V × V) :
    e ∈ p.edges ↔ ∃ z, p.step z = e := by
  classical simp [Paths.edges]

theorem grid_edges {k : ℕ} (x y : Input k) : (gridPaths x y).edges = raw x y := by
  apply Finset.eq_of_subset_of_card_le
  · intro e he
    obtain ⟨⟨q,i⟩,rfl⟩ := (path_mem_edges _ _).mp he
    exact (touch_all x y q i).choose_spec.1
  · rw [Paths.card_edges]
    exact raw_card_le x y

theorem grid_surj {k : ℕ} (x y : Input k) : Function.Surjective (gridPaths x y).walk :=
  (Function.RightInverse.surjective unrank_rank).comp
    ((Finite.injective_iff_surjective.mp (moved_inj x y)).comp (weave_bijective _).2)

theorem path_first_long {k : ℕ} (x y : Input k) :
    (gridPaths x y).walk (0,0) = .inl (.terminal (startLane x y 0)) := by
  change gridNode x y (weave _ (0,0)) = _
  rw [weave_long_start,moved_first]

theorem path_first_short {k : ℕ} (x y : Input k) :
    (gridPaths x y).walk (1,0) = .inl (.terminal (startLane x y 2)) := by
  change gridNode x y (weave _ (1,0)) = _
  rw [weave_short_start,moved_first]

theorem path_last_long {k : ℕ} (x y : Input k) :
    (gridPaths x y).walk (0,Fin.last _) = .inr (.terminal 3) := by
  change gridNode x y (weave _ _) = _
  rw [weave_long_end,moved_last]

theorem path_last_short {k : ℕ} (x y : Input k) :
    (gridPaths x y).walk (1,Fin.last _) = .inr (.tail (Fin.last _)) := by
  change gridNode x y (weave _ _) = _
  rw [weave_short_end,tail_right x y _ (Fin.last _) (by simp; omega)]

theorem bank_end_iff {k : ℕ} (x y : Input k) (q : Fin 2) (i : Fin (3*dist k+5)) :
    let v := (gridPaths x y).walk (q,i)
    (v = .inl (.terminal 0) ∨ v = .inl (.terminal 2) ∨ v = .inr (.terminal 3) ∨
       v = .inr (.tail (Fin.last _))) ↔ i = 0 ∨ i = Fin.last _ := by
  let P := gridPaths x y
  change (P.walk (q,i) = _ ∨ P.walk (q,i) = _ ∨ P.walk (q,i) = _ ∨ P.walk (q,i) = _) ↔ _
  have iff : (P.walk (q,i) = P.walk (0,0) ∨ P.walk (q,i) = P.walk (1,0) ∨
      P.walk (q,i) = P.walk (0,Fin.last _) ∨ P.walk (q,i) = P.walk (1,Fin.last _)) ↔
      i = 0 ∨ i = Fin.last _ := by
    simp only [P.unique.eq_iff,Prod.mk.injEq]
    fin_cases q <;> simp
  dsimp only [P] at iff ⊢
  rw [path_first_long,path_first_short,path_last_long,path_last_short] at iff
  by_cases h : (x.count) % 2=0
  · simpa only [startLane,shift,h,ite_true] using iff
  · simp only [startLane,shift,h,ite_false] at iff
    rw [show j 0 = 2 from rfl,show j 2 = 0 from rfl] at iff
    tauto

theorem grid_degree {k : ℕ} (x y : Input k) (v : Vertex k) :
    Paths.degree (raw x y) v = bankDegree v := by
  obtain ⟨⟨q,i⟩,rfl⟩ := grid_surj x y v
  rw [← grid_edges,Paths.degree_on]
  unfold bankDegree
  simp only [show ( (gridPaths x y).walk (q,i) = .inl (.terminal 0) ∨
      (gridPaths x y).walk (q,i) = .inl (.terminal 2) ∨
      (gridPaths x y).walk (q,i) = .inr (.terminal 3) ∨
      (gridPaths x y).walk (q,i) = .inr (.tail (Fin.last _)) ) ↔ _ from bank_end_iff x y q i]
  have bounds := i.isLt
  have hlast : i = Fin.last _ ↔ i.val = 3*dist k+4 := Fin.ext_iff
  have hfirst : i = 0 ↔ i.val=0 := Fin.ext_iff
  simp only [hfirst,hlast]
  split_ifs <;> omega

theorem grid_good {k : ℕ} (x y : Input k) :
    Good (raw x y) (.terminal 0) (.tail (Fin.last (dist k+1))) ↔
      (x.count) % 2=0 := by
  rw [← grid_edges]
  by_cases h : (x.count) % 2=0
  · have first : (gridPaths x y).walk (0,0) = .inl (.terminal 0) := by
      rw [path_first_long]; simp [startLane,shift,h]
    rw [Paths.good_endpoints (gridPaths x y) _ _ 0 1 0 (Fin.last _) first (path_last_short x y)]
    simp [h]
  · have first : (gridPaths x y).walk (1,0) = .inl (.terminal 0) := by
      rw [path_first_short]; simp [startLane,shift,h,j]
    rw [Paths.good_endpoints (gridPaths x y) _ _ 1 1 0 (Fin.last _) first (path_last_short x y)]
    simp [h]

theorem abstract_graph {k : ℕ} (x y : Input k) : ∃ paths : Paths (Port k) (3*dist k+4),
    paths.edges = raw x y ∧ (∀ v, Paths.degree (raw x y) v = bankDegree v) ∧
    (Good (raw x y) (.terminal 0) (.tail (Fin.last (dist k+1))) ↔
      (x.count) % 2=0) :=
  ⟨gridPaths x y,grid_edges x y,grid_degree x y,grid_good x y⟩

end GraphFamily3198.Layout

namespace GraphFamily3198.Orbit
open Finset
variable {V : Type} [DecidableEq V]

abbrev PairPerm (V : Type) := Equiv.Perm V × Equiv.Perm V
def Ports (α : Equiv.Perm V) (t r : V) :=
  (α t=t ∧ α r=r) ∨ (α t=r ∧ α r=t)

def labels (s l t r : V) : Subgroup (PairPerm V) where
  carrier := {p : PairPerm V | p.1 s=s ∧ p.1 l=l ∧ Ports p.2 t r}
  one_mem' := ⟨rfl,rfl,.inl ⟨rfl,rfl⟩⟩
  mul_mem' := by
    intro p q hp hq
    obtain ⟨ps,pl,pport⟩ := hp
    obtain ⟨qs,ql,qport⟩ := hq
    refine ⟨?_,?_,?_⟩
    · change p.1 (q.1 s)=s;rw [qs,ps]
    · change p.1 (q.1 l)=l;rw [ql,pl]
    · rcases pport with ⟨a,b⟩|⟨a,b⟩ <;> rcases qport with ⟨c,d⟩|⟨c,d⟩ <;>
        simp [Ports,Equiv.Perm.mul_apply,c,d,a,b]
  inv_mem' := by
    rintro p ⟨ps,pl,pport⟩
    refine ⟨p.1.symm_apply_eq.mpr ps.symm,p.1.symm_apply_eq.mpr pl.symm,?_⟩
    rcases pport with ⟨a,b⟩|⟨a,b⟩
    · exact .inl ⟨p.2.symm_apply_eq.mpr a.symm,p.2.symm_apply_eq.mpr b.symm⟩
    · exact .inr ⟨p.2.symm_apply_eq.mpr b.symm,p.2.symm_apply_eq.mpr a.symm⟩

def rename (p : PairPerm V) (D : Finset (V×V)) := D.map (p.1.prodCongr p.2).toEmbedding

@[simp] theorem rename_one (D : Finset (V×V)) : rename 1 D=D := by
  unfold rename
  exact Finset.map_refl

theorem rename_mul (p q : PairPerm V) (D : Finset (V×V)) : rename (p*q) D=rename p (rename q D) := by
  simp only [rename,Finset.map_map];rfl

theorem uniform [Fintype V] (s l t r : V) (F : Finset (Finset (V×V))) (D : Finset (V×V))
    (act : ∀ p : labels s l t r,rename p.val D∈F)
    (trans : ∀ U∈F,∀ U'∈F,∃ p : labels s l t r,rename p.val U=U')
    (U : Finset (V×V)) (hU : U∈F) :
    letI := Fintype.ofFinite (labels s l t r)
    F.card*(univ.filter (fun p : labels s l t r => rename p.val D=U)).card=Fintype.card (labels s l t r) := by
  classical
  letI := Fintype.ofFinite (labels s l t r)
  let f (p : labels s l t r) := rename p.val D
  let fiber (T : Finset (V×V)) := univ.filter fun p => f p=T
  have same (T : Finset (V×V)) (hT : T∈F) : (fiber T).card=(fiber U).card := by
    obtain ⟨q,hq⟩ := trans T hT U hU
    let shift := Equiv.mulLeft q
    have eq : (fiber T).map shift.toEmbedding =fiber U := by
      ext p
      rw [Finset.mem_map_equiv]
      simp only [fiber,mem_filter,mem_univ,true_and]
      change rename (q⁻¹*p).val D=T ↔ rename p.val D=U
      constructor
      · intro h
        rw [←hq,←h,←rename_mul]
        simp
      · intro h
        have tt := congrArg (rename (q⁻¹).val) h
        rw [←hq,←rename_mul,←rename_mul] at tt
        simpa using tt
    rw [←eq,Finset.card_map]
  have total := Finset.sum_card_fiberwise_eq_card_filter (univ : Finset (labels s l t r)) F f
  have all : (univ.filter (fun p => f p∈F))=univ := by ext p;simp [f,act]
  rw [all,Finset.card_univ] at total
  change (∑ T ∈ F,(fiber T).card)=_ at total
  rw [Finset.sum_congr rfl same,Finset.sum_const,nsmul_eq_mul] at total
  exact total

end GraphFamily3198.Orbit
namespace GraphFamily3198.Orbit
open Finset
variable {V : Type} [DecidableEq V] {L : ℕ}

def tag : V⊕V→Bool := Sum.elim (fun _ => true) (fun _ => false)
def data : V⊕V→V := Sum.elim id id
def tagged (b : Bool) (v : V) : V⊕V := if b then Sum.inl v else Sum.inr v
@[simp] theorem tag_tagged (b : Bool) (v : V) : tag (tagged b v)=b := by cases b <;> rfl
@[simp] theorem data_tagged (b : Bool) (v : V) : data (tagged b v)=v := by cases b <;> rfl
@[simp] theorem tagged_data (x : V⊕V) : tagged (tag x) (data x)=x := by cases x <;> rfl

def piece (σ : Equiv.Perm (V⊕V)) (same : ∀ x,tag (σ x)=tag x) (b : Bool) : Equiv.Perm V where
  toFun x := data (σ (tagged b x))
  invFun x := data (σ.symm (tagged b x))
  left_inv x := by
    change data (σ.symm (tagged b (data (σ (tagged b x)))))=x
    have hb : tag (σ (tagged b x))=b := (same _).trans (tag_tagged ..)
    have hz : tagged b (data (σ (tagged b x)))=σ (tagged b x) := by
      conv_lhs => arg 1;rw [←hb]
      rw [tagged_data]
    rw [hz,Equiv.symm_apply_apply,data_tagged]
  right_inv x := by
    change data (σ (tagged b (data (σ.symm (tagged b x)))))=x
    have eq := same (σ.symm (tagged b x))
    rw [Equiv.apply_symm_apply,tag_tagged] at eq
    have hz : tagged b (data (σ.symm (tagged b x)))=σ.symm (tagged b x) := by
      conv_lhs => arg 1;rw [eq]
      rw [tagged_data]
    rw [hz,Equiv.apply_symm_apply,data_tagged]

theorem piece_tag (σ : Equiv.Perm (V⊕V)) (same : ∀ x,tag (σ x)=tag x) (b : Bool) (v : V) :
    tagged b (piece σ same b v) = σ (tagged b v) := by
  change tagged b (data _) = _
  have hb : tag (σ (tagged b v))=b := (same _).trans (tag_tagged ..)
  conv_lhs => arg 1;rw [←hb]
  exact tagged_data _

def Along (a b : V⊕V) (e : V×V) := (a=.inl e.1 ∧ b=.inr e.2) ∨ (a=.inr e.2 ∧ b=.inl e.1)
theorem alternate {a b : V⊕V} {e : V×V} (h : Along a b e) : tag b= !tag a := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl

abbrev Slot (L : ℕ) := Fin 2×Fin (L+1)
structure Chart (V : Type) (L : ℕ) (s l t r : V) (D : Finset (V×V)) where
  walk : Slot L ≃ (V⊕V)
  first : walk (0,0)=.inl s ∧ walk (1,0)=.inl l
  last : (walk (0,Fin.last L)=.inr t ∧ walk (1,Fin.last L)=.inr r) ∨
    (walk (0,Fin.last L)=.inr r ∧ walk (1,Fin.last L)=.inr t)
  step : ∀ j (i : Fin L),∃ e∈D,Along (walk (j,i.castSucc)) (walk (j,i.succ)) e
  card : D.card=2*L

variable {s l t r : V} {D D' : Finset (V×V)} (f : Chart V L s l t r D) (g : Chart V L s l t r D')

theorem chart_tag (j : Fin 2) (i : Fin (L+1)) : tag (f.walk (j,i))=tag (g.walk (j,i)) := by
  induction i using Fin.induction with
  | zero =>
    fin_cases j
    · change tag (f.walk (0,0))=tag (g.walk (0,0));rw [f.first.1,g.first.1]
    · change tag (f.walk (1,0))=tag (g.walk (1,0));rw [f.first.2,g.first.2]
  | succ i ih =>
    obtain ⟨_,_,ff⟩ := f.step j i
    obtain ⟨_,_,gg⟩ := g.step j i
    rw [alternate ff,alternate gg,ih]

def matchWalk := f.walk.symm.trans g.walk
theorem sameSide (v : V⊕V) : tag (matchWalk f g v)=tag v := by
  obtain ⟨⟨j,i⟩,rfl⟩ := f.walk.surjective v
  simpa [matchWalk] using (chart_tag f g j i).symm

def renamePair : PairPerm V := (piece (matchWalk f g) (sameSide f g) true,piece (matchWalk f g) (sameSide f g) false)

theorem matchLeft (v : V) : Sum.inl ((renamePair f g).1 v)=matchWalk f g (Sum.inl v) :=
  piece_tag _ (sameSide f g) true v
theorem matchRight (v : V) : Sum.inr ((renamePair f g).2 v)=matchWalk f g (Sum.inr v) :=
  piece_tag _ (sameSide f g) false v

theorem chartLabel : renamePair f g ∈ labels s l t r := by
  have atSite (z : Slot L) : matchWalk f g (f.walk z)=g.walk z := by simp [matchWalk]
  have left (j : Fin 2) (v : V) (hf : f.walk (j,0)=Sum.inl v) (hg : g.walk (j,0)=Sum.inl v) :
      (renamePair f g).1 v=v := by
    apply Sum.inl.inj (β:=V)
    exact (matchLeft f g v).trans ((congrArg (matchWalk f g) hf.symm).trans ((atSite _).trans hg))
  have right (j : Fin 2) (v v' : V) (hf : f.walk (j,Fin.last L)=Sum.inr v)
      (hg : g.walk (j,Fin.last L)=Sum.inr v') : (renamePair f g).2 v=v' := by
    apply Sum.inr.inj (α:=V)
    exact (matchRight f g v).trans ((congrArg (matchWalk f g) hf.symm).trans ((atSite _).trans hg))
  refine ⟨left 0 s f.first.1 g.first.1,left 1 l f.first.2 g.first.2,?_⟩
  rcases f.last with ⟨a,b⟩|⟨a,b⟩ <;> rcases g.last with ⟨c,d⟩|⟨c,d⟩
  · exact .inl ⟨right _ _ _ a c,right _ _ _ b d⟩
  · exact .inr ⟨right _ _ _ a c,right _ _ _ b d⟩
  · exact .inr ⟨right _ _ _ b d,right _ _ _ a c⟩
  · exact .inl ⟨right _ _ _ b d,right _ _ _ a c⟩

end GraphFamily3198.Orbit
namespace GraphFamily3198.Orbit
open Finset
variable {V : Type} [DecidableEq V] {L : ℕ} {s l t r : V} {D D' : Finset (V×V)}
variable (f : Chart V L s l t r D) (g : Chart V L s l t r D')
noncomputable def chosen (z : Fin 2×Fin L) := (f.step z.1 z.2).choose
theorem chosen_mem (z : Fin 2×Fin L) : chosen f z∈D := (f.step z.1 z.2).choose_spec.1
theorem chosen_along (z : Fin 2×Fin L) : Along (f.walk (z.1,z.2.castSucc)) (f.walk (z.1,z.2.succ)) (chosen f z) :=
  (f.step z.1 z.2).choose_spec.2

theorem endpoints {u v u' v' : V⊕V} {e : V×V} (h : Along u v e) (h' : Along u' v' e) :
    (u=u' ∧ v=v') ∨ (u=v' ∧ v=u') := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases h' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp

theorem chosen_inj : Function.Injective (chosen f) := by
  rintro ⟨p,i⟩ ⟨q,j⟩ eq
  have hp := chosen_along f (p,i)
  rw [eq] at hp
  rcases endpoints hp (chosen_along f (q,j)) with ⟨l,r⟩|⟨l,r⟩
  · have e := f.walk.injective l
    exact Prod.ext (show p=q from congrArg Prod.fst e) (show i=j from Fin.ext (congrArg (fun z : Slot L => z.2.val) e))
  · have a := congrArg (fun z : Slot L => z.2.val) (f.walk.injective l)
    have b := congrArg (fun z : Slot L => z.2.val) (f.walk.injective r)
    simp at a b;omega

theorem all_chosen : univ.image (chosen f)=D := by
  apply Finset.eq_of_subset_of_card_le
  · intro e he
    obtain ⟨z,_,rfl⟩ := mem_image.mp he
    exact chosen_mem f z
  · simp [Finset.card_image_of_injective _ (chosen_inj f),f.card]

theorem along_unique {a b : V⊕V} {e e' : V×V} (h : Along a b e) (h' : Along a b e') : e=e' := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases h' with ⟨i,j⟩|⟨i,j⟩ <;> simp_all [Prod.ext_iff]

theorem edgeMatch (z : Fin 2×Fin L) :
    ((renamePair f g).1 (chosen f z).1,(renamePair f g).2 (chosen f z).2)=chosen g z := by
  apply along_unique _ (chosen_along g z)
  obtain h|h := chosen_along f z
  · left
    constructor
    · rw [matchLeft,←h.1];simp [matchWalk]
    · rw [matchRight,←h.2];simp [matchWalk]
  · right
    constructor
    · rw [matchRight,←h.1];simp [matchWalk]
    · rw [matchLeft,←h.2];simp [matchWalk]

include f g in
theorem chart_trans : ∃ p : labels s l t r,rename p.val D=D' := by
  refine ⟨⟨renamePair f g,chartLabel f g⟩,?_⟩
  have eq : rename (renamePair f g) D=D' := by
    apply Finset.eq_of_subset_of_card_le
    · intro e he
      obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp he
      rw [←all_chosen f] at ha
      obtain ⟨z,_,rfl⟩ := mem_image.mp ha
      change ((renamePair f g).1 (chosen f z).1,(renamePair f g).2 (chosen f z).2)∈D'
      rw [edgeMatch];exact chosen_mem g z
    · simp only [rename,Finset.card_map,f.card,g.card,Nat.le_refl]
  exact eq

end GraphFamily3198.Orbit
namespace GraphFamily3198.Orbit
open Finset
variable {V : Type} [DecidableEq V] {L : ℕ} {s l t r : V} {D : Finset (V×V)}
variable (f : Chart V L s l t r D)

def transport (p : labels s l t r) : Chart V L s l t r (rename p.val D) where
  walk := f.walk.trans (p.val.1.sumCongr p.val.2)
  first := by
    obtain ⟨hs,hl,_⟩ := p.property
    constructor
    · simp only [Equiv.trans_apply,f.first.1,Equiv.sumCongr_apply,Sum.map_inl,hs]
    · simp only [Equiv.trans_apply,f.first.2,Equiv.sumCongr_apply,Sum.map_inl,hl]
  last := by
    obtain ⟨_,_,hp⟩ := p.property
    rcases f.last with ⟨a,b⟩|⟨a,b⟩ <;> rcases hp with ⟨c,d⟩|⟨c,d⟩ <;>
      simp only [Equiv.trans_apply,a,b,Equiv.sumCongr_apply,Sum.map_inr,c,d,or_true,true_or,and_self]
  step := by
    intro j i
    obtain ⟨e,he,adj⟩ := f.step j i
    refine ⟨(p.val.1 e.1,p.val.2 e.2),Finset.mem_map.mpr ⟨e,he,rfl⟩,?_⟩
    rcases adj with ⟨a,b⟩|⟨a,b⟩
    · left;simp [a,b]
    · right;simp [a,b]
  card := by simp [rename,f.card]

noncomputable def chartFamily [Fintype V] (L : ℕ) (s l t r : V) :=
  Finset.univ.filter fun D : Finset (V×V) => @decide (Nonempty (Chart V L s l t r D)) (Classical.propDecidable _)

theorem family_uniform [Fintype V] (D U : Finset (V×V)) (dchart : Chart V L s l t r D)
    (uchart : Chart V L s l t r U) :
    letI := Fintype.ofFinite (labels s l t r)
    (chartFamily L s l t r).card*
      (univ.filter (fun p : labels s l t r => rename p.val D=U)).card=Fintype.card (labels s l t r) := by
  classical
  apply uniform s l t r _ D
  · intro p;simp [chartFamily,show Nonempty (Chart V L s l t r (rename p.val D)) from ⟨transport dchart p⟩]
  · intro a ha b hb
    simp only [chartFamily,mem_filter,mem_univ,true_and,decide_eq_true_eq] at ha hb
    exact chart_trans ha.some hb.some
  · simp [chartFamily,show Nonempty (Chart V L s l t r U) from ⟨uchart⟩]

end GraphFamily3198.Orbit
namespace GraphFamily3198.Orbit
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {L : ℕ}
abbrev Fresh (b : ℕ) := Fin 2×Fin b
abbrev Extended (V : Type) (b : ℕ) := V ⊕ Fresh b

def locate (L b : ℕ) (i : Fin (L+2*b+1)) : Fin (L+1)⊕(Fin b×Bool) :=
  if h : i.val<L+1 then .inl ⟨i.val,h⟩
  else .inr (⟨(i.val-(L+1))/2,by have := i.isLt;omega⟩,decide ((i.val-(L+1)) % 2=1))

def index (L b : ℕ) : (Fin (L+1)⊕(Fin b×Bool))→Fin (L+2*b+1)
  | .inl i => ⟨i.val,by have := i.isLt;omega⟩
  | .inr (j,a) => ⟨L+1+2*j.val+a.toNat,by have := j.isLt;cases a <;> simp <;> omega⟩

theorem index_locate (L b : ℕ) (i : Fin (L+2*b+1)) : index L b (locate L b i)=i := by
  unfold locate
  split
  · rfl
  · apply Fin.ext
    simp only [index]
    by_cases eq : (i.val-(L+1)) % 2=1 <;> simp only [eq,decide_true,decide_false,Bool.toNat_true,Bool.toNat_false] <;> omega

theorem locate_index (L b : ℕ) (v : Fin (L+1)⊕(Fin b×Bool)) : locate L b (index L b v)=v := by
  rcases v with i|⟨j,x⟩
  · simp [index,locate,i.isLt]
  · unfold locate
    split
    · rename_i h
      change L+1+2*j.val+x.toNat<L+1 at h
      omega
    · apply congrArg Sum.inr
      apply Prod.ext
      · apply Fin.ext
        change (L+1+2*j.val+x.toNat-(L+1))/2=j.val
        cases x <;> simp <;> omega
      · change decide ((L+1+2*j.val+x.toNat-(L+1)) % 2=1)=x
        cases x <;> simp <;> omega

def expanded (b : ℕ) (f : Slot L ≃ (V⊕V)) (dst : Equiv.Perm (Fin 2)) (z : Slot (L+2*b)) :
    (Extended V b⊕Extended V b) :=
  match locate L b z.2 with
  | .inl i => Sum.map Sum.inl Sum.inl (f (z.1,i))
  | .inr (i,false) => .inl (.inr (dst z.1,i))
  | .inr (i,true) => .inr (.inr (dst z.1,i))

def reverted (b : ℕ) (f : Slot L ≃ (V⊕V)) (dst : Equiv.Perm (Fin 2)) :
    (Extended V b⊕Extended V b)→Slot (L+2*b)
  | .inl (.inl a) => ((f.symm (.inl a)).1,index L b (.inl (f.symm (.inl a)).2))
  | .inr (.inl a) => ((f.symm (.inr a)).1,index L b (.inl (f.symm (.inr a)).2))
  | .inl (.inr (j,i)) => (dst.symm j,index L b (.inr (i,false)))
  | .inr (.inr (j,i)) => (dst.symm j,index L b (.inr (i,true)))

def expandedEquiv (b : ℕ) (f : Slot L ≃ (V⊕V)) (dst : Equiv.Perm (Fin 2)) :
    Slot (L+2*b) ≃ (Extended V b⊕Extended V b) where
  toFun := expanded b f dst
  invFun := reverted b f dst
  left_inv := by
    rintro ⟨j,i⟩
    have inv := index_locate L b i
    rcases h : locate L b i with h₀|⟨h₀,c⟩
    · rw [h] at inv
      cases e : f (j,h₀) with
      | inl a =>
        have ef := congrArg f.symm e.symm
        simp only [Equiv.symm_apply_apply] at ef
        simp [expanded,h,e,reverted,ef,inv]
      | inr a =>
        have ef := congrArg f.symm e.symm
        simp only [Equiv.symm_apply_apply] at ef
        simp [expanded,h,e,reverted,ef,inv]
    · rw [h] at inv
      cases c <;> simp [expanded,h,reverted,inv]
  right_inv := by
    rintro ((v|⟨j,i⟩)|(v|⟨j,i⟩)) <;>
      simp [reverted,expanded,locate_index]

end GraphFamily3198.Orbit
namespace GraphFamily3198.Orbit
open Finset
variable {V : Type} [DecidableEq V] {L b : ℕ}

def oldName (b : ℕ) : V↪Extended V b := ⟨Sum.inl,Sum.inl_injective⟩
def baseEdge (b : ℕ) : (V×V)↪(Extended V b×Extended V b) := (oldName b).prodMap (oldName b)

def exitName (target : Fin 2→V) (i : Fin 2) : Extended V b :=
  if h : 0<b then .inr (i,⟨b-1,by omega⟩) else .inl (target i)

def priorName (target : Fin 2→V) (z : Fresh b) : Extended V b :=
  if h : 0<z.2.val then .inr (z.1,⟨z.2.val-1,by have := z.2.isLt;omega⟩) else .inl (target z.1)

def inLink (target : Fin 2→V) (z : Fresh b) : Extended V b×Extended V b := (.inr z,priorName target z)
def outLink (z : Fresh b) : Extended V b×Extended V b := (.inr z,.inr z)

def padGraph (b : ℕ) (target : Fin 2→V) (D : Finset (V×V)) :=
  D.map (baseEdge b) ∪ (univ.image (inLink target : Fresh b→_) ∪ univ.image (outLink : Fresh b→_))

theorem pad_size (target : Fin 2→V) (D : Finset (V×V)) (card : D.card=2*L) :
    (padGraph b target D).card≤2*(L+2*b) := by
  have h := Finset.card_union_le (D.map (baseEdge b)) (univ.image (inLink target : Fresh b→_) ∪ univ.image (outLink : Fresh b→_))
  have f := Finset.card_union_le (univ.image (inLink target : Fresh b→_)) (univ.image (outLink : Fresh b→_))
  have g := Finset.card_image_le (s:=(univ : Finset (Fresh b))) (f:=inLink target)
  have j := Finset.card_image_le (s:=(univ : Finset (Fresh b))) (f:=outLink (V:=V))
  simp only [Finset.card_map,card] at h
  simp only [Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Fresh] at g j
  change _ ≤ _
  exact h.trans (by omega)

theorem expanded_orig (walk : Slot L ≃ (V⊕V)) (dst : Equiv.Perm (Fin 2)) (q : Fin 2) (i : Fin (L+1)) :
    expandedEquiv b walk dst (q,index L b (.inl i))=Sum.map Sum.inl Sum.inl (walk (q,i)) := by
  simp [expandedEquiv,expanded,locate_index]

theorem expanded_l (walk : Slot L ≃ (V⊕V)) (dst : Equiv.Perm (Fin 2)) (q : Fin 2) (i : Fin b) :
    expandedEquiv b walk dst (q,index L b (.inr (i,false)))=.inl (.inr (dst q,i)) := by
  simp [expandedEquiv,expanded,locate_index]

theorem expanded_r (walk : Slot L ≃ (V⊕V)) (dst : Equiv.Perm (Fin 2)) (q : Fin 2) (i : Fin b) :
    expandedEquiv b walk dst (q,index L b (.inr (i,true)))=.inr (.inr (dst q,i)) := by
  simp [expandedEquiv,expanded,locate_index]

theorem extend_step {s l t r : V} {D : Finset (V×V)} (f : Chart V L s l t r D)
    (target : Fin 2→V) (dst : Equiv.Perm (Fin 2)) (ends : ∀ q,f.walk (q,Fin.last L)=.inr (target (dst q)))
    (q : Fin 2) (i : Fin (L+2*b)) :
    ∃ e∈padGraph b target D,Along (expandedEquiv b f.walk dst (q,i.castSucc))
      (expandedEquiv b f.walk dst (q,i.succ)) e := by
  by_cases base : i.val<L
  · let u : Fin L := ⟨i.val,base⟩
    have bef : i.castSucc=index L b (.inl u.castSucc) := rfl
    have aft : i.succ=index L b (.inl u.succ) := rfl
    obtain ⟨e,he,h⟩ := f.step q u
    refine ⟨baseEdge b e,mem_union_left _ (Finset.mem_map_of_mem _ he),?_⟩
    rw [bef,aft,expanded_orig,expanded_orig]
    rcases h with ⟨a,c⟩|⟨a,c⟩ <;> simp [Along,a,c,baseEdge,oldName]
  · let j : Fin b := ⟨(i.val-L)/2,by have := i.isLt;omega⟩
    let z : Fresh b := (dst q,j)
    by_cases odd : (i.val-L) % 2=1
    · have p : i.castSucc=index L b (.inr (j,false)) := by apply Fin.ext;change i.val=L+1+2*j.val+0;dsimp [j];omega
      have a : i.succ=index L b (.inr (j,true)) := by apply Fin.ext;change i.val+1=L+1+2*j.val+1;dsimp [j];omega
      refine ⟨outLink z,mem_union_right _ (mem_union_right _ (mem_image_of_mem _ (mem_univ z))),Or.inl ?_⟩
      rw [p,a,expanded_l,expanded_r];exact ⟨rfl,rfl⟩
    · have a : i.succ=index L b (.inr (j,false)) := by apply Fin.ext;change i.val+1=L+1+2*j.val+0;dsimp [j];omega
      refine ⟨inLink target z,mem_union_right _ (mem_union_left _ (mem_image_of_mem _ (mem_univ z))),Or.inr ⟨?_,?_⟩⟩
      · by_cases pos : 0<j.val
        · let k : Fin b := ⟨j.val-1,by have := j.isLt;omega⟩
          have u : i.castSucc=index L b (.inr (k,true)) := by
            clear a
            apply Fin.ext;change i.val=L+1+2*((i.val-L)/2-1)+1
            change 0<(i.val-L)/2 at pos
            omega
          rw [u,expanded_r]
          simp [inLink,priorName,z,pos,k]
        · have old : i.castSucc=index L b (.inl (Fin.last L)) := by
            apply Fin.ext;change i.val=L;dsimp [j] at pos;omega
          rw [old,expanded_orig,ends]
          simp [inLink,priorName,z,pos]
      · rw [a,expanded_l];rfl

end GraphFamily3198.Orbit
namespace GraphFamily3198.Orbit
open Finset
variable {V : Type} [DecidableEq V] {L b : ℕ} {s l t r : V} {D : Finset (V×V)}

theorem pad_last (f : Chart V L s l t r D) (target : Fin 2→V) (dst : Equiv.Perm (Fin 2))
    (ends : ∀ q,f.walk (q,Fin.last L)=.inr (target (dst q))) (q : Fin 2) :
    expandedEquiv b f.walk dst (q,Fin.last (L+2*b))=.inr (exitName target (dst q)) := by
  by_cases pos : 0<b
  · let e : Fin b := ⟨b-1,by omega⟩
    have last : Fin.last (L+2*b)=index L b (.inr (e,true)) := by
      apply Fin.ext;change L+2*b=L+1+2*(b-1)+1;omega
    rw [last,expanded_r]
    simp [exitName,pos,e]
  · have last : Fin.last (L+2*b)=index L b (.inl (Fin.last L)) := by
      apply Fin.ext;change L+2*b=L;omega
    rw [last,expanded_orig,ends];simp [exitName,pos]

theorem permBool (σ : Equiv.Perm (Fin 2)) : (σ 0=0 ∧ σ 1=1) ∨ (σ 0=1 ∧ σ 1=0) := by
  have neq : σ 0≠σ 1 := fun h => (by decide : (0:Fin 2)≠1) (σ.injective h)
  have e₀ := (σ 0).isLt
  have e₁ := (σ 1).isLt
  simp only [Fin.ext_iff,Fin.val_zero,Fin.val_one] at *
  omega

noncomputable def paddedChart (f : Chart V L s l t r D) (target : Fin 2→V) (dst : Equiv.Perm (Fin 2))
    (ends : ∀ q,f.walk (q,Fin.last L)=.inr (target (dst q))) :
    Chart (Extended V b) (L+2*b) (.inl s) (.inl l) (exitName target 0) (exitName target 1) (padGraph b target D) := by
  let walk := expandedEquiv b f.walk dst
  have first (j : Fin 2) : walk (j,0)=Sum.map Sum.inl Sum.inl (f.walk (j,0)) := expanded_orig (b:=b) f.walk dst j (0 : Fin (L+1))
  have step := extend_step (b:=b) f target dst ends
  let paths : Layout.Paths (Extended V b) (L+2*b) :=
    {walk := walk,unique := walk.injective,step := fun z => (step z.1 z.2).choose,
     joins := fun j i => (step j i).choose_spec.2}
  have subset : paths.edges ⊆ padGraph b target D := by
    intro e he
    obtain ⟨⟨q,i⟩,rfl⟩ := (Layout.path_mem_edges paths e).mp he
    exact (step q i).choose_spec.1
  have c := (paths.card_edges ▸ Finset.card_le_card subset)
  refine ⟨walk,⟨?_,?_⟩,?_,step,Nat.le_antisymm (pad_size target D f.card) c⟩
  · rw [first,f.first.1];rfl
  · rw [first,f.first.2];rfl
  · rcases permBool dst with ⟨x,y⟩|⟨x,y⟩
    · exact Or.inl ⟨by simpa [walk,x] using pad_last (b:=b) f target dst ends 0,by simpa [walk,y] using pad_last (b:=b) f target dst ends 1⟩
    · exact Or.inr ⟨by simpa [walk,x] using pad_last (b:=b) f target dst ends 0,by simpa [walk,y] using pad_last (b:=b) f target dst ends 1⟩

end GraphFamily3198.Orbit
namespace GraphFamily3198.Layout
open Finset Orbit

def baseTarget (k : ℕ) (q : Fin 2) : Port k := if q=0 then .tail (Fin.last _) else .terminal 3
def align (x : Input k) : Equiv.Perm (Fin 2) := if x.count % 2=0 then 1 else Equiv.swap 0 1
def targetRow (x : Input k) : Equiv.Perm (Fin 2) := (align x).trans (Equiv.swap 0 1)

noncomputable def originalOrder (x : Input k) : Slot (3*dist k+4) ≃ Vertex k :=
  Equiv.ofBijective (gridPaths x x).walk ⟨(gridPaths x x).unique,by
    intro v
    have sur := (Finite.injective_iff_bijective.mp (moved_inj x x)).2
    obtain ⟨u,eu⟩ := sur (rank v)
    obtain ⟨z,hz⟩ := (weave_bijective (dist k)).2 u
    refine ⟨z,?_⟩
    change unrank (moved x x (weave _ z))=v
    rw [hz,eu,unrank_rank]⟩

noncomputable def orderedWalk (x : Input k) : Slot (3*dist k+4) ≃ Vertex k :=
  ((align x).prodCongr (Equiv.refl _)).trans (originalOrder x)

theorem ordered_last (x : Input k) (q : Fin 2) :
    orderedWalk x (q,Fin.last _) = Sum.inr (baseTarget k (targetRow x q)) := by
  change (gridPaths x x).walk (align x q,Fin.last _) = Sum.inr _
  by_cases even : x.count % 2=0 <;> fin_cases q <;>
    simp [align,targetRow,baseTarget,even,path_last_long,path_last_short]

noncomputable def graphChart (x : Input k) :
    Chart (Port k) (3*dist k+4) (.terminal 0) (.terminal 2) (baseTarget k 0) (baseTarget k 1) (raw x x) := by
  refine ⟨orderedWalk x,?_,?_,?_,?_⟩
  · change (gridPaths x x).walk (align x 0,0)=_ ∧ (gridPaths x x).walk (align x 1,0)=_
    by_cases even : x.count % 2=0 <;> simp [align,even,path_first_long,path_first_short,startLane,shift,j]
  · rcases Orbit.permBool (targetRow x) with ⟨h,e⟩|⟨h,e⟩
    · exact .inl ⟨by simpa [h] using ordered_last x 0,by simpa [e] using ordered_last x 1⟩
    · exact .inr ⟨by simpa [h] using ordered_last x 0,by simpa [e] using ordered_last x 1⟩
  · intro q i
    exact touch_all x x (align x q) i
  · rw [←grid_edges];exact (gridPaths x x).card_edges

theorem graphChart_last (x : Input k) (q : Fin 2) :
    (graphChart x).walk (q,Fin.last _)=Sum.inr (baseTarget k (targetRow x q)) := ordered_last x q

noncomputable def fullChart (x : Input k) (b : ℕ) :=
  paddedChart (b:=b) (graphChart x) (baseTarget k) (targetRow x) (graphChart_last x)

theorem full_last (x : Input k) (b : ℕ) (q : Fin 2) :
    (fullChart x b).walk (q,Fin.last _)=Sum.inr (exitName (b:=b) (baseTarget k) (targetRow x q)) :=
  pad_last (b:=b) (graphChart x) (baseTarget k) (targetRow x) (graphChart_last x) q

theorem port_card (x : Input k) : Fintype.card (Port k)=3*dist k+5 := by
  have v := Fintype.card_congr (originalOrder x)
  simp only [Slot,Vertex,Fintype.card_fin,Fintype.card_prod,Fintype.card_sum] at v
  omega

end GraphFamily3198.Layout

namespace GraphFamily3198.Path
open Finset

abbrev V (m : ℕ) := Fin ((2*m+1)+1)
abbrev Site (m : ℕ) := Fin 2 × Fin (m+1)
def number (m : ℕ) : Site m ≃ V m :=
  finProdFinEquiv.trans (finCongr (by omega : 2*(m+1)=(2*m+1)+1))

theorem setPair {X Y : Type} [DecidableEq Y] (e : X≃Y) {i j : X} (ij : i≠j) {s l : Y} (sl : s≠l) :
    ∃ v : X≃Y,v i=s ∧ v j=l := by
  let a := e.trans (Equiv.swap (e i) s)
  have ai : a i=s := Equiv.swap_apply_left ..
  have neq : a j≠s := fun eq => ij (a.injective (ai.trans eq.symm))
  refine ⟨a.trans (Equiv.swap (a j) l),?_,Equiv.swap_apply_left ..⟩
  change Equiv.swap (a j) l (a i)=s
  rw [ai,Equiv.swap_apply_of_ne_of_ne neq.symm sl]

def point (m : ℕ) (L R : Site m≃V m) (j : Fin 2) (i : V m) : V m ⊕ V m :=
  let t : Fin (m+1) := ⟨i.val/2,by have := i.isLt;omega⟩
  if i.val % 2=0 then Sum.inl (L (j,t)) else Sum.inr (R (j,t))

def inverse (m : ℕ) (L R : Site m≃V m) : V m⊕V m → Fin 2×V m
  | .inl x => let p := L.symm x; (p.1,⟨2*p.2.val,by have := p.2.isLt;omega⟩)
  | .inr x => let p := R.symm x; (p.1,⟨2*p.2.val+1,by have := p.2.isLt;omega⟩)

def weave (m : ℕ) (L R : Site m≃V m) : (Fin 2×V m) ≃ (V m⊕V m) where
  toFun j := point m L R j.1 j.2
  invFun := inverse m L R
  left_inv := by
    rintro ⟨j,i⟩
    unfold point
    dsimp only
    split_ifs with even
    all_goals simp only [inverse,Equiv.symm_apply_apply,Prod.mk.injEq,true_and];apply Fin.ext;dsimp;omega
  right_inv := by
    rintro (x|x)
    · simp only [inverse,point,show ∀ k : ℕ,2*k % 2=0 by intro k;omega,ite_true]
      convert congrArg Sum.inl (L.apply_symm_apply x) using 1
      congr 3 <;> ext <;> simp <;> omega
    · simp only [inverse,point,show ∀ k : ℕ,(2*k+1) % 2≠0 by intro k;omega,ite_false]
      convert congrArg Sum.inr (R.apply_symm_apply x) using 1
      congr 3 <;> ext <;> simp <;> omega

def edge (m : ℕ) (L R : Site m≃V m) (s : Fin 2×Fin (2*m+1)) : V m×V m :=
  (L (s.1,⟨(s.2.val+1)/2,by have := s.2.isLt;omega⟩),
   R (s.1,⟨s.2.val/2,by have := s.2.isLt;omega⟩))

theorem edge_inj (m : ℕ) (L R : Site m≃V m) : Function.Injective (edge m L R) := by
  rintro ⟨j,i⟩ ⟨j',i'⟩ eq
  obtain ⟨left,right⟩ := Prod.mk.inj eq
  obtain ⟨a,b⟩ := Prod.mk.inj (L.injective left)
  obtain ⟨_,c⟩ := Prod.mk.inj (R.injective right)
  have p := congrArg Fin.val b
  have q := congrArg Fin.val c
  refine Prod.ext a (Fin.ext ?_)
  change i.val=i'.val
  change (i.val+1)/2=(i'.val+1)/2 at p
  change i.val/2=i'.val/2 at q
  omega

noncomputable def family (m : ℕ) (s l t r : V m) : Finset (Finset (V m×V m)) := by
  classical
  exact univ.filter fun D => D.card=2*(2*m+1) ∧ ∃ f : (Fin 2×V m)≃(V m⊕V m),
    f (0,0)=Sum.inl s ∧ f (1,0)=Sum.inl l ∧
    ((f (0,Fin.last (2*m+1))=Sum.inr t ∧ f (1,Fin.last (2*m+1))=Sum.inr r) ∨
     (f (0,Fin.last (2*m+1))=Sum.inr r ∧ f (1,Fin.last (2*m+1))=Sum.inr t)) ∧
    ∀ (j : Fin 2) (i : Fin (2*m+1)),∃ e∈D,
      (f (j,i.castSucc)=Sum.inl e.1 ∧ f (j,i.succ)=Sum.inr e.2) ∨
      (f (j,i.castSucc)=Sum.inr e.2 ∧ f (j,i.succ)=Sum.inl e.1)

theorem inhabitedFamily (m : ℕ) (s l t r : V m) (sl : s≠l) (tr : t≠r) : 0<(family m s l t r).card := by
  classical
  obtain ⟨L,l0,l1⟩ := setPair (number m) (i:=(0,0)) (j:=(1,0))
    (by intro h;have e := congrArg Prod.fst h;exact (by decide : (0:Fin 2)≠1) e) sl
  obtain ⟨R,r0,r1⟩ := setPair (number m) (i:=(0,Fin.last m)) (j:=(1,Fin.last m))
    (by intro h;have e := congrArg Prod.fst h;exact (by decide : (0:Fin 2)≠1) e) tr
  let D := univ.image (edge m L R)
  let f := weave m L R
  have top (j : Fin 2) : f (j,Fin.last (2*m+1))=Sum.inr (R (j,Fin.last m)) := by
    change point m L R j (Fin.last (2*m+1))=_
    unfold point
    simp only [Fin.val_last,show (2*m+1) % 2≠0 by omega,ite_false]
    congr 3;apply Fin.ext;dsimp;omega
  have bottom (j : Fin 2) : f (j,0)=Sum.inl (L (j,0)) := by
    change point m L R j 0=_
    simp [point]
  apply Finset.card_pos.mpr
  refine ⟨D,Finset.mem_filter.mpr ⟨mem_univ _,?_,f,(bottom 0).trans (congrArg Sum.inl l0),
    (bottom 1).trans (congrArg Sum.inl l1),Or.inl ⟨(top 0).trans (congrArg Sum.inr r0),(top 1).trans (congrArg Sum.inr r1)⟩,?_⟩⟩
  · simp [D,Finset.card_image_of_injective _ (edge_inj m L R)]
  · intro j i
    refine ⟨edge m L R (j,i),mem_image_of_mem _ (mem_univ _),?_⟩
    change (point m L R j i.castSucc=Sum.inl _ ∧ point m L R j i.succ=Sum.inr _) ∨
      (point m L R j i.castSucc=Sum.inr _ ∧ point m L R j i.succ=Sum.inl _)
    by_cases even : i.val % 2=0
    · left
      simp only [point,Fin.val_castSucc,Fin.val_succ,even,ite_true,show (i.val+1) % 2≠0 by omega,ite_false,
        edge,Sum.inl.injEq,Sum.inr.injEq,Equiv.apply_eq_iff_eq,Prod.mk.injEq,true_and,Fin.ext_iff] <;> omega
    · right
      simp only [point,Fin.val_castSucc,Fin.val_succ,even,ite_false,show (i.val+1) % 2=0 by omega,ite_true,
        edge,Sum.inl.injEq,Sum.inr.injEq,Equiv.apply_eq_iff_eq,Prod.mk.injEq,true_and,Fin.ext_iff] <;> omega

end GraphFamily3198.Path
namespace GraphFamily3198.Layout
open Finset

def stageSwap (h : Fin 6) : Equiv.Perm Lane :=
  if h.val % 3=0 then Equiv.swap 1 3 else if h.val % 3=1 then Equiv.swap 0 1 else Equiv.swap 2 3

def ownerBit (x y : Bool) (h : Fin 6) := if h.val % 3=0 then x else y

def single (σ : Equiv.Perm Lane) (q : Bool) : Equiv.Perm Lane := if q then σ else 1

theorem six_stage_action : ∀ (x y : Bool) (p : Lane),
    single (stageSwap 5) (ownerBit x y 5)
      (single (stageSwap 4) (ownerBit x y 4)
       (single (stageSwap 3) (ownerBit x y 3)
        (single (stageSwap 2) (ownerBit x y 2)
         (single (stageSwap 1) (ownerBit x y 1)
          (single (stageSwap 0) (ownerBit x y 0) p)))))=shift (x && y).toNat p := by decide

def activeCount {b : ℕ} (S : Finset (Fin b)) (n : ℕ) := (S.filter (fun i => i.val<n)).card

theorem count_start {b : ℕ} (S : Finset (Fin b)) : activeCount S 0=0 := by simp [activeCount]
theorem count_end {b : ℕ} (S : Finset (Fin b)) : activeCount S b=S.card := by
  rw [activeCount,Finset.filter_true_of_mem (fun i _ => i.isLt)]

theorem count_next {b : ℕ} (S : Finset (Fin b)) (i : Fin b) :
    activeCount S (i.val+1)=activeCount S i.val+(decide (i∈S)).toNat := by
  by_cases mem : i∈S
  · have plus : S.filter (fun j => j.val < i.val+1)=insert i (S.filter (fun j => j.val < i.val)) := by
      ext j;simp only [mem_filter,mem_insert]
      constructor
      · rintro ⟨h,lt⟩
        by_cases eq : j.val=i.val
        · exact .inl (Fin.ext eq)
        · exact .inr ⟨h,by omega⟩
      · rintro (rfl|⟨h,lt⟩)
        · exact ⟨mem,by omega⟩
        · exact ⟨h,by omega⟩
    simp only [activeCount,plus,Finset.card_insert_of_notMem (show i∉S.filter (fun j => j.val < i.val) by simp),mem,decide_true,Bool.toNat_true]
  · have no : S.filter (fun j => j.val < i.val+1)=S.filter (fun j => j.val < i.val) := by
      ext j
      simp only [mem_filter]
      constructor
      · rintro ⟨h,lt⟩
        have ne : j.val≠i.val := fun eq => mem (Fin.ext eq ▸ h)
        exact ⟨h,by omega⟩
      · rintro ⟨h,lt⟩;exact ⟨h,by omega⟩
    simp only [activeCount,no,mem,decide_false,Bool.toNat_false,Nat.add_zero]

theorem bank_action {b : ℕ} (word : ℕ→Equiv.Perm Lane) (atStage : ℕ)
    (mask : Finset (Fin b)) (h : Fin 6)
    (localSteps : ∀ i : Fin b,word (atStage+i.val)=single (stageSwap h) (decide (i∈mask)))
    (p : Lane) : run word (atStage+b) p =
      single (stageSwap h) (decide (mask.card % 2=1)) (run word atStage p) := by
  have cancel (p : Lane) : stageSwap h (stageSwap h p)=p := by
    unfold stageSwap;split_ifs <;> exact Equiv.swap_apply_self ..
  have compose (n : ℕ) (bit : Bool) (z : Lane) :
      single (stageSwap h) bit (single (stageSwap h) (decide (n % 2=1)) z)=
      single (stageSwap h) (decide ((n+bit.toNat) % 2=1)) z := by
    cases bit
    · simp [single]
    · by_cases odd : n % 2=1
      · have even : (n+1) % 2≠1 := by omega
        simpa [single,odd,even] using cancel z
      · have next : (n+1) % 2=1 := by omega
        simp [single,odd,next]
  have all (n : ℕ) (hn : n≤b) : run word (atStage+n) p =
      single (stageSwap h) (decide ((activeCount mask n) % 2=1)) (run word atStage p) := by
    induction n with
    | zero => simp [single,count_start]
    | succ n ih =>
      let q : Fin b := ⟨n,hn⟩
      change word (atStage+n) (run word (atStage+n) p)=_
      rw [ih (by omega),localSteps q,count_next mask q]
      exact compose ..
  simpa only [count_end] using all b (by rfl)

end GraphFamily3198.Layout
namespace GraphFamily3198.Layout
open Finset
variable {k b : ℕ}

def offset (b i h : ℕ) := (6*i+h)*b
theorem offset_step (b i h : ℕ) : offset b i (h+1)=offset b i h+b := by simp [offset,Nat.add_mul,Nat.add_assoc]
theorem offset_coordinate (b i : ℕ) : offset b (i+1) 0=offset b i 6 := by simp [offset,Nat.mul_add]

theorem coordinate_action (w : ℕ→Equiv.Perm Lane) (i : Fin k) (X Y : Finset (Fin k))
    (mask : Fin 6→Finset (Fin b))
    (localWord : ∀ h : Fin 6,∀ j : Fin b,w (offset b i.val h.val+j.val)=single (stageSwap h) (decide (j∈mask h)))
    (parity : ∀ h : Fin 6,(mask h).card % 2=(ownerBit (decide (i∈X)) (decide (i∈Y)) h).toNat)
    (p : Lane) : run w (offset b (i.val+1) 0) p =
      shift ((decide (i∈X)) && (decide (i∈Y))).toNat (run w (offset b i.val 0) p) := by
  have step (h : Fin 6) :
      run w (offset b i.val (h.val+1)) p =
        single (stageSwap h) (ownerBit (decide (i∈X)) (decide (i∈Y)) h) (run w (offset b i.val h.val) p) := by
    rw [offset_step,bank_action w _ (mask h) h (localWord h) p,parity h]
    cases ownerBit (decide (i∈X)) (decide (i∈Y)) h <;> rfl
  have h0 : run w (offset b i.val 1) p=single (stageSwap 0) (ownerBit (decide (i∈X)) (decide (i∈Y)) 0) (run w (offset b i.val 0) p) := step 0
  have h1 : run w (offset b i.val 2) p=single (stageSwap 1) (ownerBit (decide (i∈X)) (decide (i∈Y)) 1) (run w (offset b i.val 1) p) := step 1
  have h2 : run w (offset b i.val 3) p=single (stageSwap 2) (ownerBit (decide (i∈X)) (decide (i∈Y)) 2) (run w (offset b i.val 2) p) := step 2
  have h3 : run w (offset b i.val 4) p=single (stageSwap 3) (ownerBit (decide (i∈X)) (decide (i∈Y)) 3) (run w (offset b i.val 3) p) := step 3
  have h4 : run w (offset b i.val 5) p=single (stageSwap 4) (ownerBit (decide (i∈X)) (decide (i∈Y)) 4) (run w (offset b i.val 4) p) := step 4
  have h5 : run w (offset b i.val 6) p=single (stageSwap 5) (ownerBit (decide (i∈X)) (decide (i∈Y)) 5) (run w (offset b i.val 5) p) := step 5
  rw [offset_coordinate,h5,h4,h3,h2,h1,h0,six_stage_action]

theorem stream_action (w : ℕ→Equiv.Perm Lane) (X Y : Finset (Fin k))
    (mask : Fin k→Fin 6→Finset (Fin b))
    (localWord : ∀ i : Fin k,∀ h : Fin 6,∀ j : Fin b,
      w (offset b i.val h.val+j.val)=single (stageSwap h) (decide (j∈mask i h)))
    (parity : ∀ i h,(mask i h).card % 2=(ownerBit (decide (i∈X)) (decide (i∈Y)) h).toNat)
    (p : Lane) : run w (offset b k 0) p=shift (X∩Y).card p := by
  have travelled (j : ℕ) (hj : j≤k) : run w (offset b j 0) p=shift (activeCount (X∩Y) j) p := by
    induction j with
    | zero => simp [offset,run,count_start,shift]
    | succ j ih =>
      let i : Fin k := ⟨j,hj⟩
      have membership : decide (i∈X∩Y)=(decide (i∈X) && decide (i∈Y)) := by simp
      rw [coordinate_action w i X Y (mask i) (localWord i) (parity i) p,ih (by omega),shift_add,count_next (X∩Y) i,membership]
      exact congrArg (fun c => shift c p) (Nat.add_comm ..)
  simpa only [count_end] using travelled k (by rfl)

def source (width : ℕ) (nz : 0<width) (i : ℕ) : Fin 6×Fin width :=
  (⟨i/width % 6,Nat.mod_lt _ (by decide)⟩,⟨i % width,Nat.mod_lt _ nz⟩)

def word {k b : ℕ} (nz : 0<b) (mask : Fin k→Fin 6→Finset (Fin b)) (i : ℕ) : Equiv.Perm Lane :=
  if h : i/b/6<k then
    let p:=source b nz i
    single (stageSwap p.1) (decide (p.2∈mask ⟨i/b/6,h⟩ p.1))
  else 1

theorem word_at (nz : 0<b) (mask : Fin k→Fin 6→Finset (Fin b)) (i : Fin k) (h : Fin 6) (j : Fin b) :
    word nz mask (offset b i.val h.val+j.val)=single (stageSwap h) (decide (j∈mask i h)) := by
  let z := offset b i.val h.val+j.val
  have div : z/b=6*i.val+h.val := by
    dsimp [z,offset];rw [Nat.add_comm,Nat.add_mul_div_right _ _ nz,Nat.div_eq_of_lt j.isLt,Nat.zero_add]
  have rem : z % b=j.val := by simp [z,offset,Nat.add_mod,Nat.mod_eq_of_lt j.isLt]
  have co : z/b/6=i.val := by rw [div];omega
  have hh : z/b % 6=h.val := by rw [div];omega
  change word nz mask z=_
  have S : source b nz z=(h,j) := Prod.ext (Fin.ext hh) (Fin.ext rem)
  have ci (h' : z/b/6<k) : (⟨z/b/6,h'⟩ : Fin k)=i := Fin.ext co
  simp only [word,dif_pos (show z/b/6<k by omega),S,ci]

end GraphFamily3198.Layout
namespace GraphFamily3198.Layout
open Finset Orbit
abbrev stages (k b : ℕ) := 6*k*b
def blank (k : ℕ) : Input k where
  perm := fun _ => 1
  count := 0
  endAt p := by
    have eq (a : ℕ) : run (fun _ => (1 : Equiv.Perm Lane)) a p=p := by
      induction a with
      | zero => rfl
      | succ a ih => exact ih
    simpa [shift] using eq (k+1)

def program {k b : ℕ} (nz : 0<b) (mask : Fin k→Fin 6→Finset (Fin b)) (X Y : Finset (Fin k))
    (parity : ∀ i h,(mask i h).card % 2=(ownerBit (decide (i∈X)) (decide (i∈Y)) h).toNat) :
    Input (stages k b) where
  perm := word nz mask
  count := (X∩Y).card
  endAt p := by
    have h : stages k b/b/6=k := by
      simp [stages,Nat.mul_div_cancel _ nz,Nat.mul_comm 6 k]
    change word nz mask (stages k b) (run (word nz mask) (stages k b) p)=_
    rw [show word nz mask (stages k b)=1 by simp [word,h]]
    exact stream_action (word nz mask) X Y mask (word_at nz mask) parity p

def leftLane (h : Fin 6) : Lane := if h.val % 3=0 then 1 else if h.val % 3=1 then 0 else 2
def rightLane (h : Fin 6) : Lane := if h.val % 3=0 then 3 else if h.val % 3=1 then 1 else 3
theorem lane_ne : ∀ h : Fin 6,leftLane h≠rightLane h := by decide
theorem asSwap (h : Fin 6) : stageSwap h=Equiv.swap (leftLane h) (rightLane h) := by
  unfold stageSwap leftLane rightLane;split_ifs <;> rfl

abbrev FullPort (k b : ℕ) := Extended (Port k) b
def firstL (k b : ℕ) : FullPort k b := .inl (.terminal 0)
def secondL (k b : ℕ) : FullPort k b := .inl (.terminal 2)
def firstR (k b : ℕ) : FullPort k b := exitName (baseTarget k) 0
def secondR (k b : ℕ) : FullPort k b := exitName (baseTarget k) 1

theorem distinctTerminals (k b : ℕ) :
    firstL k b≠secondL k b ∧ firstR k b≠secondR k b := by
  constructor
  · simp [firstL,secondL,Port.terminal.injEq]
  · by_cases hb : 0<b <;> simp [firstR,secondR,exitName,baseTarget,hb]

def copies (m k d : ℕ) := ((2*m+2) -(3*dist (stages k (128*d^4))+5))/2

theorem fits (m k d : ℕ) (hk : 0<k) (hd : 2≤d) (enough : 16384*d^5*k≤2*m+2) :
    (3*dist (stages k (128*d^4))+5)+2*copies m k d=2*m+2 := by
  have powle : d^4≤d^5 := (pow_le_pow_right₀ (by omega : 1≤d) (by decide))
  have small : 4608*(d^4*k)≤8192*(d^5*k) := Nat.mul_le_mul (by decide) (Nat.mul_le_mul_right k powle)
  have extra : 14≤8192*(d^5*k) := by
    have pos : 0<d^5*k := Nat.mul_pos (pow_pos (by omega) _) hk
    have e:=Nat.mul_le_mul_left 8192 pos
    omega
  have norm : 3*dist (stages k (128*d^4))+5=4608*(d^4*k)+14 := by unfold dist levels stages;ring
  unfold copies
  rw [norm]
  have h : 16384*d^5*k=2*(8192*(d^5*k)) := by ring
  omega

theorem nominalLabels (m k d : ℕ) (hk : 0<k) (hd : 2≤d) (enough : 16384*d^5*k≤2*m+2)
    (s l t r : Fin (2*m+2)) (sl : s≠l) (tr : t≠r) :
    let a:=stages k (128*d^4)
    let b:=copies m k d
    ∃ L R : FullPort a b≃Fin (2*m+2),
      L (firstL a b)=s ∧ L (secondL a b)=l ∧ R (firstR a b)=t ∧ R (secondR a b)=r := by
  intro a b
  have pc := port_card (blank a)
  have n : Fintype.card (FullPort a b)=2*m+2 := by
    simpa only [FullPort,Extended,Fresh,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,pc,a,b] using fits m k d hk hd enough
  let e : FullPort a b≃Fin (2*m+2) := Fintype.equivFinOfCardEq n
  obtain ⟨L,Ls,Ll⟩ := Path.setPair e (distinctTerminals a b).1 sl
  obtain ⟨R,Rt,Rr⟩ := Path.setPair e (distinctTerminals a b).2 tr
  exact ⟨L,R,Ls,Ll,Rt,Rr⟩

end GraphFamily3198.Layout
namespace GraphFamily3198.Orbit
open Finset
variable {V : Type} {L : ℕ} {s l t r : V} {D : Finset (V×V)}

noncomputable def geometryPath [DecidableEq V] (f : Chart V L s l t r D) : Layout.Paths V L where
  walk := f.walk
  unique := f.walk.injective
  step := chosen f
  joins j i := chosen_along f (j,i)

theorem geometry_edges [DecidableEq V] (f : Chart V L s l t r D) : (geometryPath f).edges=D := by
  calc
    _ = univ.image (chosen f) := by ext e;simp only [Layout.Paths.edges,geometryPath,mem_image]
    _ = _ := all_chosen f

theorem isGood [DecidableEq V] (f : Chart V L s l t r D) (q : Fin 2)
    (dest : f.walk (q,Fin.last L)=.inr t) : Layout.Good D s t ↔ (0 : Fin 2)≠q := by
  have h := Layout.Paths.good_endpoints (geometryPath f) s t 0 q 0 (Fin.last L) f.first.1 dest
  simpa only [geometry_edges] using h

def interchange [DecidableEq V] (s l t r : V) : labels s l t r :=
  ⟨(1,Equiv.swap t r),rfl,rfl,.inr ⟨Equiv.swap_apply_left ..,Equiv.swap_apply_right ..⟩⟩

theorem balance [DecidableEq V] [Fintype V] (n : ℕ) (s l t r : V) :
    let F := chartFamily n s l t r
    letI := Classical.propDecidable
    2*(F.filter (fun D => Layout.Good D s t)).card=F.card := by
  classical
  let F := chartFamily n s l t r
  let p := interchange s l t r
  let flip (D : Finset (V×V)) := rename p.val D
  have square (D : Finset (V×V)) : flip (flip D)=D := by
    rw [show flip (flip D)=rename (p.val*p.val) D by exact (rename_mul ..).symm]
    have eq : p.val*p.val=1 := Prod.ext rfl (Equiv.swap_mul_self _ _)
    rw [eq,rename_one]
  have members (D : Finset (V×V)) (hd : D∈F) : flip D∈F ∧ (Layout.Good (flip D) s t ↔ ¬Layout.Good D s t) := by
    have ex : Nonempty (Chart V n s l t r D) := by simpa [F,chartFamily] using hd
    let f := ex.some
    let g := transport f p
    refine ⟨by simp [F,chartFamily,flip,show Nonempty (Chart V n s l t r (rename p.val D)) from ⟨g⟩],?_⟩
    rcases f.last with ⟨a,b⟩|⟨a,b⟩
    · have dest : g.walk (1,Fin.last n)=.inr t := by simp [g,transport,p,interchange,b]
      rw [isGood g 1 dest,isGood f 0 a];decide
    · have dest : g.walk (0,Fin.last n)=.inr t := by simp [g,transport,p,interchange,a]
      rw [isGood g 0 dest,isGood f 1 b];decide
  let eqv : Finset (V×V) ≃ Finset (V×V) := ⟨flip,flip,square,square⟩
  let yes := F.filter (fun D => Layout.Good D s t)
  let no := F.filter (fun D => ¬Layout.Good D s t)
  have card : yes.card=no.card := by
    have eq : yes.map eqv.toEmbedding=no := by
      ext D
      obtain ⟨D,rfl⟩ := eqv.surjective D
      rw [Finset.mem_map_equiv,Equiv.symm_apply_apply]
      constructor
      · intro h
        obtain ⟨hd,hg⟩ := mem_filter.mp h
        have m := members D hd
        exact mem_filter.mpr ⟨m.1,fun g => (m.2.mp g) hg⟩
      · intro h
        obtain ⟨hd,hg⟩ := mem_filter.mp h
        have m := members (flip D) hd
        rw [square] at m
        exact mem_filter.mpr ⟨m.1,m.2.mpr hg⟩
    rw [←eq,Finset.card_map]
  have total := Finset.card_filter_add_card_filter_not (s:=F) (p:=fun D => Layout.Good D s t)
  change 2*yes.card=F.card
  change yes.card+no.card=F.card at total
  omega

end GraphFamily3198.Orbit
namespace GraphFamily3198.Orbit
open Finset
variable {V W : Type} [DecidableEq V] [DecidableEq W] {L : ℕ} {s l t r : V} {D : Finset (V×V)}

def mapEdges (α β : V≃W) (D : Finset (V×V)) := D.map (α.prodCongr β).toEmbedding

def mappedChart (f : Chart V L s l t r D) (α β : V≃W) :
    Chart W L (α s) (α l) (β t) (β r) (mapEdges α β D) where
  walk := f.walk.trans (α.sumCongr β)
  first := by simp [f.first.1,f.first.2]
  last := by
    rcases f.last with ⟨a,b⟩|⟨a,b⟩ <;> simp [a,b]
  step j i := by
    obtain ⟨e,h,edge⟩ := f.step j i
    refine ⟨(α e.1,β e.2),Finset.mem_map.mpr ⟨e,h,rfl⟩,?_⟩
    rcases edge with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> simp [Along,h₁,h₂]
  card := by simp [mapEdges,f.card]

theorem map_sensor {I : Type} [DecidableEq I] (left₀ right₀ : V≃W)
    (p : PairPerm W) (base : Finset (V×V)) (free : Finset I) (edge : I→V×V) :
    rename p (mapEdges left₀ right₀ (base∪free.image edge)) =
      rename p (mapEdges left₀ right₀ base) ∪ free.image (fun i => (p.1 (left₀ (edge i).1),p.2 (right₀ (edge i).2))) := by
  classical
  ext z
  simp only [rename,mapEdges,Finset.map_union,Finset.mem_union,Finset.mem_image,Finset.mem_map]
  apply or_congr_right
  constructor
  · rintro ⟨_,⟨_,⟨i,hi,rfl⟩,rfl⟩,rfl⟩
    exact ⟨i,hi,rfl⟩
  · rintro ⟨i,hi,rfl⟩
    exact ⟨_,⟨_,⟨i,hi,rfl⟩,rfl⟩,rfl⟩

end GraphFamily3198.Orbit

namespace GraphFamily3198.Layout
open Finset Orbit
variable {n k pad : ℕ}
abbrev Graph (n : ℕ) := Finset (Fin n×Fin n)

def graphName (α β : FullPort k pad≃Fin n) (p : PairPerm (Fin n)) (x : Input k) : Graph n :=
  rename p (mapEdges α β (padGraph pad (baseTarget k) (raw x x)))

noncomputable def namedChart (α β : FullPort k pad≃Fin n) (s l t r : Fin n)
    (hs : α (firstL k pad)=s) (hl : α (secondL k pad)=l) (ht : β (firstR k pad)=t) (hr : β (secondR k pad)=r)
    (x : Input k) :
    Chart (Fin n) ((3*dist k+4)+2*pad) s l t r (mapEdges α β (padGraph pad (baseTarget k) (raw x x))) := by
  simpa only [firstL,secondL,firstR,secondR] using
    (show Chart (Fin n) ((3*dist k+4)+2*pad) s l t r _ by
      rw [←hs,←hl,←ht,←hr]
      exact mappedChart (fullChart x pad) α β)

theorem correctName (α β : FullPort k pad≃Fin n) (s l t r : Fin n)
    (hs : α (firstL k pad)=s) (hl : α (secondL k pad)=l) (ht : β (firstR k pad)=t) (hr : β (secondR k pad)=r)
    (p : labels s l t r) (distinct : t≠r) (x : Input k) :
    Good (graphName α β p.val x) s t ↔
      (x.count+(if p.val.2 t=t then 0 else 1)) % 2=0 := by
  subst s;subst l;subst t;subst r
  let f := mappedChart (fullChart x pad) α β
  let g := transport f p
  have endOf (q : Fin 2) : g.walk (q,Fin.last _)=.inr (p.val.2 (β (exitName (baseTarget k) (targetRow x q)))) := by
    simp only [g,transport,f,mappedChart,Equiv.trans_apply,full_last,Equiv.sumCongr_apply,Sum.map_inr]
  have ne := distinct
  rcases p.property.2.2 with ⟨keep₀,keep₁⟩|⟨swap₀,swap₁⟩
  · rw [if_pos keep₀]
    by_cases even : x.count % 2=0
    · have dest := endOf 1
      simp only [targetRow,align,if_pos even,Equiv.trans_apply,Equiv.Perm.one_apply,
        Equiv.swap_apply_right] at dest
      have eq := Orbit.isGood g 1 (dest.trans (congrArg Sum.inr keep₀))
      simpa [graphName,firstL,firstR,even,g,f] using eq
    · have dest := endOf 0
      simp only [targetRow,align,if_neg even,Equiv.trans_apply,Equiv.swap_apply_left,
        Equiv.swap_apply_right] at dest
      have eq := Orbit.isGood g 0 (dest.trans (congrArg Sum.inr keep₀))
      simpa [graphName,firstL,firstR,even,g,f] using eq
  · have switch : p.val.2 (β (firstR k pad))≠β (firstR k pad) := fun h => ne (h.symm.trans swap₀)
    rw [if_neg switch]
    by_cases even : x.count % 2=0
    · have dest := endOf 0
      simp only [targetRow,align,if_pos even,Equiv.trans_apply,Equiv.Perm.one_apply,Equiv.swap_apply_left] at dest
      have eq := Orbit.isGood g 0 (dest.trans (congrArg Sum.inr swap₁))
      simpa [graphName,firstL,firstR,g,f,show (x.count+1) % 2≠0 by omega] using eq
    · have dest := endOf 1
      simp only [targetRow,align,if_neg even,Equiv.trans_apply,Equiv.swap_apply_right,Equiv.swap_apply_left] at dest
      have eq := Orbit.isGood g 1 (dest.trans (congrArg Sum.inr swap₁))
      simpa [graphName,firstL,firstR,g,f,show (x.count+1) % 2=0 by omega] using eq

end GraphFamily3198.Layout

namespace GraphFamily3198.Build
open Finset GraphFamily3198.Layout GraphFamily3198.Orbit

theorem a_inv : Function.Involutive a := fun x => by revert x; decide
theorem b_inv : Function.Involutive b := fun x => by revert x; decide

def aP : Equiv.Perm Lane := Function.Involutive.toPerm a a_inv
def bP : Equiv.Perm Lane := Function.Involutive.toPerm b b_inv
def jP : Equiv.Perm Lane := Function.Involutive.toPerm j j_inv

def bitAt (k : ℕ) (x : Fin k → Bool) (i : ℕ) : Bool := if h : i < k then x ⟨i,h⟩ else false

def stage (k : ℕ) (x y : Fin k → Bool) (t : ℕ) : Equiv.Perm Lane :=
  if t < 4*k then
    (if t % 2 = 0 then (if bitAt k x (t/4) then aP else 1) else (if bitAt k y (t/4) then bP else 1))
  else jP

def cntF (k : ℕ) (x y : Fin k → Bool) (i : ℕ) : ℕ :=
  ∑ t ∈ Finset.range i, (if (bitAt k x t && bitAt k y t) then 1 else 0)

theorem selP (c : Bool) (σ : Equiv.Perm Lane) (f : Lane → Lane) (hf : ∀ q, σ q = f q) (q : Lane) :
    (if c then σ else 1) q = select c f q := by
  cases c <;> simp [select, hf]

theorem run_blocks (k : ℕ) (x y : Fin k → Bool) (i : ℕ) (hi : i ≤ k) (p : Lane) :
    run (stage k x y) (4*i) p = shift (cntF k x y i) p := by
  induction i with
  | zero => simp [run, cntF, shift]
  | succ i ih =>
    have hik : i < k := by omega
    have e4 : 4*(i+1) = 4*i+1+1+1+1 := by ring
    rw [e4]
    simp only [run]
    rw [ih (by omega)]
    have s0 : stage k x y (4*i) = if x ⟨i,hik⟩ then aP else 1 := by
      simp [stage, bitAt, show 4*i < 4*k by omega, show (4*i) % 2 = 0 by omega,
        show 4*i/4 = i by omega, hik]
    have s1 : stage k x y (4*i+1) = if y ⟨i,hik⟩ then bP else 1 := by
      simp [stage, bitAt, show 4*i+1 < 4*k by omega, show (4*i+1) % 2 = 1 by omega,
        show (4*i+1)/4 = i by omega, hik]
    have s2 : stage k x y (4*i+1+1) = if x ⟨i,hik⟩ then aP else 1 := by
      simp [stage, bitAt, show 4*i+1+1 < 4*k by omega, show (4*i+1+1) % 2 = 0 by omega,
        show (4*i+1+1)/4 = i by omega, hik]
    have s3 : stage k x y (4*i+1+1+1) = if y ⟨i,hik⟩ then bP else 1 := by
      simp [stage, bitAt, show 4*i+1+1+1 < 4*k by omega, show (4*i+1+1+1) % 2 = 1 by omega,
        show (4*i+1+1+1)/4 = i by omega, hik]
    rw [s0, s1, s2, s3]
    have ha : ∀ q, aP q = a q := fun q => rfl
    have hb : ∀ q, bP q = b q := fun q => rfl
    rw [selP _ _ _ ha, selP _ _ _ hb, selP _ _ _ ha, selP _ _ _ hb]
    have hblk := block_eq (x ⟨i,hik⟩) (y ⟨i,hik⟩) (shift (cntF k x y i) p)
    unfold block at hblk
    rw [hblk, select_eq_shift, shift_add]
    congr 1
    simp only [cntF, Finset.sum_range_succ, bitAt, dif_pos hik]
    cases x ⟨i,hik⟩ <;> cases y ⟨i,hik⟩ <;> simp <;> omega

theorem run_all (k : ℕ) (x y : Fin k → Bool) (p : Lane) :
    run (stage k x y) (4*k+1) p = shift (cntF k x y k + 1) p := by
  simp only [run]
  rw [run_blocks k x y k le_rfl p]
  have : stage k x y (4*k) = jP := by simp [stage]
  rw [this]
  change j (shift (cntF k x y k) p) = _
  have h1 : j (shift (cntF k x y k) p) = shift 1 (shift (cntF k x y k) p) := rfl
  rw [h1, shift_add, Nat.add_comm]

def inp (k : ℕ) (x y : Fin k → Bool) : Input (4*k) where
  perm := stage k x y
  count := cntF k x y k + 1
  endAt := run_all k x y

def lmF (k : ℕ) (σ : Equiv.Perm (Fin k)) (t : Fin (levels (4*k))) : Fin (levels (4*k)) :=
  if h : t.val < 4*k ∧ t.val % 2 = 1 then
    ⟨4*(σ ⟨t.val/4, by omega⟩).val + t.val % 4, by
      have := (σ ⟨t.val/4, by omega⟩).isLt; unfold levels; omega⟩
  else t

theorem lmF_inv (k : ℕ) (σ : Equiv.Perm (Fin k)) (t : Fin (levels (4*k))) :
    lmF k σ.symm (lmF k σ t) = t := by
  unfold lmF
  by_cases h : t.val < 4*k ∧ t.val % 2 = 1
  · rw [dif_pos h]
    have hl := (σ ⟨t.val/4, by omega⟩).isLt
    have h2 : (4*(σ ⟨t.val/4, by omega⟩).val + t.val % 4) < 4*k ∧
        (4*(σ ⟨t.val/4, by omega⟩).val + t.val % 4) % 2 = 1 := by omega
    rw [dif_pos h2]
    apply Fin.ext
    simp only
    have h3 : (⟨(4*(σ ⟨t.val/4, by omega⟩).val + t.val % 4)/4, by omega⟩ : Fin k) =
        σ ⟨t.val/4, by omega⟩ := by apply Fin.ext; simp only; omega
    rw [h3, Equiv.symm_apply_apply]
    simp only
    omega
  · rw [dif_neg h, dif_neg h]

def lm (k : ℕ) (σ : Equiv.Perm (Fin k)) : Equiv.Perm (Fin (levels (4*k))) where
  toFun := lmF k σ
  invFun := lmF k σ.symm
  left_inv := lmF_inv k σ
  right_inv := fun t => by simpa using lmF_inv k σ.symm t

theorem lm_val_lt (k : ℕ) (σ : Equiv.Perm (Fin k)) (t : Fin (levels (4*k))) :
    (t.val < 4*k ∧ t.val % 2 = 1) ↔ ((lm k σ t).val < 4*k ∧ (lm k σ t).val % 2 = 1) := by
  change _ ↔ ((lmF k σ t).val < 4*k ∧ (lmF k σ t).val % 2 = 1)
  unfold lmF
  by_cases h : t.val < 4*k ∧ t.val % 2 = 1
  · rw [dif_pos h]
    have hl := (σ ⟨t.val/4, by omega⟩).isLt
    simp only
    omega
  · rw [dif_neg h]

theorem lm_fix (k : ℕ) (σ : Equiv.Perm (Fin k)) (t : Fin (levels (4*k)))
    (h : ¬ (t.val < 4*k ∧ t.val % 2 = 1)) : lm k σ t = t := by
  change lmF k σ t = t
  unfold lmF; rw [dif_neg h]

def aLev (k : ℕ) (i : Fin k) (c : Fin 2) : Fin (levels (4*k)) :=
  ⟨4*i.val + 2*c.val, by have := i.isLt; have := c.isLt; unfold levels; omega⟩
def bLev (k : ℕ) (i : Fin k) (c : Fin 2) : Fin (levels (4*k)) :=
  ⟨4*i.val + 2*c.val + 1, by have := i.isLt; have := c.isLt; unfold levels; omega⟩
def jLev (k : ℕ) : Fin (levels (4*k)) := ⟨4*k, by unfold levels; omega⟩

theorem lm_bLev (k : ℕ) (σ : Equiv.Perm (Fin k)) (i : Fin k) (c : Fin 2) :
    lm k σ (bLev k i c) = bLev k (σ i) c := by
  change lmF k σ _ = _
  unfold lmF bLev
  have hi := i.isLt; have hc := c.isLt
  have h : (4*i.val + 2*c.val + 1) < 4*k ∧ (4*i.val + 2*c.val + 1) % 2 = 1 := by omega
  rw [dif_pos h]
  have h3 : (⟨(4*i.val + 2*c.val + 1)/4, by omega⟩ : Fin k) = i := by apply Fin.ext; simp only; omega
  apply Fin.ext
  simp only [h3]
  omega

theorem lm_aLev (k : ℕ) (σ : Equiv.Perm (Fin k)) (i : Fin k) (c : Fin 2) :
    lm k σ (aLev k i c) = aLev k i c := by
  apply lm_fix; unfold aLev; simp only; omega

theorem lm_jLev (k : ℕ) (σ : Equiv.Perm (Fin k)) : lm k σ (jLev k) = jLev k := by
  apply lm_fix; unfold jLev; simp only; omega

def rhoF (k : ℕ) (σ : Equiv.Perm (Fin k)) : Port (4*k) → Port (4*k)
  | .wire t p => .wire (lm k σ t) p
  | .terminal p => .terminal p
  | .cap => .cap
  | .tail i => .tail i

theorem rhoF_inv (k : ℕ) (σ : Equiv.Perm (Fin k)) (v : Port (4*k)) :
    rhoF k σ.symm (rhoF k σ v) = v := by
  cases v with
  | wire t p =>
    simp only [rhoF]
    have : lm k σ.symm (lm k σ t) = t := lmF_inv k σ t
    rw [this]
  | terminal p => rfl
  | cap => rfl
  | tail i => rfl

def rho (k : ℕ) (σ : Equiv.Perm (Fin k)) : Equiv.Perm (Port (4*k)) where
  toFun := rhoF k σ
  invFun := rhoF k σ.symm
  left_inv := rhoF_inv k σ
  right_inv := fun v => by simpa using rhoF_inv k σ.symm v

def rhoX (k pad : ℕ) (σ : Equiv.Perm (Fin k)) : Equiv.Perm (FullPort (4*k) pad) :=
  Equiv.sumCongr (rho k σ) (Equiv.refl _)

def Phi (k pad : ℕ) (σ : Equiv.Perm (Fin k)) :
    Equiv.Perm (FullPort (4*k) pad × FullPort (4*k) pad) :=
  (rhoX k pad σ).prodCongr (rhoX k pad σ)

theorem Phi_base (k pad : ℕ) (σ : Equiv.Perm (Fin k)) (u v : Port (4*k)) :
    Phi k pad σ (baseEdge pad (u,v)) = baseEdge pad (rho k σ u, rho k σ v) := rfl

end GraphFamily3198.Build

namespace GraphFamily3198.Build
open Finset GraphFamily3198.Layout GraphFamily3198.Orbit

def aCell (k : ℕ) (x : Fin k → Bool) (z : Fin k × Fin 2 × Lane) : Cell (4*k) :=
  (.wire (aLev k z.1 z.2.1) ((if x z.1 then aP else 1) z.2.2), .wire (aLev k z.1 z.2.1) z.2.2)
def bCell (k : ℕ) (y : Fin k → Bool) (z : Fin k × Fin 2 × Lane) : Cell (4*k) :=
  (.wire (bLev k z.1 z.2.1) ((if y z.1 then bP else 1) z.2.2), .wire (bLev k z.1 z.2.1) z.2.2)
def jCell (k : ℕ) (p : Lane) : Cell (4*k) := (.wire (jLev k) (jP p), .wire (jLev k) p)

theorem stage_a (k : ℕ) (x y : Fin k → Bool) (i : Fin k) (c : Fin 2) :
    stage k x y (aLev k i c).val = if x i then aP else 1 := by
  have hi := i.isLt; have hc := c.isLt
  have h1 : 4*i.val + 2*c.val < 4*k := by omega
  have h2 : (4*i.val + 2*c.val) % 2 = 0 := by omega
  have h3 : (4*i.val + 2*c.val)/4 = i.val := by omega
  simp only [stage, aLev, h1, h2, h3, if_true, bitAt, dif_pos hi]

theorem stage_b (k : ℕ) (x y : Fin k → Bool) (i : Fin k) (c : Fin 2) :
    stage k x y (bLev k i c).val = if y i then bP else 1 := by
  have hi := i.isLt; have hc := c.isLt
  have h1 : 4*i.val + 2*c.val + 1 < 4*k := by omega
  have h2 : ¬ (4*i.val + 2*c.val + 1) % 2 = 0 := by omega
  have h3 : (4*i.val + 2*c.val + 1)/4 = i.val := by omega
  simp only [stage, bLev, h1, h2, h3, if_true, if_false, bitAt, dif_pos hi]

theorem stage_j (k : ℕ) (x y : Fin k → Bool) : stage k x y (jLev k).val = jP := by
  simp [stage, jLev]

theorem level_cases (k : ℕ) (t : Fin (levels (4*k))) :
    (∃ i c, t = aLev k i c) ∨ (∃ i c, t = bLev k i c) ∨ t = jLev k := by
  have ht := t.isLt
  unfold levels at ht
  by_cases h : t.val < 4*k
  · have hi : t.val/4 < k := by omega
    have hc : (t.val % 4)/2 < 2 := by omega
    by_cases hp : t.val % 2 = 0
    · left
      exact ⟨⟨t.val/4,hi⟩, ⟨(t.val % 4)/2,hc⟩, Fin.ext (by simp only [aLev]; omega)⟩
    · right; left
      exact ⟨⟨t.val/4,hi⟩, ⟨(t.val % 4)/2,hc⟩, Fin.ext (by simp only [bLev]; omega)⟩
  · right; right
    exact Fin.ext (by simp only [jLev]; omega)

theorem dyn_a (k : ℕ) (x y : Fin k → Bool) (i : Fin k) (c : Fin 2) (p : Lane) :
    dynamic (inp k x y) (inp k x y) (aLev k i c, p) = aCell k x (i,c,p) := by
  change (Port.wire _ (stage k x y (aLev k i c).val p), _) = _
  rw [stage_a]; rfl

theorem dyn_b (k : ℕ) (x y : Fin k → Bool) (i : Fin k) (c : Fin 2) (p : Lane) :
    dynamic (inp k x y) (inp k x y) (bLev k i c, p) = bCell k y (i,c,p) := by
  change (Port.wire _ (stage k x y (bLev k i c).val p), _) = _
  rw [stage_b]; rfl

theorem dyn_j (k : ℕ) (x y : Fin k → Bool) (p : Lane) :
    dynamic (inp k x y) (inp k x y) (jLev k, p) = jCell k p := by
  change (Port.wire _ (stage k x y (jLev k).val p), _) = _
  rw [stage_j]; rfl

theorem dyn_eq (k : ℕ) (x y : Fin k → Bool) :
    univ.image (dynamic (inp k x y) (inp k x y)) =
      univ.image (aCell k x) ∪ univ.image (bCell k y) ∪ univ.image (jCell k) := by
  ext e
  simp only [mem_image, mem_univ, true_and, mem_union]
  constructor
  · rintro ⟨⟨t,p⟩, rfl⟩
    rcases level_cases k t with ⟨i,c,rfl⟩ | ⟨i,c,rfl⟩ | rfl
    · exact Or.inl (Or.inl ⟨(i,c,p), (dyn_a k x y i c p).symm⟩)
    · exact Or.inl (Or.inr ⟨(i,c,p), (dyn_b k x y i c p).symm⟩)
    · exact Or.inr ⟨p, (dyn_j k x y p).symm⟩
  · rintro ((⟨⟨i,c,p⟩, rfl⟩ | ⟨⟨i,c,p⟩, rfl⟩) | ⟨p, rfl⟩)
    · exact ⟨(aLev k i c, p), dyn_a k x y i c p⟩
    · exact ⟨(bLev k i c, p), dyn_b k x y i c p⟩
    · exact ⟨(jLev k, p), dyn_j k x y p⟩

def SA (k pad : ℕ) (x : Fin k → Bool) : Finset (FullPort (4*k) pad × FullPort (4*k) pad) :=
  univ.image (fun z => baseEdge pad (aCell k x z))
def SB (k pad : ℕ) (y : Fin k → Bool) : Finset (FullPort (4*k) pad × FullPort (4*k) pad) :=
  univ.image (fun z => baseEdge pad (bCell k y z))
def PadX (k pad : ℕ) : Finset (FullPort (4*k) pad × FullPort (4*k) pad) :=
  univ.image (inLink (baseTarget (4*k)) : Fresh pad → _) ∪ univ.image (outLink : Fresh pad → _)
def S0 (k pad : ℕ) : Finset (FullPort (4*k) pad × FullPort (4*k) pad) :=
  (fixed (4*k)).map (baseEdge pad) ∪ (univ.image (jCell k)).map (baseEdge pad) ∪ PadX k pad

theorem Phi_a (k pad : ℕ) (σ : Equiv.Perm (Fin k)) (x : Fin k → Bool) (z : Fin k × Fin 2 × Lane) :
    Phi k pad σ (baseEdge pad (aCell k x z)) = baseEdge pad (aCell k x z) := by
  unfold aCell
  rw [Phi_base]
  change baseEdge pad (Port.wire (lm k σ _) _, Port.wire (lm k σ _) _) = _
  rw [lm_aLev]

theorem Phi_b (k pad : ℕ) (σ : Equiv.Perm (Fin k)) (y : Fin k → Bool) (z : Fin k × Fin 2 × Lane) :
    Phi k pad σ (baseEdge pad (bCell k (fun i => y (σ i)) z)) =
      baseEdge pad (bCell k y (σ z.1, z.2)) := by
  unfold bCell
  rw [Phi_base]
  change baseEdge pad (Port.wire (lm k σ _) _, Port.wire (lm k σ _) _) = _
  rw [lm_bLev]

theorem decomp (k pad : ℕ) (σ : Equiv.Perm (Fin k)) (x y : Fin k → Bool) :
    (padGraph pad (baseTarget (4*k)) (raw (inp k x (fun i => y (σ i))) (inp k x (fun i => y (σ i))))).map
      (Phi k pad σ).toEmbedding = SA k pad x ∪ SB k pad y ∪ (S0 k pad).map (Phi k pad σ).toEmbedding := by
  rw [padGraph, raw_eq, dyn_eq]
  ext e
  simp only [mem_map, mem_union, mem_image, mem_univ, true_and, SA, SB, S0, PadX,
    Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨d, hd, rfl⟩
    rcases hd with ⟨c, hc, rfl⟩ | hd
    · rcases hc with hc | ((⟨z, rfl⟩ | ⟨z, rfl⟩) | ⟨p, rfl⟩)
      · exact Or.inr ⟨_, Or.inl (Or.inl ⟨c, hc, rfl⟩), rfl⟩
      · exact Or.inl (Or.inl ⟨z, (Phi_a k pad σ x z).symm⟩)
      · exact Or.inl (Or.inr ⟨(σ z.1, z.2), (Phi_b k pad σ y z).symm⟩)
      · exact Or.inr ⟨_, Or.inl (Or.inr ⟨jCell k p, ⟨p, rfl⟩, rfl⟩), rfl⟩
    · exact Or.inr ⟨d, Or.inr hd, rfl⟩
  · rintro ((⟨z, rfl⟩ | ⟨z, rfl⟩) | ⟨d, hd, rfl⟩)
    · exact ⟨_, Or.inl ⟨aCell k x z, Or.inr (Or.inl (Or.inl ⟨z, rfl⟩)), rfl⟩, Phi_a k pad σ x z⟩
    · refine ⟨_, Or.inl ⟨bCell k (fun i => y (σ i)) (σ.symm z.1, z.2),
        Or.inr (Or.inl (Or.inr ⟨(σ.symm z.1, z.2), rfl⟩)), rfl⟩, ?_⟩
      rw [Phi_b]; simp
    · rcases hd with (⟨c, hc, rfl⟩ | ⟨c, ⟨p, rfl⟩, rfl⟩) | hd
      · exact ⟨_, Or.inl ⟨c, Or.inl hc, rfl⟩, rfl⟩
      · exact ⟨_, Or.inl ⟨jCell k p, Or.inr (Or.inr ⟨p, rfl⟩), rfl⟩, rfl⟩
      · exact ⟨d, Or.inr hd, rfl⟩

end GraphFamily3198.Build

namespace GraphFamily3198.Build
open Finset GraphFamily3198.Layout GraphFamily3198.Orbit

def lv (k pad : ℕ) : FullPort (4*k) pad → ℕ
  | .inl (.wire t _) => t.val
  | _ => 4*k

theorem lv_aCell (k pad : ℕ) (x : Fin k → Bool) (z : Fin k × Fin 2 × Lane) :
    lv k pad (baseEdge pad (aCell k x z)).1 = 4*z.1.val + 2*z.2.1.val ∧
    lv k pad (baseEdge pad (aCell k x z)).2 = 4*z.1.val + 2*z.2.1.val := ⟨rfl, rfl⟩

theorem lv_bCell (k pad : ℕ) (y : Fin k → Bool) (z : Fin k × Fin 2 × Lane) :
    lv k pad (baseEdge pad (bCell k y z)).1 = 4*z.1.val + 2*z.2.1.val + 1 ∧
    lv k pad (baseEdge pad (bCell k y z)).2 = 4*z.1.val + 2*z.2.1.val + 1 := ⟨rfl, rfl⟩

theorem lm_ne (k : ℕ) (σ : Equiv.Perm (Fin k)) {t u : Fin (levels (4*k))} (h : t ≠ u) :
    (lm k σ t).val ≠ (lm k σ u).val := fun e => h ((lm k σ).injective (Fin.ext e))

theorem S0_lv (k pad : ℕ) (σ : Equiv.Perm (Fin k)) (e) (he : e ∈ S0 k pad) :
    lv k pad (Phi k pad σ e).1 = lv k pad (Phi k pad σ e).2 → 4*k ≤ lv k pad (Phi k pad σ e).1 := by
  simp only [S0, PadX, mem_union, mem_map, mem_image, mem_univ, true_and, fixed] at he
  rcases he with (⟨c, ⟨idx, rfl⟩, rfl⟩ | ⟨c, ⟨p, rfl⟩, rfl⟩) | (⟨z, rfl⟩ | ⟨z, rfl⟩)
  · rcases idx with p | (⟨t,p⟩ | (b | (u | (i | i))))
    · intro _; exact Nat.le_refl _
    · simp only [fixedEdge, Phi_base, exitPort]
      split_ifs with h
      · intro e
        exfalso
        exact lm_ne k σ (show t ≠ ⟨t.val+1, h⟩ from fun q => by
          have := congrArg Fin.val q; simp at this) e
      · intro e; exact Nat.le_of_eq e.symm
    · fin_cases b <;> (intro _; exact Nat.le_refl _)
    · intro _; exact Nat.le_refl _
    · intro _; exact Nat.le_refl _
    · intro _; exact Nat.le_refl _
  · intro _
    change 4*k ≤ (lm k σ (jLev k)).val
    rw [lm_jLev]; exact Nat.le_refl _
  · intro _
    change 4*k ≤ lv k pad (Sum.inr z)
    exact Nat.le_refl _
  · intro _
    change 4*k ≤ lv k pad (Sum.inr z)
    exact Nat.le_refl _

theorem disj_AB (k pad : ℕ) (x y : Fin k → Bool) : Disjoint (SA k pad x) (SB k pad y) := by
  rw [Finset.disjoint_left]
  intro e he he'
  simp only [SA, SB, mem_image, mem_univ, true_and] at he he'
  obtain ⟨z, rfl⟩ := he
  obtain ⟨z', h⟩ := he'
  have h1 := congrArg (fun e => lv k pad e.2) h
  simp only [(lv_aCell k pad x z).2, (lv_bCell k pad y z').2] at h1
  omega

theorem disj_A0 (k pad : ℕ) (σ : Equiv.Perm (Fin k)) (x : Fin k → Bool) :
    Disjoint (SA k pad x) ((S0 k pad).map (Phi k pad σ).toEmbedding) := by
  rw [Finset.disjoint_left]
  intro e he he'
  simp only [SA, mem_image, mem_univ, true_and] at he
  obtain ⟨z, rfl⟩ := he
  rw [mem_map] at he'
  obtain ⟨d, hd, hde⟩ := he'
  have key := S0_lv k pad σ d hd
  simp only [Equiv.coe_toEmbedding] at hde
  rw [hde, (lv_aCell k pad x z).1, (lv_aCell k pad x z).2] at key
  have := z.1.isLt; have := z.2.1.isLt
  have := key rfl
  omega

theorem disj_B0 (k pad : ℕ) (σ : Equiv.Perm (Fin k)) (y : Fin k → Bool) :
    Disjoint (SB k pad y) ((S0 k pad).map (Phi k pad σ).toEmbedding) := by
  rw [Finset.disjoint_left]
  intro e he he'
  simp only [SB, mem_image, mem_univ, true_and] at he
  obtain ⟨z, rfl⟩ := he
  rw [mem_map] at he'
  obtain ⟨d, hd, hde⟩ := he'
  have key := S0_lv k pad σ d hd
  simp only [Equiv.coe_toEmbedding] at hde
  rw [hde, (lv_bCell k pad y z).1, (lv_bCell k pad y z).2] at key
  have := z.1.isLt; have := z.2.1.isLt
  have := key rfl
  omega

def testA (k pad : ℕ) (i : Fin k) : FullPort (4*k) pad × FullPort (4*k) pad :=
  baseEdge pad (.wire (aLev k i 0) 3, .wire (aLev k i 0) 1)
def testB (k pad : ℕ) (i : Fin k) : FullPort (4*k) pad × FullPort (4*k) pad :=
  baseEdge pad (.wire (bLev k i 0) 1, .wire (bLev k i 0) 0)

def lane1 (k pad : ℕ) : FullPort (4*k) pad → Lane
  | .inl (.wire _ p) => p
  | _ => 0

theorem memA (k pad : ℕ) (x : Fin k → Bool) (i : Fin k) : testA k pad i ∈ SA k pad x ↔ x i = true := by
  simp only [SA, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨⟨i',c,p⟩, h⟩
    have h1 := congrArg (fun e => lv k pad e.2) h
    have h2 := congrArg (fun e => lane1 k pad e.2) h
    have h3 := congrArg (fun e => lane1 k pad e.1) h
    simp only [(lv_aCell k pad x _).2] at h1
    change 4*i'.val + 2*c.val = 4*i.val + 2*0 at h1
    change p = 1 at h2
    have hc := c.isLt
    have ei : i' = i := Fin.ext (by omega)
    subst ei; subst h2
    change (if x i' then aP else 1) 1 = 3 at h3
    cases hx : x i' <;> simp_all [aP] <;> revert h3 <;> decide
  · intro hx
    refine ⟨(i,0,1), ?_⟩
    simp only [aCell, hx, testA, ite_true]
    rfl

theorem memB (k pad : ℕ) (y : Fin k → Bool) (i : Fin k) : testB k pad i ∈ SB k pad y ↔ y i = true := by
  simp only [SB, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨⟨i',c,p⟩, h⟩
    have h1 := congrArg (fun e => lv k pad e.2) h
    have h2 := congrArg (fun e => lane1 k pad e.2) h
    have h3 := congrArg (fun e => lane1 k pad e.1) h
    simp only [(lv_bCell k pad y _).2] at h1
    change 4*i'.val + 2*c.val + 1 = 4*i.val + 2*0 + 1 at h1
    change p = 0 at h2
    have hc := c.isLt
    have ei : i' = i := Fin.ext (by omega)
    subst ei; subst h2
    change (if y i' then bP else 1) 0 = 1 at h3
    cases hy : y i' <;> simp_all [bP] <;> revert h3 <;> decide
  · intro hy
    refine ⟨(i,0,0), ?_⟩
    simp only [bCell, hy, testB, ite_true]
    rfl

theorem SA_inj (k pad : ℕ) : Function.Injective (SA k pad) := by
  intro x x' h
  funext i
  have := (memA k pad x i).symm.trans (h ▸ memA k pad x' i)
  cases hx : x i <;> cases hx' : x' i <;> simp_all

theorem SB_inj (k pad : ℕ) : Function.Injective (SB k pad) := by
  intro y y' h
  funext i
  have := (memB k pad y i).symm.trans (h ▸ memB k pad y' i)
  cases hy : y i <;> cases hy' : y' i <;> simp_all

end GraphFamily3198.Build

namespace GraphFamily3198.Build
open Finset GraphFamily3198.Layout GraphFamily3198.Orbit

theorem lm_one (k : ℕ) (t : Fin (levels (4*k))) : lm k 1 t = t := by
  change lmF k 1 t = t
  unfold lmF
  split_ifs with h
  · apply Fin.ext; simp only [Equiv.Perm.one_apply]; omega
  · rfl

theorem rho_one (k : ℕ) (v : Port (4*k)) : rho k 1 v = v := by
  cases v with
  | wire t p => change Port.wire (lm k 1 t) p = _; rw [lm_one]
  | terminal p => rfl
  | cap => rfl
  | tail i => rfl

theorem Phi_one (k pad : ℕ) (e : FullPort (4*k) pad × FullPort (4*k) pad) : Phi k pad 1 e = e := by
  rcases e with ⟨u | u, v | v⟩ <;> simp only [Phi, rhoX, Equiv.prodCongr_apply, Prod.map,
    Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.refl_apply, rho_one]

def bl (k : ℕ) (i j : Fin k) (c : Fin 4) : ℕ :=
  4*(if c.val < 2 then i else j).val + 2*(c.val % 2) + 1

theorem moved_level (k : ℕ) (i j : Fin k) (u : Fin (levels (4*k)))
    (h : lm k (Equiv.swap i j) u ≠ u) : ∃ c : Fin 4, bl k i j c = u.val := by
  by_cases hu : u.val < 4*k ∧ u.val % 2 = 1
  · have hq : u.val/4 < k := by omega
    by_cases e1 : (⟨u.val/4, hq⟩ : Fin k) = i
    · refine ⟨⟨(u.val % 4)/2, by omega⟩, ?_⟩
      simp only [bl]
      rw [if_pos (by omega), ← e1]
      simp only
      omega
    · by_cases e2 : (⟨u.val/4, hq⟩ : Fin k) = j
      · refine ⟨⟨2 + (u.val % 4)/2, by omega⟩, ?_⟩
        simp only [bl]
        rw [if_neg (by omega), ← e2]
        simp only
        omega
      · exfalso
        apply h
        change lmF k _ u = u
        unfold lmF
        rw [dif_pos hu]
        apply Fin.ext
        simp only
        rw [Equiv.swap_apply_of_ne_of_ne e1 e2]
        simp only
        omega
  · exact absurd (lm_fix k _ u hu) h

def gB (k pad : ℕ) (i j : Fin k) (z : Fin 4 × Fin 2 × Lane) : FullPort (4*k) pad × FullPort (4*k) pad :=
  baseEdge pad (fixedEdge (.inr (.inl (⟨bl k i j z.1 - z.2.1.val, by
    have := i.isLt; have := j.isLt; have := z.1.isLt
    unfold bl levels; split_ifs <;> omega⟩, z.2.2))))

theorem rho_exit (k : ℕ) (σ : Equiv.Perm (Fin k)) (t : Fin (levels (4*k))) (p : Lane)
    (h : rho k σ (exitPort t p) ≠ exitPort t p) :
    ∃ h' : t.val + 1 < levels (4*k), lm k σ ⟨t.val+1, h'⟩ ≠ ⟨t.val+1, h'⟩ := by
  unfold exitPort at h
  split_ifs at h with h1
  · refine ⟨h1, fun e => h ?_⟩
    change Port.wire (lm k σ _) p = _
    rw [e]
  · exact absurd rfl h

theorem moved_sub (k pad : ℕ) (i j : Fin k) :
    (S0 k pad).filter (fun e => Phi k pad (Equiv.swap i j) e ≠ e) ⊆ univ.image (gB k pad i j) := by
  intro e he
  rw [mem_filter] at he
  obtain ⟨he, hmv⟩ := he
  simp only [S0, PadX, mem_union, mem_map, mem_image, mem_univ, true_and, fixed] at he
  rw [mem_image]
  rcases he with (⟨c, ⟨idx, rfl⟩, rfl⟩ | ⟨c, ⟨p, rfl⟩, rfl⟩) | (⟨z, rfl⟩ | ⟨z, rfl⟩)
  · rcases idx with p | (⟨t,p⟩ | (b | (u | (q | q))))
    · exfalso; apply hmv
      change baseEdge pad (Port.terminal p, Port.wire (lm k _ 0) p) = _
      rw [lm_fix k _ 0 (by simp)]; rfl
    · rw [Phi_base] at hmv
      by_cases h1 : rho k (Equiv.swap i j) (Port.wire t p) ≠ Port.wire t p
      · have h2 : lm k (Equiv.swap i j) t ≠ t := fun e => h1 (by
          change Port.wire (lm k _ t) p = _; rw [e])
        obtain ⟨c, hc⟩ := moved_level k i j t h2
        refine ⟨(c, 0, p), mem_univ _, ?_⟩
        simp only [gB]
        congr 4
        refine Prod.ext (Fin.ext ?_) rfl
        simp only [Fin.val_zero]; omega
      · have h1' : rho k (Equiv.swap i j) (Port.wire t p) = Port.wire t p := not_not.mp h1
        have h3 : rho k (Equiv.swap i j) (exitPort t p) ≠ exitPort t p := fun e => hmv (by
          change baseEdge pad (rho k _ (Port.wire t p), rho k _ (exitPort t p)) = _
          rw [h1', e]; rfl)
        obtain ⟨h4, h5⟩ := rho_exit k _ t p h3
        obtain ⟨c, hc⟩ := moved_level k i j _ h5
        refine ⟨(c, 1, p), mem_univ _, ?_⟩
        simp only [gB]
        congr 4
        refine Prod.ext (Fin.ext ?_) rfl
        simp only [Fin.val_one] at hc ⊢; omega
    · exfalso; apply hmv
      fin_cases b <;> rfl
    · exfalso; exact hmv rfl
    · exfalso; exact hmv rfl
    · exfalso; exact hmv rfl
  · exfalso; apply hmv
    change baseEdge pad (Port.wire (lm k _ (jLev k)) _, Port.wire (lm k _ (jLev k)) _) = _
    rw [lm_jLev]; rfl
  · exfalso; apply hmv
    simp only [inLink, priorName, baseTarget]
    split_ifs <;> rfl
  · exfalso; exact hmv rfl

theorem moved_card (k pad : ℕ) (i j : Fin k) :
    ((S0 k pad).filter (fun e => Phi k pad (Equiv.swap i j) e ≠ e)).card ≤ 32 := by
  refine (card_le_card (moved_sub k pad i j)).trans (card_image_le.trans ?_)
  simp [Lane]

theorem swap_bound (k pad n : ℕ) (α β : FullPort (4*k) pad ≃ Fin n) (i j : Fin k) :
    let C := fun σ => mapEdges α β ((S0 k pad).map (Phi k pad σ).toEmbedding)
    (C (Equiv.swap i j) \ C 1).card + (C 1 \ C (Equiv.swap i j)).card ≤ 64 := by
  intro C
  have one : (S0 k pad).map (Phi k pad 1).toEmbedding = S0 k pad := by
    ext e; simp only [mem_map, Equiv.coe_toEmbedding, Phi_one]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro h; exact ⟨e, h, rfl⟩
  simp only [C, mapEdges, one, ← Finset.map_sdiff, card_map]
  set Φ := Phi k pad (Equiv.swap i j)
  have c1 : ((S0 k pad).map Φ.toEmbedding \ S0 k pad).card ≤ 32 := by
    refine (card_le_card (t := ((S0 k pad).filter (fun e => Φ e ≠ e)).map Φ.toEmbedding) ?_).trans
      ((card_map _).le.trans (moved_card k pad i j))
    intro e he
    rw [mem_sdiff, mem_map] at he
    obtain ⟨⟨d, hd, rfl⟩, hn⟩ := he
    rw [mem_map]
    refine ⟨d, mem_filter.mpr ⟨hd, fun h => hn ?_⟩, rfl⟩
    simp only [Equiv.coe_toEmbedding] at h ⊢
    rw [h]; exact hd
  have c2 : (S0 k pad \ (S0 k pad).map Φ.toEmbedding).card ≤ 32 := by
    refine (card_le_card ?_).trans (moved_card k pad i j)
    intro e he
    rw [mem_sdiff] at he
    refine mem_filter.mpr ⟨he.1, fun h => he.2 ?_⟩
    rw [mem_map]; exact ⟨e, he.1, h⟩
  omega

end GraphFamily3198.Build

namespace GraphFamily3198.Build
open Finset GraphFamily3198.Layout GraphFamily3198.Orbit

theorem chart_F {V : Type} {L L0 : ℕ} {s l t r : V} {D : Finset (V × V)}
    (c : Chart V L s l t r D) (h : L = L0) :
    D.card = 2*L0 ∧ ∃ f : (Fin 2 × Fin (L0+1)) ≃ (V ⊕ V),
      f (0,0) = Sum.inl s ∧ f (1,0) = Sum.inl l ∧
      ((f (0,Fin.last L0) = Sum.inr t ∧ f (1,Fin.last L0) = Sum.inr r) ∨
       (f (0,Fin.last L0) = Sum.inr r ∧ f (1,Fin.last L0) = Sum.inr t)) ∧
      ∀ (j : Fin 2) (i : Fin L0), ∃ e ∈ D,
        (f (j,i.castSucc) = Sum.inl e.1 ∧ f (j,i.succ) = Sum.inr e.2) ∨
        (f (j,i.castSucc) = Sum.inr e.2 ∧ f (j,i.succ) = Sum.inl e.1) := by
  subst h
  exact ⟨c.card, c.walk, c.first.1, c.first.2, c.last, c.step⟩

theorem map_trans (k pad n : ℕ) (σ : Equiv.Perm (Fin k)) (α β : FullPort (4*k) pad ≃ Fin n)
    (D : Finset (FullPort (4*k) pad × FullPort (4*k) pad)) :
    mapEdges ((rhoX k pad σ).trans α) ((rhoX k pad σ).trans β) D =
      mapEdges α β (D.map (Phi k pad σ).toEmbedding) := by
  simp only [mapEdges, Finset.map_map]
  rfl

theorem rhoX_exit (k pad : ℕ) (σ : Equiv.Perm (Fin k)) (q : Fin 2) :
    rhoX k pad σ (exitName (baseTarget (4*k)) q) = exitName (baseTarget (4*k)) q := by
  simp only [exitName, baseTarget]
  split_ifs <;> rfl

theorem card_full (m k : ℕ) (hn : 24*k+16 ≤ 2*m+1+1) :
    Fintype.card (FullPort (4*k) ((2*m+1+1 - (24*k+14))/2)) = 2*m+1+1 := by
  have pc := port_card (inp k (fun _ => false) (fun _ => false))
  simp only [FullPort, Extended, Fresh, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, pc]
  unfold Layout.dist levels
  omega

theorem construct (m k : ℕ) (hn : 24*k+16 ≤ 2*m+1+1) (s l t r : Fin (2*m+1+1)) (sl : s ≠ l) (tr : t ≠ r) :
    ∃ (X Y : (Fin k → Bool) → Finset (Fin (2*m+1+1) × Fin (2*m+1+1)))
      (C : Equiv.Perm (Fin k) → Finset (Fin (2*m+1+1) × Fin (2*m+1+1))),
      Function.Injective X ∧ Function.Injective Y ∧
      (∀ x y π, Disjoint (X x) (Y y) ∧ Disjoint (X x) (C π) ∧ Disjoint (Y y) (C π)) ∧
      (∀ i j : Fin k, (C (Equiv.swap i j) \ C 1).card + (C 1 \ C (Equiv.swap i j)).card ≤ 64) ∧
      (∀ π x y, ((X x ∪ Y y ∪ C π).card = 2*(2*m+1) ∧ ∃ f : (Fin 2 × Fin (2*m+1+1)) ≃
          (Fin (2*m+1+1) ⊕ Fin (2*m+1+1)),
        f (0,0) = Sum.inl s ∧ f (1,0) = Sum.inl l ∧
        ((f (0,Fin.last (2*m+1)) = Sum.inr t ∧ f (1,Fin.last (2*m+1)) = Sum.inr r) ∨
         (f (0,Fin.last (2*m+1)) = Sum.inr r ∧ f (1,Fin.last (2*m+1)) = Sum.inr t)) ∧
        ∀ (j : Fin 2) (i : Fin (2*m+1)), ∃ e ∈ X x ∪ Y y ∪ C π,
          (f (j,i.castSucc) = Sum.inl e.1 ∧ f (j,i.succ) = Sum.inr e.2) ∨
          (f (j,i.castSucc) = Sum.inr e.2 ∧ f (j,i.succ) = Sum.inl e.1)) ∧
        (Good (X x ∪ Y y ∪ C π) s t ↔ (cntF k x (fun i => y (π i)) k) % 2 = 1)) := by
  set pad := (2*m+1+1 - (24*k+14))/2 with hpad
  have hc := card_full m k hn
  let e : FullPort (4*k) pad ≃ Fin (2*m+1+1) := Fintype.equivFinOfCardEq hc
  obtain ⟨α, hαs, hαl⟩ := Path.setPair e (distinctTerminals (4*k) pad).1 sl
  obtain ⟨β, hβt, hβr⟩ := Path.setPair e (distinctTerminals (4*k) pad).2 tr
  refine ⟨fun x => mapEdges α β (SA k pad x), fun y => mapEdges α β (SB k pad y),
    fun π => mapEdges α β ((S0 k pad).map (Phi k pad π).toEmbedding), ?_, ?_, ?_, ?_, ?_⟩
  · intro x x' h
    exact SA_inj k pad (Finset.map_injective _ h)
  · intro y y' h
    exact SB_inj k pad (Finset.map_injective _ h)
  · intro x y π
    simp only [mapEdges, Finset.disjoint_map]
    exact ⟨disj_AB k pad x y, disj_A0 k pad π x, disj_B0 k pad π y⟩
  · intro i j
    exact swap_bound k pad _ α β i j
  · intro π x y
    have eq : mapEdges α β (SA k pad x) ∪ mapEdges α β (SB k pad y) ∪
        mapEdges α β ((S0 k pad).map (Phi k pad π).toEmbedding) =
        mapEdges ((rhoX k pad π).trans α) ((rhoX k pad π).trans β)
          (padGraph pad (baseTarget (4*k)) (raw (inp k x (fun i => y (π i))) (inp k x (fun i => y (π i))))) := by
      rw [map_trans, decomp]
      simp only [mapEdges, Finset.map_union]
    rw [eq]
    have hs : ((rhoX k pad π).trans α) (firstL (4*k) pad) = s := hαs
    have hl : ((rhoX k pad π).trans α) (secondL (4*k) pad) = l := hαl
    have ht : ((rhoX k pad π).trans β) (firstR (4*k) pad) = t := by
      simp only [Equiv.trans_apply, firstR, rhoX_exit]; exact hβt
    have hr : ((rhoX k pad π).trans β) (secondR (4*k) pad) = r := by
      simp only [Equiv.trans_apply, secondR, rhoX_exit]; exact hβr
    have ch := namedChart ((rhoX k pad π).trans α) ((rhoX k pad π).trans β) s l t r hs hl ht hr
      (inp k x (fun i => y (π i)))
    have hL : (3*Layout.dist (4*k)+4)+2*pad = 2*m+1 := by
      unfold Layout.dist levels; omega
    refine ⟨chart_F ch hL, ?_⟩
    have cg := correctName ((rhoX k pad π).trans α) ((rhoX k pad π).trans β) s l t r hs hl ht hr
      1 tr (inp k x (fun i => y (π i)))
    simp only [graphName, OneMemClass.coe_one, rename_one, Prod.snd_one, Equiv.Perm.one_apply,
      ite_true] at cg
    rw [cg]
    change (cntF k x (fun i => y (π i)) k + 1 + 0) % 2 = 0 ↔ _
    omega

end GraphFamily3198.Build

namespace GraphFamily3198
open Finset

theorem cnt_card {k : ℕ} (x y : Fin k → Bool) {d : DecidablePred (fun i : Fin k => x i = true ∧ y i = true)} :
    (@Finset.filter (Fin k) (fun i => x i = true ∧ y i = true) d univ).card = Build.cntF k x y k := by
  rw [Finset.card_filter, Build.cntF, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [Build.bitAt, dif_pos i.isLt, Fin.eta]
  by_cases h1 : x i = true <;> by_cases h2 : y i = true <;> simp [h1, h2]

abbrev Vert (m : ℕ) := Fin (2*m+1+1)
abbrev Edge (m : ℕ) := Vert m × Vert m

noncomputable def familySet (m : ℕ) (s l t r : Vert m) : Finset (Finset (Edge m)) := by
  classical
  exact Finset.univ.filter (fun D : Finset (Edge m) =>
    D.card = 2*(2*m+1) ∧ ∃ f : (Fin 2 × Fin (2*m+1+1)) ≃ (Vert m ⊕ Vert m),
      f (0,0) = Sum.inl s ∧ f (1,0) = Sum.inl l ∧
      ((f (0,Fin.last (2*m+1)) = Sum.inr t ∧ f (1,Fin.last (2*m+1)) = Sum.inr r) ∨
       (f (0,Fin.last (2*m+1)) = Sum.inr r ∧ f (1,Fin.last (2*m+1)) = Sum.inr t)) ∧
      ∀ (j : Fin 2) (i : Fin (2*m+1)), ∃ e ∈ D,
        (f (j,i.castSucc) = Sum.inl e.1 ∧ f (j,i.succ) = Sum.inr e.2) ∨
        (f (j,i.castSucc) = Sum.inr e.2 ∧ f (j,i.succ) = Sum.inl e.1))

def dot {k : ℕ} (x y : Fin k → Bool) : Bool :=
  decide (((Finset.univ.filter (fun i => x i = true ∧ y i = true)).card % 2) = 1)

theorem family (m k : ℕ) (hn : 24*k+16 ≤ 2*m+1+1) (s l t r : Vert m)
    (sl : s ≠ l) (tr : t ≠ r) :
    ∃ (X Y : (Fin k → Bool) → Finset (Edge m)) (C : Equiv.Perm (Fin k) → Finset (Edge m)),
      Function.Injective X ∧ Function.Injective Y ∧
      (∀ x y π, Disjoint (X x) (Y y) ∧ Disjoint (X x) (C π) ∧ Disjoint (Y y) (C π)) ∧
      (∀ i j : Fin k, (C (Equiv.swap i j) \ C 1).card + (C 1 \ C (Equiv.swap i j)).card ≤ 64) ∧
      ∀ π x y, let D := X x ∪ Y y ∪ C π
               D ∈ familySet m s l t r ∧ (Layout.Good D s t ↔ dot x (fun i => y (π i)) = true) := by
  obtain ⟨X, Y, C, hX, hY, hD, hSwap, hM⟩ := Build.construct m k hn s l t r sl tr
  refine ⟨X, Y, C, hX, hY, hD, hSwap, ?_⟩
  intro π x y
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hM π x y).1⟩, (hM π x y).2.trans ?_⟩
  rw [dot, decide_eq_true_iff, cnt_card]

end GraphFamily3198

end PEqualNP.Outside.L_lib_3198_aux

open PEqualNP.Outside.L_lib_3198_aux in
set_option maxHeartbeats 1800000 in
theorem PEqualNP.Outside.L_lib_3198 : letI : ∀ Z : Prop, Decidable Z := Classical.propDecidable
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
  ∀ k : ℕ, 2 ≤ k → 24*k+16 ≤ n →
    let I := Fin k
    let W := I → Bool
    let dot := fun (x y : W) => decide
      (((Finset.univ.filter (fun i : I => x i = true ∧ y i = true)).card % 2) = 1)
    ∃ (X Y : W → Finset E) (C : Equiv.Perm I → Finset E),
      Function.Injective X ∧ Function.Injective Y ∧
      (∀ x y π, Disjoint (X x) (Y y) ∧ Disjoint (X x) (C π) ∧ Disjoint (Y y) (C π)) ∧
      (∀ i j : I, let D := C (Equiv.swap i j)
                  (D \ C 1).card + (C 1 \ D).card ≤ 64) ∧
      (∀ π x y, let D := X x ∪ Y y ∪ C π
                D ∈ F ∧ (good D ↔ dot x (fun i => y (π i)) = true)) ∧
      ∀ a b : ℕ, a+b = k →
        let A := max a b
        let B := min a b
        let pairs := Finset.univ.filter (fun ij : I × I => ij.1 < ij.2)
        let leftOut := Equiv.Perm I → Finset E → Fin (2^b) → Bool
        let rightOut := Equiv.Perm I → Finset E → Fin (2^a) → Bool
        let correct := fun (L : Finset E → Fin (2^a)) (R : Finset E → Fin (2^b))
          (p : leftOut) (q : rightOut) (π : Equiv.Perm I) (x y : W) =>
            (Bool.xor (p π (X x) (R (Y y))) (q π (Y y) (L (X x))) = true ↔
              good (X x ∪ Y y ∪ C π))
        let exact := fun L R π => ∃ p q, ∀ x y, correct L R p q π x y
        let bad := fun L R => (pairs.filter (fun ij =>
          ¬ exact L R (Equiv.swap ij.1 ij.2))).card
        let errors := fun L R p q => ∑ ij ∈ pairs,
          (Finset.univ.filter (fun xy : W × W =>
            ¬ correct L R p q (Equiv.swap ij.1 ij.2) xy.1 xy.2)).card
        (∀ L R, exact L R 1 →
          (∃ label : I → I, (∀ i j, exact L R (Equiv.swap i j) ↔ label i = label j) ∧
            ∀ z, (Finset.univ.filter (fun i : I => label i = z)).card ≤ A+1) ∧
          (A+1)*(B-1) ≤ bad L R ∧
          (∀ p q, 4^k*bad L R ≤ 4*errors L R p q) ∧
          (∃ p q, 4^k*bad L R = 4*errors L R p q)) ∧
        ∃ L R, exact L R 1 ∧ bad L R = (A+1)*(B-1) := by
  dsimp only
  intro m s l t r hsl htr k hk hn
  obtain ⟨X,Y,C,hx,hy,disj,edge,graph⟩ := GraphFamily3198.family m k hn s l t r hsl htr
  refine ⟨X,Y,C,hx,hy,disj,?_,?_,?_⟩
  · intro i j
    convert! edge i j using 1 <;> congr! (config := .unfoldSameFun)
  · intro π x y
    have hg := graph π x y
    unfold GraphFamily3198.familySet GraphFamily3198.Layout.Good GraphFamily3198.dot at hg
    convert! hg using 1 <;> congr! (config := .unfoldSameFun)
  · intro a b eq
    let test := fun (π : Equiv.Perm (Fin k)) (x y : SwapGraphTransfer3198.W k) =>
      GraphFamily3198.Layout.Good (X x ∪ Y y ∪ C π) s t
    have meaning : ∀ π x y, test π x y ↔ SwapAlgebra3198.target π x y = true := by
      intro π x y
      exact (graph π x y).2
    obtain ⟨blocks,low,high,witness⟩ := SwapProof3198.provide k a b hk eq
    have result := SwapCriterion3198.solve (by omega : 0<k) eq X Y hx hy test
      SwapAlgebra3198.target meaning blocks low high witness
    unfold SwapGraphTransfer3198.errors SwapCombine3198.graphBad
      SwapGraphTransfer3198.GraphExact SwapGraphTransfer3198.correct
      PairBlocks3198.fiber PairBlocks3198.pairs SwapSums3198.swapOf at result
    dsimp only [test,GraphFamily3198.Layout.Good] at result
    convert! result using 1 <;> congr! (config := .unfoldSameFun)

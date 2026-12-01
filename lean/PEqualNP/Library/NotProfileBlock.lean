import PEqualNP.Library.MonotonePivotalEdge
import PEqualNP.Library.NotProfileComposition

namespace NotProfileComposition

/-- Values on the diagonal of each block. -/
def broadcast {a b : ℕ} (x : Fin a → Bool) (t : Fin (a * b)) : Bool :=
  x (finProdFinEquiv.symm t).1

/-- One free block, with all other blocks fixed to their diagonal values. -/
def vary {a b : ℕ} (x : Fin a → Bool) (i : Fin a) (y : Fin b → Bool)
    (t : Fin (a*b)) : Bool :=
  let p := finProdFinEquiv.symm t
  if p.1 = i then y p.2 else x p.1

theorem compose_broadcast {a b : ℕ} (h : Rule a) (f : Rule b) (hf : Proper f)
    (x : Fin a → Bool) : compose h f (broadcast x) = h x := by
  unfold compose
  apply congrArg h
  funext i
  change f (fun j => broadcast x (finProdFinEquiv (i,j))) = x i
  simp only [broadcast, Equiv.symm_apply_apply]
  cases e : x i <;> first | exact hf.2.1 | exact hf.2.2

private def indicator {a : ℕ} (s : Finset (Fin a)) (i : Fin a) : Bool := decide (i ∈ s)

private theorem indicator_insert {a : ℕ} (s : Finset (Fin a)) (i : Fin a) :
    indicator (insert i s) = Function.update (indicator s) i true := by
  funext j
  by_cases e : j = i <;> simp [indicator, Function.update, e]

/-- A differing monotone wire is constant across a full free block on which
    the composition is exactly the inner function. -/
theorem block_or_outer {a b : ℕ} (h : Rule a) (f : Rule b) (g : Rule (a*b))
    (hh : Proper h) (hf : Proper f) (gm : Monotone g) :
    (∀ x, g (broadcast x) = h x) ∨
    ∃ x i v, (∀ y, g (vary x i y) = v) ∧ (∀ y, compose h f (vary x i y) = f y) := by
  classical
  by_cases same : ∀ x, g (broadcast x) = h x
  · exact Or.inl same
  right
  let hs := fun s : Finset (Fin a) => h (indicator s)
  let gs := fun s : Finset (Fin a) => g (broadcast (indicator s))
  have gz : Monotone gs := by
    intro u v huv
    apply gm
    intro t
    exact Bool.le_iff_imp.mpr (by simpa [broadcast, indicator] using
      (show (finProdFinEquiv.symm t).1 ∈ u → (finProdFinEquiv.symm t).1 ∈ v from fun h => huv h))
  have hd : gs ≠ hs := by
    intro eq
    apply same
    intro x
    let s := Finset.univ.filter fun i => x i
    have e : indicator s = x := by funext i; simp [indicator,s]
    simpa only [gs,hs,e] using congrFun eq s
  have e0 : indicator (∅ : Finset (Fin a)) = fun _ => false := by funext j; simp [indicator]
  have e1 : indicator (Finset.univ : Finset (Fin a)) = fun _ => true := by funext j; simp [indicator]
  have zero : hs ∅ = false := by simpa only [hs,e0] using hh.2.1
  have one : hs Finset.univ = true := by simpa only [hs,e1] using hh.2.2
  obtain ⟨s,i,hlo,hhi,ge⟩ := MonotonePivotalEdge.exists_edge hs gs zero one gz hd
  have outside : i ∉ s := by
    intro mem
    rw [Finset.insert_eq_of_mem mem,hlo] at hhi
    contradiction
  let x := indicator s
  have bot : (vary x i (fun _ : Fin b => false)) = broadcast x := by
    funext t
    change (if (finProdFinEquiv.symm t).1 = i then false else x _) = x _
    split
    · rename_i eq; rw [eq]; simp [x,indicator,outside]
    · rfl
  have top : (vary x i (fun _ : Fin b => true)) = broadcast (indicator (insert i s)) := by
    funext t
    change (if (finProdFinEquiv.symm t).1 = i then true else x _) = indicator _ _
    by_cases eq : (finProdFinEquiv.symm t).1 = i
    · rw [if_pos eq,eq]; simp [indicator]
    · rw [if_neg eq]; simp only [x, indicator, Finset.mem_insert, eq, false_or]
  refine ⟨x,i,gs s,?_,?_⟩
  · intro y
    have vm : Monotone (vary x i : (Fin b → Bool) → _) := by
      intro u v huv t
      unfold vary
      dsimp only
      split <;> first | exact huv _ | exact le_rfl
    have low := gm (vm (show (fun _ => false) ≤ y from fun _ => Bool.false_le _))
    have high := gm (vm (show y ≤ (fun _ => true) from fun _ => Bool.le_true _))
    rw [bot] at low
    rw [top] at high
    change g (vary x i y) ≤ gs (insert i s) at high
    rw [←ge] at high
    exact le_antisymm high low
  · intro y
    have vals : (fun j => f (fun l => vary x i y (finProdFinEquiv (j,l)))) =
        Function.update x i (f y) := by
      funext j
      by_cases e : j = i
      · subst j; simp [vary]
      · simp only [vary, Equiv.symm_apply_apply, if_neg e, Function.update_of_ne e]
        cases ex : x j <;> first | exact hf.2.1 | exact hf.2.2
    change h _ = _
    rw [vals]
    cases ey : f y
    · have e : Function.update x i false = x := by
        funext j; by_cases ej : j = i <;> simp [Function.update,ej,x,indicator,outside]
      rwa [e]
    · rw [← indicator_insert]; exact hhi

end NotProfileComposition

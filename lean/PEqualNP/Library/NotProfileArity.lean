import PEqualNP.Library.Helpers.TableauExpr
import PEqualNP.Library.NotProfileComposition

namespace NotProfileComposition

open PEqualNP PEqualNP.CircuitLowerBounds PEqualNP.Library.Helpers.Tableau

attribute [local instance] lineDegreeGateOpDecEq

private theorem selectCofactor : ∀ a c d : Bool, a ≤ c →
    (a || (d && c)) = (if d then c else a) := by decide

/-- Positive Shannon synthesis. Variables name existing wires, while each constant
uses a nullary gate. Appending the two compiled cofactors costs two more gates. -/
private theorem positiveExpr {α : Type} (n : ℕ) (f : Rule n) (hf : Monotone f)
    (vars : Fin n → α) : ∃ e : Ex α,
    (∀ ρ, e.eval ρ = f (fun j => ρ (vars j))) ∧
    ∀ (wire : α → ℕ) (off : ℕ), (compile wire e off).1.length + 2 ≤ 3 * 2 ^ n ∧
      ∀ g ∈ (compile wire e off).1, g.op ≠ .not := by
  induction n with
  | zero =>
    let z : Fin 0 → Bool := Fin.elim0
    refine ⟨.const (f z), fun ρ => congrArg f (Subsingleton.elim _ _), ?_⟩
    intro wire off
    constructor
    · simp [compile]
    · cases v : f z <;> simp [compile,v]
  | succ n ih =>
    let fc := fun c : Bool => fun y : Fin n → Bool => f (Fin.cons c y)
    have mono (c : Bool) : Monotone (fc c) := by
      intro y z hyz
      apply hf
      intro i
      exact Fin.cases (by simp) (fun j => by simpa using hyz j) i
    obtain ⟨lo,elo,blo⟩ := ih (fc false) (mono false) (fun j => vars j.succ)
    obtain ⟨hi,ehi,bhi⟩ := ih (fc true) (mono true) (fun j => vars j.succ)
    refine ⟨.or lo (.and (.var (vars 0)) hi), ?_, ?_⟩
    · intro ρ
      let y : Fin n → Bool := fun j => ρ (vars j.succ)
      have reconstruct : Fin.cons (ρ (vars 0)) y = fun j => ρ (vars j) := by
        funext i; exact Fin.cases (by simp) (fun j => by simp [y]) i
      have ordered : fc false y ≤ fc true y := by
        apply hf
        intro i
        exact Fin.cases (by simp) (fun j => by simp) i
      rw [←reconstruct]
      simp only [Ex.eval, elo, ehi]
      change (fc false y || (ρ (vars 0) && fc true y)) = fc (ρ (vars 0)) y
      cases ρ (vars 0)
      · exact selectCofactor _ _ false ordered
      · exact selectCofactor _ _ true ordered
    · intro wire off
      have low := blo wire off
      have high := bhi wire (off + (compile wire lo off).1.length)
      simp only [compile, List.length_nil, Nat.add_zero, List.nil_append,
        List.length_append, List.length_singleton, List.mem_append, List.mem_singleton]
      constructor
      · rw [pow_succ]; omega
      · intro g hg
        rcases hg with (h | h | rfl) | rfl
        · exact low.2 g h
        · exact high.2 g h
        all_goals simp

theorem positiveBudget {n : ℕ} (f : Rule n) (hf : Monotone f) :
    Budget f 0 (3 * 2^n - 2) := by
  obtain ⟨e,he,hc⟩ := positiveExpr n f hf id
  let wire := fun j : Fin n => j.val
  let C : Circuit := ⟨(compile wire e n).1,(compile wire e n).2⟩
  refine ⟨C, compile_basic wire e n, ?_, ?_, ?_⟩
  · unfold NotBracket.notCount
    have empty : (C.gates.filter fun g => decide (g.op = GateOp.not)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro g hg
      simp [(hc wire n).2 g hg]
    rw [empty]; decide
  · have := (hc wire n).1
    change (compile wire e n).1.length ≤ _
    omega
  · intro x
    have hr : Rep (List.ofFn x) wire x := by intro i; simp [wire,i.isLt]
    have val := (compile_spec wire e (List.ofFn x) x hr).2
    change (run (compile wire e n).1 (List.ofFn x)).getD (compile wire e n).2 false = f x
    simpa only [List.length_ofFn,he,id_eq] using val

/-- A lower bound that must hold for each component of a disjoint composition
puts a lower bound on every arity, and hence on the product of the arities. -/
theorem arityProduct (t b : ℕ) (a : Fin t → ℕ) (f : ∀ i, Rule (a i))
    (hm : ∀ i, Monotone (f i)) (hard : ∀ i, ¬ Budget (f i) 0 (3 * 2^b - 2)) :
    (b + 1)^t ≤ ∏ i, a i := by
  have ha (i : Fin t) : b+1 ≤ a i := by
    by_contra! small
    obtain ⟨C,ok,hn,hs,ev⟩ := positiveBudget (f i) (hm i)
    have power : 2 ^ a i ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
    exact hard i ⟨C,ok,hn,hs.trans (by omega),ev⟩
  simpa using (Finset.prod_le_prod' (s := Finset.univ) (fun i _ => ha i))

end NotProfileComposition

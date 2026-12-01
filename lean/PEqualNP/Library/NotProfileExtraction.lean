import PEqualNP.Library.NotProfileComposition
import PEqualNP.Library.NotProfileBlock
import PEqualNP.MetaComplexity.Helpers.Elim
import PEqualNP.MetaComplexity.Helpers.LowMergeWires

namespace NotProfileComposition

open PEqualNP PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.Helpers

attribute [local instance] lineDegreeGateOpDecEq

private def negs (gs : List Gate) : ℕ :=
  (gs.filter fun g => decide (g.op = GateOp.not)).length

private theorem simp_negs (op : GateOp) (n : ℕ) (xs : List Stat) :
    negs (simplify op n xs).1.toList ≤ negs [⟨op, []⟩] := by
  cases op
  case and =>
    rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simplify, simpAnd, negs]
  case or =>
    rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simplify, simpOr, negs]
  case not =>
    rcases xs with _ | ⟨a, l⟩ <;> (try cases a) <;> simp [simplify, simpNot, negs]
  all_goals simp [simplify, negs]

private theorem negs_append (as bs : List Gate) : negs (as ++ bs) = negs as + negs bs := by
  simp [negs]

private theorem elim_negs (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) :
    negs (elim n gs acc).2 ≤ negs acc.2 + negs gs := by
  induction gs generalizing acc with
  | nil => simp [elim, negs]
  | cons g gs ih =>
    change negs (elim n gs (elimStep n acc g)).2 ≤ _
    apply (ih _).trans
    have hs := simp_negs g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Stat.const false))
    have hcons : negs (g :: gs) = negs [⟨g.op, []⟩] + negs gs := by
      by_cases e : g.op = GateOp.not <;> simp [negs, e, Nat.add_comm]
    rw [hcons]
    unfold elimStep
    simp only [negs_append]
    omega

private abbrev Pin (n : ℕ) := Bool ⊕ Fin n

private def pinStat {n : ℕ} : Pin n → Stat
  | .inl b => .const b
  | .inr i => .wire i

private def pinInput {n m : ℕ} (p : Fin m → Pin n) (x : Fin n → Bool) : Fin m → Bool :=
  fun i => (p i).elim id x

/-- A projection may identify inputs, fix arbitrary constants, and leave malformed
    reads at their default value. The nonconstant output does not need a new gate. -/
private theorem project {n m k s : ℕ} (C : Circuit) (p : Fin m → Pin n) (f : Rule n)
    (ok : FanInTwo C) (hn : negs C.gates ≤ k) (hs : C.size ≤ s)
    (ev : ∀ x, C.eval (List.ofFn (pinInput p x)) = f x) (hp : Proper f) : Budget f k s := by
  let pins := List.ofFn (fun i => pinStat (p i))
  let acc := elim n C.gates (pins, [])
  have init (x : Fin n → Bool) :
      Inv n (List.ofFn x) (List.ofFn (pinInput p x)) (pins, []) := by
    refine ⟨by simp [pins], ?_⟩
    intro j
    by_cases hj : j < m
    · cases ep : p ⟨j,hj⟩ with
      | inl b => simp [pins,pinInput,hj,ep,pinStat,Stat.Valid,Stat.val,wiresFrom]
      | inr i => simp [pins,pinInput,hj,ep,pinStat,Stat.Valid,Stat.val,wiresFrom,i.isLt]
    · rw [List.getD_eq_default _ _ (by simp [pins]; omega),
          List.getD_eq_default _ _ (by simp; omega)]
      exact ⟨trivial,rfl⟩
  have val (x : Fin n → Bool) :
      (acc.1.getD C.output (.const false)).val (wiresFrom acc.2 (List.ofFn x)) = f x := by
    exact (((inv_elim n _ (by simp) C.gates _ _ ok (init x)).2 C.output).2).trans (ev x)
  cases hout : acc.1.getD C.output (.const false) with
  | const b =>
    have lo := val (fun _ => false)
    have hi := val (fun _ => true)
    rw [hout, hp.2.1] at lo
    rw [hout, hp.2.2] at hi
    cases b <;> contradiction
  | wire j =>
    refine ⟨⟨acc.2,j⟩, elim_ok n C.gates _ (by simp), ?_, ?_, ?_⟩
    · exact (elim_negs n C.gates (pins, [])).trans (by simpa [negs] using hn)
    · exact (elim_len n C.gates (pins, [])).trans (by simpa [Circuit.size] using hs)
    · intro x
      have v := val x
      rw [hout] at v
      exact v

private theorem splitFirst (gs : List Gate) :
    (∀ g ∈ gs, g.op ≠ .not) ∨ ∃ pre gate post,
      gs = pre ++ gate :: post ∧ gate.op = .not ∧ ∀ g ∈ pre, g.op ≠ .not := by
  induction gs with
  | nil => exact Or.inl (by simp)
  | cons g gs ih =>
    by_cases e : g.op = .not
    · exact Or.inr ⟨[],g,gs,rfl,e,by simp⟩
    · rcases ih with hn | ⟨pre,gate,post,rfl,hg,hp⟩
      · exact Or.inl (by simpa using And.intro e hn)
      · exact Or.inr ⟨g::pre,gate,post,rfl,hg,by simpa using And.intro e hp⟩

private theorem negs_zero (gs : List Gate) (hn : ∀ g ∈ gs, g.op ≠ .not) :
    negs gs = 0 := by
  unfold negs
  have emp : (gs.filter fun g => decide (g.op = .not)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro g hg
    simp [hn g hg]
  simp [emp]

private theorem rule_mono {n : ℕ} (C : Circuit) (ok : FanInTwo C)
    (hn : ∀ g ∈ C.gates, g.op ≠ .not) :
    Monotone (fun x : Fin n → Bool => C.eval (List.ofFn x)) := by
  have pos : IsMonotoneCircuit C := by
    intro g hg
    rcases (ok g hg).1 with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact (hn g hg h).elim
  intro x y hxy
  apply Bool.le_iff_imp.mpr
  apply LowMergeProof.wires_mono C pos _ _ (by simp) _ C.output
  intro j hj
  by_cases e : j < n
  · simpa [e] using (Bool.le_iff_imp.mp (hxy ⟨j,e⟩) (by simpa [e] using hj))
  · simp [e] at hj

private def fixed (b : Bool) : Gate := if b then ⟨.and,[]⟩ else ⟨.or,[]⟩

private def readGate (g : Gate) (w : List Bool) : Bool :=
  g.op.eval (g.inputs.map fun i => w.getD i false)

private theorem readFixed (b : Bool) (w : List Bool) : readGate (fixed b) w = b := by
  cases b <;> rfl

private theorem readNot (g : Gate) (hg : g.op = .not) (w : List Bool) :
    readGate g w = !(w.getD (g.inputs.headD w.length) false) := by
  obtain ⟨op, ins⟩ := g
  change op = .not at hg
  subst op
  cases ins with
  | nil => simp [readGate, GateOp.eval]
  | cons => rfl

private theorem replace_output (pre post : List Gate) (g t : Gate) (w : List Bool) (out : ℕ)
    (eqv : readGate t (wiresFrom pre w) = readGate g (wiresFrom pre w)) :
    (⟨pre ++ t :: post, out⟩ : Circuit).eval w =
      (⟨pre ++ g :: post, out⟩ : Circuit).eval w := by
  change (wiresFrom (pre ++ t :: post) w).getD out false =
    (wiresFrom (pre ++ g :: post) w).getD out false
  rw [wiresFrom_append, wiresFrom_append]
  change (wiresFrom post ((wiresFrom pre w) ++ [readGate t _])).getD out false =
    (wiresFrom post ((wiresFrom pre w) ++ [readGate g _])).getD out false
  rw [eqv]

/-- Split at the first inverter. On a diagonal restriction its driver either computes
the outer rule, or becomes constant on a block on which the circuit computes the inner rule. -/
theorem oneStep : OneStep := by
  intro a b h f r s hh hf fit
  obtain ⟨⟨gs,out⟩,ok,hn,hs,ev⟩ := fit
  let bp : Fin (a*b) → Pin a := fun t => .inr (finProdFinEquiv.symm t).1
  rcases splitFirst gs with none | ⟨pre,gate,post,rfl,ng,np⟩
  · left
    apply project ⟨gs,out⟩ bp h ok (by simpa using (negs_zero gs none).le) hs _ hh
    intro x
    exact (ev (broadcast x)).trans (compose_broadcast h f hf x)
  let D : Circuit := ⟨pre,gate.inputs.headD (a*b+pre.length)⟩
  have pok : FanInTwo D := by
    intro g hg
    exact ok g (List.mem_append_left _ hg)
  have sizeD : D.size ≤ s := by
    change (pre ++ gate :: post).length ≤ s at hs
    change pre.length ≤ s
    simp at hs
    omega
  let driver := fun z : Fin (a*b) → Bool => D.eval (List.ofFn z)
  obtain same | ⟨x,i,v,constant,inner⟩ :=
    block_or_outer h f driver hh hf (rule_mono D pok np)
  · left
    exact project D bp h pok (negs_zero pre np).le sizeD same hh
  right
  let vp : Fin (a*b) → Pin b := fun t =>
    if (finProdFinEquiv.symm t).1 = i then .inr (finProdFinEquiv.symm t).2
    else .inl (x (finProdFinEquiv.symm t).1)
  have vp_eq (y : Fin b → Bool) : pinInput vp y = vary x i y := by
    funext t
    by_cases e : (finProdFinEquiv.symm t).1 = i <;> simp only [pinInput,vp,vary,if_pos,if_neg,e] <;> rfl
  let newG := fixed (!v)
  have fg : Ok newG := by cases v <;> simp [newG,fixed,Ok]
  have nn : newG.op ≠ .not := by cases v <;> simp [newG,fixed]
  let E : Circuit := ⟨pre ++ newG :: post,out⟩
  have eok : FanInTwo E := by
    intro g hg
    change g ∈ pre ++ newG :: post at hg
    rcases List.mem_append.mp hg with hp | ht
    · exact ok _ (List.mem_append_left _ hp)
    · rcases List.mem_cons.mp ht with rfl | hm
      · exact fg
      · exact ok _ (List.mem_append_right _ (List.mem_cons_of_mem _ hm))
  have en : negs E.gates ≤ r := by
    change negs (pre ++ gate :: post) ≤ r+1 at hn
    change negs (pre ++ newG :: post) ≤ r
    simp only [negs_append] at hn ⊢
    have old : negs (gate :: post) = negs post + 1 := by simp [negs,ng]
    have new : negs (newG :: post) = negs post := by simp [negs,nn]
    omega
  have es : E.size ≤ s := by simpa [Circuit.size,E] using hs
  apply project E vp f eok en es _ hf
  intro y
  rw [vp_eq]
  let w := List.ofFn (vary x i y)
  have original := ev (vary x i y)
  have eqv : readGate newG (wiresFrom pre w) = readGate gate (wiresFrom pre w) := by
    rw [readNot gate ng,readFixed,length_wiresFrom]
    have value := constant y
    change (wiresFrom pre w).getD (gate.inputs.headD (a*b+pre.length)) false = v at value
    simpa [w] using congrArg Bool.not value.symm
  exact (replace_output pre post gate newG w out eqv).trans (original.trans (inner y))

end NotProfileComposition

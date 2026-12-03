import PEqualNP.Defs
-- ExactFront + SliceLib hybrid proof.
-- Core ExactFront framework adapted from hostiefofostie (Apache-2.0, open-goat/pequalnp-proofs).
namespace PEqualNP.Outside.V_meta_133795__k13
namespace Core
namespace CircuitNormalization
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def gateOut (d : Nat) (conj : Bool) (a b : Nat) : Nat :=
  if conj then (a &&& b) &&& d else (a ||| b) &&& d
def inverter (d a : Nat) : Nat := d ^^^ (d &&& a)
def Valid (d a : Nat) : Prop := a &&& d = a
def Nonconstant (d a : Nat) : Prop := a ≠ 0 ∧ a ≠ d
def optional (s : Finset Nat) (keep : Bool) (a : Nat) : Finset Nat :=
  if keep then insert a s else s
inductive Run (d out : Nat) : Nat → Finset Nat → Prop
  | done : Run d out 0 {out}
  | unary {s : Nat} {tail : Finset Nat} (a : Nat) (keep : Bool)
      (notTail : a ∉ tail) (fresh : inverter d a ∉ insert a tail)
      (useful : Nonconstant d (inverter d a))
      (child : Run d out s (insert (inverter d a) (optional tail keep a))) :
      Run d out (s+1) (insert a tail)
  | binary {s : Nat} {tail : Finset Nat} (a b : Nat) (conj ka kb : Bool)
      (distinct : a ≠ b) (aNew : a ∉ tail) (bNew : b ∉ tail)
      (fresh : gateOut d conj a b ∉ insert a (insert b tail))
      (useful : Nonconstant d (gateOut d conj a b))
      (child : Run d out s (insert (gateOut d conj a b) (optional (optional tail kb b) ka a))) :
      Run d out (s+1) (insert a (insert b tail))
inductive Read (d : Nat) (bank : List Nat) : Nat → Prop
  | zero : Read d bank 0
  | full : Read d bank d
  | mem {a : Nat} : a ∈ bank → Read d bank a
theorem Read.old {d v : Nat} {bank : List Nat} (r : Read d bank v)
    (nc : Nonconstant d v) : v ∈ bank := by
  cases r with
  | zero => exact (nc.1 rfl).elim
  | full => exact (nc.2 rfl).elim
  | mem h => exact h
theorem Read.valid {d v : Nat} {bank : List Nat} (r : Read d bank v)
    (all : ∀ x ∈ bank, Valid d x) : Valid d v := by
  cases r with
  | zero => simp [Valid]
  | full => simp [Valid]
  | mem hv => exact all _ hv
theorem gate_valid (d a b : Nat) (conj : Bool) : Valid d (gateOut d conj a b) := by
  cases conj <;> simp [Valid, gateOut, Nat.and_assoc, Nat.and_self]
theorem not_valid (d a : Nat) : Valid d (inverter d a) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Valid, inverter, Nat.testBit_and, Nat.testBit_xor]
  cases d.testBit i <;> cases a.testBit i <;> decide
theorem inverter_const {d a : Nat} (nc : Nonconstant d (inverter d a)) : Nonconstant d a := by
  constructor
  · intro e
    apply nc.2
    simp [e, inverter]
  · intro e
    apply nc.1
    simp [e, inverter]
private theorem or_full (d a : Nat) : (d ||| a) &&& d = d := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_or]
  cases d.testBit i <;> simp
theorem gate_simplify {d a b : Nat} (cmp : Bool) (ha : Valid d a) (hb : Valid d b) :
    Nonconstant d (gateOut d cmp a b) →
    a = 0 ∨ a = d ∨ b = 0 ∨ b = d ∨ a = b →
    gateOut d cmp a b = a ∨ gateOut d cmp a b = b := by
  unfold Valid at ha hb
  intro nc h
  rcases h with h | h | h | h | h
  · subst a
    cases cmp
    · exact Or.inr (by simpa [gateOut] using hb)
    · exact (nc.1 (by simp [gateOut])).elim
  · subst a
    cases cmp
    · exact (nc.2 (by simp [gateOut, or_full])).elim
    · exact Or.inr (by rw [gateOut, if_pos rfl, Nat.and_comm d b, hb, hb])
  · subst b
    cases cmp
    · exact Or.inl (by simpa [gateOut] using ha)
    · exact (nc.1 (by simp [gateOut])).elim
  · subst b
    cases cmp
    · exact (nc.2 (by simp [gateOut, Nat.or_comm a d, or_full])).elim
    · exact Or.inl (by simpa [gateOut] using ha)
  · subst b
    cases cmp <;> exact Or.inl (by simpa [gateOut] using ha)
inductive Step (d : Nat) (old : List Nat) : Nat → Prop
  | existing {a : Nat} : Read d old a → Step d old a
  | unary {a : Nat} : Read d old a → Step d old (inverter d a)
  | binary {a b : Nat} (conj : Bool) : Read d old a → Read d old b → Step d old (gateOut d conj a b)
theorem Step.valid {d z : Nat} {bank : List Nat} (h : Step d bank z)
    (all : ∀ x ∈ bank, Valid d x) : Valid d z := by
  cases h with
  | existing a => exact a.valid all
  | unary a => exact not_valid _ _
  | binary conj a b => exact gate_valid _ _ _ _
private theorem rebuild {S : Finset Nat} {a z : Nat} (hz : z ∈ S) (ha : a ≠ z) :
    optional ((S.erase z).erase a) (decide (a ∈ S)) a = S.erase z := by
  ext x
  by_cases i : a ∈ S
  · by_cases e : x = a
    · subst x
      simp [optional, i, ha]
    · simp [optional, i, e]
  · have no : a ∉ S.erase z := fun hm => i (Finset.mem_of_mem_erase hm)
    simp [optional, i, Finset.erase_eq_of_notMem no]
theorem pull {d target z s : Nat} {bank : List Nat} {S : Finset Nat}
    (all : ∀ a ∈ bank, Valid d a)
    (h : Step d bank z)
    (contains : ∀ x ∈ S, x ∈ z :: bank)
    (nz : ∀ x ∈ S, Nonconstant d x)
    (run : Run d target s S) :
    ∃ q R, q ≤ s+1 ∧ (∀ x ∈ R, x ∈ bank) ∧
      (∀ x ∈ R, Nonconstant d x) ∧ Run d target q R := by
  by_cases old : z ∈ bank
  · exact ⟨s, S, by omega, fun x hx => by
      rcases List.mem_cons.mp (contains x hx) with rfl | hm
      · exact old
      · exact hm, nz, run⟩
  by_cases active : z ∈ S
  · have useful := nz z active
    have prev (w : Nat) (hw : w ∈ S.erase z) : w ∈ bank := by
      rcases List.mem_cons.mp (contains w (Finset.mem_of_mem_erase hw)) with eq | hm
      · exact ((Finset.mem_erase.mp hw).1 eq).elim
      · exact hm
    cases h with
    | existing r => exact (old (r.old useful)).elim
    | unary r =>
      rename_i a
      have nna := inverter_const useful
      have ma := r.old nna
      have az : a ≠ inverter d a := fun eq => old ((congrArg (fun x : Nat => x ∈ bank) eq).mp ma)
      let R := (S.erase (inverter d a)).erase a
      refine ⟨s+1, insert a R, le_rfl, ?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hi
        · exact ma
        · exact prev x (Finset.mem_of_mem_erase hi)
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hi
        · exact nna
        · exact nz _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi))
      · refine Run.unary a (decide (a ∈ S)) (by simp [R]) (by simp [R, Ne.symm az]) useful ?_
        rw [show optional R (decide (a ∈ S)) a = S.erase (inverter d a) from rebuild active az,
          Finset.insert_erase active]
        exact run
    | binary cmp ra rb =>
      rename_i a b
      have va := ra.valid all
      have vb := rb.valid all
      have clean : ¬ (a = 0 ∨ a = d ∨ b = 0 ∨ b = d ∨ a = b) := by
        intro hs
        rcases gate_simplify cmp va vb useful hs with eq | eq
        · have na : Nonconstant d a := eq ▸ useful
          exact old (eq.symm ▸ ra.old na)
        · have nb : Nonconstant d b := eq ▸ useful
          exact old (eq.symm ▸ rb.old nb)
      push Not at clean
      have ma := ra.old ⟨clean.1, clean.2.1⟩
      have mb := rb.old ⟨clean.2.2.1, clean.2.2.2.1⟩
      let r := gateOut d cmp a b
      have an : a ≠ r := fun eq => old ((congrArg (fun x : Nat => x ∈ bank) eq).mp ma)
      have bn : b ≠ r := fun eq => old ((congrArg (fun x : Nat => x ∈ bank) eq).mp mb)
      let R := ((S.erase r).erase a).erase b
      refine ⟨s+1, insert a (insert b R), le_rfl, ?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hm
        · exact ma
        rcases Finset.mem_insert.mp hm with rfl | hm
        · exact mb
        exact prev _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hm
        · exact ⟨clean.1, clean.2.1⟩
        rcases Finset.mem_insert.mp hm with rfl | hm
        · exact ⟨clean.2.2.1, clean.2.2.2.1⟩
        exact nz _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm)))
      · refine Run.binary a b cmp (decide (a ∈ S)) (decide (b ∈ S))
          clean.2.2.2.2 (by simp [R]) (by simp [R]) (by simp [R, r, Ne.symm an, Ne.symm bn]) useful ?_
        change Run d target s (insert r (optional (optional R (decide (b ∈ S)) b) (decide (a ∈ S)) a))
        have restoreB : optional R (decide (b ∈ S)) b = (S.erase r).erase a := by
          by_cases hb : b ∈ S
          · have hb' : b ∈ (S.erase r).erase a :=
              Finset.mem_erase.mpr ⟨Ne.symm clean.2.2.2.2, Finset.mem_erase.mpr ⟨bn, hb⟩⟩
            rw [optional, if_pos (by simpa only [decide_eq_true_eq] using hb)]
            exact Finset.insert_erase hb'
          · have absent : b ∉ (S.erase r).erase a := fun hm => hb (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))
            simp [optional, hb, R, Finset.erase_eq_of_notMem absent]
        rw [restoreB, rebuild active an, Finset.insert_erase active]
        exact run
  · refine ⟨s, S, by omega, fun x hx => ?_, nz, run⟩
    rcases List.mem_cons.mp (contains x hx) with eq | h
    · exact (active (eq ▸ hx)).elim
    · exact h
end CircuitNormalization
namespace CircuitNormalization
theorem Run.card_le {d out s : Nat} {ws : Finset Nat} (h : Run d out s ws) :
    ws.card ≤ s + 1 := by
  induction h with
  | done => simp
  | unary a keep new fresh _ child ih =>
    have nt : inverter d a ∉ _ := fun hi => fresh (Finset.mem_insert_of_mem hi)
    have na : inverter d a ≠ a := fun e => fresh (by rw [e]; exact Finset.mem_insert_self _ _)
    cases keep <;> simp [optional, Finset.card_insert_of_notMem, new, nt, na] at ih ⊢ <;> omega
  | binary a b conj ka kb ab an bn fresh _ child ih =>
    have nt : gateOut d conj a b ∉ _ := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have ha : gateOut d conj a b ≠ a := fun e => fresh (by rw [e]; exact Finset.mem_insert_self _ _)
    have hb : gateOut d conj a b ≠ b := fun e => fresh (by rw [e]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    cases ka <;> cases kb <;>
      simp [optional, Finset.card_insert_of_notMem, an, bn, ab, nt, ha, hb] at ih ⊢ <;> omega
theorem Run.agree {d out s : Nat} {ws : Finset Nat} (run : Run d out s ws)
    (p n : Nat) (pd : d.testBit p = d.testBit n)
    (agree : ∀ w ∈ ws, w.testBit p = w.testBit n) :
    out.testBit p = out.testBit n := by
  induction run with
  | done => exact agree _ (Finset.mem_singleton_self _)
  | unary a keep an fresh good child ih =>
    apply ih
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · have h := agree a (Finset.mem_insert_self _ _)
      simp only [inverter, Nat.testBit_xor, Nat.testBit_and, pd, h]
    · apply agree
      cases keep
      · exact Finset.mem_insert_of_mem hz
      · exact hz
  | binary a b conj ka kb ab an bn fresh good child ih =>
    apply ih
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · have ha := agree a (Finset.mem_insert_self _ _)
      have hb := agree b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      cases conj <;> simp [gateOut, Nat.testBit_and, Nat.testBit_or, pd, ha, hb]
    · apply agree
      cases ka <;> cases kb <;> simp only [optional, Bool.false_eq_true, ite_false, ite_true] at hz
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz)
      · exact Finset.mem_insert_of_mem hz
      · rcases Finset.mem_insert.mp hz with rfl | ht
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ht)
      · exact hz
inductive GateHistory (d : Nat) (roots : List Nat) : Nat → List Nat → Prop
  | raw : GateHistory d roots 0 roots
  | step {p : Nat} {bank : List Nat} {z : Nat} :
      GateHistory d roots p bank → Step d bank z → GateHistory d roots (p + 1) (z :: bank)
theorem GateHistory.valid {d p : Nat} {roots bank : List Nat} (h : GateHistory d roots p bank)
    (raw : ∀ z ∈ roots, Valid d z) : ∀ x ∈ bank, Valid d x := by
  induction h with
  | raw => exact raw
  | step _ new ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl | inBank
    · exact new.valid ih
    · exact ih _ inBank
theorem GateHistory.reduce {d p s target : Nat} {roots bank : List Nat} {S : Finset Nat}
    (h : GateHistory d roots p bank) (raw : ∀ z ∈ roots, Valid d z)
    (active : ∀ x ∈ S, x ∈ bank) (nontrivial : ∀ x ∈ S, Nonconstant d x)
    (run : Run d target s S) :
    ∃ q R, q ≤ p + s ∧ (∀ x ∈ R, x ∈ roots) ∧ Run d target q R := by
  induction h generalizing s S with
  | raw => exact ⟨s, S, by simp, active, run⟩
  | step prev new ih =>
    obtain ⟨q, R, cost, support, nt, short⟩ :=
      pull (prev.valid raw) new active nontrivial run
    obtain ⟨r, T, smaller, atRoot, final⟩ := ih support nt short
    exact ⟨r, T, by omega, atRoot, final⟩
end CircuitNormalization
namespace CircuitNormalization
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def maskGate (d : Nat) (w : List Nat) (g : Gate) : Nat :=
  match g.op, g.inputs with
  | .and, [] => d
  | .or, [] => 0
  | .not, l => inverter d (w.getD (l.headD w.length) 0)
  | .and, [i] => w.getD i 0
  | .or, [i] => w.getD i 0
  | .and, i :: j :: _ => gateOut d true (w.getD i 0) (w.getD j 0)
  | .or, i :: j :: _ => gateOut d false (w.getD i 0) (w.getD j 0)
  | _, _ => 0
private theorem read_masked (d : Nat) {w bank : List Nat}
    (inBank : ∀ x ∈ w, x ∈ bank) (i : Nat) : Read d bank (w.getD i 0) := by
  by_cases hi : i < w.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact .mem (inBank _ (List.getElem_mem _))
  · rw [List.getD_eq_default _ _ (by omega)]
    exact .zero
theorem maskGate_step (d : Nat) {w bank : List Nat} (inBank : ∀ x ∈ w, x ∈ bank) (g : Gate) :
    Step d bank (maskGate d w g) := by
  cases op : g.op
  all_goals try exact .existing .zero
  case and =>
    rcases h : g.inputs with _ | ⟨i, _ | ⟨j, js⟩⟩
    · simpa [maskGate, op, h] using (Step.existing Read.full : Step d bank d)
    · simpa [maskGate, op, h] using Step.existing (read_masked d inBank i)
    · simpa [maskGate, op, h] using Step.binary true (read_masked d inBank i) (read_masked d inBank j)
  case or =>
    rcases h : g.inputs with _ | ⟨i, _ | ⟨j, js⟩⟩
    · simpa [maskGate, op, h] using (Step.existing Read.zero : Step d bank 0)
    · simpa [maskGate, op, h] using Step.existing (read_masked d inBank i)
    · simpa [maskGate, op, h] using Step.binary false (read_masked d inBank i) (read_masked d inBank j)
  case not =>
    simpa [maskGate, op] using Step.unary (read_masked d inBank (g.inputs.headD w.length))
  all_goals simpa [maskGate, op] using (Step.existing Read.zero : Step d bank 0)
def maskWires (d : Nat) (gs : List Gate) (w : List Nat) : List Nat :=
  gs.foldl (fun l g => l ++ [maskGate d l g]) w
theorem maskWires_process (d : Nat) (raw : List Nat) (gs : List Gate) :
    ∀ {p : Nat} {w bank : List Nat}, GateHistory d raw p bank → (∀ x ∈ w, x ∈ bank) →
    ∃ finished, GateHistory d raw (p + gs.length) finished ∧ (∀ x ∈ maskWires d gs w, x ∈ finished) := by
  induction gs with
  | nil => intro p w bank prev supply; exact ⟨bank, by simpa using prev, supply⟩
  | cons g gs ih =>
    intro p w bank prev supply
    let out := maskGate d w g
    have step : GateHistory d raw (p+1) (out :: bank) := .step prev (maskGate_step d supply g)
    have kept : ∀ x ∈ w ++ [out], x ∈ out :: bank := by
      intro x hx
      rcases List.mem_append.mp hx with hm | h
      · exact List.mem_cons_of_mem _ (supply _ hm)
      · simpa only [List.mem_singleton.mp h] using List.mem_cons_self
    obtain ⟨fin, ready, values⟩ := ih step kept
    refine ⟨fin, ?_, values⟩
    rw [show p + (g :: gs).length = p + 1 + gs.length from by simp; omega]
    exact ready
private theorem readBits (w : Option Nat) (k : Nat) :
    (w.getD 0).testBit k = (w.map (·.testBit k)).getD false := by
  cases w <;> simp
theorem maskGate_bit (d : Nat) (g : Gate) (w : List Nat) (i : Nat) (hi : d.testBit i = true)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) (len : g.inputs.length ≤ 2) :
    (maskGate d w g).testBit i =
      g.op.eval (g.inputs.map fun j => (w.map (·.testBit i)).getD j false) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with op | op | op
  · rcases h : g.inputs with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩
    · simp [maskGate, op, h, GateOp.eval, hi]
    · simp [maskGate, op, h, GateOp.eval, readBits]
    · simp [maskGate, gateOut, op, h, GateOp.eval, Nat.testBit_and, hi, readBits]
    · simp [h] at len
  · rcases h : g.inputs with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩
    · simp [maskGate, op, h, GateOp.eval]
    · simp [maskGate, op, h, GateOp.eval, readBits]
    · simp [maskGate, gateOut, op, h, GateOp.eval, Nat.testBit_and, Nat.testBit_or, hi, readBits]
    · simp [h] at len
  · cases h : g.inputs with
    | nil => simp [maskGate, op, h, GateOp.eval, inverter, List.getD_eq_default, hi]
    | cons a rest => simp [maskGate, op, h, GateOp.eval, inverter, Nat.testBit_xor, Nat.testBit_and, hi, readBits]
theorem maskWires_bits (d : Nat) (gs : List Gate) (w : List Nat) (i : Nat) (hi : d.testBit i = true)
    (fan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    (maskWires d gs w).map (·.testBit i) = (⟨gs, 0⟩ : Circuit).wires (w.map (·.testBit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    have good := fan g List.mem_cons_self
    change (maskWires d gs (w ++ [maskGate d w g])).map (·.testBit i) =
      (⟨gs, 0⟩ : Circuit).wires _
    rw [ih _ (fun t ht => fan t (List.mem_cons_of_mem _ ht))]
    simp [maskGate_bit _ _ _ _ hi good.1 good.2]
end CircuitNormalization
namespace CircuitNormalization
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem circuit_run
    {C : Circuit} (fan : FanInTwo C)
    {d out k : Nat} {raw : List Nat} {sample : Fin k → List Bool}
    (domain : ∀ i, d.testBit i = true ↔ i < k)
    (rawValid : ∀ v ∈ raw, Valid d v)
    (rawBits : ∀ i, raw.map (·.testBit i.val) = sample i)
    (target : ∀ i, C.eval (sample i) = out.testBit i.val)
    (masked : Valid d out) (nontrivial : Nonconstant d out) :
    ∃ p S, p ≤ C.size ∧ (∀ x ∈ S, x ∈ raw) ∧ Run d out p S := by
  obtain ⟨bank, arrived, supplies⟩ := maskWires_process d raw C.gates GateHistory.raw (fun _ h => h)
  let root := (maskWires d C.gates raw).getD C.output 0
  have target_eq : root = out := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < k
    · have step := maskWires_bits d C.gates raw i ((domain i).mpr hi) fan
      have output := congrArg (fun ws : List Bool => ws.getD C.output false) step
      rw [rawBits ⟨i, hi⟩] at output
      have bits : ((maskWires d C.gates raw).map (·.testBit i)).getD C.output false = root.testBit i := by
        simp [root, readBits]
      rw [bits] at output
      exact output.trans (target ⟨i, hi⟩)
    · have off : d.testBit i = false := by
        cases e : d.testBit i
        · rfl
        · exact (hi ((domain i).mp e)).elim
      have root_masked : Valid d root := by
        by_cases rvalid : C.output < (maskWires d C.gates raw).length
        · apply arrived.valid rawValid
          apply supplies
          dsimp [root]
          rw [List.getD_eq_getElem _ _ rvalid]
          exact List.getElem_mem _
        · have zero : root = 0 := List.getD_eq_default _ _ (by omega)
          simp [Valid, zero]
      have both (a : Nat) (m : Valid d a) : a.testBit i = false := by
        have h := congrArg (fun a => a.testBit i) m
        simpa [Nat.testBit_and, off] using h.symm
      exact (both _ root_masked).trans (both _ masked).symm
  have root_member : root ∈ bank := by
    by_cases rvalid : C.output < (maskWires d C.gates raw).length
    · apply supplies
      dsimp [root]
      rw [List.getD_eq_getElem _ _ rvalid]
      exact List.getElem_mem _
    · have zero : root = 0 := List.getD_eq_default _ _ (by omega)
      exact (nontrivial.1 (target_eq.symm.trans zero)).elim
  have active : ∀ x ∈ ({out} : Finset Nat), x ∈ bank := by
    intro x hx
    rw [Finset.mem_singleton.mp hx, ← target_eq]
    exact root_member
  have nc : ∀ x ∈ ({out} : Finset Nat), Nonconstant d x := by
    intro x hx
    exact (Finset.mem_singleton.mp hx).symm ▸ nontrivial
  obtain ⟨p, S, cost, atRoot, run⟩ := arrived.reduce rawValid active nc Run.done
  exact ⟨p, S, by simpa [Circuit.size] using cost, atRoot, run⟩
end CircuitNormalization
namespace Petersen1887.LiveSensitivity
open CircuitNormalization
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def Sense (d out : Nat) (src : Finset Nat) (wire row : Nat) : Prop :=
  d.testBit row = true ∧ ∃ q, d.testBit q = true ∧ out.testBit row ≠ out.testBit q ∧
    ∀ t ∈ src, t ≠ wire → t.testBit row = t.testBit q
def Clash (d out : Nat) (src : Finset Nat) (i j : Nat) : Prop :=
  i ≠ j ∧ ∃ x y, Sense d out src i x ∧ Sense d out src j x ∧
    Sense d out src i y ∧ Sense d out src j y ∧
    (i.testBit x ≠ i.testBit y ∨ j.testBit x ≠ j.testBit y)
def Palette (rel : Nat → Nat → Prop) (src : Finset Nat) (k : Nat) : Prop :=
  ∃ c : Nat → Nat, (∀ t ∈ src, c t < k) ∧ ∀ i ∈ src, ∀ j ∈ src, rel i j → c i ≠ c j
private theorem addColor {R : Nat → Nat → Prop} (ir : ∀ i, ¬R i i)
    {S k} (h : Palette R S k) (a : Nat) : Palette R (insert a S) (k+1) := by
  obtain ⟨c,lt,diff⟩ := h
  refine ⟨fun i => if i = a then k else c i, ?_, ?_⟩
  · intro t ht
    by_cases e : t = a
    · simp [e]
    · have mem := (Finset.mem_insert.mp ht).resolve_left e
      simpa [e] using Nat.lt_succ_of_lt (lt t mem)
  · intro i hi j hj hrel
    by_cases x : i = a <;> by_cases y : j = a
    · subst i; subst j; exact (ir a hrel).elim
    · have mem := (Finset.mem_insert.mp hj).resolve_left y
      simpa [x,y] using Nat.ne_of_gt (lt j mem)
    · have mem := (Finset.mem_insert.mp hi).resolve_left x
      simpa [x,y] using Nat.ne_of_lt (lt i mem)
    · simpa [x,y] using diff i ((Finset.mem_insert.mp hi).resolve_left x)
        j ((Finset.mem_insert.mp hj).resolve_left y) hrel
private theorem pullPalette {R Q : Nat → Nat → Prop} {A B : Finset Nat} {k : Nat}
    (mu : Nat → Nat) (mapMem : ∀ i ∈ A, mu i ∈ B)
    (mapEdge : ∀ i ∈ A, ∀ j ∈ A, R i j → Q (mu i) (mu j))
    (h : Palette Q B k) : Palette R A k := by
  obtain ⟨c,lt,diff⟩ := h
  exact ⟨fun i => c (mu i), fun i hi => lt _ (mapMem i hi),
    fun i hi j hj edge => diff _ (mapMem i hi) _ (mapMem j hj) (mapEdge i hi j hj edge)⟩
private theorem vary {d out s S t r q} (run : Run d out s S)
    (dr : d.testBit r = true) (dq : d.testBit q = true) (sep : out.testBit r ≠ out.testBit q)
    (others : ∀ z ∈ S, z ≠ t → z.testBit r = z.testBit q) : t.testBit r ≠ t.testBit q := by
  intro equ
  apply sep
  apply run.agree r q (dr.trans dq.symm)
  intro z hz
  by_cases e : z = t
  · simpa [e] using equ
  · exact others z hz e
private def bop (c a b : Bool) := if c then a && b else a || b
private theorem binary_bit {d a b row} (c) (dr : d.testBit row = true) :
    (gateOut d c a b).testBit row = bop c (a.testBit row) (b.testBit row) := by
  cases c <;> simp [gateOut,bop,dr,Nat.testBit_and,Nat.testBit_or]
private theorem inverter_bit {d a row} (dr : d.testBit row = true) :
    (inverter d a).testBit row = !(a.testBit row) := by
  simp [inverter,dr,Nat.testBit_and,Nat.testBit_xor]
private theorem changeLeft (c x y b : Bool) (h : bop c x b ≠ bop c y b) :
    b = c ∧ bop c x b = x := by
  cases c <;> cases x <;> cases y <;> cases b <;> simp_all [bop]
private theorem changeRight (c a x y : Bool) (h : bop c a x ≠ bop c a y) :
    a = c ∧ bop c a x = x := by
  cases c <;> cases a <;> cases x <;> cases y <;> simp_all [bop]
private theorem opt_mem {tail : Finset Nat} {keep : Bool} {a z : Nat} :
    z ∈ optional tail keep a ↔ z ∈ tail ∨ (keep = true ∧ z = a) := by
  cases keep <;> simp [CircuitNormalization.optional, or_comm]
private def Uold (a : Nat) (tail : Finset Nat) := insert a tail
private def Ukid (d a : Nat) (keep : Bool) (tail : Finset Nat) :=
  insert (inverter d a) (optional tail keep a)
private def Bold (a b : Nat) (tail : Finset Nat) := insert a (insert b tail)
private def Bkid (d a b : Nat) (c ka kb : Bool) (tail : Finset Nat) :=
  insert (gateOut d c a b) (optional (optional tail kb b) ka a)
private theorem binary_members {d a b c ka kb tail v} :
    v ∈ Bkid d a b c ka kb tail ↔
    v = gateOut d c a b ∨ v ∈ tail ∨ (kb = true ∧ v = b) ∨ (ka = true ∧ v = a) := by
  simp only [Bkid,Finset.mem_insert,opt_mem,or_assoc]
private theorem unary_members {d a keep tail v} :
    v ∈ Ukid d a keep tail ↔ v = inverter d a ∨ v ∈ tail ∨ (keep = true ∧ v = a) := by
  simp only [Ukid,Finset.mem_insert,opt_mem]
private theorem mapClash {d out : Nat} {S T K : Finset Nat} (mu : Nat → Nat)
    (inj : ∀ i ∈ K, ∀ j ∈ K, Clash d out S i j → mu i ≠ mu j)
    (forward : ∀ i ∈ K, ∀ p, Sense d out S i p → Sense d out T (mu i) p)
    (bits : ∀ i ∈ K, ∀ p q, Sense d out S i p → Sense d out S i q →
      i.testBit p ≠ i.testBit q → (mu i).testBit p ≠ (mu i).testBit q)
    {i j} (hi : i ∈ K) (hj : j ∈ K) (edge : Clash d out S i j) :
    Clash d out T (mu i) (mu j) := by
  have ne := inj i hi j hj edge
  obtain ⟨_,p,q,ip,jp,iq,jq,diff⟩ := edge
  exact ⟨ne,p,q,forward i hi p ip,forward j hj p jp,forward i hi q iq,forward j hj q jq,
    diff.imp (bits i hi p q ip iq) (bits j hj p q jp jq)⟩
private def umap (d a i : Nat) := if i = a then inverter d a else i
private theorem unarySense {d out a row i tail keep} (an : a ∉ tail)
    (gone : i = a → keep = false) (h : Sense d out (Uold a tail) i row) :
    Sense d out (Ukid d a keep tail) (umap d a i) row := by
  obtain ⟨dr,q,dq,sep,same⟩ := h
  refine ⟨dr,q,dq,sep,?_⟩
  intro z hz ne
  rcases unary_members.mp hz with gz | tz | ⟨kept,az⟩
  · subst z
    by_cases hit : i = a
    · exact (ne (by simp [umap,hit])).elim
    · have base := same a (by simp [Uold]) (Ne.symm hit)
      simp [inverter_bit dr,inverter_bit dq,base]
  · apply same z (Finset.mem_insert_of_mem tz)
    intro e
    subst z
    by_cases hit : i = a
    · exact an (hit ▸ tz)
    · exact ne (by simp [umap,hit])
  · subst z
    apply same a (Finset.mem_insert_self _ _)
    intro h
    have v := gone h.symm
    simp [kept] at v
private theorem unaryCore {d out a tail keep k} (an : a ∉ tail)
    (fresh : inverter d a ∉ Uold a tail)
    (pal : Palette (Clash d out (Ukid d a keep tail)) (Ukid d a keep tail) k) :
    Palette (Clash d out (Uold a tail)) (optional tail (!keep) a) k := by
  let K := optional tail (!keep) a
  have gone (i : Nat) (hi : i ∈ K) : i = a → keep = false := by
    intro eq
    subst i
    rcases opt_mem.mp hi with inT | ⟨dropped,_⟩
    · exact (an inT).elim
    · simpa using dropped
  have old (i : Nat) (hi : i ∈ K) : i ∈ Uold a tail := by
    rcases opt_mem.mp hi with it | ⟨_,it⟩
    · exact Finset.mem_insert_of_mem it
    · exact Finset.mem_insert.mpr (Or.inl it)
  apply pullPalette (umap d a) _ _ pal
  · intro i hi
    by_cases hit : i = a
    · simp [umap,hit,Ukid]
    · have it : i ∈ tail := (opt_mem.mp hi).resolve_right (fun h => hit h.2)
      exact unary_members.mpr (by simp [umap,hit,it])
  · intro i hi j hj edge
    apply mapClash (K:=K) (umap d a) _ _ _ hi hj edge
    · intro u hu v hv ev
      have ne := ev.1
      by_cases ua : u = a <;> by_cases va : v = a
      · exact (ne (ua.trans va.symm)).elim
      · simp [umap,ua,va]
        exact fun eq => fresh (eq ▸ old v hv)
      · simp [umap,ua,va]
        exact fun eq => fresh (eq.symm ▸ old u hu)
      · simpa [umap,ua,va] using ne
    · intro u hu p sp
      exact unarySense an (gone u hu) sp
    · intro u _ p q sp sq diff
      by_cases hit : u = a
      · subst u
        simpa [umap,inverter_bit sp.1,inverter_bit sq.1] using diff
      · simpa [umap,hit] using diff
private def bmap (d a b : Nat) (c : Bool) (i : Nat) :=
  if i = a ∨ i = b then gateOut d c a b else i
private def core (a b : Nat) (ka kb : Bool) (tail : Finset Nat) :=
  optional (optional tail (!kb) b) (!ka) a
private theorem core_mem {a b ka kb tail i} :
    i ∈ core a b ka kb tail ↔ i ∈ tail ∨ (kb = false ∧ i = b) ∨ (ka = false ∧ i = a) := by
  cases ka <;> cases kb <;> simp [core,opt_mem,or_assoc]
private theorem binaryLift {d out a b row i tail c ka kb s} (ab : a ≠ b)
    (an : a ∉ tail) (bn : b ∉ tail) (goneA : i = a → ka = false) (goneB : i = b → kb = false)
    (child : Run d out s (Bkid d a b c ka kb tail)) (h : Sense d out (Bold a b tail) i row) :
    Sense d out (Bkid d a b c ka kb tail) (bmap d a b c i) row ∧
      (bmap d a b c i).testBit row = i.testBit row ∧
      (i = a → b.testBit row = c) ∧ (i = b → a.testBit row = c) := by
  obtain ⟨dr,q,dq,different,same⟩ := h
  have others : ∀ z ∈ Bkid d a b c ka kb tail, z ≠ bmap d a b c i →
      z.testBit row = z.testBit q := by
    intro z hz ne
    rcases binary_members.mp hz with gz | zt | ⟨keep,zb⟩ | ⟨keep,za⟩
    · subst z
      by_cases inside : i = a ∨ i = b
      · exact (ne (by simp [bmap,inside])).elim
      · have ai : a ≠ i := fun e => inside (Or.inl e.symm)
        have bi : b ≠ i := fun e => inside (Or.inr e.symm)
        have ea := same a (by simp [Bold]) ai
        have eb := same b (by simp [Bold]) bi
        simp [binary_bit c dr,binary_bit c dq,ea,eb]
    · apply same z (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem zt))
      intro eq
      subst z
      by_cases inside : i = a ∨ i = b
      · rcases inside with rfl | rfl
        · exact an zt
        · exact bn zt
      · exact ne (by simp [bmap,inside])
    · subst z
      apply same b (by simp [Bold])
      intro bi
      have drop := goneB bi.symm
      simp [keep] at drop
    · subst z
      apply same a (by simp [Bold])
      intro ai
      have drop := goneA ai.symm
      simp [keep] at drop
  refine ⟨⟨dr,q,dq,different,others⟩,?_⟩
  have change := vary child dr dq different others
  by_cases ia : i = a
  · subst i
    have eb := same b (by simp [Bold]) ab.symm
    have g : bop c (a.testBit row) (b.testBit row) ≠ bop c (a.testBit q) (b.testBit row) := by
      simpa [bmap,binary_bit c dr,binary_bit c dq,←eb] using change
    have fact := changeLeft c _ _ _ g
    exact ⟨by simpa [bmap,binary_bit c dr] using fact.2, fun _ => fact.1, fun h => (ab h).elim⟩
  · by_cases ib : i = b
    · subst i
      have ea := same a (by simp [Bold]) ab
      have g : bop c (a.testBit row) (b.testBit row) ≠ bop c (a.testBit row) (b.testBit q) := by
        simpa [bmap,binary_bit c dr,binary_bit c dq,←ea] using change
      have fact := changeRight c _ _ _ g
      exact ⟨by simpa [bmap,binary_bit c dr] using fact.2, fun h => (ia h).elim, fun _ => fact.1⟩
    · exact ⟨by simp [bmap,ia,ib], fun h => (ia h).elim, fun h => (ib h).elim⟩
private theorem binaryCore {d out a b c ka kb tail k s} (ab : a ≠ b)
    (an : a ∉ tail) (bn : b ∉ tail) (fresh : gateOut d c a b ∉ Bold a b tail)
    (child : Run d out s (Bkid d a b c ka kb tail))
    (pal : Palette (Clash d out (Bkid d a b c ka kb tail)) (Bkid d a b c ka kb tail) k) :
    Palette (Clash d out (Bold a b tail)) (core a b ka kb tail) k := by
  let K := core a b ka kb tail
  have before (i : Nat) (hi : i ∈ K) : i ∈ Bold a b tail := by
    rcases core_mem.mp hi with ti | ⟨_,eb⟩ | ⟨_,ea⟩
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ti)
    · simp [Bold,eb]
    · simp [Bold,ea]
  have dropA (i : Nat) (hi : i ∈ K) : i = a → ka = false := by
    rintro rfl
    rcases core_mem.mp hi with ti | ⟨_,eb⟩ | ⟨dropped,_⟩
    · exact (an ti).elim
    · exact (ab eb).elim
    · exact dropped
  have dropB (i : Nat) (hi : i ∈ K) : i = b → kb = false := by
    rintro rfl
    rcases core_mem.mp hi with ti | ⟨dropped,_⟩ | ⟨_,ea⟩
    · exact (bn ti).elim
    · exact dropped
    · exact (ab ea.symm).elim
  have other (v w : Nat) (hv : v ∈ K) (ne : v ≠ w) (vi : v = a ∨ v = b)
      (wi : w = a ∨ w = b) {r} (sv : Sense d out (Bold a b tail) v r) : w.testBit r = c := by
    have tr := binaryLift ab an bn (dropA v hv) (dropB v hv) child sv
    rcases vi with va | vb <;> rcases wi with wa | wb
    · exact (ne (va.trans wa.symm)).elim
    · exact wb ▸ tr.2.2.1 va
    · exact wa ▸ tr.2.2.2 vb
    · exact (ne (vb.trans wb.symm)).elim
  apply pullPalette (bmap d a b c) _ _ pal
  · intro i hi
    by_cases inside : i = a ∨ i = b
    · simp [bmap,inside,Bkid]
    · have ti : i ∈ tail := by
        rcases core_mem.mp hi with ti | ⟨_,eb⟩ | ⟨_,ea⟩
        · exact ti
        · exact (inside (Or.inr eb)).elim
        · exact (inside (Or.inl ea)).elim
      exact binary_members.mpr (by simp [bmap,inside,ti])
  · intro i hi j hj edge
    apply mapClash (K:=K) (bmap d a b c) _ _ _ hi hj edge
    · intro v hv w hw oldEdge
      by_cases vi : v = a ∨ v = b <;> by_cases wi : w = a ∨ w = b
      · obtain ⟨ne,p,q,vp,wp,vq,wq,contr⟩ := oldEdge
        have sv := (other w v hw ne.symm wi vi wp).trans (other w v hw ne.symm wi vi wq).symm
        have sw := (other v w hv ne vi wi vp).trans (other v w hv ne vi wi vq).symm
        exact (contr.elim (fun h => h sv) (fun h => h sw)).elim
      · simp [bmap,vi,wi]
        exact fun eq => fresh (eq ▸ before w hw)
      · simp [bmap,vi,wi]
        exact fun eq => fresh (eq.symm ▸ before v hv)
      · simpa [bmap,vi,wi] using oldEdge.1
    · intro v hv p sp
      exact (binaryLift ab an bn (dropA v hv) (dropB v hv) child sp).1
    · intro v hv p q sp sq neq
      have ep := (binaryLift ab an bn (dropA v hv) (dropB v hv) child sp).2.1
      have eq := (binaryLift ab an bn (dropA v hv) (dropB v hv) child sq).2.1
      simpa [ep,eq] using neq
inductive BinRun (d out : Nat) : Nat → Finset Nat → Prop
  | done : BinRun d out 0 {out}
  | unary {b tail} (a : Nat) (keep : Bool) (an : a ∉ tail)
      (fresh : inverter d a ∉ insert a tail) (useful : Nonconstant d (inverter d a))
      (child : BinRun d out b (insert (inverter d a) (optional tail keep a))) :
      BinRun d out b (insert a tail)
  | binary {n tail} (a b : Nat) (c ka kb : Bool) (ab : a ≠ b) (an : a ∉ tail) (bn : b ∉ tail)
      (fresh : gateOut d c a b ∉ insert a (insert b tail)) (useful : Nonconstant d (gateOut d c a b))
      (child : BinRun d out n (insert (gateOut d c a b) (optional (optional tail kb b) ka a))) :
      BinRun d out (n+1) (insert a (insert b tail))
theorem BinRun.oldRun {d out n S} (h : BinRun d out n S) : ∃ s, Run d out s S := by
  induction h with
  | done => exact ⟨0,.done⟩
  | unary a keep an fresh u _ ih =>
    obtain ⟨s,run⟩ := ih
    exact ⟨s+1,.unary a keep an fresh u run⟩
  | binary a b c ka kb ab an bn fresh u _ ih =>
    obtain ⟨s,run⟩ := ih
    exact ⟨s+1,.binary a b c ka kb ab an bn fresh u run⟩
theorem binRun_of_run {d out s S} (h : Run d out s S) : ∃ b ≤ s, BinRun d out b S := by
  induction h with
  | done => exact ⟨0,le_rfl,.done⟩
  | unary a keep an fresh u _ ih =>
    obtain ⟨b,le,run⟩ := ih
    exact ⟨b,by omega,.unary a keep an fresh u run⟩
  | binary a b c ka kb ab an bn fresh u _ ih =>
    obtain ⟨m,le,run⟩ := ih
    exact ⟨m+1,by omega,.binary a b c ka kb ab an bn fresh u run⟩
private theorem noLoop (d out : Nat) (S : Finset Nat) : ∀ i, ¬Clash d out S i i :=
  fun _ h => h.1 rfl
theorem BinRun.color {d out b S} (h : BinRun d out b S) :
    ∃ k, Palette (Clash d out S) S k ∧ k + S.card ≤ b + 2 := by
  induction h with
  | done =>
    refine ⟨1,⟨fun _ => 0,by simp,?_⟩,by simp⟩
    intro i hi j hj e
    have eq := (Finset.mem_singleton.mp hi).trans (Finset.mem_singleton.mp hj).symm
    exact (e.1 eq).elim
  | @unary b tail a keep an fresh _ _ ih =>
    obtain ⟨k,pal,lb⟩ := ih
    have hcore := unaryCore (d:=d) (a:=a) (keep:=keep) an fresh pal
    have nt : inverter d a ∉ tail := fun hi => fresh (Finset.mem_insert_of_mem hi)
    have na : inverter d a ≠ a := fun e => fresh (by rw [e]; exact Finset.mem_insert_self _ _)
    cases keep
    · refine ⟨k,?_,?_⟩
      · simpa [Uold,CircuitNormalization.optional] using hcore
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,nt] at lb ⊢
        omega
    · refine ⟨k+1,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) hcore a
        simpa [Uold,CircuitNormalization.optional] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,nt,na] at lb ⊢
        omega
  | @binary n tail a b c ka kb ab an bn fresh _ child ih =>
    obtain ⟨k,pal,lb⟩ := ih
    obtain ⟨s,run⟩ := child.oldRun
    have hcore := binaryCore (d:=d) (a:=a) (b:=b) (ka:=ka) (kb:=kb) ab an bn fresh run pal
    have nt : gateOut d c a b ∉ tail := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have ha : gateOut d c a b ≠ a := fun e => fresh (by rw [e]; exact Finset.mem_insert_self _ _)
    have hb : gateOut d c a b ≠ b := fun e => fresh (by rw [e]; simp)
    cases ka <;> cases kb
    · refine ⟨k,?_,?_⟩
      · simpa [Bold,core,CircuitNormalization.optional] using hcore
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt] at lb ⊢
        omega
    · refine ⟨k+1,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) hcore b
        simpa [Bold,core,CircuitNormalization.optional,Finset.insert_comm] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt,hb] at lb ⊢
        omega
    · refine ⟨k+1,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) hcore a
        simpa [Bold,core,CircuitNormalization.optional] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt,ha] at lb ⊢
        omega
    · refine ⟨k+2,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) (addColor (noLoop _ _ _) hcore b) a
        simpa [Bold,core,CircuitNormalization.optional] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt,ha,hb] at lb ⊢
        omega
theorem circuit_palette {C : Circuit} (fan : FanInTwo C)
    {d out k : Nat} {raw : List Nat} {sample : Fin k → List Bool}
    (domain : ∀ i, d.testBit i = true ↔ i < k) (rawValid : ∀ v ∈ raw, Valid d v)
    (rawBits : ∀ i, raw.map (·.testBit i.val) = sample i)
    (target : ∀ i, C.eval (sample i) = out.testBit i.val)
    (masked : Valid d out) (nontrivial : Nonconstant d out) :
    ∃ S : Finset Nat, (∀ x ∈ S, x ∈ raw) ∧ ∃ m,
      Palette (Clash d out S) S m ∧ m + S.card ≤ C.size + 2 := by
  obtain ⟨s,S,sc,sub,run⟩ := circuit_run fan domain rawValid rawBits target masked nontrivial
  obtain ⟨b,bs,count⟩ := binRun_of_run run
  obtain ⟨m,pal,le⟩ := count.color
  exact ⟨S,sub,m,pal,by omega⟩
end Petersen1887.LiveSensitivity
namespace SixInputPrefix
open CircuitNormalization
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open Petersen1887.LiveSensitivity
inductive TwoRun (d out : Nat) : Nat → Nat → Finset Nat → Prop
  | done : TwoRun d out 0 0 {out}
  | unary {s u : Nat} {tail : Finset Nat} (a : Nat) (keep : Bool)
      (notTail : a ∉ tail) (fresh : inverter d a ∉ insert a tail)
      (useful : Nonconstant d (inverter d a))
      (child : TwoRun d out s u (insert (inverter d a) (optional tail keep a))) :
      TwoRun d out s (u+1) (insert a tail)
  | binary {s u : Nat} {tail : Finset Nat} (a b : Nat) (conj ka kb : Bool)
      (distinct : a ≠ b) (aNew : a ∉ tail) (bNew : b ∉ tail)
      (fresh : gateOut d conj a b ∉ insert a (insert b tail))
      (useful : Nonconstant d (gateOut d conj a b))
      (child : TwoRun d out s u (insert (gateOut d conj a b) (optional (optional tail kb b) ka a))) :
      TwoRun d out (s+1) u (insert a (insert b tail))
theorem TwoRun.binRun {d out b u : Nat} {S : Finset Nat} (r : TwoRun d out b u S) :
    BinRun d out b S := by
  induction r with
  | done => exact .done
  | unary a k na fresh useful _ ih => exact .unary a k na fresh useful ih
  | binary a b op ka kb ne na nb fresh useful _ ih =>
    exact .binary a b op ka kb ne na nb fresh useful ih
theorem countRun {d out s : Nat} {S : Finset Nat} (r : Run d out s S) :
    ∃ b u, b + u = s ∧ TwoRun d out b u S := by
  induction r with
  | done => exact ⟨0,0,rfl,.done⟩
  | unary a k na fresh useful _ ih =>
    obtain ⟨b,u,count,run⟩ := ih
    exact ⟨b,u+1,by omega,.unary a k na fresh useful run⟩
  | binary a b op ka kb ne na nb fresh useful _ ih =>
    obtain ⟨bb,u,count,run⟩ := ih
    exact ⟨bb+1,u,by omega,.binary a b op ka kb ne na nb fresh useful run⟩
theorem root_live {d out s : Nat} {raw : List Nat} {S : Finset Nat}
    (r : Run d out s S) (sub : ∀ w ∈ S, w ∈ raw)
    (essential : ∀ x ∈ raw, ∃ i j, d.testBit i = d.testBit j ∧ out.testBit i ≠ out.testBit j ∧
      ∀ w ∈ raw, w ≠ x → w.testBit i = w.testBit j) : S = raw.toFinset := by
  ext x
  simp only [List.mem_toFinset]
  refine ⟨sub x, fun xraw => ?_⟩
  by_contra missing
  obtain ⟨i,j,dom,diff,other⟩ := essential x xraw
  exact diff (r.agree i j dom (fun w hw => other w (sub w hw) (fun eq => missing (eq ▸ hw))))
def full : Nat := 18446744073709551615
def target : Nat := 17359687716890620466
def roots : List Nat := [12297829382473034410,14757395258967641292,17361641481138401520,
  18374966859414961920,18446462603027742720,18446744069414584320]
def sample (r : Fin 64) : List Bool := List.ofFn (fun i : Fin 6 => r.val.testBit i.val)
private theorem dom : ∀ i, full.testBit i = true ↔ i < 64 := by
  intro i
  have mask : full = 2^64 - 1 := by decide
  rw [mask,Nat.testBit_two_pow_sub_one]
  simp
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem initial {C : Circuit} (fan : FanInTwo C)
    (rep : ∀ i : Fin 64, C.eval (sample i) = target.testBit i.val) :
    ∃ b u, b+u ≤ C.size ∧ TwoRun full target b u roots.toFinset := by
  have rawValid : ∀ x ∈ roots, Valid full x := by unfold Valid; decide
  have rawBits : ∀ i : Fin 64, roots.map (·.testBit i.val) = sample i := by decide
  obtain ⟨p,S,le,sub,run⟩ := circuit_run fan dom rawValid rawBits rep (by unfold Valid; decide) (by unfold Nonconstant; decide)
  have ess : ∀ x ∈ roots, ∃ i j : Fin 64, target.testBit i.val ≠ target.testBit j.val ∧
      ∀ w ∈ roots, w ≠ x → w.testBit i.val = w.testBit j.val := by decide
  have equal : S = roots.toFinset := root_live run sub (fun x hx => by
    obtain ⟨i,j,ne,other⟩ := ess x hx
    exact ⟨i.val,j.val,((dom i.val).2 i.isLt).trans ((dom j.val).2 j.isLt).symm,ne,other⟩)
  obtain ⟨b,u,c,r⟩ := countRun run
  exact ⟨b,u,by omega,equal ▸ r⟩
end SixInputPrefix
namespace SixInputPrefix
open CircuitNormalization
def insertWord (w : Nat) : List Nat → List Nat
  | [] => [w]
  | h :: t => if w ≤ h then w :: h :: t else h :: insertWord w t
private theorem memInsertWord {w x : Nat} (l : List Nat) :
    x ∈ insertWord w l ↔ x = w ∨ x ∈ l := by
  induction l with
  | nil => simp [insertWord]
  | cons h t ih =>
    by_cases le : w ≤ h
    · simp [insertWord, le]
    · simp [insertWord, le, ih, or_comm, or_left_comm]
def child (l : List Nat) (w a b : Nat) (ka kb : Bool) : List Nat :=
  insertWord w (l.filter (fun v => ((v != a) || ka) && ((v != b) || kb)))
theorem memChild {l w a b ka kb x} :
    x ∈ child l w a b ka kb ↔
      x = w ∨ (x ∈ l ∧ (x ≠ a ∨ ka = true) ∧ (x ≠ b ∨ kb = true)) := by
  simp [child,memInsertWord,Bool.and_eq_true, Bool.or_eq_true,and_assoc]
private theorem unarySet {S : Finset Nat} {l : List Nat} {a w : Nat} {keep : Bool}
    (eq : l.toFinset = insert a S) (missing : a ∉ S) :
    (child l w a a keep keep).toFinset = insert w (CircuitNormalization.optional S keep a) := by
  ext x
  rw [List.mem_toFinset, memChild, ← List.mem_toFinset, eq]
  cases keep <;> by_cases same : x=a <;> simp_all [CircuitNormalization.optional]
private theorem binarySet {S : Finset Nat} {l : List Nat} {a b w : Nat} {ka kb : Bool}
    (eq : l.toFinset = insert a (insert b S)) (ne : a ≠ b) (na : a ∉ S) (nb : b ∉ S) :
    (child l w a b ka kb).toFinset =
      insert w (CircuitNormalization.optional
        (CircuitNormalization.optional S kb b) ka a) := by
  ext x
  rw [List.mem_toFinset, memChild, ← List.mem_toFinset, eq]
  cases ka <;> cases kb <;> by_cases sa : x=a <;> by_cases sb : x=b <;>
    simp_all [CircuitNormalization.optional,or_comm,or_left_comm]
private theorem childSwap (l : List Nat) (w a b : Nat) (ka kb : Bool) :
    child l w b a kb ka = child l w a b ka kb := by
  simp only [child,Bool.and_comm]
private theorem gateSwap (d a b : Nat) (op : Bool) : gateOut d op b a = gateOut d op a b := by
  cases op <;> simp [gateOut, Nat.and_comm, Nat.or_comm]
def allowed (d : Nat) (l : List Nat) (z : Nat) := z != 0 && z != d && !l.contains z
private theorem accepted {d z} {l : List Nat} (nc : Nonconstant d z) (new : z ∉ l.toFinset) :
    allowed d l z = true := by
  have h : z ∉ l := by simpa using new
  simp [allowed,h,nc.1,nc.2]
def keepFlags := [false,true]
private theorem keepMem (b : Bool) : b ∈ keepFlags := by cases b <;> decide
def unaryChildren (d : Nat) (l : List Nat) : List (List Nat) :=
  l.flatMap fun a =>
    let z := inverter d a
    if allowed d l z then keepFlags.map (fun k => child l z a a k k) else []
def binaryChildren (d : Nat) (l : List Nat) : List (List Nat) :=
  l.flatMap fun a => l.flatMap fun b =>
    if b < a then keepFlags.flatMap (fun op =>
      let z := gateOut d op a b
      if allowed d l z then keepFlags.flatMap (fun ka => keepFlags.map (fun kb => child l z a b ka kb))
      else []) else []
private theorem uChild {d l a} (ha : a ∈ l) (k : Bool) (pass : allowed d l (inverter d a) = true) :
    child l (inverter d a) a a k k ∈ unaryChildren d l := by
  apply List.mem_flatMap.mpr
  refine ⟨a,ha,?_⟩
  simp only [pass,if_true]
  exact List.mem_map.mpr ⟨k,keepMem k,rfl⟩
private theorem bChildLt {d l a b} (ha : a ∈ l) (hb : b ∈ l) (lt : b<a) (op ka kb : Bool)
    (pass : allowed d l (gateOut d op a b) = true) :
    child l (gateOut d op a b) a b ka kb ∈ binaryChildren d l := by
  apply List.mem_flatMap.mpr
  refine ⟨a,ha,List.mem_flatMap.mpr ⟨b,hb,?_⟩⟩
  simp only [lt,if_true]
  apply List.mem_flatMap.mpr
  refine ⟨op,keepMem op,?_⟩
  simp only [pass,if_true]
  exact List.mem_flatMap.mpr ⟨ka,keepMem ka,List.mem_map.mpr ⟨kb,keepMem kb,rfl⟩⟩
private theorem bChild {d l a b} (ha : a ∈ l) (hb : b ∈ l) (ne : a ≠ b) (op ka kb : Bool)
    (pass : allowed d l (gateOut d op a b) = true) :
    child l (gateOut d op a b) a b ka kb ∈ binaryChildren d l := by
  rcases Nat.lt_or_gt_of_ne ne with lt|lt
  · have h := bChildLt (d := d) hb ha lt op kb ka (by simpa only [gateSwap d a b] using pass)
    rwa [gateSwap d a b, childSwap] at h
  · exact bChildLt ha hb lt op ka kb pass
theorem nextCase {d out b u : Nat} {S : Finset Nat} {l : List Nat}
    (r : TwoRun d out b u S) (repr : l.toFinset = S) :
    (b=0 ∧ u=0 ∧ l.toFinset={out}) ∨
    (∃ u', u=u'+1 ∧ ∃ t ∈ unaryChildren d l, TwoRun d out b u' t.toFinset) ∨
    (∃ b', b=b'+1 ∧ ∃ t ∈ binaryChildren d l, TwoRun d out b' u t.toFinset) := by
  cases r with
  | done => exact Or.inl ⟨rfl,rfl,repr⟩
  | unary a k na fresh nc run =>
    have ha : a ∈ l := by rw [←List.mem_toFinset,repr]; simp
    have pass := accepted nc (repr ▸ fresh)
    exact Or.inr (Or.inl ⟨_,rfl,_,uChild ha k pass,(unarySet repr na).symm ▸ run⟩)
  | binary a b op ka kb ne na nb fresh nc run =>
    have ha : a ∈ l := by rw [←List.mem_toFinset,repr]; simp
    have hb : b ∈ l := by rw [←List.mem_toFinset,repr]; simp
    have pass := accepted nc (repr ▸ fresh)
    exact Or.inr (Or.inr ⟨_,rfl,_,bChild ha hb ne op ka kb pass,(binarySet repr ne na nb).symm ▸ run⟩)
end SixInputPrefix
namespace SixInputPrefix
structure State where
  words : List Nat
  bin : Nat
  inv : Nat
deriving BEq, DecidableEq
def Possible (d out : Nat) (s : State) : Prop :=
  ∃ b u, b ≤ s.bin ∧ u ≤ s.inv ∧ TwoRun d out b u s.words.toFinset
def doneAt (out : Nat) (s : State) : Bool :=
  s.words.contains out && s.words.all (· == out)
def children (d : Nat) (s : State) : List State :=
  (if s.inv = 0 then [] else (unaryChildren d s.words).map fun t => ⟨t,s.bin,s.inv-1⟩) ++
  (if s.bin = 0 then [] else (binaryChildren d s.words).map fun t => ⟨t,s.bin-1,s.inv⟩)
theorem completeStep {d out : Nat} {s : State} (fits : Possible d out s) :
    doneAt out s = true ∨ ∃ t ∈ children d s, Possible d out t := by
  obtain ⟨b,u,bfit,ufit,run⟩ := fits
  rcases nextCase run rfl with term|⟨u',eq,t,mem,kid⟩|⟨b',eq,t,mem,kid⟩
  · left
    have has : out ∈ s.words := by rw [← List.mem_toFinset,term.2.2]; simp
    have all (x : Nat) (hx : x ∈ s.words) : (x == out) = true := by
      rw [← List.mem_toFinset,term.2.2] at hx
      exact beq_iff_eq.mpr (Finset.mem_singleton.mp hx)
    exact Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr has,List.all_eq_true.mpr all⟩
  · right
    have nz : s.inv ≠ 0 := by omega
    let z : State := ⟨t,s.bin,s.inv-1⟩
    refine ⟨z,List.mem_append_left _ ?_,b,u',bfit,?_,kid⟩
    · simp only [nz,ite_false]
      exact List.mem_map.mpr ⟨t,mem,rfl⟩
    · change u' ≤ s.inv-1
      omega
  · right
    have nz : s.bin ≠ 0 := by omega
    let z : State := ⟨t,s.bin-1,s.inv⟩
    refine ⟨z,List.mem_append_right _ ?_,b',u,?_,ufit,kid⟩
    · simp only [nz,ite_false]
      exact List.mem_map.mpr ⟨t,mem,rfl⟩
    · change b' ≤ s.bin-1
      omega
def covered (d out : Nat) (prune next : State → Bool) (s : State) : Bool :=
  prune s || (!doneAt out s && (children d s).all (fun t => prune t || next t))
theorem coveredSound {d out : Nat} {prune next : State → Bool}
    (cut : ∀ s, prune s = true → ¬ Possible d out s)
    (after : ∀ s, next s = true → ¬ Possible d out s)
    {s : State} (gate : covered d out prune next s = true) : ¬ Possible d out s := by
  rcases Bool.or_eq_true_iff.mp gate with first|rest
  · exact cut _ first
  obtain ⟨notDone,all⟩ := Bool.and_eq_true_iff.mp rest
  intro yes
  rcases completeStep yes with terminal|⟨t,mem,poss⟩
  · simp [terminal] at notDone
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp all t mem) with failed|listed
  · exact cut t failed poss
  · exact after t listed poss
theorem layerSound {d out : Nat} {prune next : State → Bool}
    (cut : ∀ s, prune s = true → ¬ Possible d out s)
    (after : ∀ s, next s = true → ¬ Possible d out s)
    {bank : List State} (checks : bank.all (covered d out prune next) = true) :
    ∀ s ∈ bank, ¬ Possible d out s := by
  intro s hs
  exact coveredSound cut after (List.all_eq_true.mp checks s hs)
end SixInputPrefix
namespace MorningSuffix
open CircuitNormalization
def RowLe (s : Finset Nat) (r q : Nat) : Prop :=
  ∀ w ∈ s, w.testBit r = true → w.testBit q = true
def Ranked (d out : Nat) (s : Finset Nat) (nots : Nat) : Prop :=
  ∃ h : Nat → Nat, (∀ r, h r < 2 ^ nots) ∧
    ∀ r q, d.testBit r = true → d.testBit q = true → RowLe s r q →
      h r ≤ h q ∧ (h r = h q → out.testBit r = true → out.testBit q = true)
theorem rank_done (d out : Nat) : Ranked d out {out} 0 := by
  refine ⟨fun _ => 0, by simp, ?_⟩
  intro r q dr dq sub
  exact ⟨le_rfl,fun _ => sub out (Finset.mem_singleton_self _)⟩
private theorem memOpt {s : Finset Nat} {b : Bool} {a w : Nat} :
    w ∈ optional s b a ↔ w ∈ s ∨ (b = true ∧ w = a) := by
  cases b <;> simp [CircuitNormalization.optional,or_comm]
theorem rank_binary {d out a b k : Nat} {ss : Finset Nat} {op ka kb : Bool}
    (prev : Ranked d out (insert (gateOut d op a b) (optional (optional ss kb b) ka a)) k) :
    Ranked d out (insert a (insert b ss)) k := by
  obtain ⟨h,rng,prior⟩ := prev
  refine ⟨h,rng,?_⟩
  intro r q dr dq sub
  apply prior r q dr dq
  intro w hw
  rcases Finset.mem_insert.mp hw with rfl | mem
  · have A := sub a (Finset.mem_insert_self _ _)
    have B := sub b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    cases op <;> simp [gateOut,Nat.testBit_and,Nat.testBit_or,dr,dq] <;> tauto
  · rcases memOpt.mp mem with mem | ⟨_,rfl⟩
    · rcases memOpt.mp mem with base | ⟨_,rfl⟩
      · exact sub w (by simp [base])
      · exact sub _ (by simp)
    · exact sub _ (by simp)
theorem rank_unary {d out a k : Nat} {ss : Finset Nat} {keep : Bool}
    (prev : Ranked d out (insert (inverter d a) (optional ss keep a)) k) :
    Ranked d out (insert a ss) (k+1) := by
  obtain ⟨h,rng,prior⟩ := prev
  let f (r : Nat) := (if a.testBit r then 2^k else 0) + h r
  refine ⟨f,?_,?_⟩
  · intro r
    have hr := rng r
    simp only [f,pow_succ]; split <;> omega
  · intro r q dr dq sub
    have mono := sub a (Finset.mem_insert_self _ _)
    by_cases same : a.testBit r = a.testBit q
    · have child : RowLe (insert (inverter d a) (optional ss keep a)) r q := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | mem
        · simp [inverter,Nat.testBit_xor,Nat.testBit_and,dr,dq,same]
        · rcases memOpt.mp mem with h | ⟨_,rfl⟩
          · exact sub w (by simp [h])
          · exact mono
      obtain ⟨le,stable⟩ := prior r q dr dq child
      simp only [f,same]
      exact ⟨by omega,fun eq => stable (by omega)⟩
    · have ar : a.testBit r = false := by cases e : a.testBit r <;> simp_all
      have aq : a.testBit q = true := by cases e : a.testBit q <;> simp_all
      have hr := rng r
      simp only [f,ar,aq,Bool.false_eq_true,if_false,if_true,zero_add]
      exact ⟨by omega,fun eq => False.elim (by omega)⟩
def successiveDrops (out r : Nat) : List Nat → Nat
  | [] => 0
  | q :: rest => (if out.testBit r && !out.testBit q then 1 else 0) + successiveDrops out q rest
def orderedChain (d : Nat) (s : Finset Nat) (r : Nat) : List Nat → Prop
  | [] => d.testBit r = true
  | q :: rest => d.testBit r = true ∧ RowLe s r q ∧ orderedChain d s q rest
theorem orderedChain_head {d r : Nat} {s : Finset Nat} {xs : List Nat} (hc : orderedChain d s r xs) :
    d.testBit r = true := by cases xs <;> simp_all [orderedChain]
theorem inversion_bound {d out k r : Nat} {s : Finset Nat} {xs : List Nat} (rank : Ranked d out s k)
    (chain : orderedChain d s r xs) : successiveDrops out r xs < 2^k := by
  obtain ⟨h,rng,stable⟩ := rank
  suffices h r + successiveDrops out r xs < 2^k by omega
  induction xs generalizing r with
  | nil => simpa [successiveDrops] using rng r
  | cons q rest ih =>
    obtain ⟨dr,sub,tail⟩ := chain
    have sum := ih tail
    obtain ⟨le,eq⟩ := stable r q dr (orderedChain_head tail) sub
    by_cases drop : out.testBit r = true ∧ out.testBit q = false
    · have ne : h r ≠ h q := by intro e; have := eq e drop.1; simp_all
      simp only [successiveDrops,drop.1,drop.2,Bool.not_false,Bool.and_self,if_true]
      omega
    · have zero : (out.testBit r && !out.testBit q) = false := by cases a : out.testBit r <;> cases b : out.testBit q <;> simp_all
      simp only [successiveDrops,zero,Bool.false_eq_true,if_false,zero_add]
      omega
end MorningSuffix
namespace MorningSuffix
def rowLeB (ws : List Nat) (r q : Nat) : Bool :=
  ws.all (fun w => !w.testBit r || w.testBit q)
def chainB (d : Nat) (ws : List Nat) (r : Nat) : List Nat → Bool
  | [] => d.testBit r
  | q :: xs => d.testBit r && rowLeB ws r q && chainB d ws q xs
theorem rowLeB_sound {ws : List Nat} {r q : Nat} (ok : rowLeB ws r q = true) :
    RowLe ws.toFinset r q := by
  intro w hw hr
  have val := List.all_eq_true.mp ok w (List.mem_toFinset.mp hw)
  simpa [hr] using val
theorem chainB_sound {d : Nat} {ws : List Nat} {r : Nat} {xs : List Nat} (ok : chainB d ws r xs = true) :
    orderedChain d ws.toFinset r xs := by
  induction xs generalizing r with
  | nil => exact ok
  | cons q xs ih =>
    simp only [chainB,Bool.and_eq_true_iff] at ok
    exact ⟨ok.1.1,rowLeB_sound ok.1.2,ih ok.2⟩
end MorningSuffix
namespace MorningSuffix
open SixInputPrefix
theorem ranked_of_run {d out b u : Nat} {s : Finset Nat} (run : TwoRun d out b u s) :
    Ranked d out s u := by
  induction run with
  | done => exact rank_done _ _
  | unary _ _ _ _ _ _ ih => exact rank_unary ih
  | binary _ _ _ _ _ _ _ _ _ _ _ ih => exact rank_binary ih
theorem checked_chain_bound {d out b u r : Nat} {ws xs : List Nat}
    (run : TwoRun d out b u ws.toFinset) (h : chainB d ws r xs = true) :
    successiveDrops out r xs < 2^u :=
  inversion_bound (ranked_of_run run) (chainB_sound h)
end MorningSuffix
namespace MorningSuffix
def varies (scope w : Nat) : Bool :=
  let yes := scope &&& w
  yes != 0 && yes != scope
private theorem bit_if_ne_zero {w : Nat} (nz : w ≠ 0) : ∃ r, w.testBit r = true := by
  by_contra! no
  apply nz
  exact Nat.eq_of_testBit_eq (fun i => by simpa using no i)
theorem varies_pair {scope w : Nat} (ok : varies scope w = true) :
    ∃ r q, scope.testBit r = true ∧ scope.testBit q = true ∧ w.testBit r ≠ w.testBit q := by
  obtain ⟨yes,ne⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨r,hr⟩ := bit_if_ne_zero (bne_iff_ne.mp yes)
  rw [Nat.testBit_and,Bool.and_eq_true_iff] at hr
  have neg : ∃ q, scope.testBit q = true ∧ w.testBit q = false := by
    by_contra! no
    apply (bne_iff_ne.mp ne)
    apply Nat.eq_of_testBit_eq
    intro i
    cases e : scope.testBit i <;> simp_all [Nat.testBit_and]
  obtain ⟨q,hq,hv⟩ := neg
  exact ⟨r,q,hr.1,hq,by simp [hr.2,hv]⟩
def sensorEdge (a b : Nat × Nat) : Bool :=
  let shared := a.2 &&& b.2
  varies shared a.1 || varies shared b.1
end MorningSuffix
namespace MorningSuffix
def failureMask (mono : Bool) (pos neg : Nat) := if mono then pos ^^^ (pos &&& neg) else pos ^^^ neg
end MorningSuffix
namespace MorningSuffix.Matrix
open SixInputPrefix
def tile (s : Nat) (f : Nat→Nat) : Nat→Nat
  | 0 => 0
  | n+1 => 2^s * tile s (fun x => f (x+1)) n + f 0
theorem tileBit (s : Nat) (f : Nat→Nat) (bounded : ∀ k, f k < 2^s) (n a p : Nat) (hp : p<s) :
    (tile s f n).testBit (s*a+p) = (decide (a<n) && (f a).testBit p) := by
  induction n generalizing f a with
  | zero => simp [tile]
  | succ n ih =>
    rw [tile,Nat.testBit_two_pow_mul_add _ (bounded 0)]
    cases a with
    | zero => simp [hp]
    | succ a =>
      have eq : s*(a+1)+p = s+(s*a+p) := by simp [Nat.mul_add,Nat.add_comm,Nat.add_left_comm]
      have ge : ¬ s+(s*a+p)<s := by omega
      simp only [eq,ge,ite_false,Nat.add_sub_cancel_left]
      simpa using ih (fun x=>f (x+1)) (fun k=>bounded _) a
theorem tileMul (s : Nat) (f : Nat→Nat) (n w : Nat) :
    tile s f n * w = tile s (fun x => f x * w) n := by
  induction n generalizing f with
  | zero => simp [tile]
  | succ n ih =>
    simp only [tile,Nat.add_mul,Nat.mul_assoc]
    rw [ih]
def grid (s : Nat) := tile s (fun _ => 1) 64
def clip (w : Nat) := w &&& full
def rows (w : Nat) := grid 128 * clip w
def diagonal (w : Nat) := (grid 127 * clip w) &&& grid 128
def cols (w : Nat) := diagonal w * full
private theorem clipBound (w : Nat) : clip w < 2^64 := Nat.and_lt_two_pow w (by decide)
private theorem clipBit (w r : Nat) (hr : r<64) : (clip w).testBit r = w.testBit r := by
  have f : full.testBit r = true := by rw [show full=2^64-1 by decide,Nat.testBit_two_pow_sub_one];simp [hr]
  simp [clip,Nat.testBit_and,f]
theorem diagonal_eq (w : Nat) : diagonal w = tile 128 (fun q=> if (clip w).testBit q then 1 else 0) 64 := by
  apply Nat.eq_of_testBit_eq
  intro j
  let q:=j/128
  let p:=j % 128
  have hp : p<128 := Nat.mod_lt _ (by decide)
  have pos : 128*q+p=j := by dsimp [q,p];omega
  simp only [diagonal,grid,tileMul,Nat.one_mul,Nat.testBit_and]
  rw [←pos,tileBit 128 (fun _=>1) (by intro; decide) 64 q p hp,
    tileBit 128 (fun t => if (clip w).testBit t then 1 else 0) (by intro t;split <;> decide) 64 q p hp]
  by_cases hq : q<64
  · by_cases z : p=0
    · rw [z]
      have align : 128*q+0 = 127*q+q := by omega
      rw [align,tileBit 127 (fun _=>clip w) (by intro; exact lt_trans (clipBound w) (by decide)) 64 q q (by omega)]
      cases h : (clip w).testBit q <;> simp [hq,h]
    · have one : (1 : Nat).testBit p = false := Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega))
      cases h : (clip w).testBit q <;> simp [hq,h,one]
  · simp [hq]
theorem rows_eq (w : Nat) : rows w = tile 128 (fun _=>clip w) 64 := by simp [rows,grid,tileMul]
theorem cols_eq (w : Nat) : cols w = tile 128 (fun q=> if (clip w).testBit q then full else 0) 64 := by
  rw [cols,diagonal_eq,tileMul]
  congr 1
  funext q
  split <;> simp
end MorningSuffix.Matrix
namespace MorningSuffix.Matrix
open SixInputPrefix
def sparseTarget := rows target &&& cols (full ^^^ target)
def bad (mono : Bool) : List Nat → Nat
  | [] => 0
  | w::ws => failureMask mono (rows w) (cols w) ||| bad mono ws
def cuts (mono : Bool) (ws : List Nat) : Bool := (sparseTarget &&& bad mono ws) != sparseTarget
private theorem rbit (w q p : Nat) (hq : q<64) (hp : p<128) :
    (rows w).testBit (128*q+p) = (clip w).testBit p := by
  rw [rows_eq,tileBit 128 (fun _=>clip w) (by intro;exact lt_trans (clipBound _) (by decide)) 64 q p hp]
  simp [hq]
private theorem cbit (w q p : Nat) (hq : q<64) (hp : p<64) :
    (cols w).testBit (128*q+p) = w.testBit q := by
  rw [cols_eq,tileBit 128 (fun t=>if (clip w).testBit t then full else 0) (by intro;split <;> decide) 64 q p (by omega),clipBit _ _ hq]
  have f : full.testBit p = true := by rw [show full=2^64-1 by decide,Nat.testBit_two_pow_sub_one];simp [hp]
  cases h : w.testBit q <;> simp [hq,h,f]
theorem witness {mono : Bool} {ws : List Nat} (ok : cuts mono ws = true) :
    ∃ p q, full.testBit p = true ∧ full.testBit q = true ∧ target.testBit p = true ∧ target.testBit q = false ∧
      ∀ w∈ws, (if mono then w.testBit p && !(w.testBit q) else xor (w.testBit p) (w.testBit q)) = false := by
  have ne := bne_iff_ne.mp ok
  obtain ⟨j,hj⟩ : ∃ j, (sparseTarget &&& bad mono ws).testBit j ≠ sparseTarget.testBit j := by
    by_contra! no
    exact ne (Nat.eq_of_testBit_eq no)
  rw [Nat.testBit_and] at hj
  have h : sparseTarget.testBit j=true ∧ (bad mono ws).testBit j=false := by
    cases h1 : sparseTarget.testBit j <;> cases h2 : (bad mono ws).testBit j <;> simp_all
  let q:=j/128
  let p:=j % 128
  have hp0 : p<128 := Nat.mod_lt _ (by decide)
  have eq : 128*q+p=j := by dsimp [q,p];omega
  have hit := h.1
  rw [←eq,sparseTarget,Nat.testBit_and,Bool.and_eq_true_iff] at hit
  have raw := hit.1
  rw [rows_eq,tileBit 128 _ (by intro; exact lt_trans (clipBound _) (by decide)) 64 q p hp0,Bool.and_eq_true_iff,decide_eq_true_eq] at raw
  have hq := raw.1
  have hp : p<64 := by
    by_contra! ge
    have no := Nat.testBit_lt_two_pow (x:=clip target) (i:=p) (lt_of_lt_of_le (clipBound target) (Nat.pow_le_pow_right (by decide) ge))
    exact Bool.noConfusion (no.symm.trans raw.2)
  have dom (r : Nat) (hr : r<64) : full.testBit r=true := by
    rw [show full=2^64-1 by decide,Nat.testBit_two_pow_sub_one];simp [hr]
  have neg := hit.2
  rw [cbit _ _ _ hq hp,Nat.testBit_xor,dom _ hq] at neg
  refine ⟨p,q,dom _ hp,dom _ hq,by simpa [clipBit _ _ hp] using raw.2,by simpa using neg,?_⟩
  intro w hw
  have clear {vs : List Nat} (h : (bad mono vs).testBit j=false) (inc : w∈vs) :
      (failureMask mono (rows w) (cols w)).testBit j = false := by
    induction vs with
    | nil => simp at inc
    | cons x xs ih =>
      simp only [bad,Nat.testBit_or,Bool.or_eq_false_iff] at h
      rcases List.mem_cons.mp inc with same|rest
      · exact same ▸ h.1
      · exact ih h.2 rest
  have result := clear h.2 hw
  rw [←eq] at result
  cases mono <;> simp only [failureMask,Bool.false_eq_true,ite_false,ite_true,Nat.testBit_and,Nat.testBit_xor,rbit _ _ _ hq hp0,cbit _ _ _ hq hp,clipBit _ _ hp] at result ⊢ <;>
    cases a : w.testBit p <;> cases b : w.testBit q <;> simp_all
theorem cutsSound {s : State} (ok : cuts (s.inv==0) s.words = true) : ¬ Possible full target s := by
  obtain ⟨p,q,dp,dq,op,oq,agree⟩ := witness ok
  rintro ⟨b,u,_,fit,run⟩
  by_cases h : s.inv=0
  · have eu : u=0 := by omega
    subst u
    obtain ⟨rank,bound,stable⟩ := ranked_of_run run
    have le : RowLe s.words.toFinset p q := by
      intro w hw wp
      have f := agree w (List.mem_toFinset.mp hw)
      simpa [h,wp] using f
    have eq : rank p = rank q := by have bp := bound p; have bq := bound q; simp at bp bq; omega
    have cq := (stable p q dp dq le).2 eq op
    simp_all
  · obtain ⟨_,path⟩ := run.binRun.oldRun
    have eo := path.agree p q (dp.trans dq.symm) (by
      intro w hw
      have f := agree w (List.mem_toFinset.mp hw)
      cases a : w.testBit p <;> cases b : w.testBit q <;> simp_all)
    simp_all
end MorningSuffix.Matrix
namespace MorningSuffix.Matrix
open SixInputPrefix Petersen1887.LiveSensitivity
def collapse (stride : Nat) : Nat → Nat → Nat
  | 0, x => x
  | n+1,x =>
    let a := collapse stride n x
    a ||| (a >>> (stride*2^n))
theorem collapse_witness {stride n x j : Nat} (hit : (collapse stride n x).testBit j = true) :
    ∃ q < 2^n, x.testBit (stride*q+j)=true := by
  induction n generalizing j with
  | zero => exact ⟨0,by decide,by simpa [collapse] using hit⟩
  | succ n ih =>
    simp only [collapse,Nat.testBit_or,Nat.testBit_shiftRight,Bool.or_eq_true] at hit
    rcases hit with h|h
    · obtain ⟨q,hq,yes⟩ := ih h
      exact ⟨q,by rw [Nat.pow_succ];omega,yes⟩
    · obtain ⟨q,hq,yes⟩ := ih h
      refine ⟨q+2^n,by rw [Nat.pow_succ];omega,?_⟩
      simpa [Nat.mul_add,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using yes
def pairTargets := rows full &&& (rows target ^^^ cols target)
def difTable (ws : List Nat) := ws.map (fun w => (w,rows w ^^^ cols w))
def except (i : Nat) (ds : List (Nat × Nat)) : Nat :=
  ds.foldr (fun p acc => if p.1 = i then acc else p.2 ||| acc) 0
def sensitive (ds : List (Nat × Nat)) (i : Nat) :=
  collapse 128 6 (pairTargets ^^^ (pairTargets &&& except i ds)) &&& full
private theorem inExcept {w i p val : Nat} {ds : List (Nat × Nat)} (mem : (w,val) ∈ ds)
    (ne : w ≠ i) (h : val.testBit p=true) : (except i ds).testBit p=true := by
  induction ds with
  | nil => simp at mem
  | cons cur tail ih =>
    rcases List.mem_cons.mp mem with eq|later
    · subst cur; simp [except,ne,Nat.testBit_or,h]
    · by_cases same : cur.1=i
      · simpa [except,same] using ih later
      · simp only [except,List.foldr_cons,same,ite_false,Nat.testBit_or,Bool.or_eq_true]; exact Or.inr (ih later)
theorem sens_sound {w r : Nat} {ws : List Nat}
    (hit : (sensitive (difTable ws) w).testBit r=true) : Sense full target ws.toFinset w r := by
  simp only [sensitive,Nat.testBit_and,Bool.and_eq_true_iff] at hit
  obtain ⟨q,hq,yes⟩ := collapse_witness hit.1
  have dom (i : Nat) : full.testBit i = true ↔ i<64 := by
    rw [show full=2^64-1 by decide,Nat.testBit_two_pow_sub_one]
    simp
  have hr := (dom r).mp hit.2
  change q<64 at hq
  have atBit (v : Nat) : (rows v).testBit (128*q+r)=v.testBit r ∧ (cols v).testBit (128*q+r)=v.testBit q := by
    have bound (n : Nat) : clip n < 2^64 := Nat.and_lt_two_pow _ (by decide)
    constructor
    · rw [rows_eq,tileBit 128 _ (by intro;exact lt_trans (bound _) (by decide)) 64 q r (by omega)]
      simp [hq,clip,Nat.testBit_and,hit.2]
    · rw [cols_eq,tileBit 128 _ (by intro;split <;> decide) 64 q r (by omega)]
      cases e : v.testBit q <;> simp [hq,clip,Nat.testBit_and,e,(dom q).mpr hq,hit.2]
  have good : pairTargets.testBit (128*q+r) = true ∧ (except w (difTable ws)).testBit (128*q+r) = false := by
    rw [Nat.testBit_xor,Nat.testBit_and] at yes
    cases a : pairTargets.testBit (128*q+r) <;> cases b : (except w (difTable ws)).testBit (128*q+r) <;> simp_all
  have yesPair := good.1
  simp only [pairTargets,Nat.testBit_and,Nat.testBit_xor,(atBit full).1,(atBit target).1,(atBit target).2,hit.2,Bool.true_and] at yesPair
  refine ⟨hit.2,q,(dom q).mpr hq,?_,?_⟩
  · intro eq; simp [eq] at yesPair
  · intro v hv ne
    have inside : (v,rows v ^^^ cols v)∈difTable ws :=
      List.mem_map.mpr ⟨v,List.mem_toFinset.mp hv,rfl⟩
    by_contra diff
    have d : (rows v ^^^ cols v).testBit (128*q+r) = true := by
      rw [Nat.testBit_xor,(atBit v).1,(atBit v).2]
      cases a : v.testBit r <;> cases b : v.testBit q <;> simp_all
    have falseBit := inExcept inside ne d
    rw [good.2] at falseBit
    contradiction
theorem matrixEdge_sound {i j : Nat} {ws : List Nat} (ne : i ≠ j)
    (pass : sensorEdge (i,sensitive (difTable ws) i) (j,sensitive (difTable ws) j) = true) :
    Clash full target ws.toFinset i j := by
  let shared := sensitive (difTable ws) i &&& sensitive (difTable ws) j
  have both (r : Nat) (h : shared.testBit r = true) : Sense full target ws.toFinset i r ∧ Sense full target ws.toFinset j r := by
    obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp (by simpa only [shared,Nat.testBit_and] using h)
    exact ⟨sens_sound x,sens_sound y⟩
  change varies shared i || varies shared j = true at pass
  rcases Bool.or_eq_true_iff.mp pass with l | h
  · obtain ⟨r,q,hr,hq,diff⟩ := varies_pair l
    exact ⟨ne,r,q,(both r hr).1,(both r hr).2,(both q hq).1,(both q hq).2,Or.inl diff⟩
  · obtain ⟨r,q,hr,hq,diff⟩ := varies_pair h
    exact ⟨ne,r,q,(both r hr).1,(both r hr).2,(both q hq).1,(both q hq).2,Or.inr diff⟩
def matrixClique (ws vs : List Nat) (budget : Nat) : Bool :=
  decide (ws.Nodup ∧ vs.Nodup ∧ budget+2 < ws.length+vs.length) &&
    vs.all (fun i => ws.contains i) &&
    (let diffs := difTable ws
     let sensors := vs.map (fun w => (w,sensitive diffs w))
     sensors.all (fun a => sensors.all (fun b => decide (b.1 ≤ a.1) || sensorEdge a b)))
theorem matrixClique_sound {s : State} {vs : List Nat}
    (pass : matrixClique s.words vs s.bin = true) : ¬Possible full target s := by
  simp only [matrixClique,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.contains_iff_mem,
    Bool.or_eq_true] at pass
  obtain ⟨⟨⟨nd,nv,high⟩,included⟩,covered⟩ := pass
  rintro ⟨b,u,hb,hu,run⟩
  obtain ⟨m,⟨c,small,proper⟩,fit⟩ := run.binRun.color
  have distinct {i j : Nat} (hi : i ∈ vs) (hj : j ∈ vs) (lt : i < j) : c i ≠ c j := by
    have get (k : Nat) (hk : k ∈ vs) :
        (k,sensitive (difTable s.words) k) ∈ vs.map (fun w => (w,sensitive (difTable s.words) w)) :=
      List.mem_map.mpr ⟨k,hk,rfl⟩
    have clause := covered _ (get i hi) _ (get j hj)
    have edge := matrixEdge_sound (Nat.ne_of_lt lt) (clause.resolve_left (Nat.not_le.mpr lt))
    exact proper _ (List.mem_toFinset.mpr (included i hi)) _ (List.mem_toFinset.mpr (included j hj)) edge
  let color (i : vs.toFinset) : Fin m := ⟨c i.val,small i.val (List.mem_toFinset.mpr (included _ (List.mem_toFinset.mp i.property)))⟩
  have injection : Function.Injective color := by
    intro i j equal
    apply Subtype.ext
    have eq := congrArg Fin.val equal
    change c i.val = c j.val at eq
    rcases lt_trichotomy i.val j.val with lt|e|gt
    · exact False.elim (distinct (List.mem_toFinset.mp i.property) (List.mem_toFinset.mp j.property) lt eq)
    · exact e
    · exact False.elim (distinct (List.mem_toFinset.mp j.property) (List.mem_toFinset.mp i.property) gt eq.symm)
  have count := Fintype.card_le_of_injective _ injection
  simp only [Fintype.card_coe,Fintype.card_fin,List.toFinset_card_of_nodup nv] at count
  rw [List.toFinset_card_of_nodup nd] at fit
  omega
end MorningSuffix.Matrix
namespace MorningSuffix
open SixInputPrefix PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def rootState (b u : Nat) : State := ⟨roots,b,u⟩
end MorningSuffix
namespace Petersen1887.LiveSensitivity
def Binate (d out : Nat) (S : Finset Nat) (w : Nat) : Prop :=
  ∃ r q, Sense d out S w r ∧ Sense d out S w q ∧ out.testBit r = out.testBit q ∧ w.testBit r ≠ w.testBit q
namespace MarkedProof
open CircuitNormalization
def MColor (R : Nat → Nat → Prop) (P : Nat → Prop) (S : Finset Nat) (k : Nat) :=
  ∃ c : Nat → Nat, (∀ t∈S, c t<k) ∧ (∀ i∈S, ∀ j∈S, R i j → c i≠c j) ∧ (∀ i∈S, P i → 0<c i) ∧ 0<k
private theorem addColor {R : Nat → Nat → Prop} (ir : ∀ i, ¬R i i)
    {P S k} (h : MColor R P S k) (a : Nat) : MColor R P (insert a S) (k+1) := by
  obtain ⟨c,lt,diff,positive,nonzero⟩ := h
  refine ⟨fun i => if i = a then k else c i, ?_, ?_, ?_, by omega⟩
  · intro t ht
    by_cases e : t = a
    · simp [e]
    · have mem := (Finset.mem_insert.mp ht).resolve_left e
      simpa [e] using Nat.lt_succ_of_lt (lt t mem)
  · intro i hi j hj hrel
    by_cases x : i = a <;> by_cases y : j = a
    · subst i; subst j; exact (ir a hrel).elim
    · have mem := (Finset.mem_insert.mp hj).resolve_left y
      simpa [x,y] using Nat.ne_of_gt (lt j mem)
    · have mem := (Finset.mem_insert.mp hi).resolve_left x
      simpa [x,y] using Nat.ne_of_lt (lt i mem)
    · simpa [x,y] using diff i ((Finset.mem_insert.mp hi).resolve_left x)
        j ((Finset.mem_insert.mp hj).resolve_left y) hrel
  · intro i hi mark
    by_cases eq : i=a
    · simpa [eq] using nonzero
    · simpa [eq] using positive _ ((Finset.mem_insert.mp hi).resolve_left eq) mark
private theorem pullPalette {R Q : Nat → Nat → Prop} {P V : Nat → Prop} {A B : Finset Nat} {k : Nat}
    (mu : Nat → Nat) (mapMem : ∀ i ∈ A, mu i ∈ B)
    (mapEdge : ∀ i ∈ A, ∀ j ∈ A, R i j → Q (mu i) (mu j))
    (forward : ∀ i∈A, P i → V (mu i)) (h : MColor Q V B k) : MColor R P A k := by
  obtain ⟨c,lt,diff,positive,nonzero⟩ := h
  exact ⟨fun i => c (mu i), fun i hi => lt _ (mapMem i hi),
    fun i hi j hj edge => diff _ (mapMem i hi) _ (mapMem j hj) (mapEdge i hi j hj edge),
    fun i hi hp => positive _ (mapMem i hi) (forward i hi hp),nonzero⟩
private theorem vary {d out s S t r q} (run : Run d out s S)
    (dr : d.testBit r = true) (dq : d.testBit q = true) (sep : out.testBit r ≠ out.testBit q)
    (others : ∀ z ∈ S, z ≠ t → z.testBit r = z.testBit q) : t.testBit r ≠ t.testBit q := by
  intro equ
  apply sep
  apply run.agree r q (dr.trans dq.symm)
  intro z hz
  by_cases e : z = t
  · simpa [e] using equ
  · exact others z hz e
private def bop (c a b : Bool) := if c then a && b else a || b
private theorem binary_bit {d a b row} (c) (dr : d.testBit row = true) :
    (gateOut d c a b).testBit row = bop c (a.testBit row) (b.testBit row) := by
  cases c <;> simp [gateOut,bop,dr,Nat.testBit_and,Nat.testBit_or]
private theorem inverter_bit {d a row} (dr : d.testBit row = true) :
    (inverter d a).testBit row = !(a.testBit row) := by
  simp [inverter,dr,Nat.testBit_and,Nat.testBit_xor]
private theorem changeLeft (c x y b : Bool) (h : bop c x b ≠ bop c y b) :
    b = c ∧ bop c x b = x := by
  cases c <;> cases x <;> cases y <;> cases b <;> simp_all [bop]
private theorem changeRight (c a x y : Bool) (h : bop c a x ≠ bop c a y) :
    a = c ∧ bop c a x = x := by
  cases c <;> cases a <;> cases x <;> cases y <;> simp_all [bop]
private theorem opt_mem {tail : Finset Nat} {keep : Bool} {a z : Nat} :
    z ∈ optional tail keep a ↔ z ∈ tail ∨ (keep = true ∧ z = a) := by
  cases keep <;> simp [CircuitNormalization.optional, or_comm]
private def Uold (a : Nat) (tail : Finset Nat) := insert a tail
private def Ukid (d a : Nat) (keep : Bool) (tail : Finset Nat) :=
  insert (inverter d a) (optional tail keep a)
private def Bold (a b : Nat) (tail : Finset Nat) := insert a (insert b tail)
private def Bkid (d a b : Nat) (c ka kb : Bool) (tail : Finset Nat) :=
  insert (gateOut d c a b) (optional (optional tail kb b) ka a)
private theorem binary_members {d a b c ka kb tail v} :
    v ∈ Bkid d a b c ka kb tail ↔
    v = gateOut d c a b ∨ v ∈ tail ∨ (kb = true ∧ v = b) ∨ (ka = true ∧ v = a) := by
  simp only [Bkid,Finset.mem_insert,opt_mem,or_assoc]
private theorem unary_members {d a keep tail v} :
    v ∈ Ukid d a keep tail ↔ v = inverter d a ∨ v ∈ tail ∨ (keep = true ∧ v = a) := by
  simp only [Ukid,Finset.mem_insert,opt_mem]
private theorem mapClash {d out : Nat} {S T K : Finset Nat} (mu : Nat → Nat)
    (inj : ∀ i ∈ K, ∀ j ∈ K, Clash d out S i j → mu i ≠ mu j)
    (forward : ∀ i ∈ K, ∀ p, Sense d out S i p → Sense d out T (mu i) p)
    (bits : ∀ i ∈ K, ∀ p q, Sense d out S i p → Sense d out S i q →
      i.testBit p ≠ i.testBit q → (mu i).testBit p ≠ (mu i).testBit q)
    {i j} (hi : i ∈ K) (hj : j ∈ K) (edge : Clash d out S i j) :
    Clash d out T (mu i) (mu j) := by
  have ne := inj i hi j hj edge
  obtain ⟨_,p,q,ip,jp,iq,jq,diff⟩ := edge
  exact ⟨ne,p,q,forward i hi p ip,forward j hj p jp,forward i hi q iq,forward j hj q jq,
    diff.imp (bits i hi p q ip iq) (bits j hj p q jp jq)⟩
private def umap (d a i : Nat) := if i = a then inverter d a else i
private theorem unarySense {d out a row i tail keep} (an : a ∉ tail)
    (gone : i = a → keep = false) (h : Sense d out (Uold a tail) i row) :
    Sense d out (Ukid d a keep tail) (umap d a i) row := by
  obtain ⟨dr,q,dq,sep,same⟩ := h
  refine ⟨dr,q,dq,sep,?_⟩
  intro z hz ne
  rcases unary_members.mp hz with gz | tz | ⟨kept,az⟩
  · subst z
    by_cases hit : i = a
    · exact (ne (by simp [umap,hit])).elim
    · have base := same a (by simp [Uold]) (Ne.symm hit)
      simp [inverter_bit dr,inverter_bit dq,base]
  · apply same z (Finset.mem_insert_of_mem tz)
    intro e
    subst z
    by_cases hit : i = a
    · exact an (hit ▸ tz)
    · exact ne (by simp [umap,hit])
  · subst z
    apply same a (Finset.mem_insert_self _ _)
    intro h
    have v := gone h.symm
    simp [kept] at v
private theorem unaryCore {d out a tail keep k} (an : a ∉ tail)
    (fresh : inverter d a ∉ Uold a tail)
    (pal : MColor (Clash d out (Ukid d a keep tail)) (Binate d out (Ukid d a keep tail)) (Ukid d a keep tail) k) :
    MColor (Clash d out (Uold a tail)) (Binate d out (Uold a tail)) (optional tail (!keep) a) k := by
  let K := optional tail (!keep) a
  have gone (i : Nat) (hi : i ∈ K) : i = a → keep = false := by
    intro eq
    subst i
    rcases opt_mem.mp hi with inT | ⟨dropped,_⟩
    · exact (an inT).elim
    · simpa using dropped
  have old (i : Nat) (hi : i ∈ K) : i ∈ Uold a tail := by
    rcases opt_mem.mp hi with it | ⟨_,it⟩
    · exact Finset.mem_insert_of_mem it
    · exact Finset.mem_insert.mpr (Or.inl it)
  apply pullPalette (umap d a) _ _ _ pal
  · intro i hi
    by_cases hit : i = a
    · simp [umap,hit,Ukid]
    · have it : i ∈ tail := (opt_mem.mp hi).resolve_right (fun h => hit h.2)
      exact unary_members.mpr (by simp [umap,hit,it])
  · intro i hi j hj edge
    apply mapClash (K:=K) (umap d a) _ _ _ hi hj edge
    · intro u hu v hv ev
      have ne := ev.1
      by_cases ua : u = a <;> by_cases va : v = a
      · exact (ne (ua.trans va.symm)).elim
      · simp [umap,ua,va]
        exact fun eq => fresh (eq ▸ old v hv)
      · simp [umap,ua,va]
        exact fun eq => fresh (eq.symm ▸ old u hu)
      · simpa [umap,ua,va] using ne
    · intro u hu p sp
      exact unarySense an (gone u hu) sp
    · intro u _ p q sp sq diff
      by_cases hit : u = a
      · subst u
        simpa [umap,inverter_bit sp.1,inverter_bit sq.1] using diff
      · simpa [umap,hit] using diff
  · intro i hi mark
    obtain ⟨r,q,sp,sq,yo,diff⟩ := mark
    refine ⟨r,q,unarySense an (gone i hi) sp,unarySense an (gone i hi) sq,yo,?_⟩
    by_cases hit : i=a
    · subst i
      simpa [umap,inverter_bit sp.1,inverter_bit sq.1] using diff
    · simpa [umap,hit] using diff
private def bmap (d a b : Nat) (c : Bool) (i : Nat) :=
  if i = a ∨ i = b then gateOut d c a b else i
private def core (a b : Nat) (ka kb : Bool) (tail : Finset Nat) :=
  optional (optional tail (!kb) b) (!ka) a
private theorem core_mem {a b ka kb tail i} :
    i ∈ core a b ka kb tail ↔ i ∈ tail ∨ (kb = false ∧ i = b) ∨ (ka = false ∧ i = a) := by
  cases ka <;> cases kb <;> simp [core,opt_mem,or_assoc]
private theorem binaryLift {d out a b row i tail c ka kb s} (ab : a ≠ b)
    (an : a ∉ tail) (bn : b ∉ tail) (goneA : i = a → ka = false) (goneB : i = b → kb = false)
    (child : Run d out s (Bkid d a b c ka kb tail)) (h : Sense d out (Bold a b tail) i row) :
    Sense d out (Bkid d a b c ka kb tail) (bmap d a b c i) row ∧
      (bmap d a b c i).testBit row = i.testBit row ∧
      (i = a → b.testBit row = c) ∧ (i = b → a.testBit row = c) := by
  obtain ⟨dr,q,dq,different,same⟩ := h
  have others : ∀ z ∈ Bkid d a b c ka kb tail, z ≠ bmap d a b c i →
      z.testBit row = z.testBit q := by
    intro z hz ne
    rcases binary_members.mp hz with gz | zt | ⟨keep,zb⟩ | ⟨keep,za⟩
    · subst z
      by_cases inside : i = a ∨ i = b
      · exact (ne (by simp [bmap,inside])).elim
      · have ai : a ≠ i := fun e => inside (Or.inl e.symm)
        have bi : b ≠ i := fun e => inside (Or.inr e.symm)
        have ea := same a (by simp [Bold]) ai
        have eb := same b (by simp [Bold]) bi
        simp [binary_bit c dr,binary_bit c dq,ea,eb]
    · apply same z (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem zt))
      intro eq
      subst z
      by_cases inside : i = a ∨ i = b
      · rcases inside with rfl | rfl
        · exact an zt
        · exact bn zt
      · exact ne (by simp [bmap,inside])
    · subst z
      apply same b (by simp [Bold])
      intro bi
      have drop := goneB bi.symm
      simp [keep] at drop
    · subst z
      apply same a (by simp [Bold])
      intro ai
      have drop := goneA ai.symm
      simp [keep] at drop
  refine ⟨⟨dr,q,dq,different,others⟩,?_⟩
  have change := vary child dr dq different others
  by_cases ia : i = a
  · subst i
    have eb := same b (by simp [Bold]) ab.symm
    have g : bop c (a.testBit row) (b.testBit row) ≠ bop c (a.testBit q) (b.testBit row) := by
      simpa [bmap,binary_bit c dr,binary_bit c dq,←eb] using change
    have fact := changeLeft c _ _ _ g
    exact ⟨by simpa [bmap,binary_bit c dr] using fact.2, fun _ => fact.1, fun h => (ab h).elim⟩
  · by_cases ib : i = b
    · subst i
      have ea := same a (by simp [Bold]) ab
      have g : bop c (a.testBit row) (b.testBit row) ≠ bop c (a.testBit row) (b.testBit q) := by
        simpa [bmap,binary_bit c dr,binary_bit c dq,←ea] using change
      have fact := changeRight c _ _ _ g
      exact ⟨by simpa [bmap,binary_bit c dr] using fact.2, fun h => (ia h).elim, fun _ => fact.1⟩
    · exact ⟨by simp [bmap,ia,ib], fun h => (ia h).elim, fun h => (ib h).elim⟩
private theorem binaryCore {d out a b c ka kb tail k s} (ab : a ≠ b)
    (an : a ∉ tail) (bn : b ∉ tail) (fresh : gateOut d c a b ∉ Bold a b tail)
    (child : Run d out s (Bkid d a b c ka kb tail))
    (pal : MColor (Clash d out (Bkid d a b c ka kb tail)) (Binate d out (Bkid d a b c ka kb tail)) (Bkid d a b c ka kb tail) k) :
    MColor (Clash d out (Bold a b tail)) (Binate d out (Bold a b tail)) (core a b ka kb tail) k := by
  let K := core a b ka kb tail
  have before (i : Nat) (hi : i ∈ K) : i ∈ Bold a b tail := by
    rcases core_mem.mp hi with ti | ⟨_,eb⟩ | ⟨_,ea⟩
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ti)
    · simp [Bold,eb]
    · simp [Bold,ea]
  have dropA (i : Nat) (hi : i ∈ K) : i = a → ka = false := by
    rintro rfl
    rcases core_mem.mp hi with ti | ⟨_,eb⟩ | ⟨dropped,_⟩
    · exact (an ti).elim
    · exact (ab eb).elim
    · exact dropped
  have dropB (i : Nat) (hi : i ∈ K) : i = b → kb = false := by
    rintro rfl
    rcases core_mem.mp hi with ti | ⟨dropped,_⟩ | ⟨_,ea⟩
    · exact (bn ti).elim
    · exact dropped
    · exact (ab ea.symm).elim
  have other (v w : Nat) (hv : v ∈ K) (ne : v ≠ w) (vi : v = a ∨ v = b)
      (wi : w = a ∨ w = b) {r} (sv : Sense d out (Bold a b tail) v r) : w.testBit r = c := by
    have tr := binaryLift ab an bn (dropA v hv) (dropB v hv) child sv
    rcases vi with va | vb <;> rcases wi with wa | wb
    · exact (ne (va.trans wa.symm)).elim
    · exact wb ▸ tr.2.2.1 va
    · exact wa ▸ tr.2.2.2 vb
    · exact (ne (vb.trans wb.symm)).elim
  apply pullPalette (bmap d a b c) _ _ _ pal
  · intro i hi
    by_cases inside : i = a ∨ i = b
    · simp [bmap,inside,Bkid]
    · have ti : i ∈ tail := by
        rcases core_mem.mp hi with ti | ⟨_,eb⟩ | ⟨_,ea⟩
        · exact ti
        · exact (inside (Or.inr eb)).elim
        · exact (inside (Or.inl ea)).elim
      exact binary_members.mpr (by simp [bmap,inside,ti])
  · intro i hi j hj edge
    apply mapClash (K:=K) (bmap d a b c) _ _ _ hi hj edge
    · intro v hv w hw oldEdge
      by_cases vi : v = a ∨ v = b <;> by_cases wi : w = a ∨ w = b
      · obtain ⟨ne,p,q,vp,wp,vq,wq,contr⟩ := oldEdge
        have sv := (other w v hw ne.symm wi vi wp).trans (other w v hw ne.symm wi vi wq).symm
        have sw := (other v w hv ne vi wi vp).trans (other v w hv ne vi wi vq).symm
        exact (contr.elim (fun h => h sv) (fun h => h sw)).elim
      · simp [bmap,vi,wi]
        exact fun eq => fresh (eq ▸ before w hw)
      · simp [bmap,vi,wi]
        exact fun eq => fresh (eq.symm ▸ before v hv)
      · simpa [bmap,vi,wi] using oldEdge.1
    · intro v hv p sp
      exact (binaryLift ab an bn (dropA v hv) (dropB v hv) child sp).1
    · intro v hv p q sp sq neq
      have ep := (binaryLift ab an bn (dropA v hv) (dropB v hv) child sp).2.1
      have eq := (binaryLift ab an bn (dropA v hv) (dropB v hv) child sq).2.1
      simpa [ep,eq] using neq
  · intro i hi mark
    obtain ⟨r,q,sp,sq,yo,diff⟩ := mark
    have vp := binaryLift ab an bn (dropA i hi) (dropB i hi) child sp
    have vq := binaryLift ab an bn (dropA i hi) (dropB i hi) child sq
    exact ⟨r,q,vp.1,vq.1,yo,by simpa [vp.2.1,vq.2.1] using diff⟩
private theorem noLoop (d out : Nat) (S : Finset Nat) : ∀ i, ¬Clash d out S i i :=
  fun _ h => h.1 rfl
theorem result {d out b S} (h : BinRun d out b S) :
    ∃ k, MColor (Clash d out S) (Binate d out S) S k ∧ k + S.card ≤ b + 2 := by
  induction h with
  | done =>
    refine ⟨1,⟨fun _=>0,by simp,?_,?_,by decide⟩,by simp⟩
    · intro i hi j hj e
      have eq := (Finset.mem_singleton.mp hi).trans (Finset.mem_singleton.mp hj).symm
      exact (e.1 eq).elim
    · intro i hi mark
      have eq := Finset.mem_singleton.mp hi
      obtain ⟨r,q,_,_,same,different⟩ := mark
      exact False.elim (different (eq ▸ same))
  | @unary b tail a keep an fresh _ _ ih =>
    obtain ⟨k,pal,lb⟩ := ih
    have hcore := unaryCore (d:=d) (a:=a) (keep:=keep) an fresh pal
    have nt : inverter d a ∉ tail := fun hi => fresh (Finset.mem_insert_of_mem hi)
    have na : inverter d a ≠ a := fun e => fresh (by rw [e]; exact Finset.mem_insert_self _ _)
    cases keep
    · refine ⟨k,?_,?_⟩
      · simpa [Uold,CircuitNormalization.optional] using hcore
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,nt] at lb ⊢
        omega
    · refine ⟨k+1,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) hcore a
        simpa [Uold,CircuitNormalization.optional] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,nt,na] at lb ⊢
        omega
  | @binary n tail a b c ka kb ab an bn fresh _ child ih =>
    obtain ⟨k,pal,lb⟩ := ih
    obtain ⟨s,run⟩ := child.oldRun
    have hcore := binaryCore (d:=d) (a:=a) (b:=b) (ka:=ka) (kb:=kb) ab an bn fresh run pal
    have nt : gateOut d c a b ∉ tail := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have ha : gateOut d c a b ≠ a := fun e => fresh (by rw [e]; exact Finset.mem_insert_self _ _)
    have hb : gateOut d c a b ≠ b := fun e => fresh (by rw [e]; simp)
    cases ka <;> cases kb
    · refine ⟨k,?_,?_⟩
      · simpa [Bold,core,CircuitNormalization.optional] using hcore
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt] at lb ⊢
        omega
    · refine ⟨k+1,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) hcore b
        simpa [Bold,core,CircuitNormalization.optional,Finset.insert_comm] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt,hb] at lb ⊢
        omega
    · refine ⟨k+1,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) hcore a
        simpa [Bold,core,CircuitNormalization.optional] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt,ha] at lb ⊢
        omega
    · refine ⟨k+2,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) (addColor (noLoop _ _ _) hcore b) a
        simpa [Bold,core,CircuitNormalization.optional] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt,ha,hb] at lb ⊢
        omega
end MarkedProof
theorem BinRun.markedColor {d out b S} (run : BinRun d out b S) :
    ∃ (m : Nat) (c : Nat → Nat), (∀ t∈S,c t<m) ∧
      (∀ i∈S,∀ j∈S,Clash d out S i j → c i≠c j) ∧
      (∀ i∈S, Binate d out S i → 0<c i) ∧ m+S.card≤b+2 := by
  obtain ⟨m,⟨c,fit,apart,pos,_⟩,cost⟩ := MarkedProof.result run
  exact ⟨m,c,fit,apart,pos,cost⟩
end Petersen1887.LiveSensitivity
namespace MorningSuffix.Matrix
open SixInputPrefix Petersen1887.LiveSensitivity
def polarityPart (m : Nat) (pos : Bool) :=
  if pos then m &&& target else m ^^^ (m &&& target)
private theorem polarityBit {m i : Nat} {pos : Bool} (high : (polarityPart m pos).testBit i=true) :
    m.testBit i=true ∧ target.testBit i=pos := by
  cases pos <;> cases a : m.testBit i <;> cases b : target.testBit i <;>
    simp_all [polarityPart,Nat.testBit_and,Nat.testBit_xor]
def bothSigns (w m : Nat) :=
  varies (polarityPart m true) w || varies (polarityPart m false) w
theorem bothSigns_sound {ws : List Nat} {w : Nat}
    (hit : bothSigns w (sensitive (difTable ws) w)=true) :
    ∃ r q, Sense full target ws.toFinset w r ∧ Sense full target ws.toFinset w q ∧
      target.testBit r=target.testBit q ∧ w.testBit r ≠ w.testBit q := by
  have take (p : Bool) (pass : varies (polarityPart (sensitive (difTable ws) w) p) w = true) :
      ∃ r q, Sense full target ws.toFinset w r ∧ Sense full target ws.toFinset w q ∧
        target.testBit r=target.testBit q ∧ w.testBit r ≠ w.testBit q := by
    obtain ⟨r,q,hr,hq,diff⟩ := varies_pair pass
    have a:=polarityBit hr
    have b:=polarityBit hq
    exact ⟨r,q,sens_sound a.1,sens_sound b.1,a.2.trans b.2.symm,diff⟩
  exact (Bool.or_eq_true_iff.mp hit).elim (take true) (take false)
def binateClique (ws vs : List Nat) (budget : Nat) : Bool :=
  decide (vs ≠ [] ∧ ws.Nodup ∧ vs.Nodup ∧ budget+1 < ws.length+vs.length) &&
    vs.all (fun i => ws.contains i) &&
    (let ds := difTable ws
     let sensors := vs.map (fun w => (w,sensitive ds w))
     sensors.all (fun a => bothSigns a.1 a.2 &&
       sensors.all (fun b => decide (b.1 ≤ a.1) || sensorEdge a b)))
theorem binateClique_false {s : State} {vs : List Nat} {b m : Nat} {c : Nat → Nat}
    (bfit : b≤s.bin)
    (small : ∀ i∈s.words.toFinset, c i < m)
    (proper : ∀ i∈s.words.toFinset, ∀ j∈s.words.toFinset, Clash full target s.words.toFinset i j → c i ≠ c j)
    (marked : ∀ i∈s.words.toFinset, (∃ r q, Sense full target s.words.toFinset i r ∧
       Sense full target s.words.toFinset i q ∧ target.testBit r=target.testBit q ∧ i.testBit r ≠ i.testBit q) → 0<c i)
    (fit : m+s.words.toFinset.card≤b+2) (pass : binateClique s.words vs s.bin=true) : False := by
  simp only [binateClique,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.contains_iff_mem,
    Bool.or_eq_true] at pass
  obtain ⟨⟨⟨notEmpty,nd,nv,high⟩,included⟩,covered⟩ := pass
  have get (k : Nat) (hk : k∈vs) :
      (k,sensitive (difTable s.words) k) ∈ vs.map (fun w => (w,sensitive (difTable s.words) w)) :=
    List.mem_map.mpr ⟨k,hk,rfl⟩
  have used (i : Nat) (hi : i∈vs) : 0<c i :=
    marked _ (List.mem_toFinset.mpr (included _ hi)) (bothSigns_sound (covered _ (get _ hi)).1)
  have distinct {i j : Nat} (hi : i∈vs) (hj : j∈vs) (lt : i<j) : c i ≠ c j := by
    have clause := (covered _ (get i hi)).2 _ (get j hj)
    have edge := matrixEdge_sound (Nat.ne_of_lt lt) (clause.resolve_left (Nat.not_le.mpr lt))
    exact proper _ (List.mem_toFinset.mpr (included i hi)) _ (List.mem_toFinset.mpr (included j hj)) edge
  let color (v : vs.toFinset) : Fin (m-1) := ⟨c v.val - 1,by
    have h:=List.mem_toFinset.mp v.property
    have p:=used _ h
    have q:=small _ (List.mem_toFinset.mpr (included _ h))
    omega⟩
  have injection : Function.Injective color := by
    intro v w equal
    apply Subtype.ext
    have eq := congrArg Fin.val equal
    change c v.val - 1 = c w.val - 1 at eq
    have hv := List.mem_toFinset.mp v.property
    have hw := List.mem_toFinset.mp w.property
    have pv:=used _ hv
    have pw:=used _ hw
    rcases lt_trichotomy v.val w.val with l|e|r
    · exact False.elim (distinct hv hw l (by omega))
    · exact e
    · exact False.elim (distinct hw hv r (by omega))
  have count := Fintype.card_le_of_injective _ injection
  simp only [Fintype.card_coe,Fintype.card_fin,List.toFinset_card_of_nodup nv] at count
  rw [List.toFinset_card_of_nodup nd] at fit
  obtain ⟨w,hw⟩ := List.exists_mem_of_ne_nil vs notEmpty
  have positive := small w (List.mem_toFinset.mpr (included _ hw))
  omega
end MorningSuffix.Matrix
namespace MorningSuffix.Matrix
open SixInputPrefix Petersen1887.LiveSensitivity
theorem binateClique_sound {s : State} {vs : List Nat} (pass : binateClique s.words vs s.bin=true) : ¬Possible full target s := by
  rintro ⟨b,u,fit,_,run⟩
  obtain ⟨m,c,small,apart,pos,total⟩ := run.binRun.markedColor
  exact binateClique_false fit small apart pos total pass
end MorningSuffix.Matrix
namespace MorningSuffix
open SixInputPrefix PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def rootClique : List Nat := [14757395258967641292,18374966859414961920,18446462603027742720,18446744069414584320]
theorem rootLimits {b u : Nat} (run : TwoRun full target b u roots.toFinset) : 9 ≤ b ∧ 2 ≤ u := by
  constructor
  · by_contra! small
    have cert : Matrix.binateClique (rootState 8 u).words rootClique (rootState 8 u).bin = true := by
      change Matrix.binateClique roots rootClique 8 = true
      decide +kernel
    exact Matrix.binateClique_sound cert ⟨b,u,by change b ≤ 8; omega,by rfl,run⟩
  · have bound := checked_chain_bound (r := 1) (xs := [3,19,27]) run (by decide +kernel)
    have drops : 2 ≤ successiveDrops target 1 [3,19,27] := by decide +kernel
    by_contra! small
    have hpow : 2 ^ u ≤ 2 := by
      have hcases : u = 0 ∨ u = 1 := by omega
      rcases hcases with h0 | h1 <;> simp_all
    omega

theorem counts {s : Nat} (ok : HasCircuitSize 6 (fun x : Fin 6 → Bool => target.testBit (tableIndex x)) s) :
    ∃ b u, b + u ≤ s ∧ 9 ≤ b ∧ 2 ≤ u ∧ TwoRun full target b u roots.toFinset := by
  obtain ⟨C,fan,size,eval⟩ := ok
  have sampleTarget : ∀ r : Fin 64, target.testBit (tableIndex (fun i : Fin 6 => r.val.testBit i.val)) = target.testBit r.val := by decide
  have rep (i : Fin 64) : C.eval (sample i) = target.testBit i.val :=
    (eval _).trans (sampleTarget i)
  obtain ⟨b,u,total,run⟩ := initial fan rep
  obtain ⟨binMin,notMin⟩ := rootLimits run
  exact ⟨b,u,total.trans size,binMin,notMin,run⟩
end MorningSuffix
namespace MorningSuffix.Fused
open SixInputPrefix
open CircuitNormalization
def mask (mode : Bool) (w : Nat) := failureMask mode (Matrix.rows w) (Matrix.cols w)
def bank (mode : Bool) (ws : List Nat) := ws.map (fun w => (w,mask mode w))
def rest (ds : List (Nat × Nat)) (a b : Nat) := ds.filter (fun p => p.1 != a && p.1 != b)
def combine (ds : List (Nat × Nat)) := ds.foldr (fun p r => p.2 ||| r) 0
def reserve (pred : Bool) (x : Nat) := if pred then x else 0
def count (n : Nat) (a b : Nat) (ka kb : Bool) := n+1+(ka && (a != b || kb)).toNat+(kb && a != b).toNat
theorem possibleCard {s : State} (pos : Possible full target s) : s.words.toFinset.card ≤ s.bin+1 := by
  obtain ⟨b,u,fit,_,run⟩ := pos
  obtain ⟨m,⟨c,bounds,_⟩,total⟩ := run.binRun.color
  by_cases em : s.words.toFinset = ∅
  · simp [em]
  · obtain ⟨w,hw⟩ := Finset.nonempty_iff_ne_empty.mpr em
    have h := bounds w hw
    omega
theorem restWords (mode : Bool) (ws : List Nat) (a b : Nat) :
    (rest (bank mode ws) a b).map Prod.fst = ws.filter (fun w => w != a && w != b) := by
  induction ws with
  | nil => simp [rest,bank]
  | cons w ws ih =>
    by_cases hit : w != a && w != b
    · simpa [bank,rest,hit] using congrArg (List.cons w) ih
    · simpa [bank,rest,hit] using ih
theorem childSize {ws : List Nat} {z a b : Nat} (nd : ws.Nodup)
    (ha : a∈ws) (hb : b∈ws) (fresh : z∉ws) (ka kb : Bool) (mode : Bool) :
    (child ws z a b ka kb).toFinset.card =
      count (rest (bank mode ws) a b).length a b ka kb := by
  let tail := ws.filter (fun v => v != a && v != b)
  let S := tail.toFinset
  have lengthEq : (rest (bank mode ws) a b).length = tail.length := by
    simpa [tail] using congrArg List.length (restWords mode ws a b)
  rw [lengthEq]
  have seteq : (child ws z a b ka kb).toFinset =
      insert z (CircuitNormalization.optional (CircuitNormalization.optional S (kb && a != b) b) (ka && (a != b || kb)) a) := by
    ext i
    by_cases ea : i=a <;> by_cases eb : i=b <;> cases ka <;> cases kb <;>
      by_cases eq : a=b <;> simp_all [List.mem_toFinset,memChild,CircuitNormalization.optional,S,tail]
  rw [seteq]
  have na : a∉S := by simp [S,tail]
  have nb : b∉S := by simp [S,tail]
  have nz : z∉S := by simp [S,tail,fresh]
  have nza : z≠a := by rintro rfl;exact fresh ha
  have nzb : z≠b := by rintro rfl;exact fresh hb
  have card : S.card = tail.length := List.toFinset_card_of_nodup (nd.filter _)
  by_cases eq : a=b
  · subst b
    cases ka <;> cases kb <;> simp_all [CircuitNormalization.optional,count,Finset.card_insert_of_notMem]
  · have neB : (a != b) = true := bne_iff_ne.mpr eq
    simp only [count,neB]
    cases ka <;> cases kb <;> simp_all [CircuitNormalization.optional,Finset.card_insert_of_notMem] <;> omega
private theorem inCombine {x : Nat × Nat} {ds : List (Nat × Nat)} {j : Nat} (mem : x∈ds)
    (high : x.2.testBit j = true) : (combine ds).testBit j = true := by
  induction ds with
  | nil => simp at mem
  | cons q ds ih =>
    rcases List.mem_cons.mp mem with same|tail
    · subst q; simp [combine,Nat.testBit_or,high]
    · simp only [combine,List.foldr_cons,Nat.testBit_or,Bool.or_eq_true]
      exact Or.inr (ih tail)
def flagsMask (base zmask amask bmask : Nat) (ka kb : Bool) :=
  base ||| zmask ||| reserve ka amask ||| reserve kb bmask
private theorem ifCovered {ws : List Nat} {z a b j : Nat} {ka kb mode : Bool}
    {v : Nat} (mem : v∈child ws z a b ka kb) (high : (mask mode v).testBit j=true) :
    (flagsMask (combine (rest (bank mode ws) a b)) (mask mode z) (mask mode a) (mask mode b) ka kb).testBit j=true := by
  simp only [flagsMask,Nat.testBit_or,Bool.or_eq_true]
  rcases (memChild.mp mem) with hz | ⟨hw,sa,sb⟩
  · exact Or.inl (Or.inl (Or.inr (hz ▸ high)))
  · by_cases ea : v=a
    · have k := sa.resolve_left (not_not.mpr ea)
      exact Or.inl (Or.inr (by simpa [reserve,k,←ea] using high))
    by_cases eb : v=b
    · have k := sb.resolve_left (not_not.mpr eb)
      exact Or.inr (by simpa [reserve,k,←eb] using high)
    have hm : (v,mask mode v) ∈ rest (bank mode ws) a b := by
      apply List.mem_filter.mpr
      exact ⟨List.mem_map.mpr ⟨v,hw,rfl⟩,by simp [ea,eb]⟩
    exact Or.inl (Or.inl (Or.inl (inCombine hm high)))
private theorem maskCut {ws : List Nat} {z a b maskAll : Nat} {ka kb mode : Bool}
    (cover : ∀ (v j : Nat), v∈child ws z a b ka kb → (mask mode v).testBit j=true → maskAll.testBit j=true)
    (cut : (Matrix.sparseTarget &&& maskAll)  !=  Matrix.sparseTarget) :
    Matrix.cuts mode (child ws z a b ka kb)=true := by
  apply bne_iff_ne.mpr
  intro bad
  apply bne_iff_ne.mp cut
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and]
  by_cases yes : Matrix.sparseTarget.testBit j=true
  · have eq := congrArg (fun n:Nat=>n.testBit j) bad
    simp only [Nat.testBit_and,yes,Bool.true_and] at eq
    have locate {xs : List Nat} (ok : (Matrix.bad mode xs).testBit j=true) :
        ∃ v∈xs,(mask mode v).testBit j=true := by
      induction xs with
      | nil => simp [Matrix.bad] at ok
      | cons v vs ih =>
        rw [Matrix.bad,Nat.testBit_or,Bool.or_eq_true] at ok
        rcases ok with first|t
        · exact ⟨v,by simp,first⟩
        · obtain ⟨u,hu,ok⟩ := ih t;exact ⟨u,List.mem_cons_of_mem _ hu,ok⟩
    obtain ⟨v,hv,on⟩ := locate eq
    simp [yes,cover v j hv on]
  · cases bx : Matrix.sparseTarget.testBit j <;> simp_all
def bothFlags : List (Bool × Bool) := keepFlags.flatMap (fun a => keepFlags.map (fun b => (a,b)))
def oneFlags : List (Bool × Bool) := keepFlags.map (fun k => (k,k))
def flags (ws : List Nat) (bin inv : Nat) (ds : List (Nat × Nat)) (a b : Nat × Nat) (z : Nat)
    (pairs : List (Bool × Bool)) : List State :=
  let tail := rest ds a.1 b.1
  let base := combine tail
  let zm := mask (inv==0) z
  let nd := decide ws.Nodup
  pairs.filterMap fun k =>
    if nd && decide (bin+1<count tail.length a.1 b.1 k.1 k.2) then none
    else if (Matrix.sparseTarget &&& flagsMask base zm a.2 b.2 k.1 k.2) != Matrix.sparseTarget then none
    else some ⟨child ws z a.1 b.1 k.1 k.2,bin,inv⟩
private theorem emit {ws : List Nat} {bin inv a b z : Nat} {ka kb : Bool} {ps : List (Bool × Bool)}
    (mem : (ka,kb)∈ps) (ha : a∈ws) (hb : b∈ws) (fresh : z∉ws)
    (pos : Possible full target ⟨child ws z a b ka kb,bin,inv⟩) :
    (⟨child ws z a b ka kb,bin,inv⟩ : State) ∈ flags ws bin inv (bank (inv==0) ws)
      (a,mask (inv==0) a) (b,mask (inv==0) b) z ps := by
  apply List.mem_filterMap.mpr
  refine ⟨(ka,kb),mem,?_⟩
  simp only [flags]
  split
  next denied =>
    obtain ⟨nd,large⟩ := Bool.and_eq_true_iff.mp denied
    have card := possibleCard pos
    change (child ws z a b ka kb).toFinset.card ≤ bin+1 at card
    rw [childSize (of_decide_eq_true nd) ha hb fresh ka kb (inv==0)] at card
    have greater := of_decide_eq_true large
    omega
  next good =>
    split
    next cut =>
      apply False.elim
      exact Matrix.cutsSound (s:=⟨child ws z a b ka kb,bin,inv⟩) (maskCut (fun _ _ m h => ifCovered m h) cut) pos
    next => rfl
def children (s : State) : List State :=
  (if s.inv=0 then [] else
    let u:=s.inv-1
    let ds:=bank (u==0) s.words
    ds.flatMap fun a =>
      let z:=inverter full a.1
      if allowed full s.words z then flags s.words s.bin u ds a a z oneFlags else []) ++
  (if s.bin=0 then [] else
    let ds:=bank (s.inv==0) s.words
    ds.flatMap fun a => ds.flatMap fun b =>
      if b.1<a.1 then keepFlags.flatMap (fun op =>
        let z:=gateOut full op a.1 b.1
        if allowed full s.words z then flags s.words (s.bin-1) s.inv ds a b z bothFlags else []) else [])
private theorem fresh_allowed {ws : List Nat} {z : Nat} (h : allowed full ws z=true) : z∉ws := by
  have := (Bool.and_eq_true_iff.mp h).2
  simpa [List.contains_iff_mem] using this
private theorem bank_mem {ws : List Nat} (mode : Bool) {a : Nat} (ha : a∈ws) : (a,mask mode a)∈bank mode ws :=
  List.mem_map.mpr ⟨a,ha,rfl⟩
theorem retain {s t : State} (member : t∈SixInputPrefix.children full s) (pos : Possible full target t) :
    t∈children s := by
  rcases List.mem_append.mp member with un|bi
  · apply List.mem_append_left
    by_cases zero : s.inv=0
    · simpa [zero] using un
    simp only [zero,ite_false] at un ⊢
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp un
    obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp hl
    apply List.mem_flatMap.mpr
    refine ⟨(a,mask ((s.inv-1)==0) a),bank_mem _ ha,?_⟩
    by_cases al : allowed full s.words (inverter full a)=true
    · simp only [al,ite_true] at h ⊢
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
      exact emit (List.mem_map.mpr ⟨k,hk,rfl⟩) ha ha (fresh_allowed al) pos
    · simp [al] at h
  · apply List.mem_append_right
    by_cases zero : s.bin=0
    · simpa [zero] using bi
    simp only [zero,ite_false] at bi ⊢
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp bi
    obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp hl
    obtain ⟨b,hb,h⟩ := List.mem_flatMap.mp h
    apply List.mem_flatMap.mpr
    refine ⟨(a,mask (s.inv==0) a),bank_mem _ ha,List.mem_flatMap.mpr ⟨(b,mask (s.inv==0) b),bank_mem _ hb,?_⟩⟩
    by_cases ord : b<a
    · simp only [ord,ite_true] at h ⊢
      obtain ⟨op,hop,h⟩ := List.mem_flatMap.mp h
      apply List.mem_flatMap.mpr
      refine ⟨op,hop,?_⟩
      by_cases al : allowed full s.words (gateOut full op a b)=true
      · simp only [al,ite_true] at h ⊢
        obtain ⟨ka,hka,h⟩ := List.mem_flatMap.mp h
        obtain ⟨kb,hkb,rfl⟩ := List.mem_map.mp h
        exact emit (List.mem_flatMap.mpr ⟨ka,hka,List.mem_map.mpr ⟨kb,hkb,rfl⟩⟩) ha hb (fresh_allowed al) pos
      · simp [al] at h
    · simp [ord] at h
theorem complete {s : State} (pos : Possible full target s) :
    doneAt target s=true ∨ ∃ t∈children s, Possible full target t := by
  rcases completeStep pos with done|⟨t,h,p⟩
  · exact Or.inl done
  · exact Or.inr ⟨t,retain h p,p⟩
end MorningSuffix.Fused
namespace SixInputCompact
open SixInputPrefix MorningSuffix Petersen1887.LiveSensitivity
def wordsFor (words : List Nat) (mask : Nat) : List Nat :=
  words.zipIdx.filterMap fun p => if mask.testBit p.2 then some p.1 else none
structure Codebook where
  lengths : List Nat
  symbols : Array Nat
def extractRows : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, v => v % 64 :: extractRows k (v/64)
def packedHint (s : State) (code : Nat) : Bool :=
  if code % 4 == 1 then
    Matrix.matrixClique s.words (wordsFor s.words (code/4)) s.bin
  else if code % 4 == 3 then
    Matrix.binateClique s.words (wordsFor s.words (code/4)) s.bin
  else
    let rs := extractRows (2*(2^s.inv)) (code/4)
    chainB full s.words (rs.headD 0) rs.tail && decide (2^s.inv ≤ successiveDrops target (rs.headD 0) rs.tail)
theorem packedHint_sound {s : State} {code : Nat} (pass : packedHint s code = true) : ¬Possible full target s := by
  unfold packedHint at pass
  split at pass
  · exact Matrix.matrixClique_sound pass
  · split at pass
    · exact Matrix.binateClique_sound pass
    · rintro ⟨b,u,_,ufit,run⟩
      obtain ⟨chain,high⟩ := Bool.and_eq_true_iff.mp pass
      have lo := of_decide_eq_true high
      have hi := checked_chain_bound run chain
      have le : 2^u ≤ 2^s.inv := Nat.pow_le_pow_right (by decide) ufit
      omega
def SafeN (bank : Nat → Option State) (first len : Nat) :=
  ∀ i, first ≤ i → i < first+len → ∀ t, bank i = some t → ¬Possible full target t
theorem appendSafe {bank start a b} (x : SafeN bank start a) (y : SafeN bank (start+a) b) : SafeN bank start (a+b) := by
  intro i lo hi
  by_cases cut : i < start+a
  · exact x i lo cut
  · exact y i (by omega) (by omega)
theorem noNext (i : Nat) (t : State) (h : (none : Option State) = some t) : ¬Possible full target t := by contradiction
def fieldsAt (pages : Array Nat) (width i : Nat) :=
  let word := pages[i / 16]?.getD 0
  (word >>> (width * (i % 16))) % (2^width)
end SixInputCompact

namespace SliceLib
open CircuitNormalization Petersen1887.LiveSensitivity SixInputPrefix MorningSuffix MorningSuffix.Matrix
instance (d a : Nat) : Decidable (Valid d a) := inferInstanceAs (Decidable (a &&& d = a))
instance (d a : Nat) : Decidable (Nonconstant d a) := inferInstanceAs (Decidable (a ≠ 0 ∧ a ≠ d))
def normD (d w : Nat) : Nat :=
  let a := w &&& d
  let b := d ^^^ a
  if Nat.ble a b then a else b
theorem normD_eq_ite (d w : Nat) :
    normD d w = if w &&& d ≤ d ^^^ (w &&& d) then w &&& d else d ^^^ (w &&& d) := by
  unfold normD
  by_cases h : w &&& d ≤ d ^^^ (w &&& d)
  · simp [h, Nat.ble_eq]
  · simp [h, Nat.ble_eq]
theorem valid_and (d w : Nat) : Valid d (w &&& d) := by
  simp [Valid, Nat.and_assoc, Nat.and_self]
theorem inverter_and (d w : Nat) : inverter d (w &&& d) = d ^^^ (w &&& d) := by
  simp [inverter, Nat.and_comm d (w &&& d), Nat.and_assoc, Nat.and_self]
theorem inverter_inv (d a : Nat) (va : Valid d a) : inverter d (inverter d a) = a := by
  apply Nat.eq_of_testBit_eq; intro i
  have h := congrArg (fun x => x.testBit i) va
  simp only [Valid, inverter, Nat.testBit_and, Nat.testBit_xor] at h ⊢
  cases h1 : d.testBit i <;> cases h2 : a.testBit i <;> simp_all
theorem normD_valid (d w : Nat) : Valid d (normD d w) := by
  rw [normD_eq_ite]; split
  · exact valid_and d w
  · rw [← inverter_and]; exact not_valid d (w &&& d)
theorem normD_eq_zero_iff (d w : Nat) : normD d w = 0 ↔ w &&& d = 0 ∨ w &&& d = d := by
  rw [normD_eq_ite]
  have hx : d ^^^ (w &&& d) = 0 ↔ w &&& d = d := by
    constructor
    · intro h
      apply Nat.eq_of_testBit_eq; intro i
      have hi := congrArg (fun x => x.testBit i) h
      clear h
      simp only [Nat.testBit_xor, Nat.testBit_and, Nat.zero_testBit] at hi
      cases h1 : d.testBit i <;> cases h2 : w.testBit i <;> simp_all
    · intro h; rw [h, Nat.xor_self]
  split
  · next h =>
    constructor
    · intro hz; exact Or.inl hz
    · rintro (hz | hd)
      · exact hz
      · rw [hd, Nat.xor_self] at h; omega
  · next h =>
    constructor
    · intro hz; exact Or.inr (hx.mp hz)
    · rintro (hz | hd)
      · rw [hz] at h; exact False.elim (h (Nat.zero_le _))
      · exact hx.mpr hd
theorem normD_nonconst (d w : Nat) : normD d w ≠ 0 ↔ Nonconstant d (w &&& d) := by
  rw [ne_eq, normD_eq_zero_iff, Nonconstant]; tauto
theorem normD_eq_or_inv (d w : Nat) : normD d w = w &&& d ∨ normD d w = inverter d (w &&& d) := by
  rw [normD_eq_ite, ← inverter_and]; split <;> simp
theorem normD_inverter (d a : Nat) (va : Valid d a) : normD d (inverter d a) = normD d a := by
  have ha : a &&& d = a := va
  have hi : inverter d a &&& d = inverter d a := not_valid d a
  have hinv_a : d ^^^ a = inverter d a := by rw [← ha, ← inverter_and, ha]
  have hinv_i : d ^^^ inverter d a = a := by rw [← hi, ← inverter_and, hi, inverter_inv d a va]
  rw [normD_eq_ite, normD_eq_ite]
  rw [hi, ha, hinv_i, hinv_a]
  split
  · next h1 =>
    split
    · next h2 => exact Nat.le_antisymm h1 h2
    · rfl
  · next h1 =>
    split
    · rfl
    · next h2 => omega
theorem normD_mask (d a : Nat) : normD d (a &&& d) = normD d a := by
  simp [normD_eq_ite, Nat.and_assoc, Nat.and_self]
theorem normD_idem (d a : Nat) : normD d (normD d a) = normD d a := by
  rcases normD_eq_or_inv d a with h | h
  · conv_lhs => rw [h]
    exact normD_mask d a
  · conv_lhs => rw [h]
    rw [normD_inverter d _ (valid_and d a), normD_mask]
theorem normD_sub_inv (D d a : Nat) (hd : Valid D d) :
    inverter D a &&& d = inverter d (a &&& d) := by
  apply Nat.eq_of_testBit_eq; intro i
  have h := congrArg (fun x => x.testBit i) hd
  simp only [Valid, inverter, Nat.testBit_and, Nat.testBit_xor] at h ⊢
  cases h1 : D.testBit i <;> cases h2 : d.testBit i <;> cases h3 : a.testBit i <;> simp_all
theorem gateOut_mask (D d : Nat) (c : Bool) (a b : Nat) (hd : Valid D d) :
    gateOut D c a b &&& d = gateOut d c (a &&& d) (b &&& d) := by
  apply Nat.eq_of_testBit_eq; intro i
  have h := congrArg (fun x => x.testBit i) hd
  cases c <;> simp only [Valid, gateOut, ite_true, ite_false, Nat.testBit_and, Nat.testBit_or] at h ⊢ <;>
    cases h1 : D.testBit i <;> cases h2 : d.testBit i <;> cases h3 : a.testBit i <;> cases h4 : b.testBit i <;> simp_all
inductive BinHist (d : Nat) (raw : List Nat) : Nat → List Nat → Prop
  | init : BinHist d raw 0 raw
  | unary {p bank a} : Read d bank a → BinHist d raw p bank → BinHist d raw p (inverter d a :: bank)
  | binary {p bank a b} (c : Bool) : Read d bank a → Read d bank b → BinHist d raw p bank →
      BinHist d raw (p + 1) (gateOut d c a b :: bank)
theorem BinHist.valid {d p : Nat} {raw bank : List Nat} (h : BinHist d raw p bank)
    (hr : ∀ x ∈ raw, Valid d x) : ∀ x ∈ bank, Valid d x := by
  induction h with
  | init => exact hr
  | unary _ _ ih =>
    intro x hx; rcases List.mem_cons.mp hx with rfl | hm
    · exact not_valid _ _
    · exact ih _ hm
  | binary _ _ _ _ ih =>
    intro x hx; rcases List.mem_cons.mp hx with rfl | hm
    · exact gate_valid _ _ _ _
    · exact ih _ hm
private theorem rebuild' {S : Finset Nat} {a z : Nat} (hz : z ∈ S) (ha : a ≠ z) :
    CircuitNormalization.optional ((S.erase z).erase a) (decide (a ∈ S)) a = S.erase z := by
  ext x
  by_cases i : a ∈ S
  · by_cases e : x = a
    · subst x; simp [CircuitNormalization.optional, i, ha]
    · simp [CircuitNormalization.optional, i, e]
  · have no : a ∉ S.erase z := fun hm => i (Finset.mem_of_mem_erase hm)
    simp [CircuitNormalization.optional, i, Finset.erase_eq_of_notMem no]
theorem pullBin_unary {d target a s : Nat} {bank : List Nat} {S : Finset Nat}
    (ra : Read d bank a) (contains : ∀ x ∈ S, x ∈ inverter d a :: bank)
    (nz : ∀ x ∈ S, Nonconstant d x) (run : BinRun d target s S) :
    ∃ q R, q ≤ s ∧ (∀ x ∈ R, x ∈ bank) ∧ (∀ x ∈ R, Nonconstant d x) ∧ BinRun d target q R := by
  let z := inverter d a
  by_cases old : z ∈ bank
  · exact ⟨s, S, le_rfl, fun x hx => (List.mem_cons.mp (contains x hx)).elim (fun e => e ▸ old) id, nz, run⟩
  by_cases active : z ∈ S
  · have useful := nz z active
    have prev (w : Nat) (hw : w ∈ S.erase z) : w ∈ bank :=
      (List.mem_cons.mp (contains w (Finset.mem_of_mem_erase hw))).resolve_left (Finset.mem_erase.mp hw).1
    have nna := inverter_const useful
    have ma := ra.old nna
    have az : a ≠ z := fun eq => old ((congrArg (· ∈ bank) eq).mp ma)
    let R := (S.erase z).erase a
    refine ⟨s, insert a R, le_rfl, ?_, ?_, ?_⟩
    · intro x hx; rcases Finset.mem_insert.mp hx with rfl | hi
      · exact ma
      · exact prev x (Finset.mem_of_mem_erase hi)
    · intro x hx; rcases Finset.mem_insert.mp hx with rfl | hi
      · exact nna
      · exact nz _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi))
    · refine BinRun.unary a (decide (a ∈ S)) (by simp [R]) (by simp [R, z, Ne.symm az]) useful ?_
      rw [show CircuitNormalization.optional R (decide (a ∈ S)) a = S.erase z from rebuild' active az, Finset.insert_erase active]
      exact run
  · exact ⟨s, S, le_rfl, fun x hx => (List.mem_cons.mp (contains x hx)).resolve_left (fun e => active (by change inverter d a ∈ S; rwa [← e])), nz, run⟩
theorem pullBin_binary {d target a b s : Nat} {c : Bool} {bank : List Nat} {S : Finset Nat}
    (all : ∀ x ∈ bank, Valid d x) (ra : Read d bank a) (rb : Read d bank b)
    (contains : ∀ x ∈ S, x ∈ gateOut d c a b :: bank)
    (nz : ∀ x ∈ S, Nonconstant d x) (run : BinRun d target s S) :
    ∃ q R, q ≤ s + 1 ∧ (∀ x ∈ R, x ∈ bank) ∧ (∀ x ∈ R, Nonconstant d x) ∧ BinRun d target q R := by
  let r := gateOut d c a b
  by_cases old : r ∈ bank
  · exact ⟨s, S, by omega, fun x hx => (List.mem_cons.mp (contains x hx)).elim (fun e => e ▸ old) id, nz, run⟩
  by_cases active : r ∈ S
  · have useful := nz r active
    have prev (w : Nat) (hw : w ∈ S.erase r) : w ∈ bank :=
      (List.mem_cons.mp (contains w (Finset.mem_of_mem_erase hw))).resolve_left (Finset.mem_erase.mp hw).1
    have va := ra.valid all; have vb := rb.valid all
    have clean : ¬ (a = 0 ∨ a = d ∨ b = 0 ∨ b = d ∨ a = b) := by
      intro hs; rcases gate_simplify c va vb useful hs with eq | eq
      · have na : Nonconstant d a := by rwa [← eq]
        exact old (show gateOut d c a b ∈ bank by rw [eq]; exact ra.old na)
      · have nb : Nonconstant d b := by rwa [← eq]
        exact old (show gateOut d c a b ∈ bank by rw [eq]; exact rb.old nb)
    push Not at clean
    have ma := ra.old ⟨clean.1, clean.2.1⟩
    have mb := rb.old ⟨clean.2.2.1, clean.2.2.2.1⟩
    have an : a ≠ r := fun eq => old ((congrArg (· ∈ bank) eq).mp ma)
    have bn : b ≠ r := fun eq => old ((congrArg (· ∈ bank) eq).mp mb)
    let R := ((S.erase r).erase a).erase b
    refine ⟨s + 1, insert a (insert b R), le_rfl, ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hm
      · exact ma
      rcases Finset.mem_insert.mp hm with rfl | hm
      · exact mb
      exact prev _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hm
      · exact ⟨clean.1, clean.2.1⟩
      rcases Finset.mem_insert.mp hm with rfl | hm
      · exact ⟨clean.2.2.1, clean.2.2.2.1⟩
      exact nz _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm)))
    · refine BinRun.binary a b c (decide (a ∈ S)) (decide (b ∈ S))
        clean.2.2.2.2 (by simp [R]) (by simp [R]) (by simp [R, r, Ne.symm an, Ne.symm bn]) useful ?_
      have restoreB : CircuitNormalization.optional R (decide (b ∈ S)) b = (S.erase r).erase a := by
        by_cases hb : b ∈ S
        · have hb' : b ∈ (S.erase r).erase a :=
            Finset.mem_erase.mpr ⟨Ne.symm clean.2.2.2.2, Finset.mem_erase.mpr ⟨bn, hb⟩⟩
          rw [CircuitNormalization.optional, if_pos (by simpa only [decide_eq_true_eq] using hb)]
          exact Finset.insert_erase hb'
        · have absent : b ∉ (S.erase r).erase a := fun hm => hb (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))
          simp [CircuitNormalization.optional, hb, R, Finset.erase_eq_of_notMem absent]
      rw [restoreB, rebuild' active an, Finset.insert_erase active]
      exact run
  · exact ⟨s, S, by omega, fun x hx => (List.mem_cons.mp (contains x hx)).resolve_left (fun e => active (by change gateOut d c a b ∈ S; rwa [← e])), nz, run⟩
theorem BinHist.reduce {d p s out : Nat} {raw bank : List Nat} {S : Finset Nat}
    (h : BinHist d raw p bank) (hr : ∀ x ∈ raw, Valid d x)
    (active : ∀ x ∈ S, x ∈ bank) (nt : ∀ x ∈ S, Nonconstant d x)
    (run : BinRun d out s S) :
    ∃ q R, q ≤ p + s ∧ (∀ x ∈ R, x ∈ raw) ∧ (∀ x ∈ R, Nonconstant d x) ∧ BinRun d out q R := by
  induction h generalizing s S with
  | init => exact ⟨s, S, by simp, active, nt, run⟩
  | unary ra prev ih =>
    obtain ⟨q, R, hq, hs, hnt, r'⟩ := pullBin_unary ra active nt run
    obtain ⟨r, T, hr', hsub, hnt', rf⟩ := ih hs hnt r'
    exact ⟨r, T, by omega, hsub, hnt', rf⟩
  | binary c ra rb prev ih =>
    obtain ⟨q, R, hq, hs, hnt, r'⟩ := pullBin_binary (prev.valid hr) ra rb active nt run
    obtain ⟨r, T, hr', hsub, hnt', rf⟩ := ih hs hnt r'
    exact ⟨r, T, by omega, hsub, hnt', rf⟩
theorem BinHist.add_invs (d : Nat) (xs : List Nat) :
    ∃ bk, BinHist d xs 0 bk ∧ ∀ y ∈ xs, y ∈ bk ∧ inverter d y ∈ bk := by
  have aux : ∀ (ys : List Nat) (bk : List Nat), BinHist d xs 0 bk → (∀ y ∈ ys, y ∈ bk) →
      ∃ bk', BinHist d xs 0 bk' ∧ (∀ x ∈ bk, x ∈ bk') ∧ (∀ y ∈ ys, y ∈ bk' ∧ inverter d y ∈ bk') := by
    intro ys; induction ys with
    | nil => intro bk hb _; exact ⟨bk, hb, fun _ h => h, by simp⟩
    | cons y ys ih =>
      intro bk hb hy
      have hb1 : BinHist d xs 0 (inverter d y :: bk) := BinHist.unary (.mem (hy y (List.mem_cons_self ..))) hb
      obtain ⟨bk', hb', hsub', hall⟩ := ih _ hb1 (fun z hz => List.mem_cons_of_mem _ (hy z (List.mem_cons_of_mem _ hz)))
      refine ⟨bk', hb', fun x hx => hsub' _ (List.mem_cons_of_mem _ hx), fun z hz => ?_⟩
      rcases List.mem_cons.mp hz with rfl | hzt
      · exact ⟨hsub' _ (List.mem_cons_of_mem _ (hy z (List.mem_cons_self ..))), hsub' _ (List.mem_cons_self ..)⟩
      · exact hall z hzt
  obtain ⟨bk', hb', _, hall⟩ := aux xs xs BinHist.init (fun _ h => h)
  exact ⟨bk', hb', hall⟩
def constCount (d : Nat) (S : Finset Nat) : Nat :=
  (S.filter (fun w => decide (normD d w = 0))).card
private theorem constCount_insert {d a : Nat} {S : Finset Nat} (ha : a ∉ S) :
    constCount d (insert a S) = constCount d S + if normD d a = 0 then 1 else 0 := by
  unfold constCount; rw [Finset.filter_insert]
  split
  · next h => have h0 : normD d a = 0 := of_decide_eq_true h; rw [if_pos h0, Finset.card_insert_of_notMem (by simp [ha])]
  · next h => have h0 : normD d a ≠ 0 := fun e => h (decide_eq_true e); rw [if_neg h0, Nat.add_zero]
private theorem constCount_opt {d a : Nat} {S : Finset Nat} {k : Bool} (ha : a ∉ S) :
    constCount d (CircuitNormalization.optional S k a) = constCount d S + if k = true ∧ normD d a = 0 then 1 else 0 := by
  cases k <;> simp [CircuitNormalization.optional, constCount_insert, ha]
theorem binRun_restrict {D out d b : Nat} {S : Finset Nat} (run : BinRun D out b S)
    (hd : Valid D d) (hnt : Nonconstant d (out &&& d))
    {raw bank : List Nat} {p : Nat} (hr : ∀ x ∈ raw, Valid d x) (hh : BinHist d raw p bank)
    (hcov : ∀ w ∈ S, normD d w = 0 ∨ w &&& d ∈ bank ∨ inverter d (w &&& d) ∈ bank) :
    ∃ q R, q + constCount d S ≤ p + b ∧ (∀ x ∈ R, x ∈ raw) ∧
      (∀ x ∈ R, Nonconstant d x) ∧ BinRun d (out &&& d) q R := by
  induction run generalizing p bank with
  | done =>
    have hnz : normD d out ≠ 0 := (normD_nonconst d out).mpr hnt
    have hcc : constCount d {out} = 0 := by unfold constCount; simp [hnz]
    rcases hcov out (Finset.mem_singleton_self _) with hz | hm | hmi
    · exact (hnz hz).elim
    · obtain ⟨q, R, hq, hsub, hntR, rf⟩ := hh.reduce hr
        (fun x hx => by rw [Finset.mem_singleton.mp hx]; exact hm)
        (fun x hx => by rw [Finset.mem_singleton.mp hx]; exact hnt) BinRun.done
      exact ⟨q, R, by omega, hsub, hntR, rf⟩
    · have hh2 : BinHist d raw p (inverter d (inverter d (out &&& d)) :: bank) :=
        BinHist.unary (.mem hmi) hh
      rw [inverter_inv d _ (valid_and d out)] at hh2
      obtain ⟨q, R, hq, hsub, hntR, rf⟩ := hh2.reduce hr
        (fun x hx => by rw [Finset.mem_singleton.mp hx]; exact List.mem_cons_self ..)
        (fun x hx => by rw [Finset.mem_singleton.mp hx]; exact hnt) BinRun.done
      exact ⟨q, R, by omega, hsub, hntR, rf⟩
  | @unary b tail a keep an fresh useful child ih =>
    let z := inverter D a
    have hzd : z &&& d = inverter d (a &&& d) := normD_sub_inv D d a hd
    have hnz_eq : normD d z = normD d a := by
      rw [← normD_mask d z, hzd, normD_inverter d (a &&& d) (valid_and d a), normD_mask]
    have hcov' : ∀ w ∈ insert z (CircuitNormalization.optional tail keep a), normD d w = 0 ∨ w &&& d ∈ bank ∨ inverter d (w &&& d) ∈ bank := by
      intro w hw; rcases Finset.mem_insert.mp hw with rfl | hm
      · rcases hcov a (Finset.mem_insert_self _ _) with hz | hm | hmi
        · exact Or.inl (hnz_eq.trans hz)
        · exact Or.inr (Or.inr (by rw [hzd, inverter_inv d _ (valid_and d a)]; exact hm))
        · exact Or.inr (Or.inl (by rw [hzd]; exact hmi))
      · apply hcov w; cases keep <;> simp_all [CircuitNormalization.optional]
    obtain ⟨q, R, hq, hsub, hntR, rf⟩ := ih hh hcov'
    have hz_not : inverter D a ∉ CircuitNormalization.optional tail keep a := by
      intro hm; apply fresh; cases keep
      · exact Finset.mem_insert_of_mem (by simpa [CircuitNormalization.optional] using hm)
      · simpa [CircuitNormalization.optional] using hm
    have hc1 := constCount_insert (d := d) an
    have hc2 := constCount_insert (d := d) hz_not
    have hc3 := constCount_opt (d := d) (k := keep) an
    change normD d (inverter D a) = normD d a at hnz_eq
    rw [hnz_eq] at hc2
    refine ⟨q, R, ?_, hsub, hntR, rf⟩
    by_cases h0 : normD d a = 0 <;> cases keep <;> simp only [h0, ite_true, ite_false, true_and, false_and, Bool.false_eq_true] at hc1 hc2 hc3 <;> omega
  | @binary n tail a bw c ka kb ab an bn fresh useful child ih =>
    let z := gateOut D c a bw
    have hzd : z &&& d = gateOut d c (a &&& d) (bw &&& d) := gateOut_mask D d c a bw hd
    have hz_not : gateOut D c a bw ∉ CircuitNormalization.optional (CircuitNormalization.optional tail kb bw) ka a := by
      intro hm; apply fresh
      cases ka <;> cases kb <;> simp only [CircuitNormalization.optional, ite_true, ite_false, Bool.false_eq_true, Finset.mem_insert] at hm ⊢ <;> tauto
    have ha_not : a ∉ CircuitNormalization.optional tail kb bw := by cases kb <;> simp [CircuitNormalization.optional, an, ab]
    have hc_old1 := constCount_insert (d := d) (show a ∉ insert bw tail by simp [ab, an])
    have hc_old2 := constCount_insert (d := d) bn
    have hc_new1 := constCount_insert (d := d) hz_not
    have hc_new2 := constCount_opt (d := d) (k := ka) ha_not
    have hc_new3 := constCount_opt (d := d) (k := kb) bn
    have hmem_old : ∀ w ∈ CircuitNormalization.optional (CircuitNormalization.optional tail kb bw) ka a, w ∈ insert a (insert bw tail) := by
      intro w hw; cases ka <;> cases kb <;> simp only [CircuitNormalization.optional, ite_true, ite_false, Bool.false_eq_true, Finset.mem_insert] at hw ⊢ <;> tauto
    by_cases hz0 : normD d (gateOut D c a bw) = 0
    · have hcov' : ∀ w ∈ insert z (CircuitNormalization.optional (CircuitNormalization.optional tail kb bw) ka a),
          normD d w = 0 ∨ w &&& d ∈ bank ∨ inverter d (w &&& d) ∈ bank := by
        intro w hw; rcases Finset.mem_insert.mp hw with rfl | hm
        · exact Or.inl hz0
        · exact hcov w (hmem_old w hm)
      obtain ⟨q, R, hq, hsub, hntR, rf⟩ := ih hh hcov'
      refine ⟨q, R, ?_, hsub, hntR, rf⟩
      by_cases ha0 : normD d a = 0 <;> by_cases hb0 : normD d bw = 0 <;>
        cases ka <;> cases kb <;>
        simp only [hz0, ha0, hb0, ite_true, ite_false, true_and, false_and, Bool.false_eq_true] at hc_old1 hc_old2 hc_new1 hc_new2 hc_new3 <;> omega
    · have hntz : Nonconstant d (gateOut d c (a &&& d) (bw &&& d)) := by
        rw [← hzd]; exact (normD_nonconst d z).mp hz0
      by_cases hab0 : normD d a = 0 ∨ normD d bw = 0
      · have hsimp : a &&& d = 0 ∨ a &&& d = d ∨ bw &&& d = 0 ∨ bw &&& d = d ∨ a &&& d = bw &&& d := by
          rcases hab0 with ha0 | hb0
          · rcases (normD_eq_zero_iff d a).mp ha0 with h | h <;> simp [h]
          · rcases (normD_eq_zero_iff d bw).mp hb0 with h | h <;> simp [h]
        have hnot_both : ¬ (normD d a = 0 ∧ normD d bw = 0) := by
          rintro ⟨ha0, hb0⟩
          rcases (normD_eq_zero_iff d a).mp ha0 with ha | ha <;>
            rcases (normD_eq_zero_iff d bw).mp hb0 with hb | hb <;>
            cases c <;> simp [gateOut, Nonconstant, ha, hb, Nat.and_self, Nat.or_self] at hntz
        have heq := gate_simplify c (valid_and d a) (valid_and d bw) hntz hsimp
        have hcov' : ∀ w ∈ insert z (CircuitNormalization.optional (CircuitNormalization.optional tail kb bw) ka a),
            normD d w = 0 ∨ w &&& d ∈ bank ∨ inverter d (w &&& d) ∈ bank := by
          intro w hw; rcases Finset.mem_insert.mp hw with rfl | hm
          · rcases heq with eq | eq
            · have := hcov a (Finset.mem_insert_self _ _)
              rw [hzd, eq]
              rcases this with ha0 | h1 | h2
              · exact (hz0 ((normD_mask d z).symm.trans (by rw [hzd, eq, normD_mask]; exact ha0))).elim
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr h2)
            · have := hcov bw (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
              rw [hzd, eq]
              rcases this with hb0 | h1 | h2
              · exact (hz0 ((normD_mask d z).symm.trans (by rw [hzd, eq, normD_mask]; exact hb0))).elim
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr h2)
          · exact hcov w (hmem_old w hm)
        obtain ⟨q, R, hq, hsub, hntR, rf⟩ := ih hh hcov'
        refine ⟨q, R, ?_, hsub, hntR, rf⟩
        by_cases ha0 : normD d a = 0 <;> by_cases hb0 : normD d bw = 0
        · exact (hnot_both ⟨ha0, hb0⟩).elim
        · cases ka <;> cases kb <;>
            simp only [hz0, ha0, hb0, ite_true, ite_false, true_and, false_and, Bool.false_eq_true] at hc_old1 hc_old2 hc_new1 hc_new2 hc_new3 <;> omega
        · cases ka <;> cases kb <;>
            simp only [hz0, ha0, hb0, ite_true, ite_false, true_and, false_and, Bool.false_eq_true] at hc_old1 hc_old2 hc_new1 hc_new2 hc_new3 <;> omega
        · exact (hab0.elim ha0 hb0).elim
      · push Not at hab0
        obtain ⟨ha0, hb0⟩ := hab0
        have ha_cov := (hcov a (Finset.mem_insert_self _ _)).resolve_left ha0
        have hb_cov := (hcov bw (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))).resolve_left hb0
        have step1 : ∃ bank1, BinHist d raw p bank1 ∧ (∀ x ∈ bank, x ∈ bank1) ∧ (a &&& d ∈ bank1) := by
          rcases ha_cov with hm | hmi
          · exact ⟨bank, hh, fun _ h => h, hm⟩
          · refine ⟨(a &&& d) :: bank, ?_, fun _ h => List.mem_cons_of_mem _ h, List.mem_cons_self ..⟩
            simpa [inverter_inv d _ (valid_and d a)] using BinHist.unary (.mem hmi) hh
        obtain ⟨bank1, hh1, hsub1, ha1⟩ := step1
        have step2 : ∃ bank2, BinHist d raw p bank2 ∧ (∀ x ∈ bank1, x ∈ bank2) ∧ (bw &&& d ∈ bank2) := by
          rcases hb_cov with hm | hmi
          · exact ⟨bank1, hh1, fun _ h => h, hsub1 _ hm⟩
          · refine ⟨(bw &&& d) :: bank1, ?_, fun _ h => List.mem_cons_of_mem _ h, List.mem_cons_self ..⟩
            simpa [inverter_inv d _ (valid_and d bw)] using BinHist.unary (.mem (hsub1 _ hmi)) hh1
        obtain ⟨bank2, hh2, hsub2, hb2⟩ := step2
        have hh3 : BinHist d raw (p + 1) (gateOut d c (a &&& d) (bw &&& d) :: bank2) :=
          BinHist.binary c (.mem (hsub2 _ ha1)) (.mem hb2) hh2
        have hcov' : ∀ w ∈ insert z (CircuitNormalization.optional (CircuitNormalization.optional tail kb bw) ka a),
            normD d w = 0 ∨ w &&& d ∈ (gateOut d c (a &&& d) (bw &&& d) :: bank2) ∨
            inverter d (w &&& d) ∈ (gateOut d c (a &&& d) (bw &&& d) :: bank2) := by
          intro w hw; rcases Finset.mem_insert.mp hw with rfl | hm
          · exact Or.inr (Or.inl (by rw [hzd]; exact List.mem_cons_self ..))
          · rcases hcov w (hmem_old w hm) with h0 | h1 | h2
            · exact Or.inl h0
            · exact Or.inr (Or.inl (List.mem_cons_of_mem _ (hsub2 _ (hsub1 _ h1))))
            · exact Or.inr (Or.inr (List.mem_cons_of_mem _ (hsub2 _ (hsub1 _ h2))))
        obtain ⟨q, R, hq, hsub, hntR, rf⟩ := ih hh3 hcov'
        refine ⟨q, R, ?_, hsub, hntR, rf⟩
        cases ka <;> cases kb <;>
          simp only [hz0, ha0, hb0, ite_true, ite_false, true_and, false_and, Bool.false_eq_true] at hc_old1 hc_old2 hc_new1 hc_new2 hc_new3 <;> omega
def bopD (d o a b : Nat) : Nat :=
  normD d (if o == 0 then a &&& b else if o == 1 then a ||| b else if o == 2 then a &&& (d ^^^ b) else (d ^^^ a) &&& b)
private theorem bopD_hist {d o a b p : Nat} {raw bank : List Nat}
    (hr : ∀ x ∈ raw, Valid d x) (hh : BinHist d raw p bank)
    (ha : a ∈ bank ∨ a = 0 ∨ a = d) (hb : b ∈ bank ∨ b = 0 ∨ b = d) :
    ∃ bank', BinHist d raw (p + 1) bank' ∧ (∀ x ∈ bank, x ∈ bank') ∧
      (bopD d o a b ∈ bank' ∨ inverter d (bopD d o a b) ∈ bank') := by
  have toR : ∀ {x bk}, (x ∈ bk ∨ x = 0 ∨ x = d) → Read d bk x := by
    intro x bk hx; rcases hx with h | rfl | rfl
    · exact .mem h
    · exact .zero
    · exact .full
  have mkInv (x : Nat) (bk : List Nat) (h1 : BinHist d raw p bk) (rx : Read d bk x) :
      ∃ bk', BinHist d raw p bk' ∧ (∀ y ∈ bk, y ∈ bk') ∧ Read d bk' (inverter d x) :=
    ⟨inverter d x :: bk, BinHist.unary rx h1, fun _ h => List.mem_cons_of_mem _ h, .mem (List.mem_cons_self ..)⟩
  have finish (z : Nat) (bk : List Nat) (h1 : BinHist d raw (p + 1) bk) (hz : z ∈ bk) (hsub : ∀ x ∈ bank, x ∈ bk)
      (hzd : Valid d z) :
      ∃ bank', BinHist d raw (p + 1) bank' ∧ (∀ x ∈ bank, x ∈ bank') ∧
        (normD d z ∈ bank' ∨ inverter d (normD d z) ∈ bank') := by
    refine ⟨bk, h1, hsub, ?_⟩
    rcases normD_eq_or_inv d z with heq | heq
    · left; rw [heq, hzd]; exact hz
    · right; rw [heq, inverter_inv d _ (valid_and d z), hzd]; exact hz
  have va := (toR ha).valid (hh.valid hr)
  have vb := (toR hb).valid (hh.valid hr)
  by_cases h0 : (o == 0) = true
  · have hbop : bopD d o a b = normD d (a &&& b) := by simp [bopD, h0]
    rw [hbop]
    have h1 := BinHist.binary true (toR ha) (toR hb) hh
    have hge : gateOut d true a b = (a &&& b) &&& d := rfl
    rw [← normD_mask d (a &&& b), ← hge]
    exact finish _ _ h1 (List.mem_cons_self ..) (fun _ h => List.mem_cons_of_mem _ h) (gate_valid d a b true)
  · by_cases h1 : (o == 1) = true
    · have hbop : bopD d o a b = normD d (a ||| b) := by simp [bopD, h0, h1]
      rw [hbop]
      have hh1 := BinHist.binary false (toR ha) (toR hb) hh
      have hge : gateOut d false a b = (a ||| b) &&& d := rfl
      rw [← normD_mask d (a ||| b), ← hge]
      exact finish _ _ hh1 (List.mem_cons_self ..) (fun _ h => List.mem_cons_of_mem _ h) (gate_valid d a b false)
    · by_cases h2 : (o == 2) = true
      · have hbop : bopD d o a b = normD d (a &&& (d ^^^ b)) := by simp [bopD, h0, h1, h2]
        rw [hbop]
        obtain ⟨bk1, hh1, hsub1, rib⟩ := mkInv b bank hh (toR hb)
        have ra1 : Read d bk1 a := by
          rcases ha with h | rfl | rfl
          · exact .mem (hsub1 _ h)
          · exact .zero
          · exact .full
        have hh2 := BinHist.binary true ra1 rib hh1
        have heq : (a &&& (d ^^^ b)) &&& d = gateOut d true a (inverter d b) := by
          apply Nat.eq_of_testBit_eq; intro i
          have hvb := congrArg (fun x => x.testBit i) vb
          simp only [Valid, gateOut, inverter, ite_true, Nat.testBit_and, Nat.testBit_xor] at hvb ⊢
          cases h1 : d.testBit i <;> cases h2 : a.testBit i <;> cases h3 : b.testBit i <;> simp_all
        rw [← normD_mask d (a &&& (d ^^^ b)), heq]
        exact finish _ _ hh2 (List.mem_cons_self ..)
          (fun _ h => List.mem_cons_of_mem _ (hsub1 _ h)) (gate_valid d a (inverter d b) true)
      · have hbop : bopD d o a b = normD d ((d ^^^ a) &&& b) := by simp [bopD, h0, h1, h2]
        rw [hbop]
        obtain ⟨bk1, hh1, hsub1, ria⟩ := mkInv a bank hh (toR ha)
        have rb1 : Read d bk1 b := by
          rcases hb with h | rfl | rfl
          · exact .mem (hsub1 _ h)
          · exact .zero
          · exact .full
        have hh2 := BinHist.binary true ria rb1 hh1
        have heq : ((d ^^^ a) &&& b) &&& d = gateOut d true (inverter d a) b := by
          apply Nat.eq_of_testBit_eq; intro i
          have hva := congrArg (fun x => x.testBit i) va
          simp only [Valid, gateOut, inverter, ite_true, Nat.testBit_and, Nat.testBit_xor] at hva ⊢
          cases h1 : d.testBit i <;> cases h2 : a.testBit i <;> cases h3 : b.testBit i <;> simp_all
        rw [← normD_mask d ((d ^^^ a) &&& b), heq]
        exact finish _ _ hh2 (List.mem_cons_self ..)
          (fun _ h => List.mem_cons_of_mem _ (hsub1 _ h)) (gate_valid d (inverter d a) b true)
def mkPoolD (d : Nat) (base : List Nat) (ops : List (Nat × Nat × Nat)) : List Nat :=
  ops.foldl (fun p t => p ++ [bopD d t.1 (p.getD t.2.1 0) (p.getD t.2.2 0)]) base
theorem mkPoolD_hist (d : Nat) (raw : List Nat) (hr : ∀ x ∈ raw, Valid d x) (ops : List (Nat × Nat × Nat)) :
    ∀ (base : List Nat) (p : Nat) (bank : List Nat),
      BinHist d raw p bank → (∀ w ∈ base, w ∈ bank ∨ w = 0 ∨ w = d) →
      ∃ bank', BinHist d raw (p + ops.length) bank' ∧
        (∀ w ∈ mkPoolD d base ops, w ∈ bank' ∨ inverter d w ∈ bank' ∨ w = 0 ∨ w = d) := by
  induction ops with
  | nil =>
    intro base p bank hh hcov
    refine ⟨bank, by simpa using hh, fun w hw => ?_⟩
    rcases hcov w hw with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  | cons t ops ih =>
    intro base p bank hh hcov
    have get_cov : ∀ idx, base.getD idx 0 ∈ bank ∨ base.getD idx 0 = 0 ∨ base.getD idx 0 = d := by
      intro idx
      by_cases hi : idx < base.length
      · rw [List.getD_eq_getElem _ _ hi]; exact hcov _ (List.getElem_mem _)
      · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inr (Or.inl rfl)
    obtain ⟨bk1, hh1, hsub1, hz⟩ := bopD_hist (o := t.1) hr hh (get_cov t.2.1) (get_cov t.2.2)
    have step : ∃ bk2, BinHist d raw (p + 1) bk2 ∧ (∀ x ∈ bk1, x ∈ bk2) ∧ bopD d t.1 (base.getD t.2.1 0) (base.getD t.2.2 0) ∈ bk2 := by
      rcases hz with h | hi
      · exact ⟨bk1, hh1, fun _ h => h, h⟩
      · refine ⟨bopD d t.1 (base.getD t.2.1 0) (base.getD t.2.2 0) :: bk1, ?_, fun _ h => List.mem_cons_of_mem _ h, List.mem_cons_self ..⟩
        have hu := BinHist.unary (.mem hi) hh1
        have vbop : Valid d (bopD d t.1 (base.getD t.2.1 0) (base.getD t.2.2 0)) := normD_valid d _
        rw [inverter_inv d _ vbop] at hu
        exact hu
    obtain ⟨bk2, hh2, hsub2, hzb⟩ := step
    have hcov2 : ∀ w ∈ base ++ [bopD d t.1 (base.getD t.2.1 0) (base.getD t.2.2 0)], w ∈ bk2 ∨ w = 0 ∨ w = d := by
      intro w hw; rcases List.mem_append.mp hw with h | h
      · rcases hcov w h with hb | h0 | hd'
        · exact Or.inl (hsub2 _ (hsub1 _ hb))
        · exact Or.inr (Or.inl h0)
        · exact Or.inr (Or.inr hd')
      · rw [List.mem_singleton.mp h]; exact Or.inl hzb
    obtain ⟨bk3, hh3, hcov3⟩ := ih (base ++ [bopD d t.1 (base.getD t.2.1 0) (base.getD t.2.2 0)]) (p + 1) bk2 hh2 hcov2
    refine ⟨bk3, ?_, hcov3⟩
    simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using hh3
def SliceLB (d : Nat) (raw : List Nat) (L : Nat) : Prop :=
  Valid full d ∧ Nonconstant d (target &&& d) ∧ (∀ x ∈ raw, Valid d x) ∧
  ∀ q R, (∀ x ∈ R, x ∈ raw) → (∀ x ∈ R, Nonconstant d x) →
    (BinRun d (target &&& d) q R ∨ BinRun d (inverter d (target &&& d)) q R) → L ≤ q
structure SliceCut where
  d : Nat
  L : Nat
  p : Nat
  pool : List Nat
def SliceCutOK (sc : SliceCut) : Prop :=
  ∃ raw, SliceLB sc.d raw sc.L ∧ ∃ bank, BinHist sc.d raw sc.p bank ∧
    (∀ w ∈ sc.pool, w ∈ bank ∨ inverter sc.d w ∈ bank ∨ w = 0 ∨ w = sc.d)
def mkSC (d L : Nat) (raw : List Nat) (ops : List (Nat × Nat × Nat)) : SliceCut :=
  ⟨d, L, ops.length, mkPoolD d (raw.map (normD d)) ops⟩
theorem mkSliceCutOK {d L : Nat} {raw : List Nat} (hlb : SliceLB d raw L) (ops : List (Nat × Nat × Nat)) :
    SliceCutOK (mkSC d L raw ops) := by
  unfold mkSC
  refine ⟨raw, hlb, ?_⟩
  obtain ⟨bk0, hh0, hall0⟩ := BinHist.add_invs d raw
  have hcov0 : ∀ w ∈ raw.map (normD d), w ∈ bk0 ∨ w = 0 ∨ w = d := by
    intro w hw; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
    have vx := hlb.2.2.1 x hx
    rcases normD_eq_or_inv d x with heq | heq
    · left; rw [heq, vx]; exact (hall0 x hx).1
    · left; rw [heq, vx]; exact (hall0 x hx).2
  obtain ⟨bk', hh', hcov'⟩ := mkPoolD_hist d raw hlb.2.2.1 ops (raw.map (normD d)) 0 bk0 hh0 hcov0
  exact ⟨bk', by simpa using hh', hcov'⟩
theorem mkSliceCutOK' {d L : Nat} {raw pool : List Nat} (hlb : SliceLB d raw L) (ops : List (Nat × Nat × Nat))
    (heq : mkPoolD d (raw.map (normD d)) ops = pool) : SliceCutOK ⟨d, L, ops.length, pool⟩ := by
  rw [← heq]; exact mkSliceCutOK hlb ops
def sliceScan (d : Nat) (pool : List Nat) (prev : Nat) : List Nat → Option Nat
  | [] => some 0
  | w :: ws =>
    if Nat.blt prev w then
      let nw := normD d w
      if nw == 0 then
        match sliceScan d pool w ws with
        | some c => some (c + 1)
        | none => none
      else if pool.contains nw then sliceScan d pool w ws
      else none
    else none
private theorem sliceScan_ok {d prev c : Nat} {pool ws : List Nat}
    (h : sliceScan d pool prev ws = some c) :
    (∀ w ∈ ws, prev < w) ∧ ws.Nodup ∧
    (∀ w ∈ ws, normD d w = 0 ∨ normD d w ∈ pool) ∧
    (ws.filter (fun w => normD d w == 0)).length = c := by
  induction ws generalizing prev c with
  | nil =>
    simp only [sliceScan, Option.some.injEq] at h
    subst h; simp
  | cons w ws ih =>
    simp only [sliceScan] at h
    by_cases hlt : Nat.blt prev w = true
    · simp only [hlt, ite_true] at h
      have hpw : prev < w := Nat.blt_eq.mp hlt
      by_cases hz : (normD d w == 0) = true
      · simp only [hz, ite_true] at h
        cases hs : sliceScan d pool w ws with
        | none => simp [hs] at h
        | some c' =>
          simp only [hs, Option.some.injEq] at h
          rw [← h]
          obtain ⟨hgt, hnd, hall, hlen⟩ := ih hs
          refine ⟨fun u hu => by rcases List.mem_cons.mp hu with rfl | ht; exact hpw; exact Nat.lt_trans hpw (hgt u ht),
            List.nodup_cons.mpr ⟨fun hw => Nat.lt_irrefl w (hgt w hw), hnd⟩,
            fun u hu => by rcases List.mem_cons.mp hu with rfl | ht; exact Or.inl (beq_iff_eq.mp hz); exact hall u ht,
            by simp [hz, hlen]⟩
      · simp only [hz, ite_false] at h
        by_cases hmem : pool.contains (normD d w) = true
        · simp only [hmem, ite_true] at h
          obtain ⟨hgt, hnd, hall, hlen⟩ := ih h
          refine ⟨fun u hu => by rcases List.mem_cons.mp hu with rfl | ht; exact hpw; exact Nat.lt_trans hpw (hgt u ht),
            List.nodup_cons.mpr ⟨fun hw => Nat.lt_irrefl w (hgt w hw), hnd⟩,
            fun u hu => by rcases List.mem_cons.mp hu with rfl | ht; exact Or.inr (List.contains_iff_mem.mp hmem); exact hall u ht,
            by simp [hz, hlen]⟩
        · simp only [hmem, ite_false] at h; cases h
    · simp only [hlt, ite_false] at h; cases h
def sliceCutCheck (sc : SliceCut) (s : State) : Bool :=
  match sliceScan sc.d sc.pool 0 s.words with
  | none => false
  | some cc => Nat.blt (sc.p + s.bin) (sc.L + cc)
theorem sliceCut_sound {sc : SliceCut} (hok : SliceCutOK sc) {s : State}
    (pass : sliceCutCheck sc s = true) : ¬ Possible full target s := by
  unfold sliceCutCheck at pass
  cases hsc : sliceScan sc.d sc.pool 0 s.words with
  | none => simp [hsc] at pass
  | some cc =>
    simp only [hsc] at pass
    have hlt : sc.p + s.bin < sc.L + cc := Nat.blt_eq.mp pass
    obtain ⟨_, nd, hall, hclen⟩ := sliceScan_ok hsc
    obtain ⟨raw, ⟨hd, hnt, hr, hlb⟩, bank, hh, hbcov⟩ := hok
    rintro ⟨b, u, hb, _, run⟩
    have hcov : ∀ w ∈ s.words.toFinset, normD sc.d w = 0 ∨ w &&& sc.d ∈ bank ∨ inverter sc.d (w &&& sc.d) ∈ bank := by
      intro w hw
      rcases hall w (List.mem_toFinset.mp hw) with hz | hmem
      · exact Or.inl hz
      · rcases hbcov _ hmem with hm | hmi | h0 | hd'
        · rcases normD_eq_or_inv sc.d w with heq | heq
          · exact Or.inr (Or.inl (heq ▸ hm))
          · exact Or.inr (Or.inr (heq ▸ hm))
        · rcases normD_eq_or_inv sc.d w with heq | heq
          · exact Or.inr (Or.inr (heq ▸ hmi))
          · exact Or.inr (Or.inl (by rw [heq, inverter_inv sc.d _ (valid_and sc.d w)] at hmi; exact hmi))
        · exact Or.inl h0
        · exact Or.inl (by
            rcases normD_eq_or_inv sc.d w with heq | heq
            · exact (normD_eq_zero_iff sc.d w).mpr (Or.inr (heq.symm.trans hd'))
            · have : w &&& sc.d = 0 := by
                have hinv := congrArg (inverter sc.d) (heq.symm.trans hd')
                rw [inverter_inv sc.d _ (valid_and sc.d w)] at hinv
                simpa [inverter] using hinv
              exact (normD_eq_zero_iff sc.d w).mpr (Or.inl this))
    obtain ⟨q, R, hq, hRsub, hRnt, rD⟩ := binRun_restrict run.binRun hd hnt hr hh hcov
    have hL := hlb q R hRsub hRnt (Or.inl rD)
    have hcc : (s.words.filter (fun w => normD sc.d w == 0)).length = constCount sc.d s.words.toFinset := by
      unfold constCount
      rw [← List.toFinset_card_of_nodup (nd.filter _)]
      congr 1; ext w; simp [List.mem_toFinset]
    omega
inductive NormBinRun (d out : Nat) : Nat → Finset Nat → Prop
  | done : NormBinRun d out 0 {out}
  | binary {b : Nat} {tail : Finset Nat} (a bw : Nat) (o : Nat) (ho : o < 4) (ka kb : Bool)
      (distinct : a ≠ bw) (aNew : a ∉ tail) (bNew : bw ∉ tail)
      (fresh : bopD d o a bw ∉ insert a (insert bw tail))
      (useful : bopD d o a bw ≠ 0)
      (child : NormBinRun d out b (insert (bopD d o a bw) (CircuitNormalization.optional (CircuitNormalization.optional tail kb bw) ka a))) :
      NormBinRun d out (b + 1) (insert a (insert bw tail))
theorem NormBinRun.card_le {d out b : Nat} {S : Finset Nat} (r : NormBinRun d out b S) : S.card ≤ b + 1 := by
  induction r with
  | done => simp
  | @binary n tail a bw o ho ka kb ab an bn fresh useful child ih =>
    have h1 : (insert a (insert bw tail)).card = tail.card + 2 := by
      rw [Finset.card_insert_of_notMem (by simp [ab, an]), Finset.card_insert_of_notMem bn]
    have h2 : tail.card + 1 ≤ (insert (bopD d o a bw) (CircuitNormalization.optional (CircuitNormalization.optional tail kb bw) ka a)).card := by
      have hsub : insert (bopD d o a bw) tail ⊆ insert (bopD d o a bw) (CircuitNormalization.optional (CircuitNormalization.optional tail kb bw) ka a) := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | ht
        · exact Finset.mem_insert_self ..
        · exact Finset.mem_insert_of_mem (by cases ka <;> cases kb <;> simp [CircuitNormalization.optional, ht])
      have hnt : bopD d o a bw ∉ tail := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
      calc tail.card + 1 = (insert (bopD d o a bw) tail).card := by rw [Finset.card_insert_of_notMem hnt]
        _ ≤ _ := Finset.card_le_card hsub
    omega
private theorem can_valid {d x : Nat} (h : normD d x = x) : Valid d x := by
  rw [← h]; exact normD_valid d x
private theorem can_nonconst {d x : Nat} (h : normD d x = x) (hz : x ≠ 0) : Nonconstant d x := by
  have hv := can_valid h
  have hnc := (normD_nonconst d x).mp (by rw [h]; exact hz)
  rwa [hv] at hnc
private theorem can_ne_inv {d x y : Nat} (hx : normD d x = x) (hz : x ≠ 0) (hy : normD d y = y) :
    inverter d x ≠ y := by
  intro heq
  have hxy : x = y := by
    have := congrArg (normD d) heq
    rw [normD_inverter d x (can_valid hx), hx, hy] at this
    exact this
  rw [← hxy] at heq
  have hvx := can_valid hx
  have hx0 : d = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    have hi := congrArg (fun u : Nat => u.testBit i) heq
    have hv := congrArg (fun u : Nat => u.testBit i) hvx
    simp only [Valid, inverter, Nat.testBit_xor, Nat.testBit_and, Nat.zero_testBit] at hi hv ⊢
    cases hd : d.testBit i <;> cases hx' : x.testBit i <;> simp_all
  apply hz
  rw [← hvx, hx0]; simp
private theorem binRun_wrap_inv {d out b : Nat} {g z : Nat} {rest : Finset Nat}
    (hgv : Valid d g) (hgnc : Nonconstant d g) (hz_eq : normD d g = z)
    (hcan : ∀ x ∈ insert z rest, normD d x = x ∧ x ≠ 0) (hz_not : z ∉ rest)
    (child : BinRun d out b (insert z rest)) : BinRun d out b (insert g rest) := by
  rcases normD_eq_or_inv d g with heq | heq
  · rw [hgv] at heq; rw [← heq, hz_eq]; exact child
  · rw [hgv] at heq
    have hig : inverter d g = z := heq.symm.trans hz_eq
    have hg_not_rest : g ∉ rest := by
      intro hm
      have hcg := hcan g (Finset.mem_insert_of_mem hm)
      have := can_ne_inv (hcan z (Finset.mem_insert_self ..)).1 (hcan z (Finset.mem_insert_self ..)).2 hcg.1
      rw [← hig, inverter_inv d g hgv] at this
      exact this rfl
    have hfresh : inverter d g ∉ insert g rest := by
      rw [hig]; intro hm; rcases Finset.mem_insert.mp hm with hzg | hr
      · have hcz := hcan z (Finset.mem_insert_self ..)
        exact can_ne_inv hcz.1 hcz.2 hcz.1 (by rw [hzg]; exact hig.trans hzg)
      · exact hz_not hr
    have huseful : Nonconstant d (inverter d g) := by
      rw [hig]; exact can_nonconst (hcan z (Finset.mem_insert_self ..)).1 (hcan z (Finset.mem_insert_self ..)).2
    have hstep := BinRun.unary g false hg_not_rest hfresh huseful (by simpa [CircuitNormalization.optional, hig] using child)
    exact hstep
theorem NormBinRun.toBinRun {d out b : Nat} {S : Finset Nat}
    (hcan : ∀ x ∈ S, normD d x = x ∧ x ≠ 0) (r : NormBinRun d out b S) :
    BinRun d out b S := by
  induction r with
  | done => exact BinRun.done
  | @binary n tail a bw o ho ka kb ab an bn fresh useful child ih =>
    have hca := hcan a (Finset.mem_insert_self ..)
    have hcb := hcan bw (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
    have hct : ∀ x ∈ tail, normD d x = x ∧ x ≠ 0 :=
      fun x hx => hcan x (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx))
    let z := bopD d o a bw
    change z ∉ insert a (insert bw tail) at fresh
    have hcz : normD d z = z ∧ z ≠ 0 := ⟨normD_idem d _, useful⟩
    let rest := CircuitNormalization.optional (CircuitNormalization.optional tail kb bw) ka a
    have hcan_next : ∀ x ∈ insert z rest, normD d x = x ∧ x ≠ 0 := by
      intro x hx; rcases Finset.mem_insert.mp hx with rfl | hm
      · exact hcz
      · have hm_in : x ∈ insert a (insert bw tail) := by
          cases ka <;> cases kb <;> simp only [rest, CircuitNormalization.optional, ite_true, ite_false, Bool.false_eq_true, Finset.mem_insert] at hm ⊢ <;> tauto
        exact hcan x hm_in
    have hz_not_rest : z ∉ rest := by
      intro hm; apply fresh
      cases ka <;> cases kb <;> simp only [rest, CircuitNormalization.optional, ite_true, ite_false, Bool.false_eq_true, Finset.mem_insert] at hm ⊢ <;> tauto
    have ihb : BinRun d out n (insert z rest) := ih hcan_next
    have va := can_valid hca.1; have vb := can_valid hcb.1
    have h0123 : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by omega
    rcases h0123 with rfl | rfl | rfl | rfl
    · let g := gateOut d true a bw
      have hgz : normD d g = z := by
        simp only [g, z, gateOut, bopD, ite_true, beq_self_eq_true]; exact normD_mask d _
      have hgnc : Nonconstant d g := (normD_nonconst d g).mp (by rw [hgz]; exact useful) |> fun h => by rwa [gate_valid d a bw true] at h
      have hgf : g ∉ insert a (insert bw tail) := by
        intro hm; apply fresh
        have hcg := hcan g hm
        change z ∈ insert a (insert bw tail)
        rw [← hgz, hcg.1]; exact hm
      exact BinRun.binary a bw true ka kb ab an bn hgf hgnc (binRun_wrap_inv (gate_valid d a bw true) hgnc hgz hcan_next hz_not_rest ihb)
    · let g := gateOut d false a bw
      have hgz : normD d g = z := by
        simp only [g, z, gateOut, bopD, ite_true, beq_self_eq_true, Nat.reduceBEq]; exact normD_mask d _
      have hgnc : Nonconstant d g := (normD_nonconst d g).mp (by rw [hgz]; exact useful) |> fun h => by rwa [gate_valid d a bw false] at h
      have hgf : g ∉ insert a (insert bw tail) := by
        intro hm; apply fresh
        have hcg := hcan g hm
        change z ∈ insert a (insert bw tail)
        rw [← hgz, hcg.1]; exact hm
      exact BinRun.binary a bw false ka kb ab an bn hgf hgnc (binRun_wrap_inv (gate_valid d a bw false) hgnc hgz hcan_next hz_not_rest ihb)
    · let ib := inverter d bw
      let g := gateOut d true a ib
      have hgz : normD d g = z := by
        have heq : g = (a &&& (d ^^^ bw)) &&& d := by
          apply Nat.eq_of_testBit_eq; intro i
          have hvb := congrArg (fun x => x.testBit i) vb
          simp only [g, ib, gateOut, inverter, Valid, ite_true, Nat.testBit_and, Nat.testBit_xor] at hvb ⊢
          cases d.testBit i <;> cases a.testBit i <;> cases bw.testBit i <;> simp_all
        rw [heq, normD_mask d]; simp [z, bopD]
      have hgnc : Nonconstant d g := (normD_nonconst d g).mp (by rw [hgz]; exact useful) |> fun h => by rwa [gate_valid d a ib true] at h
      have hib_ne_a : a ≠ ib := fun h => can_ne_inv hcb.1 hcb.2 hca.1 h.symm
      have hib_not_tail : ib ∉ tail := fun h => can_ne_inv hcb.1 hcb.2 (hct ib h).1 rfl
      have hib_not_bw : ib ≠ bw := can_ne_inv hcb.1 hcb.2 hcb.1
      have htail2_an : a ∉ CircuitNormalization.optional tail kb bw := by cases kb <;> simp [CircuitNormalization.optional, an, ab]
      have htail2_ibn : ib ∉ CircuitNormalization.optional tail kb bw := by cases kb <;> simp [CircuitNormalization.optional, hib_not_tail, hib_not_bw]
      have hgf : g ∉ insert a (insert ib (CircuitNormalization.optional tail kb bw)) := by
        intro hm
        rcases Finset.mem_insert.mp hm with hga | hm2
        · apply fresh; change z ∈ _; rw [← hgz, hga, hca.1]; exact Finset.mem_insert_self ..
        · rcases Finset.mem_insert.mp hm2 with hgib | hm3
          · have : normD d g = bw := by rw [hgib]; exact (normD_inverter d bw vb).trans hcb.1
            apply fresh; change z ∈ _; rw [← hgz, this]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
          · have hm_in : g ∈ insert a (insert bw tail) := by cases kb <;> simp_all [CircuitNormalization.optional]
            apply fresh; change z ∈ _; rw [← hgz, (hcan g hm_in).1]; exact hm_in
      have hopt2 : CircuitNormalization.optional (CircuitNormalization.optional (CircuitNormalization.optional tail kb bw) false ib) ka a = rest := by
        simp [rest, CircuitNormalization.optional]
      have hstep_bin : BinRun d out (n + 1) (insert a (insert ib (CircuitNormalization.optional tail kb bw))) :=
        BinRun.binary a ib true ka false hib_ne_a htail2_an htail2_ibn hgf hgnc (by
          rw [hopt2]
          exact binRun_wrap_inv (gate_valid d a ib true) hgnc hgz hcan_next hz_not_rest ihb)
      have hsw1 : insert a (insert bw tail) = insert bw (insert a tail) := Finset.insert_comm a bw tail
      have hsw2 : insert ib (CircuitNormalization.optional (insert a tail) kb bw) = insert a (insert ib (CircuitNormalization.optional tail kb bw)) := by
        cases kb <;> simp [CircuitNormalization.optional, Finset.insert_comm]
      have hbw_not : bw ∉ insert a tail := by simp [ab.symm, bn]
      have hib_fresh : ib ∉ insert bw (insert a tail) := by simp [hib_not_bw, hib_ne_a.symm, hib_not_tail]
      rw [hsw1]
      exact BinRun.unary bw kb hbw_not hib_fresh (by
        have hnc := can_nonconst hcb.1 hcb.2
        constructor
        · intro h0; apply hnc.2; have := congrArg (inverter d) h0; rw [inverter_inv d bw vb] at this; simpa [inverter] using this
        · intro hd'; apply hnc.1; have := congrArg (inverter d) hd'; rw [inverter_inv d bw vb] at this; simpa [inverter] using this) (by rw [hsw2]; exact hstep_bin)
    · let ia := inverter d a
      let g := gateOut d true ia bw
      have hgz : normD d g = z := by
        have heq : g = ((d ^^^ a) &&& bw) &&& d := by
          apply Nat.eq_of_testBit_eq; intro i
          have hva := congrArg (fun x => x.testBit i) va
          simp only [g, ia, gateOut, inverter, Valid, ite_true, Nat.testBit_and, Nat.testBit_xor] at hva ⊢
          cases d.testBit i <;> cases a.testBit i <;> cases bw.testBit i <;> simp_all
        rw [heq, normD_mask d]; simp [z, bopD]
      have hgnc : Nonconstant d g := (normD_nonconst d g).mp (by rw [hgz]; exact useful) |> fun h => by rwa [gate_valid d ia bw true] at h
      have hia_ne_bw : ia ≠ bw := can_ne_inv hca.1 hca.2 hcb.1
      have hia_not_tail : ia ∉ tail := fun h => can_ne_inv hca.1 hca.2 (hct ia h).1 rfl
      have hia_ne_a : ia ≠ a := can_ne_inv hca.1 hca.2 hca.1
      have htail2_ian : ia ∉ CircuitNormalization.optional tail ka a := by cases ka <;> simp [CircuitNormalization.optional, hia_not_tail, hia_ne_a]
      have htail2_bn : bw ∉ CircuitNormalization.optional tail ka a := by cases ka <;> simp [CircuitNormalization.optional, bn, ab.symm]
      have hgf : g ∉ insert ia (insert bw (CircuitNormalization.optional tail ka a)) := by
        intro hm
        rcases Finset.mem_insert.mp hm with hgia | hm2
        · have : normD d g = a := by rw [hgia]; exact (normD_inverter d a va).trans hca.1
          apply fresh; change z ∈ _; rw [← hgz, this]; exact Finset.mem_insert_self ..
        · rcases Finset.mem_insert.mp hm2 with hgbw | hm3
          · apply fresh; change z ∈ _; rw [← hgz, hgbw, hcb.1]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
          · have hm_in : g ∈ insert a (insert bw tail) := by cases ka <;> simp_all [CircuitNormalization.optional] <;> tauto
            apply fresh; change z ∈ _; rw [← hgz, (hcan g hm_in).1]; exact hm_in
      have hopt_comm : CircuitNormalization.optional (CircuitNormalization.optional (CircuitNormalization.optional tail ka a) kb bw) false ia = rest := by
        cases ka <;> cases kb <;> simp [rest, CircuitNormalization.optional, Finset.insert_comm]
      have hstep_bin : BinRun d out (n + 1) (insert ia (insert bw (CircuitNormalization.optional tail ka a))) :=
        BinRun.binary ia bw true false kb hia_ne_bw htail2_ian htail2_bn hgf hgnc (by
          rw [hopt_comm]
          exact binRun_wrap_inv (gate_valid d ia bw true) hgnc hgz hcan_next hz_not_rest ihb)
      have hsw2 : insert ia (CircuitNormalization.optional (insert bw tail) ka a) = insert ia (insert bw (CircuitNormalization.optional tail ka a)) := by
        cases ka <;> simp [CircuitNormalization.optional, Finset.insert_comm]
      have ha_not : a ∉ insert bw tail := by simp [ab, an]
      have hia_fresh : ia ∉ insert a (insert bw tail) := by simp [hia_ne_a, hia_ne_bw, hia_not_tail]
      exact BinRun.unary a ka ha_not hia_fresh (by
        have hnc := can_nonconst hca.1 hca.2
        constructor
        · intro h0; apply hnc.2; have := congrArg (inverter d) h0; rw [inverter_inv d a va] at this; simpa [inverter] using this
        · intro hd'; apply hnc.1; have := congrArg (inverter d) hd'; rw [inverter_inv d a va] at this; simpa [inverter] using this) (by rw [hsw2]; exact hstep_bin)
def NormPossibleD (d out : Nat) (b : Nat) (ws : List Nat) : Prop :=
  (∀ w ∈ ws, normD d w = w ∧ w ≠ 0) ∧ ∃ b' ≤ b, NormBinRun d (normD d out) b' ws.toFinset
private theorem rbit' (w q p : Nat) (hq : q < 64) (hp : p < 64) : (rows w).testBit (128 * q + p) = w.testBit p := by
  have h1 : (clip w).testBit p = w.testBit p := by
    have f : full.testBit p = true := by rw [show full = 2^64 - 1 by decide, Nat.testBit_two_pow_sub_one]; simp [hp]
    simp [clip, Nat.testBit_and, f]
  rw [rows_eq, tileBit 128 (fun _ => clip w) (by intro; exact lt_trans (Nat.and_lt_two_pow (n := 64) _ (by decide)) (by decide)) 64 q p (by omega)]
  simp [hq, h1]
private theorem cbit' (w q p : Nat) (hq : q < 64) (hp : p < 64) : (cols w).testBit (128 * q + p) = w.testBit q := by
  have hq' : (clip w).testBit q = w.testBit q := by
    have f : full.testBit q = true := by rw [show full = 2^64 - 1 by decide, Nat.testBit_two_pow_sub_one]; simp [hq]
    simp [clip, Nat.testBit_and, f]
  have fp : full.testBit p = true := by rw [show full = 2^64 - 1 by decide, Nat.testBit_two_pow_sub_one]; simp [hp]
  rw [cols_eq, tileBit 128 (fun t => if (clip w).testBit t then full else 0) (by intro; split <;> decide) 64 q p (by omega), hq']
  cases h : w.testBit q <;> simp [hq, h, fp]
private theorem d_lt64 {d r : Nat} (hd : Valid full d) (hr : d.testBit r = true) : r < 64 := by
  have hf : full.testBit r = true := by
    have h := congrArg (fun x => x.testBit r) hd
    rw [Nat.testBit_and, hr] at h; cases a : full.testBit r <;> simp_all
  have : (2^64 - 1 : Nat).testBit r = true := by simpa [show full = 2^64 - 1 by decide] using hf
  rw [Nat.testBit_two_pow_sub_one] at this; exact of_decide_eq_true this
def sparseD (d out : Nat) := rows out &&& cols (d ^^^ out)
def cutsD (d out : Nat) (ws : List Nat) : Bool := (sparseD d out &&& bad false ws) != sparseD d out
theorem cutsD_sound {d out b : Nat} {ws : List Nat} (hd : Valid full d) (ho : Valid d out)
    (ok : cutsD d out ws = true) : ¬ NormPossibleD d out b ws := by
  have ne := bne_iff_ne.mp ok
  obtain ⟨j, hj⟩ : ∃ j, (sparseD d out &&& bad false ws).testBit j ≠ (sparseD d out).testBit j := by
    by_contra! no; exact ne (Nat.eq_of_testBit_eq no)
  rw [Nat.testBit_and] at hj
  have h : (sparseD d out).testBit j = true ∧ (bad false ws).testBit j = false := by
    cases a : (sparseD d out).testBit j <;> cases b : (bad false ws).testBit j <;> simp_all
  let q := j / 128; let p := j % 128
  have hp0 : p < 128 := Nat.mod_lt _ (by decide)
  have eq : 128 * q + p = j := by dsimp [q, p]; omega
  have hit := h.1
  rw [← eq, sparseD, Nat.testBit_and, Bool.and_eq_true_iff] at hit
  have raw := hit.1
  rw [rows_eq, tileBit 128 _ (by intro; exact lt_trans (Nat.and_lt_two_pow (n := 64) _ (by decide)) (by decide)) 64 q p hp0,
    Bool.and_eq_true_iff, decide_eq_true_eq] at raw
  have hq : q < 64 := raw.1
  have hp : p < 64 := by
    by_contra! ge
    have no := Nat.testBit_lt_two_pow (x := clip out) (i := p) (lt_of_lt_of_le (Nat.and_lt_two_pow (n := 64) _ (by decide)) (Nat.pow_le_pow_right (by decide) ge))
    exact Bool.noConfusion (no.symm.trans raw.2)
  have op : out.testBit p = true := by rw [← rbit' out q p hq hp]; exact hit.1
  have oq_and_dq : (d ^^^ out).testBit q = true := by rw [← cbit' (d ^^^ out) q p hq hp]; exact hit.2
  have dp : d.testBit p = true := by
    have hv := congrArg (fun x => x.testBit p) ho
    rw [Nat.testBit_and, op] at hv; cases a : d.testBit p <;> simp_all
  have dq_oq : d.testBit q = true ∧ out.testBit q = false := by
    have hv := congrArg (fun x => x.testBit q) ho
    rw [Nat.testBit_and] at hv; rw [Nat.testBit_xor] at oq_and_dq
    cases a : d.testBit q <;> cases b : out.testBit q <;> simp_all
  have agree_ws : ∀ w ∈ ws, w.testBit p = w.testBit q := by
    intro w hw
    have clear {vs : List Nat} (hb : (bad false vs).testBit j = false) (inc : w ∈ vs) :
        (failureMask false (rows w) (cols w)).testBit j = false := by
      induction vs with
      | nil => simp at inc
      | cons x xs ih =>
        simp only [bad, Nat.testBit_or, Bool.or_eq_false_iff] at hb
        rcases List.mem_cons.mp inc with rfl | rest
        · exact hb.1
        · exact ih hb.2 rest
    have res := clear h.2 hw
    rw [← eq, failureMask, if_neg (by decide), Nat.testBit_xor, rbit' w q p hq hp, cbit' w q p hq hp] at res
    cases a : w.testBit p <;> cases b : w.testBit q <;> simp_all
  rintro ⟨hcan, b', _, nr⟩
  obtain ⟨_, path⟩ := (nr.toBinRun (fun x hx => hcan x (List.mem_toFinset.mp hx))).oldRun
  have eo := path.agree p q (dp.trans dq_oq.1.symm) (fun x hx => agree_ws x (List.mem_toFinset.mp hx))
  rcases normD_eq_or_inv d out with heq | heq
  · rw [heq, ho] at eo; simp_all
  · rw [heq, ho] at eo
    simp only [inverter, Nat.testBit_xor, Nat.testBit_and, dp, dq_oq.1, op, dq_oq.2] at eo; simp at eo
def pairTargetsD (d out : Nat) := rows d &&& cols d &&& (rows out ^^^ cols out)
def sensitiveD (d out : Nat) (ds : List (Nat × Nat)) (i : Nat) :=
  collapse 128 6 (pairTargetsD d out ^^^ (pairTargetsD d out &&& except i ds)) &&& d
theorem sensD_sound {d out w r : Nat} {ws : List Nat} (hd : Valid full d)
    (hit : (sensitiveD d out (difTable ws) w).testBit r = true) :
    Sense d out ws.toFinset w r := by
  simp only [sensitiveD, Nat.testBit_and, Bool.and_eq_true_iff] at hit
  have hr : r < 64 := d_lt64 hd hit.2
  obtain ⟨q, hq, yes⟩ := collapse_witness hit.1
  change q < 64 at hq
  have good : (pairTargetsD d out).testBit (128 * q + r) = true ∧
      (except w (difTable ws)).testBit (128 * q + r) = false := by
    rw [Nat.testBit_xor, Nat.testBit_and] at yes
    cases a : (pairTargetsD d out).testBit (128 * q + r) <;>
      cases b : (except w (difTable ws)).testBit (128 * q + r) <;> simp_all
  have yp := good.1
  simp only [pairTargetsD, Nat.testBit_and, Nat.testBit_xor, rbit' _ q r hq hr, cbit' _ q r hq hr,
    hit.2, Bool.true_and, Bool.and_eq_true] at yp
  refine ⟨hit.2, q, yp.1, fun eq => by simp [eq] at yp, fun v hv ne => ?_⟩
  by_contra diff
  have inside : (v, rows v ^^^ cols v) ∈ difTable ws := List.mem_map.mpr ⟨v, List.mem_toFinset.mp hv, rfl⟩
  have db : (rows v ^^^ cols v).testBit (128 * q + r) = true := by
    rw [Nat.testBit_xor, rbit' v q r hq hr, cbit' v q r hq hr]
    cases a : v.testBit r <;> cases b : v.testBit q <;> simp_all
  have inEx : ∀ {xs : List (Nat × Nat)}, (v, rows v ^^^ cols v) ∈ xs → (except w xs).testBit (128 * q + r) = true := by
    intro xs hxs; induction xs with
    | nil => simp at hxs
    | cons cur tl ih =>
      rcases List.mem_cons.mp hxs with rfl | htl
      · simp [except, ne, Nat.testBit_or, db]
      · by_cases eq1 : cur.1 = w
        · simpa [except, eq1] using ih htl
        · simp only [except, List.foldr_cons, eq1, ite_false, Nat.testBit_or, Bool.or_eq_true]; exact Or.inr (ih htl)
  have fb := inEx inside; rw [good.2] at fb; contradiction
private theorem sensD_inv_eq (d out : Nat) (ds : List (Nat × Nat)) (w : Nat) :
    sensitiveD d (inverter d out) ds w = sensitiveD d out ds w := by
  have hpt : pairTargetsD d (inverter d out) = pairTargetsD d out := by
    apply Nat.eq_of_testBit_eq; intro j
    let q := j / 128; let p := j % 128
    have hp0 : p < 128 := Nat.mod_lt _ (by decide)
    have eq : 128 * q + p = j := by dsimp [q, p]; omega
    rw [← eq]
    simp only [pairTargetsD, Nat.testBit_and, Nat.testBit_xor]
    by_cases hq : q < 64
    · by_cases hp : p < 64
      · simp only [rbit' _ q p hq hp, cbit' _ q p hq hp, inverter, Nat.testBit_xor, Nat.testBit_and]
        cases d.testBit p <;> cases d.testBit q <;> cases out.testBit p <;> cases out.testBit q <;> rfl
      · have hdp : (rows d).testBit (128 * q + p) = false := by
          rw [rows_eq, tileBit 128 _ (by intro; exact lt_trans (Nat.and_lt_two_pow (n := 64) _ (by decide)) (by decide)) 64 q p hp0]
          have no := Nat.testBit_lt_two_pow (x := clip d) (i := p) (lt_of_lt_of_le (Nat.and_lt_two_pow (n := 64) _ (by decide)) (Nat.pow_le_pow_right (by decide) (by omega)))
          simp [no]
        simp [hdp]
    · have hdp : (rows d).testBit (128 * q + p) = false := by
        rw [rows_eq, tileBit 128 _ (by intro; exact lt_trans (Nat.and_lt_two_pow (n := 64) _ (by decide)) (by decide)) 64 q p hp0]
        simp [hq]
      simp [hdp]
  simp [sensitiveD, hpt]
private theorem sense_sub {d out' w r : Nat} {S' T : Finset Nat} (hsub : S' ⊆ T)
    (hs : Sense d out' T w r) : Sense d out' S' w r := by
  obtain ⟨hd, q, dq, hneq, hall⟩ := hs
  exact ⟨hd, q, dq, hneq, fun v hv hne => hall v (hsub hv) hne⟩
def polarityD (out m : Nat) (pos : Bool) := if pos then m &&& out else m ^^^ (m &&& out)
def bothSignsD (out w m : Nat) := varies (polarityD out m true) w || varies (polarityD out m false) w
def cliqueD (d out : Nat) (ws vs : List Nat) (budget : Nat) (binate : Bool) : Bool :=
  let ds := difTable ws
  let need := if binate then budget + 1 else budget + 2
  decide (ws.Nodup ∧ vs.Nodup ∧ (!binate || vs ≠ []) ∧ need < ws.length + vs.length) &&
  vs.all (fun i => ws.contains i) &&
  (let sensors := vs.map (fun w => (w, sensitiveD d out ds w))
   sensors.all (fun a => (!binate || bothSignsD out a.1 a.2) &&
     sensors.all (fun b => decide (b.1 ≤ a.1) || sensorEdge a b)))
theorem cliqueD_sound {d out b : Nat} {ws vs : List Nat} {binate : Bool} (hd : Valid full d) (ho : Valid d out)
    (pass : cliqueD d out ws vs b binate = true) : ¬ NormPossibleD d out b ws := by
  simp only [cliqueD, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.contains_iff_mem,
    Bool.or_eq_true, Bool.not_eq_true'] at pass
  obtain ⟨⟨⟨nd, nv, hne, hhigh⟩, hincl⟩, hcov⟩ := pass
  let ds := difTable ws
  rintro ⟨hcan, b', hb', nr⟩
  have r' : BinRun d (normD d out) b' ws.toFinset := nr.toBinRun (fun x hx => hcan x (List.mem_toFinset.mp hx))
  have ho' : normD d out = out ∨ normD d out = inverter d out := by
    rcases normD_eq_or_inv d out with h | h <;> rw [ho] at h
    · exact Or.inl h
    · exact Or.inr h
  have hseq : ∀ w, sensitiveD d (normD d out) ds w = sensitiveD d out ds w := by
    intro w; rcases ho' with h | h
    · rw [h]
    · rw [h]; exact sensD_inv_eq d out ds w
  have hvs_in_S : ∀ i ∈ vs, i ∈ ws.toFinset := fun i hi => List.mem_toFinset.mpr (hincl i hi)
  have edge_of : ∀ {i j}, i ∈ vs → j ∈ vs → i < j → Clash d (normD d out) ws.toFinset i j := by
    intro i j hi hj hlt
    have gi : (i, sensitiveD d out ds i) ∈ vs.map (fun w => (w, sensitiveD d out ds w)) :=
      List.mem_map.mpr ⟨i, hi, rfl⟩
    have gj : (j, sensitiveD d out ds j) ∈ vs.map (fun w => (w, sensitiveD d out ds w)) :=
      List.mem_map.mpr ⟨j, hj, rfl⟩
    have hse := ((hcov _ gi).2 _ gj).resolve_left (Nat.not_le.mpr hlt)
    have both : ∀ r, ((sensitiveD d out ds i &&& sensitiveD d out ds j).testBit r = true) →
        Sense d (normD d out) ws.toFinset i r ∧ Sense d (normD d out) ws.toFinset j r := by
      intro r hr
      obtain ⟨x, y⟩ := Bool.and_eq_true_iff.mp (by simpa [Nat.testBit_and] using hr)
      rw [← hseq i] at x; rw [← hseq j] at y
      exact ⟨sensD_sound hd x, sensD_sound hd y⟩
    rcases Bool.or_eq_true_iff.mp hse with h1 | h2
    · obtain ⟨r1, r2, hr1, hr2, hdiff⟩ := varies_pair h1
      exact ⟨Nat.ne_of_lt hlt, r1, r2, (both r1 hr1).1, (both r1 hr1).2, (both r2 hr2).1, (both r2 hr2).2, Or.inl hdiff⟩
    · obtain ⟨r1, r2, hr1, hr2, hdiff⟩ := varies_pair h2
      exact ⟨Nat.ne_of_lt hlt, r1, r2, (both r1 hr1).1, (both r1 hr1).2, (both r2 hr2).1, (both r2 hr2).2, Or.inr hdiff⟩
  have hws_card : ws.toFinset.card = ws.length := List.toFinset_card_of_nodup nd
  cases binate
  · obtain ⟨m, ⟨c, csmall, cprop⟩, cfit⟩ := r'.color
    let col (x : vs.toFinset) : Fin m := ⟨c x.val, csmall x.val (hvs_in_S _ (List.mem_toFinset.mp x.property))⟩
    have hinj : Function.Injective col := by
      intro x y heq; apply Subtype.ext
      have hce : c x.val = c y.val := congrArg Fin.val heq
      have hx := List.mem_toFinset.mp x.property; have hy := List.mem_toFinset.mp y.property
      rcases lt_trichotomy x.val y.val with l | e | g
      · exact False.elim (cprop _ (hvs_in_S _ hx) _ (hvs_in_S _ hy) (edge_of hx hy l) hce)
      · exact e
      · exact False.elim (cprop _ (hvs_in_S _ hy) _ (hvs_in_S _ hx) (edge_of hy hx g) hce.symm)
    have hcard := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_coe, Fintype.card_fin, List.toFinset_card_of_nodup nv] at hcard
    simp only [ite_false, Bool.false_eq_true] at hhigh; omega
  · obtain ⟨m, c, csmall, cprop, cpos, cfit⟩ := r'.markedColor
    have hne' : vs ≠ [] := hne.resolve_left (by decide)
    have hbin : ∀ i ∈ vs, 0 < c i := by
      intro i hi
      have gi : (i, sensitiveD d out ds i) ∈ vs.map (fun w => (w, sensitiveD d out ds w)) :=
        List.mem_map.mpr ⟨i, hi, rfl⟩
      have hbs := (hcov _ gi).1.resolve_left (by decide)
      apply cpos i (hvs_in_S i hi)
      have take : ∀ p : Bool, varies (polarityD out (sensitiveD d out ds i) p) i = true → Binate d (normD d out) ws.toFinset i := by
        intro p hv
        obtain ⟨r1, r2, hr1, hr2, hdiff⟩ := varies_pair hv
        have pol : ∀ r, (polarityD out (sensitiveD d out ds i) p).testBit r = true →
            (sensitiveD d out ds i).testBit r = true ∧ out.testBit r = p := by
          intro r hr
          cases p <;> simp only [polarityD, ite_true, ite_false, Nat.testBit_and, Nat.testBit_xor] at hr <;>
            cases a : (sensitiveD d out ds i).testBit r <;> cases b : out.testBit r <;> simp_all
        have p1 := pol r1 hr1; have p2 := pol r2 hr2
        have s1 : Sense d (normD d out) ws.toFinset i r1 := sensD_sound hd (by rw [hseq i]; exact p1.1)
        have s2 : Sense d (normD d out) ws.toFinset i r2 := sensD_sound hd (by rw [hseq i]; exact p2.1)
        refine ⟨r1, r2, s1, s2, ?_, hdiff⟩
        rcases ho' with h | h
        · rw [h]; exact p1.2.trans p2.2.symm
        · rw [h]; simp [inverter, Nat.testBit_xor, Nat.testBit_and, s1.1, s2.1, p1.2, p2.2]
      exact (Bool.or_eq_true_iff.mp hbs).elim (take true) (take false)
    let col (x : vs.toFinset) : Fin (m - 1) := ⟨c x.val - 1, by
      have hx := List.mem_toFinset.mp x.property
      have h1 := hbin _ hx; have h2 := csmall _ (hvs_in_S _ hx); omega⟩
    have hinj : Function.Injective col := by
      intro x y heq; apply Subtype.ext
      have hce : c x.val - 1 = c y.val - 1 := congrArg Fin.val heq
      have hx := List.mem_toFinset.mp x.property; have hy := List.mem_toFinset.mp y.property
      have h1 := hbin _ hx; have h2 := hbin _ hy
      rcases lt_trichotomy x.val y.val with l | e | g
      · exact False.elim (cprop _ (hvs_in_S _ hx) _ (hvs_in_S _ hy) (edge_of hx hy l) (by omega))
      · exact e
      · exact False.elim (cprop _ (hvs_in_S _ hy) _ (hvs_in_S _ hx) (edge_of hy hx g) (by omega))
    have hcard := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_coe, Fintype.card_fin, List.toFinset_card_of_nodup nv] at hcard
    obtain ⟨w0, hw0⟩ := List.exists_mem_of_ne_nil vs hne'
    have hmpos := csmall w0 (hvs_in_S w0 hw0)
    simp only [ite_true] at hhigh; omega
private theorem bopD_of_gateOut {d : Nat} {c : Bool} {a bw : Nat} (va : Valid d a) (vb : Valid d bw) :
    ∃ o < 4, normD d (gateOut d c a bw) = bopD d o (normD d a) (normD d bw) := by
  have case_eq : ∀ (x y : Nat) (vx : Valid d x) (vy : Valid d y) (fa fb : Bool),
      ∃ o < 4, normD d (gateOut d c (if fa then inverter d x else x) (if fb then inverter d y else y)) = bopD d o x y := by
    intro x y vx vy fa fb
    let expr (o : Nat) := (if o == 0 then x &&& y else if o == 1 then x ||| y else if o == 2 then x &&& (d ^^^ y) else (d ^^^ x) &&& y) &&& d
    have mk_eq (o : Nat) (ho : o < 4) (h : gateOut d c (if fa then inverter d x else x) (if fb then inverter d y else y) = expr o) :
        ∃ o < 4, normD d (gateOut d c (if fa then inverter d x else x) (if fb then inverter d y else y)) = bopD d o x y :=
      ⟨o, ho, by rw [h]; unfold bopD; exact normD_mask d _⟩
    have mk_inv (o : Nat) (ho : o < 4) (h : gateOut d c (if fa then inverter d x else x) (if fb then inverter d y else y) = inverter d (expr o)) :
        ∃ o < 4, normD d (gateOut d c (if fa then inverter d x else x) (if fb then inverter d y else y)) = bopD d o x y :=
      ⟨o, ho, by rw [h, normD_inverter d _ (valid_and d _)]; unfold bopD; exact normD_mask d _⟩
    cases c <;> cases fa <;> cases fb
    · exact mk_eq 1 (by decide) (by apply Nat.eq_of_testBit_eq; intro i; simp [gateOut, expr, Nat.testBit_and, Nat.testBit_or])
    · exact mk_inv 3 (by decide) (by apply Nat.eq_of_testBit_eq; intro i; simp [gateOut, expr, inverter, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor]; cases d.testBit i <;> cases x.testBit i <;> cases y.testBit i <;> decide)
    · exact mk_inv 2 (by decide) (by apply Nat.eq_of_testBit_eq; intro i; simp [gateOut, expr, inverter, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor]; cases d.testBit i <;> cases x.testBit i <;> cases y.testBit i <;> decide)
    · exact mk_inv 0 (by decide) (by apply Nat.eq_of_testBit_eq; intro i; simp [gateOut, expr, inverter, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor]; cases d.testBit i <;> cases x.testBit i <;> cases y.testBit i <;> decide)
    · exact mk_eq 0 (by decide) (by apply Nat.eq_of_testBit_eq; intro i; simp [gateOut, expr, Nat.testBit_and])
    · exact mk_eq 2 (by decide) (by apply Nat.eq_of_testBit_eq; intro i; simp [gateOut, expr, inverter, Nat.testBit_and, Nat.testBit_xor]; cases d.testBit i <;> cases x.testBit i <;> cases y.testBit i <;> decide)
    · exact mk_eq 3 (by decide) (by apply Nat.eq_of_testBit_eq; intro i; simp [gateOut, expr, inverter, Nat.testBit_and, Nat.testBit_xor]; cases d.testBit i <;> cases x.testBit i <;> cases y.testBit i <;> decide)
    · exact mk_inv 1 (by decide) (by apply Nat.eq_of_testBit_eq; intro i; simp [gateOut, expr, inverter, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor]; cases d.testBit i <;> cases x.testBit i <;> cases y.testBit i <;> decide)
  have ha_eq : a = normD d a ∨ a = inverter d (normD d a) := by
    rcases normD_eq_or_inv d a with h | h
    · left; rw [h, va]
    · right; rw [h, va, inverter_inv d a va]
  have hb_eq : bw = normD d bw ∨ bw = inverter d (normD d bw) := by
    rcases normD_eq_or_inv d bw with h | h
    · left; rw [h, vb]
    · right; rw [h, vb, inverter_inv d bw vb]
  rcases ha_eq with ha' | ha' <;> rcases hb_eq with hb' | hb'
  · simpa [← ha', ← hb'] using case_eq (normD d a) (normD d bw) (normD_valid d a) (normD_valid d bw) false false
  · simpa [← ha', ← hb'] using case_eq (normD d a) (normD d bw) (normD_valid d a) (normD_valid d bw) false true
  · simpa [← ha', ← hb'] using case_eq (normD d a) (normD d bw) (normD_valid d a) (normD_valid d bw) true false
  · simpa [← ha', ← hb'] using case_eq (normD d a) (normD d bw) (normD_valid d a) (normD_valid d bw) true true
private theorem bopD_comm (d o a bw : Nat) (ho : o < 4) :
    ∃ o' < 4, bopD d o a bw = bopD d o' bw a := by
  have h0123 : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by omega
  rcases h0123 with rfl | rfl | rfl | rfl
  · exact ⟨0, by decide, by simp [bopD, Nat.and_comm]⟩
  · exact ⟨1, by decide, by simp [bopD, Nat.or_comm]⟩
  · exact ⟨3, by decide, by simp [bopD, Nat.and_comm]⟩
  · exact ⟨2, by decide, by simp [bopD, Nat.and_comm]⟩
theorem binRun_toNorm {d out b : Nat} {S : Finset Nat} (r : BinRun d out b S)
    (hSv : ∀ x ∈ S, Valid d x ∧ Nonconstant d x) :
    ∃ b' ≤ b, ∃ S' : Finset Nat, S' ⊆ S.image (normD d) ∧ NormBinRun d (normD d out) b' S' := by
  induction r with
  | done => exact ⟨0, Nat.le_refl _, {normD d out}, by simp, NormBinRun.done⟩
  | @unary bb tail a keep an fresh useful child ih =>
    have va := (hSv a (Finset.mem_insert_self ..)).1
    have hSv' : ∀ x ∈ insert (inverter d a) (CircuitNormalization.optional tail keep a), Valid d x ∧ Nonconstant d x := by
      intro x hx; rcases Finset.mem_insert.mp hx with rfl | hm
      · exact ⟨not_valid d a, useful⟩
      · exact hSv x (by cases keep <;> simp_all [CircuitNormalization.optional])
    obtain ⟨b', hb', S', hsub, nr⟩ := ih hSv'
    refine ⟨b', hb', S', fun u hu => ?_, nr⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (hsub hu)
    rcases Finset.mem_insert.mp hx with rfl | hm
    · rw [normD_inverter d a va]; exact Finset.mem_image.mpr ⟨a, Finset.mem_insert_self .., rfl⟩
    · exact Finset.mem_image.mpr ⟨x, by cases keep <;> simp_all [CircuitNormalization.optional], rfl⟩
  | @binary n tail a bw c ka kb ab an bn fresh useful child ih =>
    let z := gateOut d c a bw
    have va := (hSv a (Finset.mem_insert_self ..)).1
    have vb := (hSv bw (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))).1
    have hmem_old : ∀ x ∈ CircuitNormalization.optional (CircuitNormalization.optional tail kb bw) ka a, x ∈ insert a (insert bw tail) := by
      intro x hx; cases ka <;> cases kb <;> simp only [CircuitNormalization.optional, ite_true, ite_false, Bool.false_eq_true, Finset.mem_insert] at hx ⊢ <;> tauto
    have hSv' : ∀ x ∈ insert z (CircuitNormalization.optional (CircuitNormalization.optional tail kb bw) ka a), Valid d x ∧ Nonconstant d x := by
      intro x hx; rcases Finset.mem_insert.mp hx with rfl | hm
      · exact ⟨gate_valid d a bw c, useful⟩
      · exact hSv x (hmem_old x hm)
    obtain ⟨b', hb', S', hsub, nr⟩ := ih hSv'
    by_cases hz_in_S' : normD d z ∈ S'
    · by_cases hz_in_T : normD d z ∈ (insert a (insert bw tail)).image (normD d)
      · refine ⟨b', by omega, S', fun u hu => ?_, nr⟩
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (hsub hu)
        rcases Finset.mem_insert.mp hx with rfl | hm
        · exact hz_in_T
        · exact Finset.mem_image.mpr ⟨x, hmem_old x hm, rfl⟩
      · have hne_ab : normD d a ≠ normD d bw := by
          intro heq
          have : a = bw ∨ a = inverter d bw := by
            rcases normD_eq_or_inv d a with ha1 | ha1 <;> rcases normD_eq_or_inv d bw with hb1 | hb1
            · left; rw [← va, ← ha1, heq, hb1, vb]
            · right; rw [← va, ← ha1, heq, hb1, vb]
            · right; have := congrArg (inverter d) (ha1.symm.trans (heq.trans hb1))
              rw [va, vb, inverter_inv d a va] at this; exact this
            · left; have := congrArg (inverter d) (ha1.symm.trans (heq.trans hb1))
              rw [va, vb, inverter_inv d a va, inverter_inv d bw vb] at this; exact this
          rcases this with rfl | rfl
          · exact ab rfl
          · have hconst : z = 0 ∨ z = d := by
              cases c
              · right; apply Nat.eq_of_testBit_eq; intro i
                have hv := congrArg (fun u => u.testBit i) vb
                simp only [z, gateOut, inverter, Valid, ite_false, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor] at hv ⊢
                cases h1 : d.testBit i <;> cases h2 : bw.testBit i <;> simp_all
              · left; apply Nat.eq_of_testBit_eq; intro i
                have hv := congrArg (fun u => u.testBit i) vb
                simp only [z, gateOut, inverter, Valid, ite_true, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at hv ⊢
                cases h1 : d.testBit i <;> cases h2 : bw.testBit i <;> simp_all
            rcases hconst with h0 | hd'
            · exact useful.1 h0
            · exact useful.2 hd'
        obtain ⟨o, ho, hzo⟩ := bopD_of_gateOut (c := c) va vb
        let na := normD d a; let nb := normD d bw; let nz := normD d z
        let tail' := ((S'.erase nz).erase na).erase nb
        let ka' := decide (na ∈ S'); let kb' := decide (nb ∈ S')
        have hnz_ne_a : nz ≠ na := by
          intro h; apply hz_in_T; change nz ∈ _; rw [h]; exact Finset.mem_image.mpr ⟨a, Finset.mem_insert_self .., rfl⟩
        have hnz_ne_b : nz ≠ nb := by
          intro h; apply hz_in_T; change nz ∈ _; rw [h]; exact Finset.mem_image.mpr ⟨bw, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), rfl⟩
        have hS'_eq : S' = insert nz (CircuitNormalization.optional (CircuitNormalization.optional tail' kb' nb) ka' na) := by
          ext u
          by_cases h1 : na ∈ S' <;> by_cases h2 : nb ∈ S'
          · simp only [ka', kb', decide_eq_true h1, decide_eq_true h2, CircuitNormalization.optional, ite_true,
              Finset.mem_insert, Finset.mem_erase, tail']
            constructor
            · intro hu; by_cases h_uz : u = nz
              · exact Or.inl h_uz
              · by_cases h_ua : u = na
                · exact Or.inr (Or.inl h_ua)
                · by_cases h_ub : u = nb
                  · exact Or.inr (Or.inr (Or.inl h_ub))
                  · exact Or.inr (Or.inr (Or.inr ⟨h_ub, h_ua, h_uz, hu⟩))
            · rintro (rfl | rfl | rfl | ⟨_, _, _, hu⟩) <;> assumption
          · simp only [ka', kb', decide_eq_true h1, decide_eq_false h2, CircuitNormalization.optional, ite_true, ite_false,
              Bool.false_eq_true, Finset.mem_insert, Finset.mem_erase, tail']
            constructor
            · intro hu; by_cases h_uz : u = nz
              · exact Or.inl h_uz
              · by_cases h_ua : u = na
                · exact Or.inr (Or.inl h_ua)
                · exact Or.inr (Or.inr ⟨fun e => h2 (e ▸ hu), h_ua, h_uz, hu⟩)
            · rintro (rfl | rfl | ⟨_, _, _, hu⟩) <;> assumption
          · simp only [ka', kb', decide_eq_false h1, decide_eq_true h2, CircuitNormalization.optional, ite_true, ite_false,
              Bool.false_eq_true, Finset.mem_insert, Finset.mem_erase, tail']
            constructor
            · intro hu; by_cases h_uz : u = nz
              · exact Or.inl h_uz
              · by_cases h_ub : u = nb
                · exact Or.inr (Or.inl h_ub)
                · exact Or.inr (Or.inr ⟨h_ub, fun e => h1 (e ▸ hu), h_uz, hu⟩)
            · rintro (rfl | rfl | ⟨_, _, _, hu⟩) <;> assumption
          · simp only [ka', kb', decide_eq_false h1, decide_eq_false h2, CircuitNormalization.optional, ite_false,
              Bool.false_eq_true, Finset.mem_insert, Finset.mem_erase, tail']
            constructor
            · intro hu; by_cases h_uz : u = nz
              · exact Or.inl h_uz
              · exact Or.inr ⟨fun e => h2 (e ▸ hu), fun e => h1 (e ▸ hu), h_uz, hu⟩
            · rintro (rfl | ⟨_, _, _, hu⟩) <;> assumption
        have hS0_sub : insert na (insert nb tail') ⊆ (insert a (insert bw tail)).image (normD d) := by
          intro u hu
          rcases Finset.mem_insert.mp hu with rfl | hu2
          · exact Finset.mem_image.mpr ⟨a, Finset.mem_insert_self .., rfl⟩
          · rcases Finset.mem_insert.mp hu2 with rfl | hu3
            · exact Finset.mem_image.mpr ⟨bw, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), rfl⟩
            · have huS' : u ∈ S' := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu3))
              have hunz : u ≠ nz := (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu3))).1
              obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (hsub huS')
              rcases Finset.mem_insert.mp hx with rfl | hm
              · exact (hunz rfl).elim
              · exact Finset.mem_image.mpr ⟨x, hmem_old x hm, rfl⟩
        have hnz_fresh : bopD d o na nb ∉ insert na (insert nb tail') := by
          rw [← hzo]; intro hm; exact hz_in_T (hS0_sub hm)
        have hnz_nz : bopD d o na nb ≠ 0 := by
          rw [← hzo]; exact (normD_nonconst d z).mpr (by rw [gate_valid d a bw c]; exact useful)
        have ha_not : na ∉ tail' := by simp [tail', hne_ab]
        have hb_not : nb ∉ tail' := by simp [tail']
        have hnr' : NormBinRun d (normD d out) (b' + 1) (insert na (insert nb tail')) :=
          NormBinRun.binary na nb o ho ka' kb' hne_ab ha_not hb_not hnz_fresh hnz_nz (by rw [← hzo, ← hS'_eq]; exact nr)
        exact ⟨b' + 1, by omega, insert na (insert nb tail'), hS0_sub, hnr'⟩
    · refine ⟨b', by omega, S', fun u hu => ?_, nr⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (hsub hu)
      rcases Finset.mem_insert.mp hx with rfl | hm
      · exact (hz_in_S' hu).elim
      · exact Finset.mem_image.mpr ⟨x, hmem_old x hm, rfl⟩
def binChildrenD (d : Nat) (b : Nat) (ws : List Nat) : List (List Nat) :=
  if b = 0 then [] else
  ws.flatMap fun a => ws.flatMap fun bw =>
    if bw < a then
      [0, 1, 2, 3].flatMap fun o =>
        let z := bopD d o a bw
        if z != 0 && !ws.contains z then
          keepFlags.flatMap fun ka => keepFlags.flatMap fun kb =>
            if ws.length - 1 + (if ka then 1 else 0) + (if kb then 1 else 0) ≤ b then
              [SixInputPrefix.child ws z a bw ka kb]
            else []
        else []
    else []
theorem binCompleteD {d out b : Nat} {ws : List Nat} (nd : ws.Nodup) (hp : NormPossibleD d out b ws) :
    ws.contains (normD d out) = true ∨ ∃ t ∈ binChildrenD d b ws, NormPossibleD d out (b - 1) t := by
  obtain ⟨hcan, b', hb', nr⟩ := hp
  generalize heq_S : ws.toFinset = S at nr
  cases nr with
  | done =>
    left; apply List.contains_iff_mem.mpr
    have : normD d out ∈ ws.toFinset := by rw [heq_S]; exact Finset.mem_singleton_self ..
    exact List.mem_toFinset.mp this
  | @binary n tail a bw o ho ka kb ab an bn fresh useful nr_child =>
    right
    have ha_in : a ∈ ws := List.mem_toFinset.mp (heq_S ▸ Finset.mem_insert_self ..)
    have hb_in : bw ∈ ws := List.mem_toFinset.mp (heq_S ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
    let z := bopD d o a bw
    have hz_not : z ∉ ws := fun hm => fresh (heq_S ▸ List.mem_toFinset.mpr hm)
    have hcard_le : (insert z (CircuitNormalization.optional (CircuitNormalization.optional tail kb bw) ka a)).card ≤ b := by
      have hcl := nr_child.card_le
      change (insert z (CircuitNormalization.optional (CircuitNormalization.optional tail kb bw) ka a)).card ≤ n + 1 at hcl
      omega
    have hlen_ws : ws.length = tail.card + 2 := by
      rw [← List.toFinset_card_of_nodup nd, heq_S,
        Finset.card_insert_of_notMem (by simp [ab, an]), Finset.card_insert_of_notMem bn]
    have hlen_child : (insert z (CircuitNormalization.optional (CircuitNormalization.optional tail kb bw) ka a)).card =
        ws.length - 1 + (if ka then 1 else 0) + (if kb then 1 else 0) := by
      have hz_nt : z ∉ CircuitNormalization.optional (CircuitNormalization.optional tail kb bw) ka a := by
        intro hm; apply fresh
        cases ka <;> cases kb <;> simp only [CircuitNormalization.optional, ite_true, ite_false, Bool.false_eq_true, Finset.mem_insert] at hm ⊢ <;> tauto
      have ha_nt : a ∉ CircuitNormalization.optional tail kb bw := by cases kb <;> simp [CircuitNormalization.optional, an, ab]
      rw [Finset.card_insert_of_notMem hz_nt]
      cases ka <;> cases kb <;> simp only [CircuitNormalization.optional, ite_true, ite_false, Bool.false_eq_true]
      · omega
      · rw [Finset.card_insert_of_notMem bn]; omega
      · rw [Finset.card_insert_of_notMem an]; omega
      · rw [Finset.card_insert_of_notMem (by simp [ab, an]), Finset.card_insert_of_notMem bn]; omega
    have hfit : ws.length - 1 + (if ka then 1 else 0) + (if kb then 1 else 0) ≤ b := by omega
    have mk_child (x y : Nat) (hx : x ∈ ws) (hy : y ∈ ws) (hxy : y < x) (kx ky : Bool)
        (o' : Nat) (ho' : o' < 4) (hzo' : bopD d o' x y = z)
        (heq_opt : (x = a ∧ y = bw ∧ kx = ka ∧ ky = kb) ∨ (x = bw ∧ y = a ∧ kx = kb ∧ ky = ka)) :
        ∃ t ∈ binChildrenD d b ws, NormPossibleD d out (b - 1) t := by
      let t := SixInputPrefix.child ws z x y kx ky
      have ht_fin : t.toFinset = insert z (CircuitNormalization.optional (CircuitNormalization.optional tail kb bw) ka a) := by
        ext u
        simp only [t, List.mem_toFinset, SixInputPrefix.memChild]
        have hu_iff : u ∈ ws ↔ u = a ∨ u = bw ∨ u ∈ tail := by
          rw [← List.mem_toFinset, heq_S]; simp
        have hta : u ∈ tail → u ≠ a := fun ht e => an (e ▸ ht)
        have htb : u ∈ tail → u ≠ bw := fun ht e => bn (e ▸ ht)
        rcases heq_opt with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
        · cases kx <;> cases ky <;> simp only [CircuitNormalization.optional, ite_true, ite_false, Bool.false_eq_true, Finset.mem_insert, hu_iff]
          · constructor
            · rintro (rfl | ⟨(rfl | rfl | ht), hx', hy'⟩)
              · exact Or.inl rfl
              · exact (hx'.resolve_right (by decide) rfl).elim
              · exact (hy'.resolve_right (by decide) rfl).elim
              · exact Or.inr ht
            · rintro (rfl | ht)
              · exact Or.inl rfl
              · exact Or.inr ⟨Or.inr (Or.inr ht), Or.inl (hta ht), Or.inl (htb ht)⟩
          · constructor
            · rintro (rfl | ⟨(rfl | rfl | ht), hx', _⟩)
              · exact Or.inl rfl
              · exact (hx'.resolve_right (by decide) rfl).elim
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr ht)
            · rintro (rfl | rfl | ht)
              · exact Or.inl rfl
              · exact Or.inr ⟨Or.inr (Or.inl rfl), Or.inl ab.symm, Or.inr trivial⟩
              · exact Or.inr ⟨Or.inr (Or.inr ht), Or.inl (hta ht), Or.inr trivial⟩
          · constructor
            · rintro (rfl | ⟨(rfl | rfl | ht), _, hy'⟩)
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact (hy'.resolve_right (by decide) rfl).elim
              · exact Or.inr (Or.inr ht)
            · rintro (rfl | rfl | ht)
              · exact Or.inl rfl
              · exact Or.inr ⟨Or.inl rfl, Or.inr trivial, Or.inl ab⟩
              · exact Or.inr ⟨Or.inr (Or.inr ht), Or.inr trivial, Or.inl (htb ht)⟩
          · constructor
            · rintro (rfl | ⟨h, _, _⟩)
              · exact Or.inl rfl
              · exact Or.inr h
            · rintro (rfl | h)
              · exact Or.inl rfl
              · exact Or.inr ⟨h, Or.inr trivial, Or.inr trivial⟩
        · cases kx <;> cases ky <;> simp only [CircuitNormalization.optional, ite_true, ite_false, Bool.false_eq_true, Finset.mem_insert, hu_iff]
          · constructor
            · rintro (rfl | ⟨(rfl | rfl | ht), hx', hy'⟩)
              · exact Or.inl rfl
              · exact (hy'.resolve_right (by decide) rfl).elim
              · exact (hx'.resolve_right (by decide) rfl).elim
              · exact Or.inr ht
            · rintro (rfl | ht)
              · exact Or.inl rfl
              · exact Or.inr ⟨Or.inr (Or.inr ht), Or.inl (htb ht), Or.inl (hta ht)⟩
          · constructor
            · rintro (rfl | ⟨(rfl | rfl | ht), hx', _⟩)
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact (hx'.resolve_right (by decide) rfl).elim
              · exact Or.inr (Or.inr ht)
            · rintro (rfl | rfl | ht)
              · exact Or.inl rfl
              · exact Or.inr ⟨Or.inl rfl, Or.inl ab, Or.inr trivial⟩
              · exact Or.inr ⟨Or.inr (Or.inr ht), Or.inl (htb ht), Or.inr trivial⟩
          · constructor
            · rintro (rfl | ⟨(rfl | rfl | ht), _, hy'⟩)
              · exact Or.inl rfl
              · exact (hy'.resolve_right (by decide) rfl).elim
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr ht)
            · rintro (rfl | rfl | ht)
              · exact Or.inl rfl
              · exact Or.inr ⟨Or.inr (Or.inl rfl), Or.inr trivial, Or.inl ab.symm⟩
              · exact Or.inr ⟨Or.inr (Or.inr ht), Or.inr trivial, Or.inl (hta ht)⟩
          · constructor
            · rintro (rfl | ⟨h, _, _⟩)
              · exact Or.inl rfl
              · exact Or.inr h
            · rintro (rfl | h)
              · exact Or.inl rfl
              · exact Or.inr ⟨h, Or.inr trivial, Or.inr trivial⟩
      have hfit' : ws.length - 1 + (if kx then 1 else 0) + (if ky then 1 else 0) ≤ b := by
        rcases heq_opt with ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩ <;> omega
      refine ⟨t, ?_, ?_, n, by omega, by rw [ht_fin]; exact nr_child⟩
      · unfold binChildrenD
        rw [if_neg (by omega)]
        apply List.mem_flatMap.mpr; refine ⟨x, hx, List.mem_flatMap.mpr ⟨y, hy, ?_⟩⟩
        rw [if_pos hxy]
        have ho_mem : o' ∈ [0, 1, 2, 3] := by simp; omega
        apply List.mem_flatMap.mpr; refine ⟨o', ho_mem, ?_⟩
        rw [hzo']
        have hnz : z ≠ 0 := useful
        have hcond : (z != 0 && !ws.contains z) = true := by simp [hnz, hz_not]
        rw [if_pos hcond]
        apply List.mem_flatMap.mpr; refine ⟨kx, by cases kx <;> decide, List.mem_flatMap.mpr ⟨ky, by cases ky <;> decide, ?_⟩⟩
        rw [if_pos hfit']; exact List.mem_singleton_self ..
      · intro u hu
        rw [SixInputPrefix.memChild] at hu
        rcases hu with rfl | ⟨huw, _, _⟩
        · exact ⟨normD_idem d _, useful⟩
        · exact hcan u huw
    rcases Nat.lt_or_gt_of_ne ab with hlt | hgt
    · obtain ⟨o', ho', hcomm⟩ := bopD_comm d o a bw ho
      exact mk_child bw a hb_in ha_in hlt kb ka o' ho' hcomm.symm (Or.inr ⟨rfl, rfl, rfl, rfl⟩)
    · exact mk_child a bw ha_in hb_in hgt ka kb o ho rfl (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
def cutsD' (sp : Nat) (ws : List Nat) : Bool := (sp &&& bad false ws) != sp
def sensitiveD' (d pt : Nat) (ds : List (Nat × Nat)) (i : Nat) :=
  collapse 128 6 (pt ^^^ (pt &&& except i ds)) &&& d
def cliqueD' (d out pt : Nat) (ws vs : List Nat) (budget : Nat) (binate : Bool) : Bool :=
  let ds := difTable ws
  let need := if binate then budget + 1 else budget + 2
  decide (ws.Nodup ∧ vs.Nodup ∧ (!binate || vs ≠ []) ∧ need < ws.length + vs.length) &&
  vs.all (fun i => ws.contains i) &&
  (let sensors := vs.map (fun w => (w, sensitiveD' d pt ds w))
   sensors.all (fun a => (!binate || bothSignsD out a.1 a.2) &&
     sensors.all (fun b => decide (b.1 ≤ a.1) || sensorEdge a b)))
def binHintOK' (d out sp pt b : Nat) (ws : List Nat) (code : Nat) : Bool :=
  if code == 0 then cutsD' sp ws
  else if code % 2 == 1 then cliqueD' d out pt ws (SixInputCompact.wordsFor ws (code / 2)) b false
  else cliqueD' d out pt ws (SixInputCompact.wordsFor ws (code / 2)) b true
theorem binHintOK'_sound {d out b : Nat} {ws : List Nat} {code : Nat}
    (hd : Valid full d) (ho : Valid d out) (ok : binHintOK' d out (sparseD d out) (pairTargetsD d out) b ws code = true) :
    ¬ NormPossibleD d out b ws := by
  unfold binHintOK' at ok
  split at ok
  · exact cutsD_sound hd ho ok
  · split at ok
    · exact cliqueD_sound hd ho ok
    · exact cliqueD_sound hd ho ok
def binEdgesOK (d out sp pt b : Nat) (next : List (List Nat)) : List (List Nat) → Nat → Bool
  | [], _ => true
  | t :: ts, s =>
    if s % 2 == 0 then
      cutsD' sp t && binEdgesOK d out sp pt b next ts (s >>> 1)
    else if (s >>> 1) % 2 == 0 then
      decide (next[(s >>> 2) % 512]? = some t) && binEdgesOK d out sp pt b next ts (s >>> 11)
    else
      binHintOK' d out sp pt b t ((s >>> 2) % 1024) && binEdgesOK d out sp pt b next ts (s >>> 12)
theorem binEdgesOK_sound {d out b : Nat} {next : List (List Nat)} {ts : List (List Nat)} {s : Nat}
    (hd : Valid full d) (ho : Valid d out)
    (hlater : ∀ t ∈ next, ¬ NormPossibleD d out b t)
    (ok : binEdgesOK d out (sparseD d out) (pairTargetsD d out) b next ts s = true) : ∀ t ∈ ts, ¬ NormPossibleD d out b t := by
  induction ts generalizing s with
  | nil => simp
  | cons t ts ih =>
    simp only [binEdgesOK] at ok
    split at ok
    · obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp ok
      intro u hu; rcases List.mem_cons.mp hu with rfl | htl
      · exact cutsD_sound hd ho h1
      · exact ih h2 u htl
    · split at ok
      · obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp ok
        intro u hu; rcases List.mem_cons.mp hu with rfl | htl
        · exact hlater _ (List.mem_of_getElem? (of_decide_eq_true h1))
        · exact ih h2 u htl
      · obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp ok
        intro u hu; rcases List.mem_cons.mp hu with rfl | htl
        · exact binHintOK'_sound hd ho h1
        · exact ih h2 u htl
def binLayerOK (d out b : Nat) (cur next : List (List Nat)) (hss : List Nat) : Bool :=
  let sp := sparseD d out
  let pt := pairTargetsD d out
  let ndo := normD d out
  (cur.zip hss).length == cur.length &&
  (cur.zip hss).all fun p =>
    decide p.1.Nodup && !p.1.contains ndo &&
    binEdgesOK d out sp pt (b - 1) next (binChildrenD d b p.1) p.2
theorem binLayerOK_sound {d out b : Nat} {cur next : List (List Nat)} {hss : List Nat}
    (hd : Valid full d) (ho : Valid d out)
    (hlater : ∀ t ∈ next, ¬ NormPossibleD d out (b - 1) t)
    (ok : binLayerOK d out b cur next hss = true) : ∀ ws ∈ cur, ¬ NormPossibleD d out b ws := by
  simp only [binLayerOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.not_eq_true', decide_eq_true_eq] at ok
  intro ws hws hp
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hws
  have hlen : i < (cur.zip hss).length := by omega
  have hmem : (cur.zip hss)[i] ∈ cur.zip hss := List.getElem_mem hlen
  have hp_ok := ok.2 _ hmem
  have hfst : (cur.zip hss)[i].1 = cur[i] := by simp
  rw [hfst] at hp_ok
  rcases binCompleteD hp_ok.1.1 hp with hterm | ⟨t, ht, htp⟩
  · exact Bool.noConfusion (hterm.symm.trans hp_ok.1.2)
  · exact binEdgesOK_sound hd ho hlater hp_ok.2 t ht htp
theorem SliceLB_of_notNormPossible {d L : Nat} {raw : List Nat}
    (hd : Valid full d) (hnt : Nonconstant d (target &&& d)) (hr : ∀ x ∈ raw, Valid d x)
    (hess : (raw.map (normD d)).all (fun w => sensitiveD d (target &&& d) (difTable (raw.map (normD d))) w != 0) = true)
    (hnp : ¬ NormPossibleD d (target &&& d) (L - 1) (raw.map (normD d))) : SliceLB d raw L := by
  refine ⟨hd, hnt, hr, fun q R hRsub hRnt hrun => ?_⟩
  by_contra! hlt
  have hSv : ∀ x ∈ R, Valid d x ∧ Nonconstant d x := fun x hx => ⟨hr x (hRsub x hx), hRnt x hx⟩
  have hex : ∃ b' ≤ q, ∃ S' : Finset Nat, S' ⊆ R.image (normD d) ∧ NormBinRun d (normD d (target &&& d)) b' S' := by
    rcases hrun with r1 | r2
    · exact binRun_toNorm r1 hSv
    · obtain ⟨b', hb', S', hsub, nr⟩ := binRun_toNorm r2 hSv
      rw [normD_inverter d _ (valid_and d target)] at nr
      exact ⟨b', hb', S', hsub, nr⟩
  obtain ⟨b', hb', S', hS'_sub, nr⟩ := hex
  have hsub_raw : S' ⊆ (raw.map (normD d)).toFinset := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (hS'_sub hw)
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, hRsub x hx, rfl⟩)
  have hcan_S' : ∀ x ∈ S', normD d x = x ∧ x ≠ 0 := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (hS'_sub hw)
    exact ⟨normD_idem d x, (normD_nonconst d x).mpr (by rw [hr x (hRsub x hx)]; exact hRnt x hx)⟩
  have hS'_eq : S' = (raw.map (normD d)).toFinset := by
    apply Finset.Subset.antisymm hsub_raw
    intro w hw
    have hwm := List.mem_toFinset.mp hw
    have hsens : sensitiveD d (target &&& d) (difTable (raw.map (normD d))) w ≠ 0 :=
      bne_iff_ne.mp (List.all_eq_true.mp hess w hwm)
    by_contra hnot
    obtain ⟨r, hrb⟩ : ∃ r, (sensitiveD d (target &&& d) (difTable (raw.map (normD d))) w).testBit r = true := by
      by_contra! no; exact hsens (Nat.eq_of_testBit_eq (fun i => by simpa using no i))
    have hs := sensD_sound hd hrb
    obtain ⟨dr, q', dq', sep, oth⟩ := hs
    obtain ⟨_, path⟩ := (nr.toBinRun hcan_S').oldRun
    have hag := path.agree r q' (dr.trans dq'.symm) (fun v hv => oth v (hsub_raw hv) (fun e => hnot (e ▸ hv)))
    rcases normD_eq_or_inv d (target &&& d) with heq | heq
    · rw [valid_and d target] at heq; rw [heq] at hag; exact sep hag
    · rw [valid_and d target] at heq; rw [heq] at hag
      simp only [inverter, Nat.testBit_xor, Nat.testBit_and, dr, dq', Bool.true_and] at hag
      apply sep
      cases a : (target &&& d).testBit r <;> cases b : (target &&& d).testBit q' <;> simp_all
  have hcan_raw : ∀ w ∈ raw.map (normD d), normD d w = w ∧ w ≠ 0 :=
    fun w hw => hcan_S' w (hS'_eq.symm ▸ List.mem_toFinset.mpr hw)
  apply hnp
  exact ⟨hcan_raw, b', by omega, hS'_eq ▸ nr⟩
namespace Compact2
open SixInputCompact
def extras2 (dictionary : Array Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, v => if v == 0 then [] else dictionary[v % 2048 - 1]?.getD 0 :: extras2 dictionary k (v / 2048)
def decodeState2 (dict : Array Nat) (total code : Nat) : State :=
  let u := code % 8
  let xs := wordsFor roots ((code / 8) % 64) ++ extras2 dict 8 (code / 512)
  ⟨xs.foldr insertWord [], total - u, u⟩
def pageBank2 (dict : Array Nat) (total n width : Nat) (pages : Array Nat) (i : Nat) : Option State :=
  if i < n then some (decodeState2 dict total (fieldsAt pages width i)) else none
def hint2 (book : Codebook) (cuts : Array SliceCut) (nCuts : Nat) (s : State) (h : Nat) : Bool :=
  if Nat.blt h nCuts then sliceCutCheck (cuts[h]?.getD ⟨0, 0, 0, []⟩) s
  else packedHint s (book.symbols[h - nCuts]?.getD 0)
theorem hint2_sound {book : Codebook} {cuts : Array SliceCut}
    (hcuts : ∀ i, i < cuts.size → SliceCutOK (cuts[i]?.getD ⟨0, 0, 0, []⟩))
    {s : State} {h : Nat} (ok : hint2 book cuts cuts.size s h = true) : ¬ Possible full target s := by
  unfold hint2 at ok
  split at ok
  · next hlt => exact sliceCut_sound (hcuts h (Nat.blt_eq.mp hlt)) ok
  · exact packedHint_sound ok
def edges2 (book : Codebook) (cuts : Array SliceCut) (nCuts : Nat) (next : Nat → Option State) : List State → Nat → Bool
  | [], _ => true
  | t :: ts, s =>
    if s % 2 == 0 then
      hint2 book cuts nCuts t ((s >>> 1) % 16) && edges2 book cuts nCuts next ts (s >>> 5)
    else if (s >>> 1) % 2 == 0 then
      hint2 book cuts nCuts t (16 + (s >>> 2) % 64) && edges2 book cuts nCuts next ts (s >>> 8)
    else if (s >>> 2) % 2 == 0 then
      hint2 book cuts nCuts t (80 + (s >>> 3) % 1024) && edges2 book cuts nCuts next ts (s >>> 13)
    else
      decide (next ((s >>> 3) % 2048) = some t) && edges2 book cuts nCuts next ts (s >>> 14)
theorem edges2_sound {book cuts next ts s}
    (hcuts : ∀ i, i < cuts.size → SliceCutOK (cuts[i]?.getD ⟨0, 0, 0, []⟩))
    (later : ∀ i t, next i = some t → ¬ Possible full target t)
    (ok : edges2 book cuts cuts.size next ts s = true) : ∀ t ∈ ts, ¬ Possible full target t := by
  induction ts generalizing s with
  | nil => simp
  | cons t ts ih =>
    simp only [edges2] at ok
    split at ok
    · obtain ⟨cut, rest⟩ := Bool.and_eq_true_iff.mp ok
      intro z hz; rcases List.mem_cons.mp hz with rfl | tl
      · exact hint2_sound hcuts cut
      · exact ih rest z tl
    · split at ok
      · obtain ⟨cut, rest⟩ := Bool.and_eq_true_iff.mp ok
        intro z hz; rcases List.mem_cons.mp hz with rfl | tl
        · exact hint2_sound hcuts cut
        · exact ih rest z tl
      · split at ok
        · obtain ⟨cut, rest⟩ := Bool.and_eq_true_iff.mp ok
          intro z hz; rcases List.mem_cons.mp hz with rfl | tl
          · exact hint2_sound hcuts cut
          · exact ih rest z tl
        · obtain ⟨found, rest⟩ := Bool.and_eq_true_iff.mp ok
          intro z hz; rcases List.mem_cons.mp hz with rfl | tl
          · exact later _ _ (of_decide_eq_true found)
          · exact ih rest z tl
def rowOK2 (book : Codebook) (cuts : Array SliceCut) (nCuts : Nat) (next : Nat → Option State) (s : State) (data : Nat) : Bool :=
  !doneAt target s && edges2 book cuts nCuts next (Fused.children s) data
theorem rowOK2_sound {book cuts next s data}
    (hcuts : ∀ i, i < cuts.size → SliceCutOK (cuts[i]?.getD ⟨0, 0, 0, []⟩))
    (past : ∀ i t, next i = some t → ¬ Possible full target t)
    (ok : rowOK2 book cuts cuts.size next s data = true) : ¬ Possible full target s := by
  obtain ⟨fresh, steps⟩ := Bool.and_eq_true_iff.mp ok
  intro run
  rcases Fused.complete run with terminal | ⟨t, mem, r⟩
  · simp [terminal] at fresh
  · exact edges2_sound hcuts past steps t mem r
def chunk2 (book : Codebook) (cuts : Array SliceCut) (nCuts : Nat) (bank next : Nat → Option State) : Nat → Nat → Nat → Bool
  | _, 0, _ => true
  | start, len + 1, code =>
    match bank start with
    | none => false
    | some s =>
      let n := code % 4096
      let bits := code / 4096
      rowOK2 book cuts nCuts next s (bits % (2 ^ n)) && chunk2 book cuts nCuts bank next (start + 1) len (bits >>> n)
theorem chunk2Safe {book cuts bank next len start code}
    (hcuts : ∀ i, i < cuts.size → SliceCutOK (cuts[i]?.getD ⟨0, 0, 0, []⟩))
    (later : ∀ i t, next i = some t → ¬ Possible full target t)
    (pass : chunk2 book cuts cuts.size bank next start len code = true) : SafeN bank start len := by
  induction len generalizing start code with
  | zero => intro i lo hi; omega
  | succ n ih =>
    cases e : bank start with
    | none => simp [chunk2, e] at pass
    | some t =>
      obtain ⟨ok, tail⟩ := Bool.and_eq_true_iff.mp (by simpa only [chunk2, e] using pass)
      intro i lo hi z get
      by_cases eq : i = start
      · subst i; rw [e] at get; exact Option.some.inj get ▸ rowOK2_sound hcuts later ok
      · exact ih tail _ (by omega) (by omega) _ get
theorem pageAfter2 {dict total n width pages} (safe : SafeN (pageBank2 dict total n width pages) 0 n) :
    ∀ i t, pageBank2 dict total n width pages i = some t → ¬ Possible full target t := by
  intro i t get
  by_cases h : i < n
  · exact safe i (by omega) (by omega) _ get
  · simp [pageBank2, h] at get
end Compact2
end SliceLib
end Core

namespace ExactFront
open Core Core.SixInputPrefix Core.SixInputCompact Core.MorningSuffix Core.SliceLib Core.SliceLib.Compact2
def sl0_d : Nat := 0x3333333333333333
def sl0_raw : List Nat := [0x3333333300000000,0x3333000033330000,0x3300330033003300,0x3030303030303030,0x2222222222222222]
def sl0_L0 : List (List Nat) := [[0x33333333,0x333300003333,0x33003300330033,0x303030303030303,0x1111111111111111]]
def sl0_L1_c0 : List (List Nat) := [[0x3333,0x33333333,0x333300003333,0x33003300330033,0x303030303030303,0x1111111111111111],[0x33333333,0x333300003333,0x333333333333,0x33003300330033,0x303030303030303,0x1111111111111111],[0x33333333,0x333300000000,0x333300003333,0x33003300330033,0x303030303030303,0x1111111111111111],[0x33330000,0x33333333,0x333300003333,0x33003300330033,0x303030303030303,0x1111111111111111],[0x330033,0x33333333,0x333300003333,0x33003300330033,0x303030303030303,0x1111111111111111],[0x33333333,0x333300003333,0x33003300330033,0x33003333333333,0x303030303030303,0x1111111111111111],[0x33333333,0x333300003333,0x33003300000000,0x33003300330033,0x303030303030303,0x1111111111111111],[0x33003300,0x33333333,0x333300003333,0x33003300330033,0x303030303030303,0x1111111111111111],[0x33333333,0x3300000033,0x333300003333,0x33003300330033,0x303030303030303,0x1111111111111111],[0x33333333,0x333300003333,0x33333300333333,0x303030303030303,0x1111111111111111],[0x33333333,0x333300003333,0x33003300330033,0x33333300333333,0x303030303030303,0x1111111111111111],[0x33333333,0x333300003333,0x33000000330000,0x303030303030303,0x1111111111111111],[0x33333333,0x333300003333,0x33000000330000,0x33003300330033,0x303030303030303,0x1111111111111111],[0x33333333,0x330000003300,0x333300003333,0x33003300330033,0x303030303030303,0x1111111111111111],[0x33333333,0x333300003333,0x33003300330033,0x303030303030303,0x303030333333333,0x1111111111111111],[0x30303030,0x33333333,0x333300003333,0x33003300330033,0x303030303030303,0x1111111111111111]]
def sl0_L1_c1 : List (List Nat) := [[0x33333333,0x30300000303,0x333300003333,0x33003300330033,0x303030303030303,0x1111111111111111],[0x33333333,0x333300003333,0x33003300330033,0x303000003030000,0x303030303030303,0x1111111111111111],[0x33333333,0x333300003333,0x3000300030003,0x33003300330033,0x303030303030303,0x1111111111111111],[0x33333333,0x333300003333,0x33003300330033,0x303030303030303,0x333033303330333,0x1111111111111111],[0x33333333,0x333300003333,0x33003300330033,0x300030003000300,0x303030303030303,0x1111111111111111],[0x33333333,0x333300003333,0x30003000300030,0x33003300330033,0x303030303030303,0x1111111111111111],[0x11111111,0x33333333,0x333300003333,0x33003300330033,0x303030303030303,0x1111111111111111],[0x33333333,0x333300003333,0x33003300330033,0x303030303030303,0x1111111100000000,0x1111111111111111],[0x33333333,0x333300003333,0x33003300330033,0x303030303030303,0x1111111111111111,0x1111333311113333],[0x33333333,0x222200002222,0x333300003333,0x33003300330033,0x303030303030303,0x1111111111111111],[0x33333333,0x333300003333,0x11001100110011,0x33003300330033,0x303030303030303,0x1111111111111111],[0x33333333,0x333300003333,0x33003300330033,0x303030303030303,0x1111111111111111,0x1133113311331133],[0x33333333,0x333300003333,0x33003300330033,0x303030303030303,0x1100110011001100,0x1111111111111111],[0x33333333,0x333300003333,0x22002200220022,0x33003300330033,0x303030303030303,0x1111111111111111]]
def sl0_L1 : List (List Nat) := sl0_L1_c0 ++ sl0_L1_c1
def sl0_L2_c0 : List (List Nat) := [[0x33330000,0x33333333,0x333300003333,0x33003300330033,0x303030303030303,0x1111111111111111],[0x3333,0x33333333,0x333333333333,0x33003300330033,0x303030303030303,0x1111111111111111],[0x33333333,0x333300003333,0x33003300333333,0x303030303030303,0x1111111111111111],[0x33333333,0x333300003333,0x33003300330033,0x33003300333333,0x303030303030303,0x1111111111111111],[0x3333,0x33333333,0x333300003333,0x33003300330033,0x33003333333333,0x303030303030303,0x1111111111111111],[0x3333,0x33333333,0x333300003333,0x33003300000000,0x33003300330033,0x303030303030303,0x1111111111111111],[0x33330000,0x33333333,0x333333333333,0x33003300330033,0x303030303030303,0x1111111111111111],[0x33333333,0x333300003333,0x333333333333,0x33003300330033,0x33003333333333,0x303030303030303,0x1111111111111111],[0x33333333,0x333300003333,0x333333333333,0x33003300000000,0x33003300330033,0x303030303030303,0x1111111111111111],[0x33333333,0x333333333333,0x33333300333333,0x303030303030303,0x1111111111111111],[0x33333333,0x333300003333,0x333333333333,0x33333300333333,0x303030303030303,0x1111111111111111],[0x33333333,0x333333333333,0x33003300330033,0x33333300333333,0x303030303030303,0x1111111111111111],[0x33333333,0x333300003333,0x333333333333,0x33003300330033,0x33333300333333,0x303030303030303,0x1111111111111111],[0x33333333,0x333300003333,0x333333333333,0x33000000330000,0x303030303030303,0x1111111111111111],[0x33333333,0x333300003333,0x333333333333,0x33000000330000,0x33003300330033,0x303030303030303,0x1111111111111111],[0x33333333,0x330000003300,0x333333333333,0x33003300330033,0x303030303030303,0x1111111111111111]]
def sl0_L2_c1 : List (List Nat) := [[0x33333333,0x333300003333,0x333333333333,0x33003300330033,0x33333333333333,0x303030303030303,0x1111111111111111],[0x33333333,0x333300003333,0x333333333333,0x33000000000000,0x33003300330033,0x303030303030303,0x1111111111111111],[0x33333333,0x333300003333,0x333333333333,0x33003300330033,0x303030303030303,0x333033303330333,0x1111111111111111],[0x33333333,0x333300003333,0x333333333333,0x30003000300030,0x33003300330033,0x303030303030303,0x1111111111111111],[0x33333333,0x333300003333,0x333333333333,0x11001100110011,0x33003300330033,0x303030303030303,0x1111111111111111],[0x33333333,0x333300003333,0x333333333333,0x33003300330033,0x303030303030303,0x1100110011001100,0x1111111111111111],[0x33333333,0x333300003333,0x333333333333,0x33003300330033,0x303030303030303,0x1111111111111111],[0x33333333,0x333300000000,0x333300003333,0x33003300330033,0x33003333333333,0x303030303030303,0x1111111111111111],[0x33333333,0x333300000000,0x333300003333,0x33003300000000,0x33003300330033,0x303030303030303,0x1111111111111111],[0x33333333,0x333300003333,0x33000000330033,0x303030303030303,0x1111111111111111],[0x33333333,0x333300000000,0x33333300333333,0x303030303030303,0x1111111111111111],[0x33333333,0x333300000000,0x33003300330033,0x33333300333333,0x303030303030303,0x1111111111111111],[0x33333333,0x333300003333,0x33003300330033,0x303000003030303,0x1111111111111111],[0x33333333,0x333300003333,0x33003300330033,0x303030303030303,0x1111333311111111],[0x33333333,0x333300003333,0x33003300330033,0x33003333330033,0x303030303030303,0x1111111111111111],[0x33330000,0x33333333,0x333300003333,0x33003300330033,0x33003333330033,0x303030303030303,0x1111111111111111]]
def sl0_L2_c2 : List (List Nat) := [[0x33330000,0x33333333,0x333300003333,0x33003300000033,0x33003300330033,0x303030303030303,0x1111111111111111],[0x33000000,0x33333333,0x333300003333,0x33003300330033,0x303030303030303,0x1111111111111111],[0x33330000,0x33333333,0x333300003333,0x33003300330033,0x33003333333333,0x303030303030303,0x1111111111111111],[0x33330000,0x33333333,0x333300003333,0x33003300000000,0x33003300330033,0x303030303030303,0x1111111111111111],[0x33330000,0x33333333,0x333300003333,0x33333300333333,0x303030303030303,0x1111111111111111],[0x33330000,0x33333333,0x333300003333,0x33003300330033,0x33333300333333,0x303030303030303,0x1111111111111111],[0x33330000,0x33333333,0x333300003333,0x33000000330000,0x303030303030303,0x1111111111111111],[0x33330000,0x33333333,0x333300003333,0x33000000330000,0x33003300330033,0x303030303030303,0x1111111111111111],[0x33330000,0x33333333,0x333300003333,0x33003300330033,0x303030303030303,0x333033303330333,0x1111111111111111],[0x33330000,0x33333333,0x333300003333,0x30003000300030,0x33003300330033,0x303030303030303,0x1111111111111111],[0x33330000,0x33333333,0x333300003333,0x11001100110011,0x33003300330033,0x303030303030303,0x1111111111111111],[0x33330000,0x33333333,0x333300003333,0x33003300330033,0x303030303030303,0x1100110011001100,0x1111111111111111],[0x33333333,0x333300333333,0x33003300330033,0x303030303030303,0x1111111111111111],[0x33333333,0x333300003333,0x333300333333,0x33003300330033,0x303030303030303,0x1111111111111111],[0x330033,0x33333333,0x333300003333,0x33333300333333,0x303030303030303,0x1111111111111111],[0x33333333,0x333300003333,0x33003333333333,0x33333300333333,0x303030303030303,0x1111111111111111]]
def sl0_L2_c3 : List (List Nat) := [[0x33333333,0x333300003333,0x33000000330000,0x33003333333333,0x303030303030303,0x1111111111111111],[0x33333333,0x333300003333,0x33000033330000,0x33003300330033,0x303030303030303,0x1111111111111111],[0x33333333,0x333300003333,0x11001111111111,0x33003300330033,0x33003333333333,0x303030303030303],[0x33333333,0x333300003333,0x22002222222222,0x33003300330033,0x303030303030303],[0x33333333,0x333300003333,0x22002222222222,0x33003300330033,0x33003333333333,0x303030303030303],[0x33333333,0x333300003333,0x33003300330033,0x33003333333333,0x303030303030303,0x1111111111111111],[0x33333333,0x333300003333,0x33003300330033,0x33333300003333,0x303030303030303,0x1111111111111111],[0x33333333,0x333300003333,0x33003300000000,0x33333300333333,0x303030303030303,0x1111111111111111],[0x33333333,0x333300003333,0x33003300330033,0x333033303030303,0x1111111111111111],[0x33333333,0x333300003333,0x33003300330033,0x300030003030303,0x1111111111111111],[0x33333333,0x333300003333,0x333333003333,0x33003300330033,0x303030303030303,0x1111111111111111],[0x33003300,0x33333333,0x333300003333,0x33333300333333,0x303030303030303,0x1111111111111111],[0x33003300,0x33333333,0x333300003333,0x33000000330000,0x303030303030303,0x1111111111111111],[0x33333333,0x3333333333,0x333300003333,0x33003300330033,0x303030303030303,0x1111111111111111],[0x33333333,0x333300003333,0x33000000330000,0x303030303030303,0x1111111111111111],[0x333333,0x33333333,0x333300003333,0x33333300333333,0x303030303030303,0x1111111111111111]]
def sl0_L2_c4 : List (List Nat) := [[0x33333333,0x333300003333,0x33333300333333,0x33333333333333,0x303030303030303,0x1111111111111111],[0x33333333,0x333300003333,0x33333300000000,0x33333300333333,0x303030303030303,0x1111111111111111],[0x33000000,0x33333333,0x333300003333,0x33333300333333,0x303030303030303,0x1111111111111111],[0x33333333,0x33000000330000,0x33333300333333,0x303030303030303,0x1111111111111111],[0x33333333,0x333300003333,0x33000000330000,0x33333300333333,0x303030303030303,0x1111111111111111],[0x33333333,0x333300003333,0x33333300333333,0x303030303030303,0x303030333333333,0x1111111111111111],[0x30303030,0x33333333,0x333300003333,0x33333300333333,0x303030303030303,0x1111111111111111],[0x33333333,0x333300003333,0x33333300333333,0x303030303030303,0x333333303333333,0x1111111111111111],[0x33333333,0x333300003333,0x30303000303030,0x33333300333333,0x303030303030303,0x1111111111111111],[0x11111111,0x33333333,0x333300003333,0x33333300333333,0x303030303030303,0x1111111111111111],[0x33333333,0x333300003333,0x33333300333333,0x303030303030303,0x1111111100000000,0x1111111111111111],[0x33333333,0x33333300333333,0x303030303030303,0x1111111111111111,0x1111333311113333],[0x33333333,0x222200002222,0x33333300333333,0x303030303030303,0x1111111111111111],[0x33333333,0x333300003333,0x11111100111111,0x33333300333333,0x303030303030303],[0x33333333,0x333300003333,0x11111100111111,0x33333300333333,0x303030303030303,0x1111111111111111],[0x33333333,0x333300003333,0x33333300333333,0x303030303030303,0x1100000011000000,0x1111111111111111]]
def sl0_L2_c5 : List (List Nat) := [[0x33333333,0x333300003333,0x22222200222222,0x33333300333333,0x303030303030303],[0x333333,0x33333333,0x333300003333,0x33003300330033,0x303030303030303,0x1111111111111111],[0x333333,0x33333333,0x333300003333,0x33003300330033,0x33333300333333,0x303030303030303,0x1111111111111111],[0x33333333,0x333300003333,0x33003300330033,0x33333300000000,0x303030303030303,0x1111111111111111],[0x33333333,0x333300003333,0x33003300330033,0x33333300000000,0x33333300333333,0x303030303030303,0x1111111111111111],[0x33333333,0x333300003333,0x33003300330033,0x33333300333333,0x303030303030303,0x303030333333333,0x1111111111111111],[0x30303030,0x33333333,0x333300003333,0x33003300330033,0x33333300333333,0x303030303030303,0x1111111111111111],[0x33333333,0x333300003333,0x33333300333333,0x303030303030303,0x333033303330333,0x1111111111111111],[0x33333333,0x333300003333,0x30003000300030,0x33333300333333,0x303030303030303,0x1111111111111111],[0x33333333,0x333300003333,0x11001100110011,0x33333300333333,0x303030303030303,0x1111111111111111],[0x33333333,0x333300003333,0x33333300333333,0x303030303030303,0x1100110011001100,0x1111111111111111],[0x33333333,0x333300003333,0x11111100111111,0x33003300330033,0x303030303030303],[0x33333333,0x333300003333,0x11111100111111,0x33003300330033,0x33333300333333,0x303030303030303],[0x33333333,0x333300003333,0x22222200222222,0x33003300330033,0x303030303030303],[0x33333333,0x333300003333,0x22222200222222,0x33003300330033,0x33333300333333,0x303030303030303],[0x33333333,0x333300003333,0x33000000330000,0x33000033333333,0x303030303030303,0x1111111111111111]]
def sl0_L2_c6 : List (List Nat) := [[0x33003333,0x33333333,0x333300003333,0x33000000330000,0x303030303030303,0x1111111111111111],[0x33333333,0x333300003333,0x33333300333333,0x303030303030303,0x1111111111111111],[0x33333333,0x333300003333,0x33000000330000,0x303030303030303,0x303030333333333,0x1111111111111111],[0x30303030,0x33333333,0x333300003333,0x33000000330000,0x303030303030303,0x1111111111111111],[0x33333333,0x333300003333,0x33000033333333,0x33003300330033,0x303030303030303,0x1111111111111111],[0x33333333,0x333300003333,0x33003300330033,0x33333300333333,0x303030303030303,0x1111111111111111],[0x33330033,0x33333333,0x333300003333,0x33003300330033,0x303030303030303,0x1111111111111111],[0x33333333,0x333300003333,0x33003300330033,0x303000033330000,0x303030303030303,0x1111111111111111],[0x33333333,0x333300003333,0x333330303333,0x33003300330033,0x303030303030303,0x1111111111111111],[0x30303030,0x33333333,0x333300003333,0x33003300330033,0x303000003030000,0x1111111111111111],[0x30303030,0x33333333,0x333300003333,0x33003300330033,0x333033303330333,0x1111111111111111],[0x30303030,0x33333333,0x333300003333,0x33003300330033,0x300030003000300,0x1111111111111111],[0x33333333,0x333300003333,0x33003300330033,0x303030303030303,0x1111111101010101],[0x33333333,0x30333333333,0x333300003333,0x33003300330033,0x303030303030303,0x1111111111111111],[0x33333333,0x333300003333,0x33003000330030,0x303030303030303,0x1111111111111111],[0x333300003333,0x33003300330033,0x303000033333333,0x303030303030303,0x1111111111111111]]
def sl0_L2_c7 : List (List Nat) := [[0x33333333,0x333300003333,0x33003300330033,0x303000033333333,0x303030303030303,0x1111111111111111],[0x33333333,0x333300003333,0x3000333333333,0x33003300330033,0x303030303030303,0x1111111111111111],[0x33333333,0x333300003333,0x33003300330033,0x111011101110111,0x303030303030303],[0x33333333,0x333300003333,0x33003300330033,0x300030033333333,0x303030303030303,0x1111111111111111],[0x33333333,0x333300003333,0x30333300303333,0x33003300330033,0x303030303030303,0x1111111111111111],[0x33333333,0x333300003333,0x333311113333,0x33003300330033,0x303030303030303,0x1111111111111111],[0x11111111,0x33333333,0x333300003333,0x33003300330033,0x303030303030303,0x1111333311113333],[0x33333333,0x333300003333,0x33003300330033,0x303030303030303,0x1111111111111111,0x1111333300003333],[0x33333333,0x333300003333,0x33003300330033,0x303030303030303,0x1111111111111111,0x1111333300000000],[0x33333333,0x222233333333,0x333300003333,0x33003300330033,0x303030303030303,0x1111111111111111],[0x33333333,0x333300003333,0x33001100330011,0x303030303030303,0x1111111111111111],[0x33333333,0x333300003333,0x33003300330033,0x303010103030101,0x1111111111111111],[0x33333333,0x11333300113333,0x33003300330033,0x303030303030303,0x1111111111111111],[0x33333333,0x333300003333,0x11333300113333,0x33003300330033,0x303030303030303,0x1111111111111111],[0x33333333,0x333300003333,0x22002233333333,0x33003300330033,0x303030303030303,0x1111111111111111],[0x33333333,0x333300003333,0x33003300330033,0x301030103010301,0x1111111111111111]]
def sl0_L2 : List (List Nat) := sl0_L2_c0 ++ sl0_L2_c1 ++ sl0_L2_c2 ++ sl0_L2_c3 ++ sl0_L2_c4 ++ sl0_L2_c5 ++ sl0_L2_c6 ++ sl0_L2_c7
def sl0_L3_c0 : List (List Nat) := [[0x33333333,0x333333333333,0x33003300333333,0x303030303030303,0x1111111111111111],[0x33333333,0x333333333333,0x33003300330033,0x33003300333333,0x303030303030303,0x1111111111111111],[0x3333,0x333333333333,0x33003300000000,0x33003300330033,0x303030303030303,0x1111111111111111],[0x33333333,0x333300003333,0x33003300000000,0x33003300333333,0x303030303030303,0x1111111111111111],[0x33333333,0x333300003333,0x11001100111111,0x33003300333333,0x303030303030303],[0x33333333,0x333333333333,0x33003300330033,0x33003333330033,0x303030303030303,0x1111111111111111],[0x33333333,0x333333333333,0x33003333333333,0x33333300333333,0x303030303030303,0x1111111111111111],[0x33333333,0x333333333333,0x33000033330000,0x33003300330033,0x303030303030303,0x1111111111111111],[0x33333333,0x333333333333,0x33003300330033,0x33333300003333,0x303030303030303,0x1111111111111111],[0x33333333,0x333333333333,0x33003300000000,0x33333300333333,0x303030303030303,0x1111111111111111],[0x333333,0x333333333333,0x33333300333333,0x303030303030303,0x1111111111111111],[0x33333333,0x333333333333,0x33333300333333,0x33333333333333,0x303030303030303,0x1111111111111111],[0x333333333333,0x33333300000000,0x33333300333333,0x303030303030303,0x1111111111111111],[0x33333333,0x333333333333,0x33333300000000,0x33333300333333,0x303030303030303,0x1111111111111111],[0x33333333,0x333300333333,0x33333300333333,0x303030303030303,0x1111111111111111],[0x33333333,0x333333333333,0x33000000000000,0x33333300333333,0x303030303030303,0x1111111111111111]]
def sl0_L3_c1 : List (List Nat) := [[0x33333333,0x333333333333,0x33333300333333,0x303030303030303,0x333333303333333,0x1111111111111111],[0x33333333,0x333333333333,0x30303000303030,0x33333300333333,0x303030303030303,0x1111111111111111],[0x33333333,0x333333333333,0x11111100111111,0x33333300333333,0x303030303030303],[0x33333333,0x333333333333,0x11111100111111,0x33333300333333,0x303030303030303,0x1111111111111111],[0x33333333,0x333333333333,0x33333300333333,0x303030303030303,0x1100000011000000,0x1111111111111111],[0x33333333,0x333333333333,0x22222200222222,0x33333300333333,0x303030303030303],[0x333300003333,0x333333333333,0x33333300000000,0x33333300333333,0x303030303030303,0x1111111111111111],[0x33333333,0x333333333333,0x33000000330000,0x33333300333333,0x303030303030303,0x1111111111111111],[0x33333333,0x333300003333,0x333333333333,0x11111100111111,0x33333300333333,0x303030303030303],[0x333333,0x333333333333,0x33003300330033,0x303030303030303,0x1111111111111111],[0x333333,0x333333333333,0x33003300330033,0x33333300333333,0x303030303030303,0x1111111111111111],[0x333333333333,0x33003300330033,0x33333300000000,0x33333300333333,0x303030303030303,0x1111111111111111],[0x33333333,0x333333333333,0x33333300333333,0x303030303030303,0x333033303330333,0x1111111111111111],[0x33333333,0x333333333333,0x11111100111111,0x33003300330033,0x33333300333333,0x303030303030303],[0x33333333,0x333333333333,0x22222200222222,0x33003300330033,0x33333300333333,0x303030303030303],[0x333300003333,0x333333333333,0x33003300330033,0x33333300000000,0x303030303030303,0x1111111111111111]]
def sl0_L3_c2 : List (List Nat) := [[0x33333333,0x333300003333,0x333333333333,0x11111100111111,0x33003300330033,0x303030303030303],[0x333300003333,0x333333333333,0x33000000330000,0x33000033333333,0x303030303030303,0x1111111111111111],[0x33333333,0x333333333333,0x33333300333333,0x303030303030303,0x1111111111111111],[0x333300003333,0x333333333333,0x33000033333333,0x33003300330033,0x303030303030303,0x1111111111111111],[0x33333333,0x333333333333,0x33003300330033,0x33333300333333,0x303030303030303,0x1111111111111111],[0x33333333,0x333300003333,0x333333333333,0x33003300330033,0x111011101110111,0x303030303030303],[0x33333333,0x333333333333,0x30333300303333,0x33003300330033,0x303030303030303,0x1111111111111111],[0x33333333,0x333333333333,0x11333300113333,0x33003300330033,0x303030303030303,0x1111111111111111],[0x33333333,0x333300000000,0x33003333333333,0x33333300333333,0x303030303030303,0x1111111111111111],[0x33333333,0x333300000000,0x33003300000000,0x33333300333333,0x303030303030303,0x1111111111111111],[0x33333333,0x333300000000,0x33333300333333,0x33333333333333,0x303030303030303,0x1111111111111111],[0x33333333,0x333300000000,0x33333300000000,0x33333300333333,0x303030303030303,0x1111111111111111],[0x33333333,0x33000000333333,0x33333300333333,0x303030303030303,0x1111111111111111],[0x33333333,0x33333300333333,0x303030303030303,0x1111333311111111],[0x33333333,0x333300000000,0x11111100111111,0x33333300333333,0x303030303030303],[0x33330000,0x333300003333,0x33333300000000,0x33333300333333,0x303030303030303,0x1111111111111111]]
def sl0_L3_c3 : List (List Nat) := [[0x33330000,0x33333333,0x33000000330000,0x33333300333333,0x303030303030303,0x1111111111111111],[0x33330000,0x33333333,0x333300003333,0x11111100111111,0x33333300333333,0x303030303030303],[0x33330000,0x33333333,0x333300003333,0x11111100111111,0x33003300330033,0x303030303030303],[0x33330000,0x333300003333,0x33000000330000,0x33000033333333,0x303030303030303,0x1111111111111111],[0x33330000,0x33333333,0x333300003333,0x33003300330033,0x111011101110111,0x303030303030303],[0x33330000,0x33333333,0x11333300113333,0x33003300330033,0x303030303030303,0x1111111111111111],[0x33333333,0x33000033330000,0x33333300333333,0x303030303030303,0x1111111111111111],[0x33333333,0x333300003333,0x33333300333333,0x333033303030303,0x1111111111111111],[0x33333333,0x333300003333,0x33333300000000,0x33333300333333,0x303030303030303,0x1111111111111111],[0x333333,0x33333333,0x33000000330000,0x33333300333333,0x303030303030303,0x1111111111111111],[0x333333,0x33333333,0x333300003333,0x11111100111111,0x33333300333333,0x303030303030303],[0x333333,0x33333333,0x333300003333,0x22222200222222,0x33333300333333,0x303030303030303],[0x33333333,0x33333300333333,0x33333333333333,0x303030303030303,0x1111111111111111,0x1111333311113333],[0x33333333,0x222200002222,0x33333300333333,0x33333333333333,0x303030303030303,0x1111111111111111],[0x33333333,0x33000000000000,0x33333300000000,0x33333300333333,0x303030303030303,0x1111111111111111],[0x33333333,0x333300003333,0x33000000330000,0x33333300000000,0x303030303030303,0x1111111111111111]]
def sl0_L3_c4 : List (List Nat) := [[0x33333333,0x33000000330000,0x33333300000000,0x33333300333333,0x303030303030303,0x1111111111111111],[0x333300003333,0x33333300000000,0x33333300333333,0x303030303030303,0x303030333333333,0x1111111111111111],[0x30303030,0x333300003333,0x33333300000000,0x33333300333333,0x303030303030303,0x1111111111111111],[0x33333333,0x333300003333,0x33333300333333,0x333333303030303,0x1111111111111111],[0x33333333,0x333300003333,0x33333300000000,0x33333300333333,0x333333303030303,0x1111111111111111],[0x33333333,0x333300003333,0x33333300000000,0x33333300333333,0x300000003030303,0x1111111111111111],[0x33333333,0x33333300000000,0x33333300333333,0x303030303030303,0x1111111111111111,0x1111333311113333],[0x33333333,0x222200002222,0x33333300000000,0x33333300333333,0x303030303030303,0x1111111111111111],[0x33333333,0x333300003333,0x11111100111111,0x33333300000000,0x33333300333333,0x303030303030303],[0x33333333,0x333300003333,0x22222200222222,0x33333300000000,0x33333300333333,0x303030303030303],[0x33333333,0x333300003333,0x33333300333333,0x303030333030303,0x1111111111111111],[0x33333333,0x33000033333333,0x33333300333333,0x303030303030303,0x1111111111111111],[0x33333333,0x333300003333,0x33000033333333,0x33333300333333,0x303030303030303,0x1111111111111111],[0x33333333,0x333300003333,0x30303000303030,0x33333300333333,0x303030333333333,0x1111111111111111],[0x33333333,0x333300003333,0x11111100111111,0x33333300333333,0x303030303030303,0x303030333333333],[0x33333333,0x333330303333,0x33333300333333,0x303030303030303,0x1111111111111111]]
def sl0_L3_c5 : List (List Nat) := [[0x30303030,0x33333333,0x333300003333,0x33333300333333,0x333333303333333,0x1111111111111111],[0x33333333,0x333300003333,0x33333300333333,0x303030303030303,0x1111111101010101],[0x30303030,0x33333333,0x333300003333,0x11111100111111,0x33333300333333,0x303030303030303],[0x33333333,0x333300003333,0x33333300333333,0x303030303030303,0x333333300000000,0x1111111111111111],[0x33333333,0x333300003333,0x33333300333333,0x111111101111111,0x303030303030303],[0x33333333,0x33333300333333,0x303030303030303,0x1111111111111111,0x1111333300000000],[0x33333333,0x11333300113333,0x33333300333333,0x303030303030303,0x1111111111111111],[0x33333333,0x222233333333,0x33333300333333,0x303030303030303,0x1111111111111111],[0x33333333,0x222200002222,0x11111100111111,0x33333300333333,0x303030303030303],[0x33333333,0x333300003333,0x11111100111111,0x11111133333333,0x33333300333333,0x303030303030303],[0x33222222,0x33333333,0x333300003333,0x11111100111111,0x33333300333333,0x303030303030303],[0x33333333,0x11111100111111,0x11333300113333,0x33333300333333,0x303030303030303],[0x33333333,0x333300003333,0x11111100111111,0x33333300333333,0x303030303030303],[0x333333,0x33333333,0x333300003333,0x11111100111111,0x33003300330033,0x303030303030303],[0x333333,0x33333333,0x333300003333,0x22222200222222,0x33003300330033,0x303030303030303],[0x33333333,0x333330303333,0x33003300330033,0x33333300333333,0x303030303030303,0x1111111111111111]]
def sl0_L3_c6 : List (List Nat) := [[0x30303030,0x33333333,0x333300003333,0x33333300333333,0x333033303330333,0x1111111111111111],[0x33333333,0x333300003333,0x33333300333333,0x111011101110111,0x303030303030303],[0x113333,0x33333333,0x11333300113333,0x33003300330033,0x303030303030303,0x1111111111111111],[0x33333333,0x11333300113333,0x11333333333333,0x33003300330033,0x303030303030303,0x1111111111111111],[0x33333333,0x11333300000000,0x11333300113333,0x33003300330033,0x303030303030303,0x1111111111111111],[0x33220000,0x33333333,0x11333300113333,0x33003300330033,0x303030303030303,0x1111111111111111]]
def sl0_L3 : List (List Nat) := sl0_L3_c0 ++ sl0_L3_c1 ++ sl0_L3_c2 ++ sl0_L3_c3 ++ sl0_L3_c4 ++ sl0_L3_c5 ++ sl0_L3_c6
def sl0_L4_c0 : List (List Nat) := [[0x333333333333,0x33003300000000,0x33003300333333,0x303030303030303,0x1111111111111111],[0x33333333,0x333333333333,0x11001100111111,0x33003300333333,0x303030303030303],[0x333333333333,0x33333300000000,0x33333300333333,0x303030303030303,0x1111111111111111],[0x333333,0x333333333333,0x11111100111111,0x33333300333333,0x303030303030303],[0x333333,0x333333333333,0x22222200222222,0x33333300333333,0x303030303030303],[0x333333333333,0x33333300000000,0x33333300333333,0x333333303030303,0x1111111111111111],[0x333333333333,0x33333300000000,0x33333300333333,0x300000003030303,0x1111111111111111],[0x333333333333,0x11111100111111,0x33333300000000,0x33333300333333,0x303030303030303],[0x333333333333,0x22222200222222,0x33333300000000,0x33333300333333,0x303030303030303],[0x333333333333,0x33000033333333,0x33333300333333,0x303030303030303,0x1111111111111111],[0x33333333,0x333333333333,0x33333300333333,0x111111101111111,0x303030303030303],[0x33333333,0x11111100111111,0x11333333333333,0x33333300333333,0x303030303030303],[0x33333333,0x222233222222,0x11111100111111,0x33333300333333,0x303030303030303],[0x33333333,0x333333333333,0x11111100111111,0x33333300333333,0x303030303030303],[0x333333,0x333333333333,0x11111100111111,0x33003300330033,0x303030303030303],[0x333333,0x333333333333,0x22222200222222,0x33003300330033,0x303030303030303]]
def sl0_L4_c1 : List (List Nat) := [[0x33333333,0x333333333333,0x33333300333333,0x111011101110111,0x303030303030303],[0x33333333,0x33000000333333,0x33333333333333,0x303030303030303,0x1111111111111111],[0x33333333,0x33333300333333,0x33333333333333,0x303030303030303,0x1111333311111111],[0x33333333,0x33000000333333,0x33333300000000,0x303030303030303,0x1111111111111111],[0x33333333,0x33333300000000,0x33333300333333,0x303030303030303,0x1111333311111111],[0x33333333,0x11333300111111,0x33333300333333,0x303030303030303],[0x33333300333333,0x33333333333333,0x303030303030303,0x1111111111111111,0x1111333300000000],[0x222233333333,0x33333300000000,0x33333300333333,0x303030303030303,0x1111111111111111],[0x33333333,0x333330303333,0x11111100111111,0x33333300333333,0x303030303030303],[0x33333333,0x22000000333333,0x33333300333333,0x303030303030303,0x1111111111111111],[0x33333333,0x222233333333,0x11111100111111,0x33333300333333,0x303030303030303],[0x33222222,0x33333333,0x11333300113333,0x33333300333333,0x303030303030303],[0x33333333,0x11111100111111,0x11333300000000,0x33333300333333,0x303030303030303]]
def sl0_L4 : List (List Nat) := sl0_L4_c0 ++ sl0_L4_c1
def sl0_L5 : List (List Nat) := [[0x22000000333333,0x33333333333333,0x303030303030303,0x1111111111111111]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem sl0_p5 : ∀ ws ∈ sl0_L5, ¬ NormPossibleD sl0_d (target &&& sl0_d) 3 ws :=
  binLayerOK_sound (hss := [0x0]) (by decide) (by decide) (next := []) (fun _ h => by cases h) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem sl0_p4_c0 : ∀ ws ∈ sl0_L4_c0, ¬ NormPossibleD sl0_d (target &&& sl0_d) 4 ws :=
  binLayerOK_sound (hss := [0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xb00,0x0,0x0,0x0,0x0,0x0,0x0]) (by decide) (by decide) sl0_p5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem sl0_p4_c1 : ∀ ws ∈ sl0_L4_c1, ¬ NormPossibleD sl0_d (target &&& sl0_d) 4 ws :=
  binLayerOK_sound (hss := [0x0,0x0,0x58016000000,0xdc0000,0x2c0dc00,0x58010c0016016000000,0x2c001000000,0x0,0x0,0x16000000010016,0x0,0x580000058,0x2c0]) (by decide) (by decide) sl0_p5 (by decide +kernel)
theorem sl0_p4 : ∀ ws ∈ sl0_L4, ¬ NormPossibleD sl0_d (target &&& sl0_d) 4 ws := by
  intro ws hw; simp only [sl0_L4, List.mem_append] at hw
  rcases hw with hw | h1
  swap; · exact sl0_p4_c1 ws h1
  exact sl0_p4_c0 ws hw
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem sl0_p3_c0 : ∀ ws ∈ sl0_L3_c0, ¬ NormPossibleD sl0_d (target &&& sl0_d) 5 ws :=
  binLayerOK_sound (hss := [0x10c0002800000000000000000000100118026016,0x1180008,0x80,0xb00b000000002,0x2c02c001600580000058002c000000160050,0x0,0x43031c000000011800b004600b0,0xb00,0x460016000,0x460ce00000b004600b0,0x88000d00000000000000000118046002408c046046,0x21818e000000000b0120058046,0x4200074000000000006402a000004604600980011804600026,0x460ce000013013011805802c,0xb0000b0058002c00000000000000160160013002c0002c0230,0x2306700000b004604a]) (by decide) (by decide) sl0_p4 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem sl0_p3_c1 : ∀ ws ∈ sl0_L3_c1, ¬ NormPossibleD sl0_d (target &&& sl0_d) 5 ws :=
  binLayerOK_sound (hss := [0x8c0520106000005802c03e02300000,0x8600000000000,0x43023000b0005800e800680c400b40000026016,0x46002c0160000000011819c0,0x6a0000001600b011807c00000,0x86008300021808600000000d408c002c001600420022000b00058000026016,0x580026,0xb00460460160094,0x26,0x460118001180460046046,0x3d01c80000000000,0x460000,0x8c082000000058000000,0x2c03900058000,0x2c03d00058000,0x2c000024]) (by decide) (by decide) sl0_p4 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem sl0_p3_c2 : ∀ ws ∈ sl0_L3_c2, ¬ NormPossibleD sl0_d (target &&& sl0_d) 5 ws :=
  binLayerOK_sound (hss := [0xd400000,0x58013004a,0x10c001a802c001600000000000000016000b000900118026016,0x4a00160,0x5802300580,0x10400,0x460000160,0x160058000000460000160,0x2c00b008c00000002c00230,0x2c0000b067000000b0,0x1600580124000000230450,0x1440000b06700026800b009,0x580005802c02c0ac005800b0000058002c000001600430005805802681140002c0230,0x16002c005800b001602b005800b00160aa0130026002c011800b0016002c005802301b002c0098158026008c05101240118,0xb002c002c0106000b00b005805800002c005802c02c2a800001306a,0x9]) (by decide) (by decide) sl0_p4 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem sl0_p3_c3 : ∀ ws ∈ sl0_L3_c3, ¬ NormPossibleD sl0_d (target &&& sl0_d) 5 ws :=
  binLayerOK_sound (hss := [0x160002c08c,0x6a,0x0,0x0,0x0,0x16000000000058,0x860008600b0005800000000000000058002c001600130002c0230,0x2c0002c00b0000b0058002c0000000002c00160000058058000019c0670,0x5805800000b0058012,0x478013002c02c,0xd002c02c,0xbc000011002c02c,0x5801600b200058016000000,0x16005800000004600,0x2c02c00013001600b,0x16016000002c005800]) (by decide) (by decide) sl0_p4 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem sl0_p3_c4 : ∀ ws ∈ sl0_L3_c4, ¬ NormPossibleD sl0_d (target &&& sl0_d) 5 ws :=
  binLayerOK_sound (hss := [0xb00b000001600b0016,0x25c009800000013,0xb000000b00ce,0x2c0002c00b0000b0058002c0000000002c00160000058058000019c0670,0x2c00000b033802a,0x2c00000b0058032,0x580ce00000b00b00002c02c00,0x5805800000b00580ba,0xb00b00000000b00580003a,0x580580000338000b005800042,0x2f0002f0118004c0000000000000046026012e00230008c0230,0x860008600b04302b0016010c002c00260000000118004c0002c0016000b00098026016,0x58016000000002c0016046004a,0x430000002300000010c,0xbc016000000000020c,0x10c0030802c001600000000000000016000b00338008c0026016011808c]) (by decide) (by decide) sl0_p4 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem sl0_p3_c5 : ∀ ws ∈ sl0_L3_c5, ¬ NormPossibleD sl0_d (target &&& sl0_d) 5 ws :=
  binLayerOK_sound (hss := [0x418000058023000580000580,0x2c0002c016000b00058004c000160058000580160001601180058058000008c0230,0x2c0bc00b0016184,0xb0002c0160000003e,0xb00b000b001600b00058000002c02c00000160290,0x23001601300b01b00000ca000ce00b00b004c0004c02300023009811800580230000098002c002600b20,0x160001600b00b01b0016002c0160160016002c013000130000000000058058000019c0670,0x43000d200b00058004c001600000000000016000b005d00118026016,0x2c00b000000b00b005805800002c02c00000160690,0x1605a000,0xb02f00006d00002c0bc,0x2c0016000005805802c02c06c00002c02c01c405a00da00026,0x1601600b00b0000058002c000000160350,0x58000072002c,0xbc005800007a002c,0x2c011802c00]) (by decide) (by decide) sl0_p4 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem sl0_p3_c6 : ∀ ws ∈ sl0_L3_c6, ¬ NormPossibleD sl0_d (target &&& sl0_d) 5 ws :=
  binLayerOK_sound (hss := [0x460000160008c000580000580,0xb00b000b001600b00058000002c02c00000160410,0x26009800000002c02c0,0x2c00b0000000019c00,0x1601600000580580067002c02c00,0xb00b000002c04c0000]) (by decide) (by decide) sl0_p4 (by decide +kernel)
theorem sl0_p3 : ∀ ws ∈ sl0_L3, ¬ NormPossibleD sl0_d (target &&& sl0_d) 5 ws := by
  intro ws hw; simp only [sl0_L3, List.mem_append] at hw
  rcases hw with hw | h6
  swap; · exact sl0_p3_c6 ws h6
  rcases hw with hw | h5
  swap; · exact sl0_p3_c5 ws h5
  rcases hw with hw | h4
  swap; · exact sl0_p3_c4 ws h4
  rcases hw with hw | h3
  swap; · exact sl0_p3_c3 ws h3
  rcases hw with hw | h2
  swap; · exact sl0_p3_c2 ws h2
  rcases hw with hw | h1
  swap; · exact sl0_p3_c1 ws h1
  exact sl0_p3_c0 ws hw
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem sl0_p2_c0 : ∀ ws ∈ sl0_L2_c0, ¬ NormPossibleD sl0_d (target &&& sl0_d) 6 ws :=
  binLayerOK_sound (hss := [0x26005801600980000000000460058026009800860218000021801608780260058218086013010c10c026026,0x2400860218043005043002008c04c08608607e086086,0x5800b0016002c005812c016002c005808802c005800b0016004c005800b0026002c005800b0016002c005800b0016010c00580230026002c005806c01602b0058043003408780430086002c0560430010098,0x160160360160058016016036016005801600580000000160058016005801600580160058000000026026005801600580160218016009808600580160058016021803410f004c00160050,0x4c0130000000000043c0004c43c0,0x4c31c0000000b01a00058024,0x21800a8010c10c086086036086086,0x1060c3800000000002c02c04c08c074086023002c03200,0x10c31c000023002c04a00460160260160860420009,0x230046008c01180430550510046026824810c0ac023004603602180430046008c021808a008c0410086010c01180230086010c01180230086010c03d02b0168043072021806a0c405a010c148086066056,0x20c0030802c00b002c00b010c023008c043000000010c00b008c00b010c023008c043000010c00b043c00b02e82180590021808608602300b010c046086066046086,0x3c8007502180ce011818e0058002c000000018e01181c4043000000010c10c0430058002c10c06c0860da00d208619408600b07a05605a00b043010c04a019010c026016,0x41820400000000008601602601607d02182180588780582185d04300026,0x160058016005800000000008600580460058000000086005821e009817410c4482180428010c10c046016021808c023043033,0x4601621e0160ba004300b01301312202611a0013,0x2c001600000000000000000000016000b048821889000043043011805808600086]) (by decide) (by decide) sl0_p3 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem sl0_p2_c1 : ∀ ws ∈ sl0_L2_c1, ¬ NormPossibleD sl0_d (target &&& sl0_d) 6 ws :=
  binLayerOK_sound (hss := [0x1060c3800000000002c0e87d02300580b400,0x430c7000008c01603d000982111a0,0x2182540000002300b01300b00004600580001c400,0x638008c02c04c02c10c26400,0xb002c000000000638010c02c31c02c10c27400,0xb00b00b00b0000000019c00,0xb002c00b002c000000000023002c013002c000000023002c013002c0430086122086224000021821808c02c0430118046086,0x2c00b00009809800000260260023c016016026026016050802602600,0x1601600005863800160160029400b00b000b005802c02c04c02c0,0xb0016002c005800b0016002c005800b0016002c00580130016002c009800b0016002c005800b0016002c00580230016004c009800b01b002c03600b02b02b00980230016004c00980430016010c0098,0x16002c005800b001604b005800b001617200b02b002c05600b01b02b16a016004c011800b0086002c005800b0016002c00580ac01602b005804302b002c0118298026002c58815810c0ad02a40218043033112,0x580005802c00b002c00b002c005802c02c0ac0000000058016005801600058016001600830005805802c02c04300043002c01601605600b00580580860a50508026013122,0xb0016002c005800b0016002c005800b0016002c00580130016002c009800b0016002c005800b0016002c009802301b002c0098258026002c005806c01602b00580230016004c00980430016010c0098,0xb0016002c005800b0016002c00580130016002c00580130026002c011800b0016002c005800b0016002c005802301b002c0098258026002c06c00b00d802c0ac0ac5a80580230016004c00980430016010c0098,0x2c00b002c00b000000000004c00b004c00b000000000010c10c00b043c013002c013002c013010c00260878010c0004c011e0150,0xb00043009802a]) (by decide) (by decide) sl0_p3 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem sl0_p2_c2 : ∀ ws ∈ sl0_L2_c2, ¬ NormPossibleD sl0_d (target &&& sl0_d) 6 ws :=
  binLayerOK_sound (hss := [0x10c0260021e0,0x2600582180d80582180d809800000000004600582180d80982181980980086021800218086021e0860043010c010c10c086086,0x20c1870000000000002c002180260,0x8618e00000043004c021e0,0x830018a04300118000004c00b002c013000000000010c00b008c01306082180bd00218086005821e0098016086021804c043043112026026,0x1060c9000000000002604304300b0130130c100218058878098122,0x4c00b002c013000010c00460000023002c013004c18208604300cd0021801608780260058218086013010c10c026026,0x182004300b013013021804c08601621e0260,0x218344000000002300b01301300000000,0x580980000008601621e0260,0xb00b00000000010c354008601618e0260,0x2601601602600000000,0x5800b0016002c005800b0016002c005800b0016002c009800b0016004c005800b0016002c005800b0016002c011800b0026004c005800b00d802c0e4016008c005806c02601b00980430086010c0218,0x580160058016005801600580160000000058016005801600580160058016000005801601600b00b02b00b002c00b00b01b00b00b0720160005801600260260218016021808602180860218026,0x260002601300098000004c00b002c013000000000004c00b002c013004c04c004600980058098004c0430013002c04c0ac02c04c1c8098086026,0xbc000bc01605e096016005801605e19e0860023000000008780160878016000000021821802c10f002c43c0ac10c04c0430938043c10c00b0218878d9087810c02c04601601420190]) (by decide) (by decide) sl0_p3 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem sl0_p2_c3 : ∀ ws ∈ sl0_L2_c3, ¬ NormPossibleD sl0_d (target &&& sl0_d) 6 ws :=
  binLayerOK_sound (hss := [0x16026036016005801602603600000000002600580260058000000000046046005821e087801600b00b021887804600026000,0x16005801600580000000000260058026005804600130000021821802c10f002c43c06c10c087843c43c6c802180009804c04c013002c013010c011e01d0,0x260058026005800000000000004604601301301b005805e009801600b00b0000009805e00230058026026000000000,0xb0016002c005800b001601b005806c016002c005800b0016008c00580130026004c005800b0016002c005806c01604b00580230016004c009800b0016002c00580230016004c00980830016020c0098,0x98016009801600000098026000000004604601301301b005805e009801600b00b0000009805e00230058026026000000000,0x16026036016005801602603600000000002600580260058000000000046046005821e009801600b00b0009821e00230058026026000,0x2c00b002c00b000002c0016000000b002c00b002c000000000013013002c01601605600b005805808600980260098005805815802c016010c0004c00160210,0xb0000b005801600580160058002c00000000160058058158058058dd00b000000002c02c01601602180021801600b00b02b005802c02c04621e014a0250,0x5806c016002c005806c016002c005800b0016002c005800b0026002c00580130026002c005800b0016002c005800b0046002c00980130016002c03600b0dd00580230016004c00980c7018e031c0638,0x2c005800b0016002c005800b0016002c005800b0016004c005800b0026002c005800b0026002c005800b0016008c00580130026002c005806c01602b00580230016004c00980430016010c0098,0x16005801600580000000000460058026005800000004600582180d809821802c043008610f0430af00086021802182180260058086011808600086,0x57000570218008c00000260058016009800000000008600580460098086046024e046011810c043002c08c06c43c08c0260021808600860058218158218218578098026026,0x2600580160098000000000046005802600980860860023008c004c08c00008600580860098026026,0x160058016005800000000004600580260058000046008c086086004600580260058002c002602180160218016000b00098026016,0x16002c005800b0016002c005800b0016002c005800b0026002c00580130016002c005800b0016002c005800b0046002c009801300160560560230016004c00980430016010c0098,0x76800e90218008c00000260058016009800000008600230009801600580260e50430218043087821870821810c021810c10c148013002c10c0ac02c10c1c8098086086]) (by decide) (by decide) sl0_p3 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem sl0_p2_c4 : ∀ ws ∈ sl0_L2_c4, ¬ NormPossibleD sl0_d (target &&& sl0_d) 6 ws :=
  binLayerOK_sound (hss := [0xb02f04b00b002c00b02f0cf0178001787a80788000043c00b043c00b000000000010c10c21e21e36445c70843c43c04308b821e086015202d0,0x92801210058016005801611d0119000000000580164540ac02c8890d00b00008480828010c10c4047e849c10c22e010c0130f900b02b00585680581588b88785e815a0b20d4188,0x57000570218008c00000260058218158058218158098000000000086005821815811821929013045c10c24e086021810c10f04300218086008608615e086086,0xb0016002c005800b025802c005800b025802c0ac00b001603600580130016002c009800b0016002c005800b0016002c00580430016008c009800b02b01b08b8202043c0e50086002c05604312d0098,0xb00b01b00b002c00b00b01b00b002c00b002c00b002c00b002c00000b002c00b002c00b002c00b002c00b002c00b002c00002183f410f010c043002c262009830400b02e8026,0xb002c00b002c004600230086004e4046001300118004c0086086005821e08780160058046011801601300b09a800218000086013008c10c046026041400460023023053011808c,0x10600524086002300098002c002600582194500b04302b0130010c2820008602180058098086013008c10c0860460424008602180160878026000b04302b021804c043002c10c0ac10c10c9e8098026026,0x580581580580160058059510016000b002c02c22c005800b0058002c000001601600b00b00580580d810c29a0878086005802c00b00b0000a080009802c02c00000160410,0x16016096002c005802c00b002c00b002c0016000000b00b002c0160058058002c00b0000b09a8005805802c02c00000b002c00b002c043002c0c7004c00160450,0x4c0004c026004c026026066002c009802c04c016026000000000013002c00b004c013013000009801600580260021808600260058098158058098158098026016,0x13013002c0002c00b0000b0058002c00160260130026005801600580160058016005801600b00b02b005802c02c06c01601300b0000000000058058000008c0230,0x5815815802c005800b0016002c05600b0016002c564026004c55401601b011800b00d802c005800b00d802c05600b0016002c056013019802c0058013019802c005800b0016008c00580130026008c11903c40118,0xb0016002c005800b025802c005800b16100580d815804c005800b0026002c005800b0016002c00580ac01602b00580430016008c009800b02b01b021823a07a80430086002c05604315d0098,0x2c005800b0016002c005800b0016002c005800b00160a4800b04e4009800b04b02b00582580d815c121005e074800b2c2005800b2da00582d2002c1650026062800b0b90610490098,0xb002c00b002c01601605600b005805802c02c01601658401600b00b02b00580260058016009800002c00b002c00b000000002c02c01601600000b00b02b005802c02cac802c043002c0c7004c001604d0,0x160165c400002c02c016002c016000b0000002c00b002c00b005805802c02c06c08600580ce009800000000002c02c00000160510]) (by decide) (by decide) sl0_p3 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem sl0_p2_c5 : ∀ ws ∈ sl0_L2_c5, ¬ NormPossibleD sl0_d (target &&& sl0_d) 6 ws :=
  binLayerOK_sound (hss := [0x2c12c00b0016116005800b001604b005812c016002c005800b0016020c00580430026002cb8815802c12c06c0ae092802f03b4005800b04b002c0058258106002c04180130106002c0960830550098,0x26005801600980000000860023000980160058026002180860086010c21e0860026005821802c10c0ac04c04300860430430ca004c00b04300582180d8098086086,0x1790ba800000000008610f0130e5021843c026016016026069002c02c,0x160058016005800000000001600580980d80580980d8058000000026000b0011809801601300b01b00580260058016005802c04c03f41c200260460016008c02600fa0,0x980260000000b00b000021802601601300b00b00b005802c20212709380da,0x4c0130000058878098058058878878058004c013000002c0460230020c,0x8c0230000058058046046021981000013021811805809809810c008601621e02600b00165f4,0xb00b02b00b002c00b00b30a002c001600580580d800b001600b00058000002c02c00b005805801600b00b01b005802c02c06c01600b00b010c00b043c013002c016000b00b0000c080009802c02c00000160710,0xb00b01b0016002c01600580160058016000b0000000b0005801601600000000b00b005805800001600580160058086005818e0098002c0c70,0x2c0002c016016036002c005802c02c0160160016002c0130001300000580160058016000000005805802c02c00001601605600b0058059590058086005818e0098002c0c70,0x5805800002c02c002c005802c001600000058016005801600b00b01b005802c02c00b005805815802c01601603600b004c00b002c0130000000000058058000002c0670,0x5800b0016002c005800b0016002c005800b0016002c011800b0026004c005800b00d802c03600b0016002c03600b17100580230016004c009800b01b002c0058158016008c00580130026064800b02040098,0x58016005801600580160058016000000000005805802c02c06c02c02c057004c0130ba80160058016005801600b00b04b00b00b015c00b00bc0130058002c000000160750,0xb01b002c00580d8016002c005806c01601b005800b0016002c00580230016004c009800b001601b005806c016002c005806c01604b00580230016004c009800b0016002c00580230016004c00980830016020c0098,0x16005801600580160058016005800160058000000005805802c02c06c02c02c057004c0130bc80160058016005801600b00b04b00b00b015c00b00bc013000b0005800000160790,0x160260360160058016026036000000002c0026009801600980160000000098002c0046046005821e087802600b00b02193125a023005802604619a010a0]) (by decide) (by decide) sl0_p3 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem sl0_p2_c6 : ∀ ws ∈ sl0_L2_c6, ¬ NormPossibleD sl0_d (target &&& sl0_d) 6 ws :=
  binLayerOK_sound (hss := [0x58004c013002c00b004c00000002300098008c00b004c013010c10c016046011804c0130230218010c008600580860098026026,0xb0016002c005800b025802c005800b1710058158016002c06c00b0026002c00580130016002c005800b0016002c005800b0086002c01180130016056036043038408780430086002c0560430890098,0xb002c00b002c00260013000000004c00160023023002c013004c00b002c023008c00b005805800000004600b004c08c0460460130005800118008c,0x4c00160013002c08c06c02c08c06c04c0023008c0008c043000b013008c026009811810c10c0460013001180160098026000b0009804600580860098026026,0xb01301b00b002c00b01301b00000160013000004c00b004c00b000004c00160023023005802600580980d809801302193125a004600b000981180160878026009802c02c026011a0,0xb00b01b00b002c00b00b01b00b002c00b002c00b00058000002c00b002c00b002c00b002c00b000000002c02c01601602180260098086005802c02c0ac02c02c043002c10f004c00160910,0x4c00b002c013000000000008c00b004c0130008c043004300118010c00b043c01300058218086013010c00b04301b0430430098026026,0x118008c00b002c00b002c000000000023002c013002c00002300098008600086005821e0878016013013011809801601301302b0218008c02300000046046011808c,0x1600580160058000000000046005802600580460013000001180160098016021804317d04327a000008c08c013011805808604302301b021808c0046086,0x98002c0002c08c06c0460130008c023002302301180130098118298013023001180860000000002c0026000b00098026026,0x8c0008c046002300000098002c0002c08c06c046013008c08c00460118000b013008c026000b02301b011804c00230c08000000b023008c026000b00098000026026,0x4c00160001604603602300980460460023010c0004c0230013023001180860000002c0026000b00098000026026,0x16002c005800b0016002c005800b0016002c005800b0046036005801301b004c005800b00d802c03600b0016002c03600b00d802c011800b00d804c0660130016002c03600b14500580230016004c00980430086010c0218,0x1600580160058026000b000000001180160098016000b00098004602180118016009801600002180160218016000b00098026016,0x2c005800b0016002c005800b0016002c005800b0016004c005800b0026002c005800b0016002c005800b0016008c00580130026002c005806c01602b00580230016004c00980430016010c0098,0x2c0058158016002c12c00b0016002c005800b0016002c00580130016002c0098013029804c005800b025802c005800b0016008c00580130026002c005800b0016008c00980130046008c00580ac0860330098]) (by decide) (by decide) sl0_p3 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem sl0_p2_c7 : ∀ ws ∈ sl0_L2_c7, ¬ NormPossibleD sl0_d (target &&& sl0_d) 6 ws :=
  binLayerOK_sound (hss := [0x1300098016005801600580000000260058016009804604600b004c00b01301b00000001302305300b002c013023002c013004c00b002c023004c0130058058004c0230013002c00b004c013008c023008c,0x5801600580160000098002c000004600580260058000002c002601180160098016000980860002c0026002c043004c00b00580580118008c,0x5800b0016002c005800b0016002c005800b0016002c011800b0026004c00580d8016002c06c00b0016036005800b04b002c011800b0026004c005800b00d802c614016008c00580130026068800b02540098,0x260013002c00b002c00b000000004c00160023023005802600580980d800000008c0160013023002c013004c013002c023008c00b0058058004c02300130005800118008c,0x2c0016000b002c00b002c00b0005800000058002c00b002c00b002c00b00058000002c00b00b0058058158058002c02c06c01600b000002c02c043004c013010c00160990,0x2c00b002c00b00058002c00000000b002c00b002c00b00058000002c00b002c00b002c005802c02c0ac00000980980260058086011808600026,0x980009804c04c00460098005809800004c0026000000160013004c009804c04c0cc000000000000b00098026016,0x2600580160058016005801600580160058016005802c02c043004c00b004c00b0000b000000b00058013000130000058002c0000016002c0160160360000002c0230,0x23013002c02601603600b002c00b002c00b002c00b002c00b004c00b002c00b005805802600026000000013023000b004600000001300058004c009808c08caa801300058004c00460,0x5801600580260098002c000000004600580260058000046008c0860865740118016009801600002180160218016000b00098026016,0xb0016002c005800b0016002c005800b0016002c00580130016002c009800b0016002c005800b0016002c00580230016004c009800b01b002c03600b02b02b00580230016004c00980430016010c0098,0x2c005800b0016002c03600b0016002c03600b001601b005806c016004c005800b0026002c005800b0016002c06c00b0016036005802301b002c0098258026002c005806c01602b00580230016004c00980430016010c0098,0x1601b005800b001601b00580d8016002c06c00b001602b005800b001602b00980cc016002c00980cc016002c005800b0016002c005800b0046002c00980130016002c03600b15900580230016004c009832a0c8831a0c48,0x2c0002c016000b0005805802c00b002c02c06c02c02c0ac02c00b002c02c013000130000058016005801600580160058016000005801601600b00b02b00b002c00b00b01b00b00b2b20160000058058086063818e021835400b04e8026,0x260002600000b01301b00b002c013023000009809800580230000098016009801600000001180160098016000980860002c0026002c043004c00b00580580118008c,0xb0016002c005800b0016002c005800b0016002c00580130016002c009800b01b002c00580d8016002c005800b0016008c00580130026002c005806c01602b00580230016004c00980430016010c0098]) (by decide) (by decide) sl0_p3 (by decide +kernel)
theorem sl0_p2 : ∀ ws ∈ sl0_L2, ¬ NormPossibleD sl0_d (target &&& sl0_d) 6 ws := by
  intro ws hw; simp only [sl0_L2, List.mem_append] at hw
  rcases hw with hw | h7
  swap; · exact sl0_p2_c7 ws h7
  rcases hw with hw | h6
  swap; · exact sl0_p2_c6 ws h6
  rcases hw with hw | h5
  swap; · exact sl0_p2_c5 ws h5
  rcases hw with hw | h4
  swap; · exact sl0_p2_c4 ws h4
  rcases hw with hw | h3
  swap; · exact sl0_p2_c3 ws h3
  rcases hw with hw | h2
  swap; · exact sl0_p2_c2 ws h2
  rcases hw with hw | h1
  swap; · exact sl0_p2_c1 ws h1
  exact sl0_p2_c0 ws hw
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem sl0_p1_c0 : ∀ ws ∈ sl0_L1_c0, ¬ NormPossibleD sl0_d (target &&& sl0_d) 7 ws :=
  binLayerOK_sound (hss := [0x26004c00980130026004c00980130026004c00980130046010c0098083004606600980d80260360118198026004c00980130026004c009801301060a600980430a3008c011819802603600980d80460660098013029804c0a6013010600a8022020c01182980260360a607602603414c0481181981060a6009814c1060c60140260960a60830020a6,0x2180430086010c04180aa010c051010605602180d80860360418158106010c02180830106010c021808301340218092020c0418318086036021819810605604180430086020c04180430086020c041897811406c08223e04181581060f407206a0620b4148250830106010803a020c04181900208306304b04180c820c18c08306300a,0xb0016002c005800b0016002c005800b0016002c005800b02b002c06c12c0ec02c06c12c3a8058158026010c00580830016002c005800b0016002c005800b001605600580d82587100b01b04b03b00b02b020c12c00b0086146009800b04b002c09600b0da0961a402c005815801603609619402c06c12c0ec02c0ac083018405d0106004c14c14c1060961ae083063004c0a60830630b2,0x430086010c021808302b40218152020c02180430106020c02180430106020c0cc04301b010c06c0830330528043028404180830086010c04180830086010c0418083063010c06c043033020c0cc0830274264254244106020c08d0224041808310a08101b03e879020c0cc08304b0d704180c820c14c0830b20641060a60a6,0x4c00980130026004c00980130026004c00980130026008c00980130046008c0cc01301b004c06c023033004c00980130026004c00980130026010c00980230046008c0cc01301b004c06c023033004c00980cc026172013008606600980cc04606606601301b03304180830106020c01181980260960660760262d40cc5881181980860c6066,0x980130026004c00980d8d119a02603600980d802603632437c04c00980130026008c00980130046008c00980130046004c47c01301b004c47c01301b004c00980130026008c00980130046008c00980130046008c18c18c04602b107862804c23e20f025804c12c06c41e004c30441e17a0230046063009825804606606611202e803a0088,0xb0016002c005800b0016002c005800b01b002c06c00b01b002c06c00b0016002c00580130016002c009800b0016002c005800b01b002c06c06c7280580d80d8e100b01b002c005800b0016008c00580130026004c0cc0cc016002c03600b0dd005802301b0630098258026033005812c01601b00586c802c05601304b1aa11a030804200a8,0x230046008c01180230046008c01180430046008c02180430046008c0218043033008c06c02301b010c0cc0230046008c01180430046008c02180430046008c0218043063008c06c023033010c0cc08300461e22170ed021802301b063011818c0860660118d506304180830106020c041885020c12c0831d20418298086066066,0xb0016002c005800b0016002c005800b0016002c005800b02b002c06c00b01b002c0ac0130016002c009800b0016002c005800b0016002c005800b02b002c06c00b01b002c0ac0430016008c009800b02b002c05600b04b04b00580d8158f90430016008c009800b04b02b041800b0106004c021818c01602b02187a804c066,0x2b005600ac015804b14113d005609c89a812c98805600ac968096014c1290056092824200ac11d0096012c015802b009608c802b045402982224347c884820a08081fa048804b0690290250298,0xb0016002c005800b01b2f25d402c06c00b01b002c06cb896d00b04b002cb48016056005965002c12c00b001605600580130016002c009800b01b002c06c00b01b002c06c00b2c2005815801657400b04b002c005800b00160ac800b0554009800b04b04b00582580d885c21454453441e11f149145005812c01609644486805825825885c3b40161ba20f0bd00985c84a800b06d03102d0098,0x1b0036006c00d801b0036006c00d802b0036006c01580330036006c019801b0036006c00d804b003600ac015831a006c189006608890d30a302006c17d006604c804b00d40298,0x16002c005800b001603600580d801603600580d801603600580d801603600580d8016002c005800b0026002c0058013001603600580d801603600580d801603600580d801603600580d8016002c005800b0046002c0098013001605605600b01b02b00582591121a01602b011878802c0360130c100980cc016096654046063005806c02632201301984e800b00e40098,0x2c005800b0016002c005800b0016002c0ac00b0016036005800b02b002c06c00b01b002c0ac0130016002c009800b0016002c005800b0016002c005800b02b002c06c00b01b002c0ac0830016010c009800b01b02b005812c01605600599504b30a106002c10780130016056056083001604b04181e804c0418cc802c056083031804c0a6,0x980d802603600980d80260360098013033004c0098198026004c00980130046004c00980230046066009801301b008c011831831804c03601308f804c23e01300d808c05602319d00980cc08604b00980d80d804c00980130026008c00980130046008c0c601301b008c0cc18c086004c624554454046008c00980130046010c0218518086010c28c,0x46008c01180230046008c01180230086008c01180430086066011802301b010c02181980460360c66c408c06c18c0ec10c0cc023004635a0231a90118043004634a023031810c01180d819808c0c6043033008c0cc18c106008c634564464086010c01180230086010c18c02301b008c47c043033020c0418258106020c14c043063020c12c0833420218198086066066]) (by decide) (by decide) sl0_p2 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem sl0_p1_c1 : ∀ ws ∈ sl0_L1_c1, ¬ NormPossibleD sl0_d (target &&& sl0_d) 7 ws :=
  binLayerOK_sound (hss := [0x5800b0016002c005800b0016002c005800b0016002c005815801603600580d8016056009800b0016004c005800b0016002c00580d801602b00580d815802c06c0ac086002c01180130016002c05600b025802c00581580160360566e402c06c0ac0ec02c0ac0430016008c009800b02b01b041800b0106004c021818c01602b0218da804c066,0x2c00580d8016002c06c00b01b002c06c00b01b002c06c00b0016002c005800b0016002c00580130016002c009800b02b02b005800b0016002c00580d815802c06c00b015808c694016004c00980cc01601b005806c01601b005806c01603603602301b06303b00b00d804c12ce09bd013019802c005806c01602b00580230016004c00980430016010c0098,0xb0016002c005800b0016002c005800b01b002c06c00b01b002c06c00b0016002c00580130016002c009800b01b002c03600b01b01b00580d80d802c005800b0016008c00580130026002c06c06c016002c03600b025802c011800b0026004c005812c01601b005812c01602b011818c01601b0098e2804c0660830016020c0098,0x2c06c06c0ec02c06c00b01b002c06c06ce4805800b01b002c00580d8016036005800b01b002c005800b0016002c009800b0016004c00580d80d802c06c06c01602b005806c01601b00580ac046063005806c02611f00980cc01601b00580d801603603600b0016002c00580231a900580130026033005800b00d802c574016008c00580130026050800b01240098,0x5800b01b002c00580d801603600580d801603600580d8016002c005800b0016002c005800b0026002c0058013001603603600b01b01b00580d801601b005800b0016002c0118d6802c0098013019802c06c06c01604b005806c01602b00580ac046063005806c02639a013019802c005806c01602b00580230016004c00980430016010c0098,0x5800b0016002c00580d8016002c06c00b001603600580d801603600580d8016002c005800b0026002c0058013001603603600b00d802c06c00b01b01b005800b0016002c011800b0026004c00580d80d802c005806c0162c200b0046002c0098013001604b005806c0163a200b015808c0c600b00d804c1ae013019852800b01340098,0x4c00980130026004c0660130026004c06601300260330098ec804c021815802603301180d819804c06c0cc026004c00980130026004c00980130086004c0118023004606600980d80260360118198026004c06601312500980430026008c0118023033004c06c01301b008c0cc0830106020c0418023033004c12c0133aa0118198086066056,0x2606606600b00d802c005800b00d802c005800b0016002c005800b0016008c06c0cc02603600980cc01601b005806c01601b005806c01601b005806c01601b005806c01604b005806c0163ba00b015804c06c06c016002c005800b0016002c005800b0046002c00980130016002c03600b12900580230016004c00980430086010c0218,0x1605605600b00d802c03600b00d802c03600b00d802c03600b00d802c03600b01b01b00980cc0263c200b00d808c0c600b00d802c005800b00d802c005800b0016002c05600b01b002c06c0ac026033005800b00263b200b0016002c005800b01b002c00580d8016008c00580130026002c06c00b00d802c0ac0ac9680580230016004c00980430016010c0098,0x2c005800b0016002c05600b0016002c05600b01b02b00580ac01603600580d815804c005800b0026002c005800b0016002c06c00b0016036005800b02b002c06c0acf680580d81581d8058158086002c0118013001605600580ac0160960964c402c00581580160360567a402c06c0ac0ec02c0ac0430016008c009800b02b01b041800b0106004c021818c01602b0218f2804c066,0x2c03600b0016002c03600b01b002c03600b01b01b00580d80d802c05600b0016002c056013019802c0058013019802c005800b0016002c06c00b01b002c06c00b01b002c005800b0016008c00580130026002c06c06c016002c03600b16500580230016004c009800b01b04b03b00b00d802c0acfa9f100b015808c0c600b00d804c1ae013019854800b01440098,0x580d80d802c03600b00d802c03600b00d802c06c06c01602b005806c01601b00580ac026033005806c01601b00980cc016002c005800b001601b00580d801603603600b0016002c00580130016002c009800b01b002c00580d8016002c005800b0016008c00580130026002c005806c01602b00580230016004c00980430016010c0098,0x2c06c06c016002c005800b001603603600b01b002c03600b0016002c00580130016002c009800b00d802c03600b00d802c03600b01b01b00580ac01601b005806c01602b00980cc01601b005806c026033005800b0016002c005800b0016002c011800b0026004c005800b00d802c5a4016008c00580130026056800b01540098,0x5806c016002c005806c01603603600b00d802c06c00b01b01b00580ac016002c00580ac026033005800b002603300580d8016002c06c00b001603600580d80d9fd00b01b01b03b00b01b002c005800b0016008c00580130026002c06c06c016002c03600b025802c011800b0026004c005812c01601b005812c01602b011818c01601b0098fc804c0660830016020c0098]) (by decide) (by decide) sl0_p2 (by decide +kernel)
theorem sl0_p1 : ∀ ws ∈ sl0_L1, ¬ NormPossibleD sl0_d (target &&& sl0_d) 7 ws := by
  intro ws hw; simp only [sl0_L1, List.mem_append] at hw
  rcases hw with hw | h1
  swap; · exact sl0_p1_c1 ws h1
  exact sl0_p1_c0 ws hw
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem sl0_p0 : ∀ ws ∈ sl0_L0, ¬ NormPossibleD sl0_d (target &&& sl0_d) 8 ws :=
  binLayerOK_sound (hss := [0x3b007600ec01d80ea03880da03480ca00ec06100d601cc05d007602c80aa028809a024806b011401d808201e803b00e4039806a018816814812810803a00c802a008801a004800a0008]) (by decide) (by decide) sl0_p1 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sl0_lb : SliceLB sl0_d sl0_raw 9 :=
  SliceLB_of_notNormPossible (by decide) (by decide) (by decide) (by decide +kernel) (sl0_p0 _ (by decide))
def sl1_d : Nat := 0xf0f0f0f0f0f0f0f0
def sl1_raw : List Nat := [0xf0f0f0f000000000,0xf0f00000f0f00000,0xf000f000f000f000,0xc0c0c0c0c0c0c0c0,0xa0a0a0a0a0a0a0a0]
def sl1_L0 : List (List Nat) := [[0xf0f0f0f0,0xf0f00000f0f0,0xf000f000f000f0,0x3030303030303030,0x5050505050505050]]
def sl1_L1 : List (List Nat) := [[0x30303030,0xf0f00000f0f0,0xf000f000f000f0,0x3030303030303030,0x5050505050505050],[0x30303030,0xf0f0f0f0,0xf0f00000f0f0,0xf000f000f000f0,0x3030303030303030,0x5050505050505050],[0xf0f00000f0f0,0xf000f000f000f0,0x3030303000000000,0x3030303030303030,0x5050505050505050],[0xf0f0f0f0,0xf0f00000f0f0,0x30003000300030,0x3030303030303030,0x5050505050505050],[0xf0f0f0f0,0xf0f00000f0f0,0xf000f000f000f0,0x3030303030303030,0x5050505000000000],[0xf0f0f0f0,0xf0f00000f0f0,0xf000f000f000f0,0x1010101010101010,0x3030303030303030]]
def sl1_L2 : List (List Nat) := [[0x30303030,0xf0f00000f0f0,0x30003000300030,0x5050505050505050],[0x30303030,0xf0f00000f0f0,0xf000f000f000f0,0x1010101010101010]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem sl1_p2 : ∀ ws ∈ sl1_L2, ¬ NormPossibleD sl1_d (target &&& sl1_d) 5 ws :=
  binLayerOK_sound (hss := [0xb00d802c005800b00d802c005806c01601b0058013001601b005806c026002c005806c01602b00580230016004c00980430016010c0098,0xb00d802c005800b00d802c005806c01601b0058013001601b005806c026002c005806c01602b00580230016004c00980430016010c0098]) (by decide) (by decide) (next := []) (fun _ h => by cases h) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem sl1_p1 : ∀ ws ∈ sl1_L1, ¬ NormPossibleD sl1_d (target &&& sl1_d) 6 ws :=
  binLayerOK_sound (hss := [0x5806c016036005800b01b01b00a01601b005800b001601b005800b00d802c03600b0026002c03600b00d804c005806c016036005800b01b01b002016002c05600b00d802c00981580d802c005806c01602b00580230016004c00980430016010c0098,0x8c016000b02302b011800118008c023000b002c08c06c02c08c06c02c013002c08c06c02c08c06c04c005808c004601605600860118005802601603601601601300b00118086004600580260098046005802600980860058026009808600580860098026016,0x1604b005800b001604b005812c016002c005812c01604b005800b001604b009800b015802c056013002603603600b0016056005800b02b004c009800b0046002c005800b0016008c00580130026008c00580ac0860330098,0x1601b005800b001601b005806c016002c005806c016002c03600b00d802c009800b00d802c036013001603603600b0016002c0058013015804c0ac00b004603605600402c005806c01602b00580230016004c00980430016004c0098,0x1601b005800b001601b005806c016002c005806c016002c03600b031802c00981580d802c00580d8016002c06c00b0016002c00580130026056005802301b002c005806c01606300580230016004c00980430046004c0218,0x1603603600b0016036005800b01b002c005800b0016004c05601304b002c01180d81580500b00d802c005800b00d802c005806c01601b0058013001601b005806c026002c005806c01602b00580230016004c00980430016004c0098]) (by decide) (by decide) sl1_p2 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem sl1_p0 : ∀ ws ∈ sl1_L0, ¬ NormPossibleD sl1_d (target &&& sl1_d) 7 ws :=
  binLayerOK_sound (hss := [0x1b04d806c00d801b01500d826c036006c00d826c056006c0b601b02d80ac019801b01100d816c066006c00d82d8036006c06805600ac00d804b0066024c048036002801012c00d816c11606b01580a30036024c01980c30096024c0298]) (by decide) (by decide) sl1_p1 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sl1_lb : SliceLB sl1_d sl1_raw 8 :=
  SliceLB_of_notNormPossible (by decide) (by decide) (by decide) (by decide +kernel) (sl1_p0 _ (by decide))
def sl2_d : Nat := 0xffff0000ffff0000
def sl2_raw : List Nat := [0xffff000000000000,0xff000000ff000000,0xf0f00000f0f00000,0xcccc0000cccc0000,0xaaaa0000aaaa0000]
def sl2_L0 : List (List Nat) := [[0xffff0000,0xff000000ff0000,0xf0f00000f0f0000,0x3333000033330000,0x5555000055550000]]
def sl2_L1 : List (List Nat) := [[0xffff0000,0x55000000550000,0xff000000ff0000,0xf0f00000f0f0000,0x3333000033330000]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem sl2_p1 : ∀ ws ∈ sl2_L1, ¬ NormPossibleD sl2_d (target &&& sl2_d) 5 ws :=
  binLayerOK_sound (hss := [0x580160000000010c00160000000058010c0016016000000]) (by decide) (by decide) (next := []) (fun _ h => by cases h) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem sl2_p0 : ∀ ws ∈ sl2_L0, ¬ NormPossibleD sl2_d (target &&& sl2_d) 6 ws :=
  binLayerOK_sound (hss := [0x5800b0016002c005800b0016002c00580ac016002c005800804c009800b0046002c005806c01601b005800b0016002c00580130026056005802301b002c005800b0016008c06c00b0026056009802300ce015c0118]) (by decide) (by decide) sl2_p1 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sl2_lb : SliceLB sl2_d sl2_raw 7 :=
  SliceLB_of_notNormPossible (by decide) (by decide) (by decide) (by decide +kernel) (sl2_p0 _ (by decide))
def sl3_d : Nat := 0xff00ff00ff00ff00
def sl3_raw : List Nat := [0xff00ff0000000000,0xff000000ff000000,0xf000f000f000f000,0xcc00cc00cc00cc00,0xaa00aa00aa00aa00]
def sl3_L0 : List (List Nat) := [[0xff00ff00,0xff000000ff00,0xf000f000f000f00,0x3300330033003300,0x5500550055005500]]
def sl3_L1 : List (List Nat) := [[0x33003300,0xff000000ff00,0xf000f000f000f00,0x5500550055005500]]
def sl3_L2 : List (List Nat) := [[0x3300,0x33003300,0xff000000ff00,0xf000f000f000f00,0x5500550055005500],[0x33003300,0xff000000ff00,0xff003300ff00,0xf000f000f000f00,0x5500550055005500],[0x33003300,0xff000000cc00,0xff000000ff00,0xf000f000f000f00,0x5500550055005500],[0x33000000,0x33003300,0xff000000ff00,0xf000f000f000f00,0x5500550055005500]]
def sl3_L3 : List (List Nat) := [[0x3300,0xff003300ff00,0xf000f000f000f00,0x5500550055005500]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem sl3_p3 : ∀ ws ∈ sl3_L3, ¬ NormPossibleD sl3_d (target &&& sl3_d) 3 ws :=
  binLayerOK_sound (hss := [0x0]) (by decide) (by decide) (next := []) (fun _ h => by cases h) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem sl3_p2 : ∀ ws ∈ sl3_L2, ¬ NormPossibleD sl3_d (target &&& sl3_d) 4 ws :=
  binLayerOK_sound (hss := [0x260098000004,0x16005800000001,0xb00b00002c02c00,0xb00b00002c04c0]) (by decide) (by decide) sl3_p3 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem sl3_p1 : ∀ ws ∈ sl3_L1, ¬ NormPossibleD sl3_d (target &&& sl3_d) 5 ws :=
  binLayerOK_sound (hss := [0x2c03600b0016002c03600b015802c005800b015804c06600b0016004c06600b0016002c00580230016004c009801a004800a0008]) (by decide) (by decide) sl3_p2 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem sl3_p0 : ∀ ws ∈ sl3_L0, ¬ NormPossibleD sl3_d (target &&& sl3_d) 6 ws :=
  binLayerOK_sound (hss := [0x2c03600b0016002c03600b00d802c005800b00d802c05600b0016002c056013019802c0058013019802c005800b0016002c005800b0016004c05601302b002c01180d81580100b0016002c00580230016004c00980830046004c0418]) (by decide) (by decide) sl3_p1 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sl3_lb : SliceLB sl3_d sl3_raw 7 :=
  SliceLB_of_notNormPossible (by decide) (by decide) (by decide) (by decide +kernel) (sl3_p0 _ (by decide))
def sl4_d : Nat := 0x5555555555555555
def sl4_raw : List Nat := [0x5555555500000000,0x5555000055550000,0x5500550055005500,0x5050505050505050,0x4444444444444444]
set_option maxHeartbeats 0 in
theorem sl4_lb : SliceLB sl4_d sl4_raw 7 :=
  SliceLB_of_notNormPossible (by decide) (by decide) (by decide) (by decide +kernel)
    (cliqueD_sound (vs := [0x55555555,0x555500005555,0x1111111111111111]) (binate := true) (by decide) (by decide) (by decide +kernel))
def sl5_d : Nat := 0xffffffff
def sl5_raw : List Nat := [0xffff0000,0xff00ff00,0xf0f0f0f0,0xcccccccc,0xaaaaaaaa]
def sl5_L0 : List (List Nat) := [[0xffff,0xff00ff,0xf0f0f0f,0x33333333,0x55555555]]
def sl5_L1 : List (List Nat) := [[0xffff,0xffffff,0xf0f0f0f,0x33333333,0x55555555]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem sl5_p1 : ∀ ws ∈ sl5_L1, ¬ NormPossibleD sl5_d (target &&& sl5_d) 5 ws :=
  binLayerOK_sound (hss := [0x20c0020c0830008300000000001b8007c0000000026016]) (by decide) (by decide) (next := []) (fun _ h => by cases h) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem sl5_p0 : ∀ ws ∈ sl5_L0, ¬ NormPossibleD sl5_d (target &&& sl5_d) 6 ws :=
  binLayerOK_sound (hss := [0x5800b0016002c005822c016002c005822c016002c005800b0026002c00580130016002c005800b0016002c005800b00ce00dc01b80670016002c005800b0026002c00580130106002c0960830010098]) (by decide) (by decide) sl5_p1 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sl5_lb : SliceLB sl5_d sl5_raw 7 :=
  SliceLB_of_notNormPossible (by decide) (by decide) (by decide) (by decide +kernel) (sl5_p0 _ (by decide))
def sl6_d : Nat := 0xff00ff00
def sl6_raw : List Nat := [0xff000000,0xf000f000,0xcc00cc00,0xaa00aa00]
def sl6_L0 : List (List Nat) := [[0xff00,0xf000f00,0x33003300,0x55005500]]
def sl6_L1 : List (List Nat) := [[0x3300,0xff00,0xf000f00,0x33003300,0x55005500],[0xff00,0xf000f00,0x33003300,0x3300ff00,0x55005500],[0xff00,0xf000f00,0x33000000,0x33003300,0x55005500],[0xcc00,0xff00,0xf000f00,0x33003300,0x55005500]]
def sl6_L2 : List (List Nat) := [[0x3300,0xf000f00,0x3300ff00,0x55005500]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem sl6_p2 : ∀ ws ∈ sl6_L2, ¬ NormPossibleD sl6_d (target &&& sl6_d) 3 ws :=
  binLayerOK_sound (hss := [0x0]) (by decide) (by decide) (next := []) (fun _ h => by cases h) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem sl6_p1 : ∀ ws ∈ sl6_L1, ¬ NormPossibleD sl6_d (target &&& sl6_d) 4 ws :=
  binLayerOK_sound (hss := [0x260098000400,0x160058000000010,0xb00b0000005802c0,0xb00b000002c08c]) (by decide) (by decide) sl6_p2 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem sl6_p0 : ∀ ws ∈ sl6_L0, ¬ NormPossibleD sl6_d (target &&& sl6_d) 5 ws :=
  binLayerOK_sound (hss := [0x2c09600b0016002c09600b025802c005800b025804c0a600b0016004c0a600b0016002c005801a004800a00080430016010c0098]) (by decide) (by decide) sl6_p1 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sl6_lb : SliceLB sl6_d sl6_raw 6 :=
  SliceLB_of_notNormPossible (by decide) (by decide) (by decide) (by decide +kernel) (sl6_p0 _ (by decide))
def sl7_d : Nat := 0x5050505050505050
def sl7_raw : List Nat := [0x5050505000000000,0x5050000050500000,0x5000500050005000,0x4040404040404040]
set_option maxHeartbeats 0 in
theorem sl7_lb : SliceLB sl7_d sl7_raw 6 :=
  SliceLB_of_notNormPossible (by decide) (by decide) (by decide) (by decide +kernel)
    (cliqueD_sound (vs := [0x50505050,0x505000005050,0x1010101010101010]) (binate := true) (by decide) (by decide) (by decide +kernel))
def sl8_d : Nat := 0x3333000033330000
def sl8_raw : List Nat := [0x3333000000000000,0x3300000033000000,0x3030000030300000,0x2222000022220000]
def sl8_L0 : List (List Nat) := [[0x33330000,0x33000000330000,0x303000003030000,0x1111000011110000]]
def sl8_L1 : List (List Nat) := [[0x33330000,0x33000000330000,0x33000033330000,0x303000003030000,0x1111000011110000],[0x33330000,0x33000000000000,0x33000000330000,0x303000003030000,0x1111000011110000],[0x33330000,0x11000000110000,0x33000000330000,0x303000003030000]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem sl8_p1 : ∀ ws ∈ sl8_L1, ¬ NormPossibleD sl8_d (target &&& sl8_d) 4 ws :=
  binLayerOK_sound (hss := [0x58016000000,0x2c0dc00,0x58010c0016016000000]) (by decide) (by decide) (next := []) (fun _ h => by cases h) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem sl8_p0 : ∀ ws ∈ sl8_L0, ¬ NormPossibleD sl8_d (target &&& sl8_d) 5 ws :=
  binLayerOK_sound (hss := [0x16002c005800b001602b005800b00160120130026002c011800b0016002c005802301b002c0098158026008c00500040118]) (by decide) (by decide) sl8_p1 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sl8_lb : SliceLB sl8_d sl8_raw 6 :=
  SliceLB_of_notNormPossible (by decide) (by decide) (by decide) (by decide +kernel) (sl8_p0 _ (by decide))
def sl9_d : Nat := 0x3300330033003300
def sl9_raw : List Nat := [0x3300330000000000,0x3300000033000000,0x3000300030003000,0x2200220022002200]
def sl9_L0 : List (List Nat) := [[0x33003300,0x330000003300,0x300030003000300,0x1100110011001100]]
def sl9_L1 : List (List Nat) := [[0x3300,0x33003300,0x330000003300,0x300030003000300,0x1100110011001100],[0x33003300,0x330000003300,0x330033003300,0x300030003000300,0x1100110011001100],[0x33003300,0x330000000000,0x330000003300,0x300030003000300,0x1100110011001100],[0x33000000,0x33003300,0x330000003300,0x300030003000300,0x1100110011001100]]
def sl9_L2 : List (List Nat) := [[0x3300,0x330033003300,0x300030003000300,0x1100110011001100]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem sl9_p2 : ∀ ws ∈ sl9_L2, ¬ NormPossibleD sl9_d (target &&& sl9_d) 3 ws :=
  binLayerOK_sound (hss := [0x0]) (by decide) (by decide) (next := []) (fun _ h => by cases h) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem sl9_p1 : ∀ ws ∈ sl9_L1, ¬ NormPossibleD sl9_d (target &&& sl9_d) 4 ws :=
  binLayerOK_sound (hss := [0x260098000004,0x16005800000001,0xb00b00002c02c00,0xb00b00002c04c0]) (by decide) (by decide) sl9_p2 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem sl9_p0 : ∀ ws ∈ sl9_L0, ¬ NormPossibleD sl9_d (target &&& sl9_d) 5 ws :=
  binLayerOK_sound (hss := [0x2c03600b0016002c03600b015802c005800b015804c06600b0016004c06600b0016002c00580230016004c009801a004800a0008]) (by decide) (by decide) sl9_p1 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sl9_lb : SliceLB sl9_d sl9_raw 6 :=
  SliceLB_of_notNormPossible (by decide) (by decide) (by decide) (by decide +kernel) (sl9_p0 _ (by decide))
def sl10_d : Nat := 0xff00ff00ff00ff
def sl10_raw : List Nat := [0xff00ff00000000,0xff000000ff0000,0xf000f000f000f0,0xcc00cc00cc00cc,0xaa00aa00aa00aa]
set_option maxHeartbeats 0 in
theorem sl10_lb : SliceLB sl10_d sl10_raw 6 :=
  SliceLB_of_notNormPossible (by decide) (by decide) (by decide) (by decide +kernel)
    (cliqueD_sound (vs := [0xff00ff,0x33003300330033,0x55005500550055]) (binate := false) (by decide) (by decide) (by decide +kernel))
def sl11_d : Nat := 0xaaaaaaaaaaaaaaaa
def sl11_raw : List Nat := [0xaaaaaaaa00000000,0xaaaa0000aaaa0000,0xaa00aa00aa00aa00,0xa0a0a0a0a0a0a0a0,0x8888888888888888]
set_option maxHeartbeats 0 in
theorem sl11_lb : SliceLB sl11_d sl11_raw 6 :=
  SliceLB_of_notNormPossible (by decide) (by decide) (by decide) (by decide +kernel)
    (cliqueD_sound (vs := [0xaaaaaaaa,0xaaaa0000aaaa]) (binate := true) (by decide) (by decide) (by decide +kernel))
def sl12_d : Nat := 0x55555555
def sl12_raw : List Nat := [0x55550000,0x55005500,0x50505050,0x44444444]
set_option maxHeartbeats 0 in
theorem sl12_lb : SliceLB sl12_d sl12_raw 5 :=
  SliceLB_of_notNormPossible (by decide) (by decide) (by decide) (by decide +kernel)
    (cliqueD_sound (vs := [0x5555,0x11111111]) (binate := true) (by decide) (by decide) (by decide +kernel))
def sl13_d : Nat := 0xf0f00000f0f00000
def sl13_raw : List Nat := [0xf0f0000000000000,0xf0000000f0000000,0xc0c00000c0c00000,0xa0a00000a0a00000]
set_option maxHeartbeats 0 in
theorem sl13_lb : SliceLB sl13_d sl13_raw 5 :=
  SliceLB_of_notNormPossible (by decide) (by decide) (by decide) (by decide +kernel)
    (cliqueD_sound (vs := [0xf0f00000,0xf0000000f00000]) (binate := true) (by decide) (by decide) (by decide +kernel))
def sl14_d : Nat := 0x5555000055550000
def sl14_raw : List Nat := [0x5555000000000000,0x5500000055000000,0x5050000050500000,0x4444000044440000]
set_option maxHeartbeats 0 in
theorem sl14_lb : SliceLB sl14_d sl14_raw 5 :=
  SliceLB_of_notNormPossible (by decide) (by decide) (by decide) (by decide +kernel)
    (cliqueD_sound (vs := [0x55550000,0x55000000550000]) (binate := true) (by decide) (by decide) (by decide +kernel))
def sl15_d : Nat := 0xaaaaaaaa
def sl15_raw : List Nat := [0xaaaa0000,0xaa00aa00,0xa0a0a0a0,0x88888888]
set_option maxHeartbeats 0 in
theorem sl15_lb : SliceLB sl15_d sl15_raw 5 :=
  SliceLB_of_notNormPossible (by decide) (by decide) (by decide) (by decide +kernel)
    (cliqueD_sound (vs := [0xaaaa,0x22222222]) (binate := true) (by decide) (by decide) (by decide +kernel))
def sl16_d : Nat := 0x55005500
def sl16_raw : List Nat := [0x55000000,0x50005000,0x44004400]
set_option maxHeartbeats 0 in
theorem sl16_lb : SliceLB sl16_d sl16_raw 4 :=
  SliceLB_of_notNormPossible (by decide) (by decide) (by decide) (by decide +kernel)
    (cliqueD_sound (vs := [0x5500,0x11001100]) (binate := true) (by decide) (by decide) (by decide +kernel))
def sl17_d : Nat := 0x5000500050005000
def sl17_raw : List Nat := [0x5000500000000000,0x5000000050000000,0x4000400040004000]
set_option maxHeartbeats 0 in
theorem sl17_lb : SliceLB sl17_d sl17_raw 4 :=
  SliceLB_of_notNormPossible (by decide) (by decide) (by decide) (by decide +kernel)
    (cliqueD_sound (vs := [0x50005000,0x500000005000]) (binate := true) (by decide) (by decide) (by decide +kernel))
def sl18_d : Nat := 0xa000a000a000a000
def sl18_raw : List Nat := [0xa000a00000000000,0xa0000000a0000000,0x8000800080008000]
set_option maxHeartbeats 0 in
theorem sl18_lb : SliceLB sl18_d sl18_raw 4 :=
  SliceLB_of_notNormPossible (by decide) (by decide) (by decide) (by decide +kernel)
    (cliqueD_sound (vs := [0xa000a000,0xa0000000a000]) (binate := true) (by decide) (by decide) (by decide +kernel))
def sl19_d : Nat := 0x5050000050500000
def sl19_raw : List Nat := [0x5050000000000000,0x5000000050000000,0x4040000040400000]
set_option maxHeartbeats 0 in
theorem sl19_lb : SliceLB sl19_d sl19_raw 4 :=
  SliceLB_of_notNormPossible (by decide) (by decide) (by decide) (by decide +kernel)
    (cliqueD_sound (vs := [0x50500000,0x50000000500000]) (binate := true) (by decide) (by decide) (by decide +kernel))
def sl20_d : Nat := 0x1111000011110000
def sl20_raw : List Nat := [0x1111000000000000,0x1100000011000000,0x1010000010100000]
set_option maxHeartbeats 0 in
theorem sl20_lb : SliceLB sl20_d sl20_raw 4 :=
  SliceLB_of_notNormPossible (by decide) (by decide) (by decide) (by decide +kernel)
    (cliqueD_sound (vs := [0x11110000,0x11000000110000]) (binate := true) (by decide) (by decide) (by decide +kernel))
def sl21_d : Nat := 0x2200220022002200
def sl21_raw : List Nat := [0x2200220000000000,0x2200000022000000,0x2000200020002000]
set_option maxHeartbeats 0 in
theorem sl21_lb : SliceLB sl21_d sl21_raw 4 :=
  SliceLB_of_notNormPossible (by decide) (by decide) (by decide) (by decide +kernel)
    (cliqueD_sound (vs := [0x22002200,0x220000002200]) (binate := true) (by decide) (by decide) (by decide +kernel))
def sl22_d : Nat := 0xa0a0a0a0
def sl22_raw : List Nat := [0xa0a00000,0xa000a000,0x80808080]
set_option maxHeartbeats 0 in
theorem sl22_lb : SliceLB sl22_d sl22_raw 4 :=
  SliceLB_of_notNormPossible (by decide) (by decide) (by decide) (by decide +kernel)
    (cliqueD_sound (vs := [0xa0a0,0x20202020]) (binate := true) (by decide) (by decide) (by decide +kernel))
def sl23_d : Nat := 0x50505050
def sl23_raw : List Nat := [0x50500000,0x50005000,0x40404040]
set_option maxHeartbeats 0 in
theorem sl23_lb : SliceLB sl23_d sl23_raw 4 :=
  SliceLB_of_notNormPossible (by decide) (by decide) (by decide) (by decide +kernel)
    (cliqueD_sound (vs := [0x5050,0x10101010]) (binate := true) (by decide) (by decide) (by decide +kernel))
def sl24_d : Nat := 0xaa00aa00
def sl24_raw : List Nat := [0xaa000000,0xa000a000,0x88008800]
set_option maxHeartbeats 0 in
theorem sl24_lb : SliceLB sl24_d sl24_raw 4 :=
  SliceLB_of_notNormPossible (by decide) (by decide) (by decide) (by decide +kernel)
    (cliqueD_sound (vs := [0xaa00,0x22002200]) (binate := true) (by decide) (by decide) (by decide +kernel))
def sl25_d : Nat := 0x55005500550055
def sl25_raw : List Nat := [0x55005500000000,0x55000000550000,0x50005000500050,0x44004400440044]
set_option maxHeartbeats 0 in
theorem sl25_lb : SliceLB sl25_d sl25_raw 4 :=
  SliceLB_of_notNormPossible (by decide) (by decide) (by decide) (by decide +kernel)
    (cliqueD_sound (vs := [0x11001100110011]) (binate := true) (by decide) (by decide) (by decide +kernel))
def sl26_d : Nat := 0x33003300330033
def sl26_raw : List Nat := [0x33003300000000,0x33000000330000,0x30003000300030,0x22002200220022]
set_option maxHeartbeats 0 in
theorem sl26_lb : SliceLB sl26_d sl26_raw 4 :=
  SliceLB_of_notNormPossible (by decide) (by decide) (by decide) (by decide +kernel)
    (cliqueD_sound (vs := [0x330033,0x11001100110011]) (binate := false) (by decide) (by decide) (by decide +kernel))
def sl27_d : Nat := 0xf0f0f0f
def sl27_raw : List Nat := [0xf0f0000,0xf000f00,0xc0c0c0c,0xa0a0a0a]
set_option maxHeartbeats 0 in
theorem sl27_lb : SliceLB sl27_d sl27_raw 4 :=
  SliceLB_of_notNormPossible (by decide) (by decide) (by decide) (by decide +kernel)
    (cliqueD_sound (vs := [0xf0f]) (binate := true) (by decide) (by decide) (by decide +kernel))
def sl28_d : Nat := 0xffff000000000000
def sl28_raw : List Nat := [0xff00000000000000,0xf0f0000000000000,0xcccc000000000000,0xaaaa000000000000]
set_option maxHeartbeats 0 in
theorem sl28_lb : SliceLB sl28_d sl28_raw 4 :=
  SliceLB_of_notNormPossible (by decide) (by decide) (by decide) (by decide +kernel)
    (cliqueD_sound (vs := [0xff000000000000]) (binate := true) (by decide) (by decide) (by decide +kernel))
def sl29_d : Nat := 0xffff0000
def sl29_raw : List Nat := [0xff000000,0xf0f00000,0xcccc0000,0xaaaa0000]
set_option maxHeartbeats 0 in
theorem sl29_lb : SliceLB sl29_d sl29_raw 4 :=
  SliceLB_of_notNormPossible (by decide) (by decide) (by decide) (by decide +kernel)
    (cliqueD_sound (vs := [0xff0000,0xf0f0000]) (binate := false) (by decide) (by decide) (by decide +kernel))
def sl30_d : Nat := 0x50005000
def sl30_raw : List Nat := [0x50000000,0x40004000]
set_option maxHeartbeats 0 in
theorem sl30_lb : SliceLB sl30_d sl30_raw 3 :=
  SliceLB_of_notNormPossible (by decide) (by decide) (by decide) (by decide +kernel)
    (cliqueD_sound (vs := [0x5000,0x10001000]) (binate := true) (by decide) (by decide) (by decide +kernel))
def sl31_d : Nat := 0xa000a000
def sl31_raw : List Nat := [0xa0000000,0x80008000]
set_option maxHeartbeats 0 in
theorem sl31_lb : SliceLB sl31_d sl31_raw 3 :=
  SliceLB_of_notNormPossible (by decide) (by decide) (by decide) (by decide +kernel)
    (cliqueD_sound (vs := [0xa000,0x20002000]) (binate := true) (by decide) (by decide) (by decide +kernel))
def sl32_d : Nat := 0x1000100010001000
def sl32_raw : List Nat := [0x1000100000000000,0x1000000010000000]
set_option maxHeartbeats 0 in
theorem sl32_lb : SliceLB sl32_d sl32_raw 3 :=
  SliceLB_of_notNormPossible (by decide) (by decide) (by decide) (by decide +kernel)
    (cliqueD_sound (vs := [0x10001000,0x100000001000]) (binate := true) (by decide) (by decide) (by decide +kernel))
def sl33_d : Nat := 0x3333000000000000
def sl33_raw : List Nat := [0x3300000000000000,0x3030000000000000,0x2222000000000000]
set_option maxHeartbeats 0 in
theorem sl33_lb : SliceLB sl33_d sl33_raw 3 :=
  SliceLB_of_notNormPossible (by decide) (by decide) (by decide) (by decide +kernel)
    (cliqueD_sound (vs := [0x33000000000000]) (binate := true) (by decide) (by decide) (by decide +kernel))
def sl34_d : Nat := 0x50005000500050
def sl34_raw : List Nat := [0x50005000000000,0x50000000500000,0x40004000400040]
set_option maxHeartbeats 0 in
theorem sl34_lb : SliceLB sl34_d sl34_raw 3 :=
  SliceLB_of_notNormPossible (by decide) (by decide) (by decide) (by decide +kernel)
    (cliqueD_sound (vs := [0x10001000100010]) (binate := true) (by decide) (by decide) (by decide +kernel))
def cuts : Array SliceCut := #[
  ⟨sl6_d,6,0,[0xff00,0xf000f00,0x33003300,0x55005500]⟩,
  ⟨sl10_d,6,0,[0xff00ff,0xff000000ff,0xf000f000f000f,0x33003300330033,0x55005500550055]⟩,
  ⟨sl2_d,7,0,[0xffff0000,0xff000000ff0000,0xf0f00000f0f0000,0x3333000033330000,0x5555000055550000]⟩,
  ⟨sl9_d,6,0,[0x33003300,0x330000003300,0x300030003000300,0x1100110011001100]⟩,
  ⟨sl17_d,4,0,[0x50005000,0x500000005000,0x1000100010001000]⟩,
  ⟨sl18_d,4,0,[0xa000a000,0xa0000000a000,0x2000200020002000]⟩,
  ⟨sl24_d,4,0,[0xaa00,0xa000a00,0x22002200]⟩,
  ⟨sl4_d,7,0,[0x55555555,0x555500005555,0x55005500550055,0x505050505050505,0x1111111111111111]⟩,
  ⟨sl14_d,5,0,[0x55550000,0x55000000550000,0x505000005050000,0x1111000011110000]⟩,
  ⟨sl28_d,4,0,[0xff000000000000,0xf0f000000000000,0x3333000000000000,0x5555000000000000]⟩,
  ⟨sl12_d,5,0,[0x5555,0x550055,0x5050505,0x11111111]⟩,
  ⟨sl0_d,9,2,[0x33333333,0x333300003333,0x33003300330033,0x303030303030303,0x1111111111111111,0x33333300333333,0x11111100111111]⟩,
  ⟨sl8_d,6,0,[0x33330000,0x33000000330000,0x303000003030000,0x1111000011110000]⟩,
  ⟨sl16_d,4,0,[0x5500,0x5000500,0x11001100]⟩,
  ⟨sl1_d,8,0,[0xf0f0f0f0,0xf0f00000f0f0,0xf000f000f000f0,0x3030303030303030,0x5050505050505050]⟩,
  ⟨sl7_d,6,0,[0x50505050,0x505000005050,0x50005000500050,0x1010101010101010]⟩,
  ⟨sl1_d,8,1,[0xf0f0f0f0,0xf0f00000f0f0,0xf000f000f000f0,0x3030303030303030,0x5050505050505050,0xf0f0f000f0f0f0]⟩,
  ⟨sl3_d,7,0,[0xff00ff00,0xff000000ff00,0xf000f000f000f00,0x3300330033003300,0x5500550055005500]⟩,
  ⟨sl0_d,9,1,[0x33333333,0x333300003333,0x33003300330033,0x303030303030303,0x1111111111111111,0x33333300333333]⟩,
  ⟨sl0_d,9,0,[0x33333333,0x333300003333,0x33003300330033,0x303030303030303,0x1111111111111111]⟩,
  ⟨sl19_d,4,0,[0x50500000,0x50000000500000,0x1010000010100000]⟩,
  ⟨sl15_d,5,0,[0xaaaa,0xaa00aa,0xa0a0a0a,0x22222222]⟩,
  ⟨sl0_d,9,2,[0x33333333,0x333300003333,0x33003300330033,0x303030303030303,0x1111111111111111,0x33333300333333,0x333333]⟩,
  ⟨sl29_d,4,0,[0xff0000,0xf0f0000,0x33330000,0x55550000]⟩,
  ⟨sl26_d,4,0,[0x330033,0x3300000033,0x3000300030003,0x11001100110011]⟩,
  ⟨sl2_d,7,1,[0xffff0000,0xff000000ff0000,0xf0f00000f0f0000,0x3333000033330000,0x5555000055550000,0x55000000550000]⟩,
  ⟨sl13_d,5,0,[0xf0f00000,0xf0000000f00000,0x3030000030300000,0x5050000050500000]⟩,
  ⟨sl22_d,4,0,[0xa0a0,0xa000a0,0x20202020]⟩,
  ⟨sl11_d,6,0,[0xaaaaaaaa,0xaaaa0000aaaa,0xaa00aa00aa00aa,0xa0a0a0a0a0a0a0a,0x2222222222222222]⟩,
  ⟨sl25_d,4,0,[0x550055,0x5500000055,0x5000500050005,0x11001100110011]⟩,
  ⟨sl0_d,9,1,[0x33333333,0x333300003333,0x33003300330033,0x303030303030303,0x1111111111111111,0x11111111]⟩,
  ⟨sl0_d,9,2,[0x33333333,0x333300003333,0x33003300330033,0x303030303030303,0x1111111111111111,0x33333300333333,0x11111111]⟩,
  ⟨sl1_d,8,2,[0xf0f0f0f0,0xf0f00000f0f0,0xf000f000f000f0,0x3030303030303030,0x5050505050505050,0xf0f0f000f0f0f0,0xf0f0f0]⟩,
  ⟨sl0_d,9,2,[0x33333333,0x333300003333,0x33003300330033,0x303030303030303,0x1111111111111111,0x33333300333333,0x22222200222222]⟩,
  ⟨sl32_d,3,0,[0x10001000,0x100000001000]⟩,
  ⟨sl34_d,3,0,[0x500050,0x5000000050,0x10001000100010]⟩,
  ⟨sl0_d,9,1,[0x33333333,0x333300003333,0x33003300330033,0x303030303030303,0x1111111111111111,0x333033303330333]⟩,
  ⟨sl0_d,9,2,[0x33333333,0x333300003333,0x33003300330033,0x303030303030303,0x1111111111111111,0x333033303330333,0x111011101110111]⟩,
  ⟨sl0_d,9,2,[0x33333333,0x333300003333,0x33003300330033,0x303030303030303,0x1111111111111111,0x33333300333333,0x33333333333333]⟩,
  ⟨sl21_d,4,0,[0x22002200,0x220000002200,0x200020002000200]⟩,
  ⟨sl0_d,9,1,[0x33333333,0x333300003333,0x33003300330033,0x303030303030303,0x1111111111111111,0x303030333333333]⟩,
  ⟨sl0_d,9,2,[0x33333333,0x333300003333,0x33003300330033,0x303030303030303,0x1111111111111111,0x303030333333333,0x33333300333333]⟩,
  ⟨sl0_d,9,1,[0x33333333,0x333300003333,0x33003300330033,0x303030303030303,0x1111111111111111,0x33003333333333]⟩,
  ⟨sl1_d,8,2,[0xf0f0f0f0,0xf0f00000f0f0,0xf000f000f000f0,0x3030303030303030,0x5050505050505050,0xf0f0f000f0f0f0,0x50505000505050]⟩,
  ⟨sl20_d,4,0,[0x11110000,0x11000000110000,0x101000001010000]⟩,
  ⟨sl1_d,8,1,[0xf0f0f0f0,0xf0f00000f0f0,0xf000f000f000f0,0x3030303030303030,0x5050505050505050,0x50005000500050]⟩,
  ⟨sl0_d,9,3,[0x33333333,0x333300003333,0x33003300330033,0x303030303030303,0x1111111111111111,0x33333300333333,0x11111100111111,0x333333]⟩,
  ⟨sl8_d,6,1,[0x33330000,0x33000000330000,0x303000003030000,0x1111000011110000,0x11000000110000]⟩,
  ⟨sl0_d,9,2,[0x33333333,0x333300003333,0x33003300330033,0x303030303030303,0x1111111111111111,0x33333300333333,0x333333303333333]⟩,
  ⟨sl0_d,9,2,[0x33333333,0x333300003333,0x33003300330033,0x303030303030303,0x1111111111111111,0x33003333333333,0x11001111111111]⟩,
  ⟨sl0_d,9,1,[0x33333333,0x333300003333,0x33003300330033,0x303030303030303,0x1111111111111111,0x1111333311113333]⟩,
  ⟨sl0_d,9,1,[0x33333333,0x333300003333,0x33003300330033,0x303030303030303,0x1111111111111111,0x1133113311331133]⟩,
  ⟨sl0_d,9,2,[0x33333333,0x333300003333,0x33003300330033,0x303030303030303,0x1111111111111111,0x33333300333333,0x33333300000000]⟩,
  ⟨sl0_d,9,2,[0x33333333,0x333300003333,0x33003300330033,0x303030303030303,0x1111111111111111,0x33333300333333,0x33003333333333]⟩,
  ⟨sl0_d,9,3,[0x33333333,0x333300003333,0x33003300330033,0x303030303030303,0x1111111111111111,0x33333300333333,0x303030333333333,0x3030300333333]⟩,
  ⟨sl31_d,3,0,[0xa000,0x20002000]⟩,
  ⟨sl0_d,9,2,[0x33333333,0x333300003333,0x33003300330033,0x303030303030303,0x1111111111111111,0x33333300333333,0x30303000303030]⟩,
  ⟨sl33_d,3,0,[0x33000000000000,0x303000000000000,0x1111000000000000]⟩,
  ⟨sl0_d,9,2,[0x33333333,0x333300003333,0x33003300330033,0x303030303030303,0x1111111111111111,0x11111111,0x333311113333]⟩,
  ⟨sl0_d,9,3,[0x33333333,0x333300003333,0x33003300330033,0x303030303030303,0x1111111111111111,0x33333300333333,0x11111100111111,0x11111133333333]⟩,
  ⟨sl0_d,9,1,[0x33333333,0x333300003333,0x33003300330033,0x303030303030303,0x1111111111111111,0x33000000330000]⟩,
  ⟨sl0_d,9,3,[0x33333333,0x333300003333,0x33003300330033,0x303030303030303,0x1111111111111111,0x33333300333333,0x22222200222222,0x333333]⟩,
  ⟨sl30_d,3,0,[0x5000,0x10001000]⟩,
  ⟨sl0_d,9,2,[0x33333333,0x333300003333,0x33003300330033,0x303030303030303,0x1111111111111111,0x33003333333333,0x33000033330000]⟩,
  ⟨sl0_d,9,2,[0x33333333,0x333300003333,0x33003300330033,0x303030303030303,0x1111111111111111,0x333033303330333,0x33333300333333]⟩,
  ⟨sl0_d,9,3,[0x33333333,0x333300003333,0x33003300330033,0x303030303030303,0x1111111111111111,0x303030333333333,0x33333300333333,0x333333]⟩,
  ⟨sl0_d,9,3,[0x33333333,0x333300003333,0x33003300330033,0x303030303030303,0x1111111111111111,0x33333300333333,0x11111111,0x33333300222222]⟩,
  ⟨sl0_d,9,3,[0x33333333,0x333300003333,0x33003300330033,0x303030303030303,0x1111111111111111,0x33333300333333,0x333333303333333,0x111111101111111]⟩,
  ⟨sl0_d,9,3,[0x33333333,0x333300003333,0x33003300330033,0x303030303030303,0x1111111111111111,0x33333300333333,0x333033303330333,0x111011101110111]⟩,
  ⟨sl0_d,9,3,[0x33333333,0x333300003333,0x33003300330033,0x303030303030303,0x1111111111111111,0x33333300333333,0x22222200222222,0x33333300000000]⟩,
  ⟨sl0_d,9,2,[0x33333333,0x333300003333,0x33003300330033,0x303030303030303,0x1111111111111111,0x1111333311113333,0x11111111]⟩,
  ⟨sl0_d,9,3,[0x33333333,0x333300003333,0x33003300330033,0x303030303030303,0x1111111111111111,0x33333300333333,0x333333,0x303030303333333]⟩,
  ⟨sl0_d,9,3,[0x33333333,0x333300003333,0x33003300330033,0x303030303030303,0x1111111111111111,0x303030333333333,0x33333300333333,0x11111100111111]⟩,
  ⟨sl1_d,8,1,[0xf0f0f0f0,0xf0f00000f0f0,0xf000f000f000f0,0x3030303030303030,0x5050505050505050,0xf0f00000]⟩,
  ⟨sl0_d,9,2,[0x33333333,0x333300003333,0x33003300330033,0x303030303030303,0x1111111111111111,0x33333300333333,0x33000000]⟩,
  ⟨sl23_d,4,0,[0x5050,0x500050,0x10101010]⟩,
  ⟨sl0_d,9,2,[0x33333333,0x333300003333,0x33003300330033,0x303030303030303,0x1111111111111111,0x303030333333333,0x303000033330000]⟩,
  ⟨sl1_d,8,1,[0xf0f0f0f0,0xf0f00000f0f0,0xf000f000f000f0,0x3030303030303030,0x5050505050505050,0xf0000000f00000]⟩,
  ⟨sl0_d,9,4,[0x33333333,0x333300003333,0x33003300330033,0x303030303030303,0x1111111111111111,0x33333300333333,0x11111100111111,0x333333333333,0x11333333333333]⟩,
  ⟨sl1_d,8,2,[0xf0f0f0f0,0xf0f00000f0f0,0xf000f000f000f0,0x3030303030303030,0x5050505050505050,0x50005000500050,0x50f0f00050f0f0]⟩,
  ⟨sl0_d,9,3,[0x33333333,0x333300003333,0x33003300330033,0x303030303030303,0x1111111111111111,0x33333300333333,0x33003333333333,0x11001111111111]⟩,
  ⟨sl0_d,9,1,[0x33333333,0x333300003333,0x33003300330033,0x303030303030303,0x1111111111111111,0x333333333333]⟩,
  ⟨sl6_d,6,1,[0xff00,0xf000f00,0x33003300,0x55005500,0x3300]⟩,
  ⟨sl1_d,8,2,[0xf0f0f0f0,0xf0f00000f0f0,0xf000f000f000f0,0x3030303030303030,0x5050505050505050,0xf0f0f000f0f0f0,0x50005000500050]⟩,
  ⟨sl0_d,9,3,[0x33333333,0x333300003333,0x33003300330033,0x303030303030303,0x1111111111111111,0x33333300333333,0x33333333333333,0x11111111111111]⟩,
  ⟨sl0_d,9,3,[0x33333333,0x333300003333,0x33003300330033,0x303030303030303,0x1111111111111111,0x33333300333333,0x33333300000000,0x11111100111111]⟩,
  ⟨sl0_d,9,1,[0x33333333,0x333300003333,0x33003300330033,0x303030303030303,0x1111111111111111,0x33330000]⟩,
  ⟨sl0_d,9,2,[0x33333333,0x333300003333,0x33003300330033,0x303030303030303,0x1111111111111111,0x33333300333333,0x1100000011000000]⟩,
  ⟨sl0_d,9,2,[0x33333333,0x333300003333,0x33003300330033,0x303030303030303,0x1111111111111111,0x33003333333333,0x3300003333]⟩,
  ⟨sl27_d,4,0,[0xf0f,0xf000f,0x3030303,0x5050505]⟩,
  ⟨sl0_d,9,1,[0x33333333,0x333300003333,0x33003300330033,0x303030303030303,0x1111111111111111,0x1100110011001100]⟩,
  ⟨sl0_d,9,2,[0x33333333,0x333300003333,0x33003300330033,0x303030303030303,0x1111111111111111,0x33003333333333,0x333033333333333]⟩,
  ⟨sl5_d,7,1,[0xffff,0xff00ff,0xf0f0f0f,0x33333333,0x55555555,0x3333ffff]⟩,
  ⟨sl0_d,9,1,[0x33333333,0x333300003333,0x33003300330033,0x303030303030303,0x1111111111111111,0x1111000011110000]⟩]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem hcuts : ∀ i, i < cuts.size → SliceCutOK (cuts[i]?.getD ⟨0,0,0,[]⟩) := by
  intro i hi
  match i with
  | 0 => exact mkSliceCutOK' sl6_lb [] (by decide +kernel)
  | 1 => exact mkSliceCutOK' sl10_lb [] (by decide +kernel)
  | 2 => exact mkSliceCutOK' sl2_lb [] (by decide +kernel)
  | 3 => exact mkSliceCutOK' sl9_lb [] (by decide +kernel)
  | 4 => exact mkSliceCutOK' sl17_lb [] (by decide +kernel)
  | 5 => exact mkSliceCutOK' sl18_lb [] (by decide +kernel)
  | 6 => exact mkSliceCutOK' sl24_lb [] (by decide +kernel)
  | 7 => exact mkSliceCutOK' sl4_lb [] (by decide +kernel)
  | 8 => exact mkSliceCutOK' sl14_lb [] (by decide +kernel)
  | 9 => exact mkSliceCutOK' sl28_lb [] (by decide +kernel)
  | 10 => exact mkSliceCutOK' sl12_lb [] (by decide +kernel)
  | 11 => exact mkSliceCutOK' sl0_lb [(1,1,2),(0,4,5)] (by decide +kernel)
  | 12 => exact mkSliceCutOK' sl8_lb [] (by decide +kernel)
  | 13 => exact mkSliceCutOK' sl16_lb [] (by decide +kernel)
  | 14 => exact mkSliceCutOK' sl1_lb [] (by decide +kernel)
  | 15 => exact mkSliceCutOK' sl7_lb [] (by decide +kernel)
  | 16 => exact mkSliceCutOK' sl1_lb [(1,1,2)] (by decide +kernel)
  | 17 => exact mkSliceCutOK' sl3_lb [] (by decide +kernel)
  | 18 => exact mkSliceCutOK' sl0_lb [(1,1,2)] (by decide +kernel)
  | 19 => exact mkSliceCutOK' sl0_lb [] (by decide +kernel)
  | 20 => exact mkSliceCutOK' sl19_lb [] (by decide +kernel)
  | 21 => exact mkSliceCutOK' sl15_lb [] (by decide +kernel)
  | 22 => exact mkSliceCutOK' sl0_lb [(1,1,2),(0,0,5)] (by decide +kernel)
  | 23 => exact mkSliceCutOK' sl29_lb [] (by decide +kernel)
  | 24 => exact mkSliceCutOK' sl26_lb [] (by decide +kernel)
  | 25 => exact mkSliceCutOK' sl2_lb [(0,1,4)] (by decide +kernel)
  | 26 => exact mkSliceCutOK' sl13_lb [] (by decide +kernel)
  | 27 => exact mkSliceCutOK' sl22_lb [] (by decide +kernel)
  | 28 => exact mkSliceCutOK' sl11_lb [] (by decide +kernel)
  | 29 => exact mkSliceCutOK' sl25_lb [] (by decide +kernel)
  | 30 => exact mkSliceCutOK' sl0_lb [(0,0,4)] (by decide +kernel)
  | 31 => exact mkSliceCutOK' sl0_lb [(1,1,2),(0,0,4)] (by decide +kernel)
  | 32 => exact mkSliceCutOK' sl1_lb [(1,1,2),(0,0,5)] (by decide +kernel)
  | 33 => exact mkSliceCutOK' sl0_lb [(1,1,2),(3,4,5)] (by decide +kernel)
  | 34 => exact mkSliceCutOK' sl32_lb [] (by decide +kernel)
  | 35 => exact mkSliceCutOK' sl34_lb [] (by decide +kernel)
  | 36 => exact mkSliceCutOK' sl0_lb [(1,2,3)] (by decide +kernel)
  | 37 => exact mkSliceCutOK' sl0_lb [(1,2,3),(0,4,5)] (by decide +kernel)
  | 38 => exact mkSliceCutOK' sl0_lb [(1,1,2),(1,0,5)] (by decide +kernel)
  | 39 => exact mkSliceCutOK' sl21_lb [] (by decide +kernel)
  | 40 => exact mkSliceCutOK' sl0_lb [(1,0,3)] (by decide +kernel)
  | 41 => exact mkSliceCutOK' sl0_lb [(1,0,3),(1,1,2)] (by decide +kernel)
  | 42 => exact mkSliceCutOK' sl0_lb [(1,0,2)] (by decide +kernel)
  | 43 => exact mkSliceCutOK' sl1_lb [(1,1,2),(0,4,5)] (by decide +kernel)
  | 44 => exact mkSliceCutOK' sl20_lb [] (by decide +kernel)
  | 45 => exact mkSliceCutOK' sl1_lb [(0,2,4)] (by decide +kernel)
  | 46 => exact mkSliceCutOK' sl0_lb [(1,1,2),(0,4,5),(0,0,5)] (by decide +kernel)
  | 47 => exact mkSliceCutOK' sl8_lb [(0,1,3)] (by decide +kernel)
  | 48 => exact mkSliceCutOK' sl0_lb [(1,1,2),(1,3,5)] (by decide +kernel)
  | 49 => exact mkSliceCutOK' sl0_lb [(1,0,2),(0,4,5)] (by decide +kernel)
  | 50 => exact mkSliceCutOK' sl0_lb [(1,1,4)] (by decide +kernel)
  | 51 => exact mkSliceCutOK' sl0_lb [(1,2,4)] (by decide +kernel)
  | 52 => exact mkSliceCutOK' sl0_lb [(1,1,2),(3,0,5)] (by decide +kernel)
  | 53 => exact mkSliceCutOK' sl0_lb [(1,1,2),(1,0,2)] (by decide +kernel)
  | 54 => exact mkSliceCutOK' sl0_lb [(1,1,2),(1,0,3),(0,5,6)] (by decide +kernel)
  | 55 => exact mkSliceCutOK' sl31_lb [] (by decide +kernel)
  | 56 => exact mkSliceCutOK' sl0_lb [(1,1,2),(3,3,5)] (by decide +kernel)
  | 57 => exact mkSliceCutOK' sl33_lb [] (by decide +kernel)
  | 58 => exact mkSliceCutOK' sl0_lb [(0,0,4),(1,1,5)] (by decide +kernel)
  | 59 => exact mkSliceCutOK' sl0_lb [(1,1,2),(0,4,5),(1,0,6)] (by decide +kernel)
  | 60 => exact mkSliceCutOK' sl0_lb [(3,1,2)] (by decide +kernel)
  | 61 => exact mkSliceCutOK' sl0_lb [(1,1,2),(3,4,5),(0,0,5)] (by decide +kernel)
  | 62 => exact mkSliceCutOK' sl30_lb [] (by decide +kernel)
  | 63 => exact mkSliceCutOK' sl0_lb [(1,0,2),(3,1,5)] (by decide +kernel)
  | 64 => exact mkSliceCutOK' sl0_lb [(1,2,3),(1,1,2)] (by decide +kernel)
  | 65 => exact mkSliceCutOK' sl0_lb [(1,0,3),(1,1,2),(0,0,6)] (by decide +kernel)
  | 66 => exact mkSliceCutOK' sl0_lb [(1,1,2),(0,0,4),(2,5,6)] (by decide +kernel)
  | 67 => exact mkSliceCutOK' sl0_lb [(1,1,2),(1,3,5),(0,4,6)] (by decide +kernel)
  | 68 => exact mkSliceCutOK' sl0_lb [(1,1,2),(1,2,3),(0,4,6)] (by decide +kernel)
  | 69 => exact mkSliceCutOK' sl0_lb [(1,1,2),(3,4,5),(3,0,5)] (by decide +kernel)
  | 70 => exact mkSliceCutOK' sl0_lb [(1,1,4),(0,0,4)] (by decide +kernel)
  | 71 => exact mkSliceCutOK' sl0_lb [(1,1,2),(0,0,5),(1,3,6)] (by decide +kernel)
  | 72 => exact mkSliceCutOK' sl0_lb [(1,0,3),(1,1,2),(0,4,6)] (by decide +kernel)
  | 73 => exact mkSliceCutOK' sl1_lb [(2,0,1)] (by decide +kernel)
  | 74 => exact mkSliceCutOK' sl0_lb [(1,1,2),(2,0,5)] (by decide +kernel)
  | 75 => exact mkSliceCutOK' sl23_lb [] (by decide +kernel)
  | 76 => exact mkSliceCutOK' sl0_lb [(1,0,3),(3,1,5)] (by decide +kernel)
  | 77 => exact mkSliceCutOK' sl1_lb [(3,1,2)] (by decide +kernel)
  | 78 => exact mkSliceCutOK' sl0_lb [(1,1,2),(0,4,5),(1,0,1),(1,6,7)] (by decide +kernel)
  | 79 => exact mkSliceCutOK' sl1_lb [(0,2,4),(1,1,5)] (by decide +kernel)
  | 80 => exact mkSliceCutOK' sl0_lb [(1,1,2),(1,0,2),(0,4,6)] (by decide +kernel)
  | 81 => exact mkSliceCutOK' sl0_lb [(1,0,1)] (by decide +kernel)
  | 82 => exact mkSliceCutOK' sl6_lb [(0,0,2)] (by decide +kernel)
  | 83 => exact mkSliceCutOK' sl1_lb [(1,1,2),(0,2,4)] (by decide +kernel)
  | 84 => exact mkSliceCutOK' sl0_lb [(1,1,2),(1,0,5),(0,4,6)] (by decide +kernel)
  | 85 => exact mkSliceCutOK' sl0_lb [(1,1,2),(3,0,5),(0,4,5)] (by decide +kernel)
  | 86 => exact mkSliceCutOK' sl0_lb [(2,0,1)] (by decide +kernel)
  | 87 => exact mkSliceCutOK' sl0_lb [(1,1,2),(2,4,5)] (by decide +kernel)
  | 88 => exact mkSliceCutOK' sl0_lb [(1,0,2),(0,1,5)] (by decide +kernel)
  | 89 => exact mkSliceCutOK' sl27_lb [] (by decide +kernel)
  | 90 => exact mkSliceCutOK' sl0_lb [(3,2,4)] (by decide +kernel)
  | 91 => exact mkSliceCutOK' sl0_lb [(1,0,2),(1,3,5)] (by decide +kernel)
  | 92 => exact mkSliceCutOK' sl5_lb [(1,0,3)] (by decide +kernel)
  | 93 => exact mkSliceCutOK' sl0_lb [(3,1,4)] (by decide +kernel)
  | _ + 94 => simp [cuts] at hi
def book : Codebook := ⟨[], #[0x1b4c304,0x13,0xb,0x610004,0x10b,0x304010,0x213,0x1d7db4c,0x25d7450,0x113,0x7,0x53,0x1a4c304,0x153,0x18b,0x26db450,0x2b,0x3451c30,0x17,0x23,0x39c6104,0x93,0xb25944,0x193,0x8b,0x123,0x223,0x1c79a4c,0x43,0x107,0x9b,0x4b,0xcb,0xd3,0x219,0xe31c50,0x1258610,0x6b,0xab,0x209,0x20b,0x127,0x2a3,0x313,0x34f1c30,0x1b,0xc7,0x323,0x109,0x149,0x87,0xb3,0x103,0x1d3,0x14b,0x1c79b4c,0x39c6124,0xf,0x1d,0x5b,0xc3,0x105,0x117,0x12b,0x143,0x253,0x293,0xe79c50,0x19c6104,0x38c6104,0x31,0x39,0x83,0x97,0xa3,0xa7,0xeb,0x10d,0x10f,0x119,0x147,0x157,0x16b,0x187,0x197,0x1a3,0x1cb,0x211,0xb25844,0xe30804,0x124c304,0x1804010,0x2104010,0x2410004,0x30c6104,0x34f2c30,0x38c6124]⟩
def extraWords : Array Nat := #[0xff000000ff000000,0xffffff00ffffff,0xffaaaaaaffaaaaaa,0xffff0000ffff,0xffffffffff000000,0xff00ff00ff00ff,0xffffffffaaaaaaaa,0xaaaaaa00aaaaaa,0xffff000000000000,0xffccffcccccccccc,0xf0f0f0f000000000,0xffffff,0xffffffffff00ff00,0xff00ff00ff000000,0xffeeeeeecccccccc,0xffff0000ff000000,0xff00ffffff00ffff,0xff000000ff0000,0xfaaafaaafaaafaaa,0xff00ff00ffffff,0xffaaffaaffaaffaa,0xf000f000f000f000,0xffffff00000000,0x33003333333333,0xff00ff0000000000,0xfffffffff000f000,0xffaaffaaaaaaaaaa,0xf0f0f0f0f000f000,0xffff00ffffff,0xffee0000cccc0000,0xffcccccccccccccc,0x5555ffff5555ffff,0xffaaaaaa00000000,0xffaaaaaaaaaaaaaa,0xffffffffffaaaaaa,0xff00000000000000,0xfff0f0f0ff000000,0xffffffffffff0000,0xaaaa0000aaaa0000,0xffffffff0000ffff,0xf0c0f0c0c0c0c0c0,0xffaaffaaffaaaaaa,0xffaa0000ffaa0000,0xf0f0f0f0f0000000,0xf0000000f0000000,0x11111133333333,0xffffff00aaaaaa,0xfffffffff0000000,0xfaaaaaaafaaaaaaa,0xffcc0000cccc0000,0x11ffff3333ffff,0xffff1111ffff3333,0xaaffffffaaffffff,0xffff,0x55ffff0055ffff,0xff00ffaaff00ffaa,0xffffffff00f0f0f0,0xaa00aa00aa00aa,0xffffffff00ffffff,0xffffff0000ff00,0xffffffccffffcccc,0xffff0000aaaa0000,0xffff5555ffff,0xaaaa0000aaaa,0xf0f0f00ffffff,0xff000000ff,0x33333333333333,0x3300003333,0xffffff00ffffff00,0xf0f0ffff0000ffff,0xaaffffffaaaaaaaa,0xff00ff,0x33ffff3333ffff,0xff00ffff0000ffff,0x55ff55ff55ff55ff,0xaa00aa00aa00aa00,0xffff00ffffff00ff,0xf0f0f000f0f0f0]
def pD0 := pageBank2 extraWords 12 1 9 #[0x1fa]
def pD1 := pageBank2 extraWords 11 15 20 #[0x13fa04dfa033fa01bfa017fa00ffa003fa003ba08bfa04ffa02dfa099fa02bfa009f900df9]
def pD2 := pageBank2 extraWords 10 61 31 #[0x2c013f2054027e408804fc800023f90220137200008ee400040fc82600df900e01bf2004037e400806dc800025f909a01bf2058036e40a806dc800075f9,0xe09fe4000107e40001afd00102dba00004fe400025fe40002bfd015003ba012013f2064027e406804fc80b009f900e013f20a0027e400804fc801009b9,0xe007f400c00fc800003f9001005f900000bf202400ee800824dd005003ba00202f7401c00ee80082ddd003003ba00600764004016e400002dc800085f9,0x1dfa00003b740001b7e40000af5000037f2000043f40000e7e800048fc80007dfa0320077403400ee802801fd00000bfa]
def pD3 := pageBank2 extraWords 9 104 42 #[0x6004026c40001a009f900004c027c400028023b900001c08ee400011003b90000001c6e40000e00db900a004036e40380100db9006004036c40000300db1000004096e4000010253900004c036c40002b00db9,0x58016e400001027b20000001bfe400015005b9000028027a40001b009f1000000257e400010009f9000040025e40001c009f9000000237e406801009b9000014027e400003009f1012004024e402801009b9,0xc016e400003005b1002008046c400001011b1000024016e40000b005b900001c016e40000202fb90000ec016e400002025b9000008094e40000209db9000008046c400035005b900001c107c40001a003ba,0xe00c00ec804803003b200608400ec811803003b200a00c00ec801801017b2012004016e400024005b900a004016e400005005b900202c016e403801005b90020080bee400802025390000b4016e401801005b1,0x64016e40000d005b900001c017e400002011f1000000047c40001f003aa00008800ec800010003ba000004166e802809002ba00a004066e400001019b900a00405ae800025003ba0000c000ee800001063b2,0x400efe40000003bf90000001ffe40000a003aa00006c00ec800001039ba000004067e40000501dba000014067e400000019f901a00c00ec800005007f201a004016e400005005f900000c017c400001011f1,0xa7e40002a01db20000380a6e400000029b9000028197a80003d015ea00002814fa80000a031e9]
def pD4 := pageBank2 extraWords 8 54 53 #[0x8c01802d880000602c016c40000300405f6200002802011b10000040b808d880000a004046c4000000040bf7200000047005b90000001c802dc80000405c046c40000003400b7200000013005b1000040008049c805012004020e404803002012620000280300db1,0x3c01801d1000006004066c40000003e00b5200000022005b100000008002dc8000000b0016e400005012009720000280b004b900000012802dc80000000417ee40000006000b7200000031005b100001401802d880000e00c016c40000900600b6200001821005b1,0x2814dc800000038066e400000006033e200006803005b100003400808d8800000014047c40000001400b520000001b005b10000000e002dc8000000081e6e40000d004023620000f801087a90000000081ddc800012004062e4000010160317200000001083b9,0x54053620000000a093e900000005044f48000000c80c7a400000052063d200005001031a9]
def pD5 := pageBank2 extraWords 7 3 53 #[0xf03c00c00c88078030020bb4200007803005a1]
def pD6 := pageBank2 extraWords 6 4 53 #[0x1e00c008339081e006004174841a00f0060064203c0f00300521]
namespace CpD6
def R := chunk2 book cuts 94 pD6 (fun _ => none)
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN pD6 i n := chunk2Safe hcuts noNext ok
set_option maxHeartbeats 0 in
theorem c0 : R 0 4 0xf9008000000f9008 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
theorem safe : ∀ i t, pD6 i = some t → ¬Possible full target t := by
  apply pageAfter2
  exact (cs c0)
end CpD6
namespace CpD5
def R := chunk2 book cuts 94 pD5 pD6
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN pD5 i n := chunk2Safe hcuts CpD6.safe ok
set_option maxHeartbeats 0 in
theorem c0 : R 0 3 0xf9069802e00f822c0071a582cd6b0017003c0a6b58c6000ec6319a03e = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
theorem safe : ∀ i t, pD5 i = some t → ¬Possible full target t := by
  apply pageAfter2
  exact (cs c0)
end CpD5
namespace CpD4
def R := chunk2 book cuts 94 pD4 pD5
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN pD4 i n := chunk2Safe hcuts CpD5.safe ok
set_option maxHeartbeats 0 in
theorem c0 : R 0 24 0x4c800000104469942800419903db01ee593a0434025ce4820d40f352b483648b420047c808203490a00a48321484205b608b14c53337344235508a884444a12946aa10888442a108420c8041c0d54083559e5820419a820de5826081062104e820d401014a5594a03d83cc4052e814a540225907d63eb18c531567d50a1005e62995ac6414a6334c55995a003c040e6083529565280f60f362974106a5280f610022c62b858c8294c53356e16304206d631802b10982541828298ab00ac1a80f7003da116d742401ec0f607bb5d080f7a101ec0f620b2d0b5ad5d2202d51684cd235ad54681c81070041a116d500830418842041da820c56a2041820c2c327520434a500973a4649b274a1684007a5d0000826800520cad0b40a602080692140204d926ca49a9a0c9ad6a8842d304885ce91a16b551a06d9100032108108120004096c1162188668e88846a811410888902420d50211108850210841900000c003da0c642800041800030354800000120481060048124106fb063142041b1567d612b184a0e2a83153a8b3cb0426318f2c1318206d = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c24 : R 24 24 0x1872c4a120000090040102e800004802000020024232a58301958c1098f22109101214c10993a8b3c83b820d4a529565284bac409021030020d08422a108124892448402e2202108572845b542b4210b56ba10b5ad042000004a800000000211d0a98ee98000085374c10b4c1084210620000000000000c00d28106a211d0000a569421088542108417c0000c0c32000808598c840e8900d060000000003a831848502701ed08422a1024212688121020630008564400000423a1f31d10885374c10841f321d302a8003000600010600490632140bb4a00000090240830029413c000020c00462813715009a099000004199041b0556004846994281eeb586ac005d8c069854c1d6007852d808b35001d3413616208335108106f2212a1054e898083559e420c000016400000000108e854c774c0000429ba6085a608421083100000000000046006940835108e800052b4a108442a108420be00006018000030d0632140001ec1aa4016e830c13b3a8210b36ea140101ec1f00090014a000240101ec13008c54000000314407b04a = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c48 : R 48 6 0x190631822c7d7d10896023025809423561ab0501108888421061ac90ac908084061d2121bd211d1d1000965b4604c010c02601d1d211d1d1d0f9de8e8803a01d2da302740621310909090908e880425b460e8e83d909680c4262d2d21211d211008405a425b42d630b4b4b42d4002195100000108e87cc7442214dd3042107cc874c0aa = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
theorem safe : ∀ i t, pD4 i = some t → ¬Possible full target t := by
  apply pageAfter2
  exact (appendSafe (cs c0) (appendSafe (cs c24) (cs c48)))
end CpD4
namespace CpD3
def R := chunk2 book cuts 94 pD3 pD4
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN pD3 i n := chunk2Safe hcuts CpD4.safe ok
set_option maxHeartbeats 0 in
theorem c0 : R 0 24 0x180000000007c040000f6103420c63190e5280000000000000000031908920c6318c850a78000000c0001ec00b3021007b4040c88218c84000000000421063390821108418c8408800002900000000000000007880000b58000014f294f894d0540000000000001de52920e9bc7c68e1557294d05682a2e409003e00000f603020001080000000180003da0c64281060002483190a0e900000002402000f68349ca000000000000000048009044e4019001ee4332d4800002483219d304c8545604a2aa1285556b5a02a4a29b25049a942b0aca51288ed4ab5a16112a94ab2a04aa509425084a512878eca812a950b5ac32200002e00001800000000000003e00000400060000032c00201eca71883000f00018c40a484c6084210829929003f22100f60269424000000002400bc80203dc8129044c0f72199042e4083000124190cc80f62784a007c0941060831020c106236b5a04a4a29b25049c09494127025b5a1604188dad025250ad884456250ad92878ed681292b6c2d6b0d522410341080000064390821108400000480090016604212648400000211249420404545444266240aa05502aaaaa2a2a083089881262075a10083049a1022ea842aaa88aa89d5024090212100930f1a10aa811049a10ea81175420455555547a0000000000e85aca518363104494000080000000030000080205ac8421080000000631029c604b15a510000014a4214652800000000000ba000007a05212608d28000000002908421421a00000000000000000000600080932108621088210009300006000100004093420c6318485056d41e33190831858c0000000000c000080210842100000000319ce318280000000000000c00000000000004210842000020842408c2c08421282e60203188148000163000004000042aa0001ed061942800008040000000c80001000010904432213000710002008020f9d11421294a520ca0000a008003d00000d00008290727ae52950001403d0000a0fc612b14210800762ad6b081a6211aa8106ab5840931068c4252aca1024c421084a1085610856508126210ac210b08a928aa85556b5942049a8266ab594173129565283362b2942508344000000000000000c0000000101764210c4211042081768418c63090a049a82e663210000004c60000600000bb16600000000c000002418c25068c04018c8400063000000568a84cc5502a815555540812687542aaaa02e624215508f09d50812041bc000000000000180000002211b418c64289540000003508da106318c8228126ab0000000c6423f400318c000000169 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c24 : R 24 24 0x190601410362ad6b40176a025d823505da8822ab4200bb512a94a502ed403632ad0842ca502ed4da9a285956b0a1005d868c42196023c9408701fc0776db5ac037881264a09325b581761730b1824db6d605d868d16d605d8ac212c03dc042100ce07b11714545100be21400f62307180817620bdc20210844421228840bbb38888817621404417627110a0e230e0f38080570b588b8a2a2c01e623071842020b18889151412760d1b888c04434707110d00080000180000001084c1084000000000400060000040c0000b18814842ca718c6201db6092800520000800ca00000000080800023294e8a4000008080808080800065000010300002d31959741db60a668206a228206a01d1947ba013d420400a048f400802422a3d840206a00007aa528216a828f4f601db50a400000000004880000082163b223ba60000000049191d302a62000003a6488800048e803710000011c5040000042eb108461084280aec420481204ba41200040c3974c8d640003a534d5344235e910842109b800000000018000000000000204ec842188422084319080a984ec480000026318c630000321013b0b189400002762dc00000600000000c64204e62000c6318004082c400053042ca40406868684442161531054c09a01f8084ec0684a444a42a613b139854c0024010101011008846868454264da1111109d858c42304d09d8e6076e01db1171454500dc500ed88c1c6013b0b1882e10711109d858c50110b1b889160e2234c8314c01d80ec4010a0a108454bb0104ec42cb8284a12ea8413b1094a1084610a0a1085010935144523c84515b2ea3a94a23c8a5365c07681e68f790930729c84690e703c8739ce10b91042000c8420121200e60039c8166200bd009b49055a0116186029020001005e0c1c1028020140842208c52850000321080110842318582210840bb009c44108465184240bc2165608884c4310cd1d135408a1244442108421090835424a00e607304983ac4013824c11601b04de888ac5180000000000c00000000000bb000442068318c8512a800000000020000000018c847ea6846d08318c6318c8212a842e200000000000018000000005d8002283190a250000005d800030000040c64200369a2318c6321c0bb70852c000000069000000000000001ab0918e8a2c01fb002cc00159880cb4b69415150003565b4151d08986ac0e60000000000005054744a65a5b4a0a8a8eb8000000000000004280000528a500126007580008311da950b0a3b0a0029545528a500000000000010aa1d099a943b0b0b0a31c000000000000000005e800000002db002cc008309996de8ed05400000001d09996a074d7b7b470aa80000000bd2da0ad05462c000000600240007c007b418c854804001ed063394000000002483190a0e6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c48 : R 48 24 0x24016e820c08220030d04dba8501ec0e607b05981ec0d74104d81ec0e7ba11303d822c4500095280009030e408bc8017001cc0f606781ec1374a0ab03d822c3525203dc866410b9480203dc8421000083000124190cc80f617a0045e4000a40043e4090c82421080f72199042e40000024110c880f607b80001919085a0c80e682023233230c8cca010b0658c90118a80001878a07b043c0f60b303d818e8209b00a4f1452607b04586e0000990010446994290664186c121800e607b05981ec10703d817e8209b9905581ec116235200808203490a9090642901ce4073902cc4057a0826e9415607b04586f3044426298a666e69aa8454ba222108421084a51aa9b54073039824c1d62029c12608b6d04de688ac504186a0080a5094a5594052e814073601cc1060eb501cc10604ba8326ba0ab0f2258030df5f58a1030d8ab3eb01a64a007b01a6c045820c08f9d04dbe852c3b98a35656b20c11ab15665681fec069820c1d6c045b01a66a043a6826eb42961ea0c3529565314ba0c35034d80d304183ad40d304180fea0c9ae852c35c1870355030d56790619a8840c3799d04181ee083069820c1d60830458809f041826de429624a22c061b15c2c83142061b04876e16034c1060eb6022c10603bb6826d80d3e10a58830080001ec0cfc00000600000000001ec0df000830003d8000008407b29c6200836011e07b29c62007b079b0564000000059000000000f63ab23ba6000000000200000b20778000002ec0e70004b2b3a6085a608421085200f6403d809866007b000007b008407b1900842000024110c88407b027c0f6219101ec402b884b2406fc880c3035e40232690c830e1208180000019f20018f2048641200042061c86640c3900001919061a0842c4323232208580ce21a6290000f60638005940000000200000101000007b0017ecacba041b00770101032800f6000002132b2e80f616b60b481ec9a109407b08181ec04c7ba085816ea108123d0401203d800003da8f4f600835012e07b51e9ec00f60f350b0000000012201080000082b9148884c01bc401908588003222048e8402f88010b0ff0000000000300000000000842418c6308421282c60200863210209d8840018c6318c0009020bd884000a481eca40404401015f0303022207b108040604a444a440bb100808080808842108c2811084205d814e2108460442108882c6218f041929a820c421013e0836db5ac20698846a4a08325b5840931068cd5b6d61024c48a2109b44215ad61024c4215842178 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c72 : R 72 24 0x1800900c000240047c007b418c85000004906321416c0000000000001800000000023e0001ed063190a000000000000000000c6422411b420c6318c64394a145a529455154a54d154051da065a847b55530a294a5294ad294aa0940a952954ed5228aa1a94a114013c0000095000400000423a1531dd3042214dd30421085a6000e61fb059830e0ab1029e1fb04d81cc116286000000000000000f4a061a97474421295a5084212ea8007304983ac12608b1028e09304d800c1562780000c08322048520c6420007303d82cc0f609fa0136803998226804587100001000000003201000000802008001100000904432213016f000007b418650a103000106538942400001200a40bb800e720598817f03d826e9415607b0458748012002ee003dc8665a90000048021480000000920c8674c0bf000000000000000190000010064007b90ccb5200000000000000000003233a648236828d0cc8c3233a73142ae0c35294a559425d4286e6c069820c1d6a045881675026d74296198a8314210853a8b3cb182131e4426020c16f6034c1060eb6022c4003ce826de429621007b001ec0604000101cc00300000004831842502ce07b118c8102be20e1000402000003da0c32850000000020006400108400000200802000407b10c8b42055c422ec2562842102cec55ad610a8846aa10844a2041aad612842108126a5594204989c2109b44215842159420998842b0842f1a80842057c42102afa46915151a14042284982202108444212288420498842408424510812764942100934248b1000000012a000000000002000f63a61dd300000000010000095053c000001760a38000008d2ba6084661842108594006f800004fc00018000400000013700000000c000000061a0c642800018c84042c46318c804bc427ba228020000a4194ad514210007a000007a006800500f40a000008290727aed394209a8084204bf48d22a28a821234210a0211424c048122021084442122884210840bb49408176212100bb12488484916da4048f2288a8ae709151e424c1ce1790242289cef21ce739c18600000b200080000164742a63ba6084429ba6084210b4c001cc3f60b3049c156203bc3f609b039822c50c000000000000011e940c352e8e884252b4a108425d5000e6093075824c1162039c12609b01182ac4f000000c6041a0c64281860039c801f9023e07b037c0f609b302ac0f608b0ea = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c96 : R 96 8 0x6000000000100021084210000000200002000020000026310291046c42c60461084e138421552583182130458fafa4b010844b02581ab0d5821084e2220d30699283ac12608b1035e09304dbe852c5080400040bf80a418c000f60008442108421084200000084229108581084205d835f8c40a440bb10b181604214041a31086000401483180040c022108421000063102909d8b18c0a01631061ac90ac80c426211d212110084b682a06303986ac246420cb90834e420fb109826c42608b11f00e810c0263a21000965b4151d211d12d8e81cc7419f1d14586ac15601307d86ac6a62a31ad8969690816d24b406213096c848474b4b4b440b9016d0b45454b40e61ab09190831f720fb2d04d9081ccb46862ac000000034b480000000000000000841970d582ac00c3804265b41519581cc8422600000420c79696d282a2a000000000141510981ccb4b69415151d5 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
theorem safe : ∀ i t, pD3 i = some t → ¬Possible full target t := by
  apply pageAfter2
  exact (appendSafe (appendSafe (cs c0) (cs c24)) (appendSafe (cs c48) (appendSafe (cs c72) (cs c96))))
end CpD3
namespace CpD2
def R := chunk2 book cuts 94 pD2 pD3
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN pD2 i n := chunk2Safe hcuts CpD3.safe ok
set_option maxHeartbeats 0 in
theorem c0 : R 0 24 0x420000000180000000000010004780040819084c1084a108000000003800030000019600100660000000000000018c505484216d30421304210547740000000000000348000000000c18016600000000080201ec2065a5a6334b4d282a2a0000000000000000003800000d206f80000028c0d70000000030606799a682a3a0bb2d2d30a98cd2d34a0a8a939800063817e00000002dc0000680007000001080000000000000000000c0000000000a7002cc0003d840d08318c64214a000000000000000319089046d08318c63190852887400000a441600001c0018400000000000008d8016600739ce000000080230b0b0b0fbc2a2a00000000000000000001ce739ce738000184000046c000000008d815fe6161616161f78545494294065862cc4c484a028c00a046fdca069c9cd28421898832c33600401960003c03939001c00481e607b06582cc1660008840fde393939397032dc18b3131500e40e00200cb00019602f9cf9de8032fde71c9c9c9c9cb9c62620cb0cd971800000e860c001d08d94f301b8c41d2065800421080000a418c024001084202cc16600102364213042105864201ec180400420004019f188149084e5c6084260842032c8640021001830014e0001ec09f000802424007b0008113010042028c84218842050c841028c0026090048a00051908420004015c40a301e183424244e03d86cc14604b800001826002421004c12421024842028ca508047908183021c2360212121300659084089902564210248420c6c84051808484c014603f900572588484c00484200848490840921080db1be000a4176000380020077028a88140001ec22620518816600739ce081462131a088218ca2a3ef2940070c0f780210000a3071f39ce739ce70c1a851f3901b305180de2110884028c1c66513194547de528a080000000000000000030000000000028c00eb000000028c00eb00044207ef18c6339c624a622e30028c0000680000108000000000000380000000319de75802efde718c6318ce712838cc4c497000000000000000000000c000000000800901000b3000002028c8421884220840028c0000680007000005180003000080000010863210421106310843108450fb80000000000000000060000120000ae00598001b3218882001c600003400038000038c00018000036c00319083185b4002100001483180032c00200ce4202cc24812b2108621081bb2101460302003620524213d4d82109821080db1620100007a82c6c4002f80ae120b311190c406d901c603001b60358836fd4d621ee42511ef5318738802066c84213c4210842108427bd8439c0e3210802009fef39c421384e39c42130280020004700000202ec8420690847108000000200800000000000000180000000004000842108400004002ec000600004000c620520000a7180001800000bb1f1a68c480a0025600001457b940d393900000018803360000000000001c8000000000006e002bc7272ed1880000798140000e40003800000e7cef0000f38e40001c8000000c4898000000000000000003000000000000007b218882000000080100003000010002123860d3190e10940e301004319080000231800018000086f00400003f0e9800401212000dc0073008cc146431028640003e0005c84104ac07860d090913814601784ac02721086090a180800e62013048024c12006d880e63fa0000000000001800000000003e0005c0005190c4410012b0000600001bb00000018c840000e18c0000c00002562d000000000000000000180000000010012405d90840d2108e21004000002108421000000020000600002000c642000008c600006000021ad002ec1c00101d3028a8814007382095a08651f28012b1739ce7000e70c1a851f3900e3095801fce70ca20303c81680000000000000c0000000000e0002efc6338c44460000012b00001a000000319de75001c630000000028e00000000006000000000006d83de319ce1358000203c00000000000000c673bc000380e39c600006141 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c24 : R 24 24 0x3445004000282a18a8c54832800000f4000034a01e81400015e393d728c4c54073001cc0f60b30006e07b09bd41933d055a86c6332c2535508420abc421054ec55ad6355089440c355894421056d4ab28421368842b084250842b5940d306986cc1d61b30458802f1051e1b304dd82963b02a4a2a62250aa856d60ad988aca101aac4a20f198a8c6c622509565034c1a604b8ccc1c608b071804e0e304dd82962e80200400a7c001052e00100484800f60008402000f64310d4800000210004c1200910800a32108410840263048488421028c28f3049a8088146211824c609091028c4143884450020027f004ee001004848026f0004113090901000a3218814320000101fe001304802441bb001ce4210c12143010a184ac5c30498342424286e099c25f104ac7ec00200011b80000600021098210800002470000020003000001e608329c620c07df18814e3000399008f001cc1cf057c19609bc02ac19608b1c2000001000002c8000831d591dd0e88421084200000200000b212b80000024c24f5959d334c001cc3060b31038e0039860c136b20ab039822c70a4123c8808308fe40232690c81ee1207980237900020043f20486412041c866407b90904432204183be323207b41191908bc22703981cc087059837e0db81cc136320ab039822c8d0002900021f0000400650000020200008ca53a290101000010bb2b2e980eb80808080800065000016bd30007308d82cc1af055c041360039b282ac23608b1eed03cd44d0940f3505ad403a328f4100480a048f400808a8f610079a8106a3d3d8281ff3d529505032c0e60cb039832c1660d3829e0cb0c99e82ac1960731ec041948840202200820f818181110418080c0948894884022108421008080808088c28110842049840e2302073039828c1662063c041362039c0844c14608b1f4640d40a07988106c55ad68024d40ff9a824d441155a10049a8954093500d8cab0942b0850b294093536c2cab01cc0e60a3075828c0e60a305fc146193b02ac14607321007dc941ef079c40ef83aedb6b582b64a15b25b12856db6d61368ad6b034c1a603f83ac1a608b061c177069826ec14b178073c82071c1bf06dc1af010909090a1834e0cf81cc4113051902481432050c01f065c0171031e02021212121220dd828c18705fc17709090a180850c0e62010909090909090a1836c16f059c4073270057c80ab8084848486ec14f051c13f131902481bb2026f62097848486ec041270109090909135823e08b8a880000000001800000000100021084210040000000000002c4c642000070c600006000017b123a509447bdea536694a23dea5365c07681e68f7bc930f7b487381ef39ce7501174039832c317a07df8327b20ab7021e2ef42511ef522625ce043dc07381460db27bc4c11c4239c06b77bd8439ce095b81ef39de779dc73a25c1ae71084161404cd040000000000406a1087210000000000000248000041c08424c908000000010842108401cc007301dc24600e9a0136920ab4022c6c8052010100020107060e081402810904418a50a1205c10904e10c24784232108013191828120409303dcca03981cc1460b3101fe0209b101cf042260a30458f98a880c481540af8555554407ba02b6875f2aaaa1d508f0908f2aa1d7c07303980de123071801e0e3045ba826d544562ec080000f0236340e001ce1036c1ef1a35ce7036dc4f7806046b8007380a6e379ce779dc739c1ae70000149000000000000000300000024c0011099a0c6320c494c400930100035099a3860d31904310ad98d80000010018c847e98c6001cc1460eb05181de0001c14609b302ac14608b228000000000000000300000024c0011418c8512801260000c000906321ca0ad98c84006cc63000e60a3075800e60a3039c146193302ac14633b1c4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c48 : R 48 13 0x60000100000000210842100200018000020004217301b8c09c2118878f18814e300039901660011c419f828c1378055828c1163b802002c70148318003cc84210842108229c6040930cdf18814e3007303990166197864e0db04de01560db0458af0004200001059483180032c80332108021084210000028c180400420004169e310292109cc608426084205ec57400001a400000000063e18b802e70094cb682a00061e5b41500000a0a800e606f848c307055801f607304d81cc1162e200000000000042d0c4016f80406a858500286343100000855000e606b862c1c608b003ec1c609b850558a700000000000000000060000123800083418c6428012380800020c2668e1834c6439462000000018c8418c0039818e05f85fe17b806d607304d981560730458fa00000000000000000c00002d702108099a086321000000000000000c6421060d3190e420c6001cc0b7091803a6804da00e66089a011635c0000000000001800000001198017683190a000040000000000018c840000e18c0000c00002f62614a5280a3a94a5294a9a5340f3508f6aaa614a5294a0294a7281b4a9a128052b4aa52a554a5294039832c31740bbf40fbed04dd482ae808b1bd00000008000025400000040020c74c3ba1d0000021000000800004a85ce000000930b7c423084211a574c33000730c182cc0073104fe18304dca82ac0e608b1f80048e00002d7000060001000000000000000600010683190a120c64282af319083180233001cc0a7059853e13b81cc136605581cc11635e0008040000083418650a000020000000c8002008020090443221302a703d859e003981ec166000fc414b81ec136320ab03d822c66c00000016380800020c2672e0c86c8674e9188000000000000000c8000190020e4332d4800000001919d334c0afc2b7001cc09f059803a607304d8c82ac0e608b202 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
theorem safe : ∀ i t, pD2 i = some t → ¬Possible full target t := by
  apply pageAfter2
  exact (appendSafe (cs c0) (appendSafe (cs c24) (cs c48)))
end CpD2
namespace CpD1
def R := chunk2 book cuts 94 pD1 pD2
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN pD1 i n := chunk2Safe hcuts CpD2.safe ok
set_option maxHeartbeats 0 in
theorem c0 : R 0 15 0x1000000000058000055c016b2609420000050001c006800160000336000000060b682b415001cc0bf091800e6007d836c13600b055836c1163984203ce0ef8014817327081a4211c420004000024b29063000799080210842101260c0200c620530c101d703981cc80b3011c1f60db04de01560db0458f10000a005000006900000cf8280002024cb4cd3415002801400a0003800d001a41cf00000071838e669a0a9854007302dc246007d800e607304db482ac0e608b1fb0506fc1414141b705e0286828282b81414000500280000180005065c1426683190a05050505050531908318141af001cc0af09182874c0e609b302ac0e608b1f800049600739c001840000013f073800008c2c3e15e700000280000739ce00340c200002e7e61001cc0a7091801f7c04d800e6c20ab095822c70a80d3989140e3002a82e663ca06989c801e60003c03939001c0bf826e00b5f8e4e5c07f98a80720700073e718b8c42f60730bd81cc09f0c5807e0fb0bd864ce415617b0399118080067c1419700018f061c00200909002fe0a4050d990c405190407382809824142440db05031c40e301e183424244e0d982ee0e305bcc120a30130481cc0e604782cc03700bc167057c0e609b0905581cc1165340ab9014f051c13f0109090906d826e223204901b6404bc0424241b6093823e12120db01090903981cc087059822e08781cc136120ab039822c71c1400a0a000282800001800050b982f01434141415c0a0a0a40521084210141414141414c6820c6001cc141072048c141f627b04d9815627b0458e7d09447bd131312e701fee0383360a306d93de244908477bd128739ce702fbce779ce771ce89706ba240e60730e1862c3d60fbf026e24156e045b80f71df0024c00bce000803bc0a2a205080e705e7040e3410ca3e5739c302fbc0bce739c306a8a8f9c8185838c0df32881cc0e603f848c39600bf01361cb039a8844c39608b21004000a0f0236340e001c19b1036c17de346b9ce7389ef029816341415c68d739ce770ce306ba340e60730e1862c3d60fbf026e34156e045b80d71d00001400a0a0a0a00000600000a067828282818e0a09375319c622f30507182f014341414141414141415c6339d5d4c63000e603b83ac140e60a007872c3266055872c0e643e05f848c80b302dc0af029f81a1a1a1c3027c8073025c226047810e0b305990246283189f381a1a1a1a1c30c5905f603ff0343438603b900e603780ce02f80ae1a1a1c3e10437ce0686868686869004f0e1886ca5c0023801f60a1d3070343434001f8281cc011300dc02f0507d872f81a1a1eb14182804e00f81cc39600bf381a1a1a1a1eb07d82801e1a1a1ebe0281cf9c0d0d0d0d0d0d05001c3d607324a = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
theorem safe : ∀ i t, pD1 i = some t → ¬Possible full target t := by
  apply pageAfter2
  exact (cs c0)
end CpD1
namespace CpD0
def R := chunk2 book cuts 94 pD0 pD1
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN pD0 i n := chunk2Safe hcuts CpD1.safe ok
set_option maxHeartbeats 0 in
theorem c0 : R 0 1 0xee03780ce02f80afc0d0d0d10d809e023807e01b8c8f81a1a0178c0c027e0686803e00b8686886f81a1a073039801e123001c1f607304d8682ac0e608b1ef = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
theorem safe : ∀ i t, pD0 i = some t → ¬Possible full target t := by
  apply pageAfter2
  exact (cs c0)
end CpD0
set_option maxRecDepth 32768 in
theorem close_9_3 : ¬Possible full target (MorningSuffix.rootState 9 3) := sliceCut_sound (hcuts 19 (by decide +kernel)) (by decide +kernel)
theorem close_10_2 : ¬Possible full target (MorningSuffix.rootState 10 2) := CpD0.safe 0 _ (by decide +kernel)
end ExactFront

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness13 : Circuit := ⟨[⟨.or, [5, 1]⟩, ⟨.and, [3, 4]⟩, ⟨.not, [7]⟩, ⟨.or, [1, 0]⟩, ⟨.and, [9, 4]⟩, ⟨.not, [6]⟩, ⟨.or, [10, 7]⟩, ⟨.or, [11, 12]⟩, ⟨.or, [8, 6]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [15, 2]⟩, ⟨.and, [13, 14]⟩, ⟨.and, [17, 16]⟩], 18⟩
theorem upper13 : HasCircuitSize 6 (fun x : Fin 6 → Bool => (17359687716890620466 : ℕ).testBit (tableIndex x)) 13 :=
  ⟨witness13, by simp [witness13, FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_133795__k13

open PEqualNP.Outside.V_meta_133795__k13 in
theorem PEqualNP.Outside.V_meta_133795__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17359687716890620466 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17359687716890620466 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) := by
  refine ⟨upper13, ?_⟩
  intro s ok
  obtain ⟨b,u,total,bm,um,run⟩ := Core.MorningSuffix.counts ok
  by_contra! short
  by_cases h9 : b ≤ 9
  · apply ExactFront.close_9_3
    exact ⟨b, u, by change b ≤ 9; omega, by change u ≤ 3; omega, run⟩
  · apply ExactFront.close_10_2
    exact ⟨b, u, by change b ≤ 10; omega, by change u ≤ 2; omega, run⟩

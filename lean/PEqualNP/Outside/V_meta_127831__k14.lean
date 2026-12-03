import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127831__k14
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
def target : Nat := 3544387868982288552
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
def rootClique : List Nat := [12297829382473034410,14757395258967641292,18374966859414961920,18446744069414584320]
theorem rootLimits {b u : Nat} (run : TwoRun full target b u roots.toFinset) : 9 ≤ b ∧ 2 ≤ u := by
  constructor
  · by_contra! small
    have cert : Matrix.binateClique (rootState 8 u).words rootClique (rootState 8 u).bin = true := by
      change Matrix.binateClique roots rootClique 8 = true
      decide +kernel
    exact Matrix.binateClique_sound cert ⟨b,u,by change b ≤ 8; omega,by rfl,run⟩
  · have bound := checked_chain_bound (r := 3) (xs := [11,15,47]) run (by decide +kernel)
    have drops : 2 ≤ successiveDrops target 3 [11,15,47] := by decide +kernel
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
def sl0_d : Nat := 0xff00ff00ff00ff
def sl0_raw : List Nat := [0xff00ff00000000,0xff000000ff0000,0xf000f000f000f0,0xcc00cc00cc00cc,0xaa00aa00aa00aa]
def sl0_L0 : List (List Nat) := [[0xff00ff,0xff000000ff,0xf000f000f000f,0x33003300330033,0x55005500550055]]
def sl0_L1 : List (List Nat) := [[0xff,0xff00ff,0xff000000ff,0xf000f000f000f,0x33003300330033,0x55005500550055],[0xff0000,0xff00ff,0xff000000ff,0xf000f000f000f,0x33003300330033,0x55005500550055],[0xff00ff,0xf0000000f,0xff000000ff,0xf000f000f000f,0x33003300330033,0x55005500550055],[0xff00ff,0xff000000ff,0xf0000000f0000,0xf000f000f000f,0x33003300330033,0x55005500550055],[0x330033,0xff00ff,0xff000000ff,0xf000f000f000f,0x33003300330033,0x55005500550055],[0xff00ff,0xff000000ff,0xf000f000f000f,0x33003300330033,0x33003300ff00ff,0x55005500550055],[0xff00ff,0xff000000ff,0xf000f000f000f,0x33003300000000,0x33003300330033,0x55005500550055],[0xcc00cc,0xff00ff,0xff000000ff,0xf000f000f000f,0x33003300330033,0x55005500550055],[0xff00ff,0x3300000033,0xff000000ff,0xf000f000f000f,0x33003300330033,0x55005500550055],[0xff00ff,0xf000f000f000f,0x33003300330033,0x3300ff003300ff,0x55005500550055],[0xff00ff,0xff000000ff,0xf000f000f000f,0x33003300330033,0x3300ff003300ff,0x55005500550055],[0xff00ff,0xff000000ff,0xf000f000f000f,0x33000000330000,0x33003300330033,0x55005500550055],[0xff00ff,0xcc000000cc,0xf000f000f000f,0x33003300330033,0x55005500550055],[0xff00ff,0xcc000000cc,0xff000000ff,0xf000f000f000f,0x33003300330033,0x55005500550055],[0xff00ff,0xff000000ff,0x3000300030003,0xf000f000f000f,0x33003300330033,0x55005500550055],[0xff00ff,0xff000000ff,0xf000f000f000f,0x33003300330033,0x3f003f003f003f,0x55005500550055],[0xff00ff,0xff000000ff,0xf000f000f000f,0x30003000300030,0x33003300330033,0x55005500550055],[0xff00ff,0xff000000ff,0xc000c000c000c,0xf000f000f000f,0x33003300330033,0x55005500550055],[0x550055,0xff00ff,0xff000000ff,0xf000f000f000f,0x33003300330033],[0x550055,0xff00ff,0xff000000ff,0xf000f000f000f,0x33003300330033,0x55005500550055],[0xaa00aa,0xff00ff,0xff000000ff,0xf000f000f000f,0x33003300330033],[0xff00ff,0x5500000055,0xff000000ff,0xf000f000f000f,0x33003300330033,0x55005500550055],[0xff00ff,0xff000000ff,0xf000f000f000f,0x33003300330033,0x55000000550000,0x55005500550055],[0xff00ff,0xff000000ff,0xf000f000f000f,0x11001100110011,0x33003300330033,0x55005500550055],[0xff00ff,0xff000000ff,0xf000f000f000f,0x33003300330033,0x44004400440044,0x55005500550055]]
def sl0_L2 : List (List Nat) := [[0xff00ff,0xff000000ff,0xf000f000f000f,0x33003300330033,0x330033003300ff,0x55005500550055],[0xff,0xff00ff,0xf000f000f000f,0x33003300330033,0x3300ff003300ff,0x55005500550055],[0xff00ff,0xff000000ff,0xf000f000f000f,0x33003300330033,0x33003300ff0033,0x55005500550055],[0xcc0000,0xff00ff,0xff000000ff,0xf000f000f000f,0x33003300330033,0x55005500550055],[0xff0000,0xff00ff,0xf000f000f000f,0x33003300330033,0x3300ff003300ff,0x55005500550055],[0x550000,0xff00ff,0xff000000ff,0xf000f000f000f,0x33003300330033,0x55005500550055],[0x550055,0xff0000,0xff000000ff,0xf000f000f000f,0x33003300330033],[0x550055,0xff0000,0xff000000ff,0xf000f000f000f,0x33003300330033,0x55005500550055],[0xff00ff,0xff003300ff,0xf000f000f000f,0x33003300330033,0x55005500550055],[0xff00ff,0xff000000ff,0xff003300ff,0xf000f000f000f,0x33003300330033,0x55005500550055],[0xff00ff,0xff000000ff,0xf000f000f000f,0x33000000ff0000,0x33003300330033,0x55005500550055],[0xff00ff,0xff000000ff,0x30003000f000f0,0x33003300330033,0x55005500550055],[0x550055,0xff000000ff,0xf000f000f000f,0x33003300330033,0x33003300ff00ff],[0x550055,0xff000000ff,0xf000f000f000f,0x33003300330033,0x33003300ff00ff,0x55005500550055],[0xff00ff,0xff000000ff,0xf000f000f000f,0x33003300330033,0x33003300ff00ff,0x55000000550000,0x55005500550055],[0xff00ff,0xf000f000f000f,0x33003300330033,0x3300ff000000ff,0x55005500550055],[0xff00ff,0xff000000ff,0xf000f000f000f,0x33003300330033,0x3300ff000000ff,0x55005500550055],[0x550055,0xcc00cc,0xff000000ff,0xf000f000f000f,0x33003300330033],[0xff00ff,0xcc000000cc,0xf000f000f000f,0x33003300330033,0x55005500550055],[0xff00ff,0x3000300030003,0xf000f000f000f,0x3300ff003300ff,0x55005500550055],[0xff00ff,0xc000c000c000c,0xf000f000f000f,0x3300ff003300ff,0x55005500550055],[0x3300ff,0xff00ff,0xf000f000f000f,0x33003300330033,0x3300ff003300ff,0x55005500550055],[0xcc0000,0xff00ff,0xf000f000f000f,0x33003300330033,0x3300ff003300ff,0x55005500550055],[0xff00ff,0xcc000000cc,0xf000f000f000f,0x3300ff003300ff,0x55005500550055],[0xff00ff,0xcc000000cc,0xf000f000f000f,0x33003300330033,0x3300ff003300ff,0x55005500550055],[0x550055,0xff00ff,0xf000f000f000f,0x33003300330033,0x3300ff003300ff],[0x550055,0xff00ff,0xf000f000f000f,0x33003300330033,0x3300ff003300ff,0x55005500550055],[0xaa00aa,0xff00ff,0xf000f000f000f,0x33003300330033,0x3300ff003300ff],[0xff00ff,0xf000f000f000f,0x11005500110055,0x33003300330033,0x3300ff003300ff,0x55005500550055],[0xff00ff,0xf000f000f000f,0x33003300330033,0x3300ff003300ff,0x44000000440000,0x55005500550055],[0x3300ff,0xff00ff,0xff000000ff,0xf000f000f000f,0x33003300330033,0x55005500550055],[0x550055,0xff00ff,0xff000000ff,0xf000f000f000f,0x33003300330033,0x3300ff003300ff],[0x550055,0xff00ff,0xff000000ff,0xf000f000f000f,0x33003300330033,0x3300ff003300ff,0x55005500550055],[0xaa00aa,0xff00ff,0xff000000ff,0xf000f000f000f,0x33003300330033,0x3300ff003300ff],[0xff00ff,0x5500000055,0xf000f000f000f,0x33003300330033,0x3300ff003300ff,0x55005500550055],[0xff00ff,0xf000f000f000f,0x33003300330033,0x3300ff003300ff,0x55000000550000,0x55005500550055],[0xff00ff,0xff000000ff,0xf000f000f000f,0x11005500110055,0x33003300330033,0x55005500550055],[0xff00ff,0xff000000ff,0xf000f000f000f,0x33003300330033,0x44000000440000,0x55005500550055],[0xff00ff,0xf000f000f000f,0x33003300330033,0x3300ff003300ff,0x55005500550055],[0xff00ff,0xff000000ff,0xf000f000f000f,0x33003300330033,0x3300ff003300ff,0x55005500550055],[0xff00ff,0xcc000000cc,0xf00cf000f00cf,0x33003300330033,0x55005500550055],[0xff00ff,0xcc000000cc,0xf0003000f0003,0x33003300330033,0x55005500550055],[0x550055,0xff00ff,0xcc000000cc,0xf000f000f000f,0x33003300330033],[0x550055,0xff00ff,0xcc000000cc,0xf000f000f000f,0x33003300330033,0x55005500550055],[0xaa00aa,0xff00ff,0xcc000000cc,0xf000f000f000f,0x33003300330033],[0xff00ff,0xff000000ff,0xf0003000f0003,0x33003300330033,0x55005500550055],[0xff00ff,0xfc000000fc,0xf000f000f000f,0x33003300330033,0x55005500550055],[0xff00ff,0xf000f000f000f,0x3000ff003000ff,0x33003300330033,0x55005500550055],[0xff00ff,0xff000000ff,0xf000f000f000f,0x3000ff003000ff,0x33003300330033,0x55005500550055],[0x550055,0xff00ff,0xff000000ff,0xff005500ff,0xf000f000f000f,0x33003300330033],[0x550000,0x550055,0xff00ff,0xff000000ff,0xf000f000f000f,0x33003300330033],[0x550055,0xff00ff,0xff000000ff,0xf000f000a000a,0x33003300330033],[0x550055,0xff00ff,0xff000000ff,0xf000f000f000f,0x33003300330033,0x33003300770077],[0xff00ff,0xff000000ff,0xff005500ff,0xf000f000f000f,0x33003300330033,0x55005500550055],[0xff00ff,0xff000000ff,0xf000f000f000f,0x33003300330033,0x33003300770077,0x55005500550055],[0x550055,0xff00ff,0xff000000ff,0xf000f000f000f,0x33003300330033,0x55000000550000],[0xff00ff,0xff000000ff,0xf000f000f000f,0x33003300330033,0x33007700330077,0x55005500550055],[0xff00ff,0xf000f000f000f,0x1100ff001100ff,0x33003300330033,0x55005500550055],[0xff00ff,0xff000000ff,0xf000f000f000f,0x1100ff001100ff,0x33003300330033,0x55005500550055]]
def sl0_L3 : List (List Nat) := [[0x550055,0xff000000ff,0xf000f000f000f,0x33003300330033,0x33003300ff0033],[0x550055,0xff000000ff,0xf000f000f000f,0x33003300330033,0x33003300ff0033,0x55005500550055],[0x550055,0xff0000,0xf000f000f000f,0x33003300330033,0x3300ff003300ff],[0x550055,0xff0000,0xf000f000f000f,0x33003300330033,0x3300ff003300ff,0x55005500550055],[0x550055,0xff0000,0xff005500ff,0xf000f000f000f,0x33003300330033],[0x550055,0xff0000,0xff000000ff,0xf000f000a000a,0x33003300330033],[0x550055,0xff0000,0xff000000ff,0xf000f000f000f,0x33003300330033,0x33003300770077],[0x550055,0xff000000ff,0xf000f000f000f,0x33000000ff0000,0x33003300330033],[0x550055,0xff000000ff,0x30003000f000f0,0x33003300330033],[0x550055,0xff000000ff,0xff005500ff,0xf000f000f000f,0x33003300330033,0x33003300ff00ff],[0x550000,0x550055,0xff000000ff,0xf000f000f000f,0x33003300330033,0x33003300ff00ff],[0x550055,0xff000000ff,0xf000f000a000a,0x33003300330033,0x33003300ff00ff],[0xff00ff,0xf000f000f000f,0x3000fc003000fc,0x3300ff003300ff,0x55005500550055],[0x110055,0xff00ff,0xf000f000f000f,0x33003300330033,0x3300ff003300ff,0x55005500550055],[0xff00ff,0xf000f000f000f,0x33003300330033,0x3300ff003300ff,0x55005500440000,0x55005500550055],[0x550055,0xcc0000,0xf000f000f000f,0x33003300330033,0x3300ff003300ff],[0x550055,0xcc0000,0xf000f000f000f,0x33003300330033,0x3300ff003300ff,0x55005500550055],[0xff00ff,0xf0003000f0003,0x3300ff003300ff,0x55005500550055],[0x550055,0xff00ff,0xf000f000a000a,0x33003300330033,0x3300ff003300ff],[0x550055,0xff00ff,0xf000f000f000f,0x33003300770077,0x3300ff003300ff],[0x110055,0x550055,0xff00ff,0xf000f000f000f,0x33003300330033,0x3300ff003300ff],[0x550055,0xff00ff,0xf000f000f000f,0x33003300330033,0x3300ff003300ff,0x3300ff007700ff],[0x550055,0xff00ff,0xf000f000f000f,0x33003300330033,0x3300ff002200aa,0x3300ff003300ff],[0x440000,0x550055,0xff00ff,0xf000f000f000f,0x33003300330033,0x3300ff003300ff],[0xff00ff,0xf000f000f000f,0x33003300330033,0x3300ff002200aa,0x3300ff003300ff,0x55005500550055],[0x550055,0xff00ff,0xf000f000f000f,0x11005500110055,0x33003300330033,0x3300ff003300ff],[0x550055,0xff00ff,0xf000f000f000f,0x33003300330033,0x3300ff003300ff,0x44000000440000],[0xee00aa,0xff00ff,0xf000f000f000f,0x33003300330033,0x3300ff003300ff,0x55005500550055],[0xbb00ff,0xff00ff,0xf000f000f000f,0x33003300330033,0x3300ff003300ff,0x55005500550055],[0x550055,0xff00ff,0xff005500ff,0xf000f000f000f,0x33003300330033,0x3300ff003300ff],[0x550000,0x550055,0xff00ff,0xf000f000f000f,0x33003300330033,0x3300ff003300ff],[0x550055,0xff00ff,0xff000000ff,0xf000f000a000a,0x33003300330033,0x3300ff003300ff],[0x550055,0xff00ff,0xff000000ff,0xf000f000f000f,0x33003300770077,0x3300ff003300ff],[0x550055,0xff00ff,0xff000000ff,0xf000f000f000f,0x33003300330033,0x3300ff002200aa],[0xff00ff,0xff000000ff,0xf000f000f000f,0x33003300330033,0x3300ff002200aa,0x55005500550055],[0x550055,0xff00ff,0xf000f000f000f,0x33003300330033,0x3300ff003300ff,0x55000000550000],[0x550055,0xff00ff,0xcc000000cc,0xf000f000a000a,0x33003300330033],[0x550055,0xff00ff,0xcc004400cc,0xff000000ff,0xf000f000f000f,0x33003300330033],[0x550055,0xff00ff,0xff000000ff,0xf000f000f000f,0x33003300330033,0x33003300770033]]
def sl0_L4 : List (List Nat) := [[0x550055,0xff005500ff,0xf000f000f000f,0x33003300330033,0x33003300ff0033],[0x550055,0xff000000ff,0xf000f000a000a,0x33003300330033,0x33003300ff0033],[0x550055,0xff0000,0xf000f000a000a,0x33003300330033,0x3300ff003300ff],[0x550055,0xff0000,0xf000f000f000f,0x33003300330033,0x3300ff002200aa],[0xff0000,0xf000f000f000f,0x33003300330033,0x3300ff002200aa,0x55005500550055],[0x550055,0xff0000,0xcc004400cc,0xf000f000f000f,0x33003300330033],[0x550055,0xff005500ff,0xf000f000f000f,0x33000000ff0000,0x33003300330033],[0x550055,0xff000000ff,0xf000f000a000a,0x33000000ff0000,0x33003300330033],[0x550055,0xff000000ff,0xff005500ff,0x30003000f000f0,0x33003300330033],[0x550000,0x550055,0xff000000ff,0x30003000f000f0,0x33003300330033],[0x550055,0xff000000ff,0x30003000f500f5,0x33003300330033],[0x550055,0xcc0000,0xf000f000a000a,0x33003300330033,0x3300ff003300ff],[0x550055,0xcc0000,0xf000f000f000f,0x33003300770077,0x3300ff003300ff],[0x550055,0xcc0000,0xf000f000f000f,0x33003300330033,0x3300ff007700ff],[0x550055,0xcc0000,0xf000f000f000f,0x33003300330033,0x3300ff002200aa],[0xcc0000,0xf000f000f000f,0x33003300330033,0x3300ff002200aa,0x55005500550055],[0x110055,0xff00ff,0xf000f000a000a,0x33003300330033,0x3300ff003300ff],[0xff00ff,0xf000f000a000a,0x33003300330033,0x3300ff002200aa,0x3300ff003300ff],[0x110055,0xff00ff,0xf000f000f000f,0x33003300330033,0x3300ff007700ff]]
def sl0_L5 : List (List Nat) := [[0xcc0000,0xf000f000a000a,0x33003300330033,0x3300ff002200aa]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem sl0_p5 : ∀ ws ∈ sl0_L5, ¬ NormPossibleD sl0_d (target &&& sl0_d) 3 ws :=
  binLayerOK_sound (hss := [0x0]) (by decide) (by decide) (next := []) (fun _ h => by cases h) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem sl0_p4 : ∀ ws ∈ sl0_L4, ¬ NormPossibleD sl0_d (target &&& sl0_d) 4 ws :=
  binLayerOK_sound (hss := [0x1f0000,0x13c000008c000,0xdc0008c000,0xdc0,0x0,0x3e0000000,0x0,0x0,0xf8016000000,0x2c04c0,0x98010c0000000016016000,0x40023000016,0x230000b000230016,0x0,0x11800040,0x0,0x0,0x4000058000,0x0]) (by decide) (by decide) sl0_p5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem sl0_p3 : ∀ ws ∈ sl0_L3, ¬ NormPossibleD sl0_d (target &&& sl0_d) 5 ws :=
  binLayerOK_sound (hss := [0x16016001601603600b0058016002c016016000160058000005800b00580582580418000980000028016000160010,0x16008600b00001600000460000,0x2c02c000016002c0160160003404f000580005802c005802c02c12c000581060016000b00009002c0002c00b0,0x16000011000230000016,0x54009e00830001000000000000418106000160058011805804c00460,0x20c00240106000a000000008300418008c02c0260260083020c0002c0230,0x2c09e00b00580041820c000020c00,0x58002c0000016000b0000000580160016016000b002c000000e8016000160190,0x16002c005800b0016036005800b04b002c011800b0026004c005800b0016002c011800b00d804c0a4026012800b00840098,0x840058058064000f8016000000,0x940005800000004c02c0,0x23023001301305201300980074013000b00b0000098020c0000000016016000,0x58002c00000b0005800160001600b00b0058058005800b020c0020c016016056002c005800002600026,0xb00b0002c02c,0x0,0x2c02c0000160160072035000580005802c02c12c002c0620016000b0002d002c0002c0830,0x580007a00118000016,0x2c005800b0016002c005800b0016004c0960230016010c09600b0016002c00580830106020c04180430016010c0098,0x8302300002d0021800450041010600106083004180020c083008300418004c02c026016,0x16000b0000188010c0008c0086020c0020c10600830021805820c0106004301060430830630106106,0x49000086005805801040058058016,0x83000b0058006a009200000,0x720002c016010600b00002300228,0x83000418058016,0x218000003d000b00580058000,0x16000002c001600b001600058,0x10c20c01600b0021800000000,0x16016000000000,0x16016000000000,0x161060041804180000000b0058,0xb0000016106000418058016,0x106013019c10601060000004820c0,0x2c010600002c0000043041820c0,0x2c04600b00000000ce00d00,0x4c000000002c016000000088,0x2c0086000b0005800000000,0x460118041841808c002600000023020c008c0026001300b0418004c0000026016,0x41800f8000460160000160540005802c0,0xb001600b0001060830000000]) (by decide) (by decide) sl0_p4 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem sl0_p2 : ∀ ws ∈ sl0_L2, ¬ NormPossibleD sl0_d (target &&& sl0_d) 6 ws :=
  binLayerOK_sound (hss := [0x5801600580160058002c000000000b0000b00980980160058016005802c02c00b005805825802c083002c013020c00b0000b005805825800b0016041800098000000002c0830,0x1300013009801600580260098098000002c00b000b00b004c0004c0000260058016009800002600580160098206026,0xb002c00b002c008600830000000016103000500b002106106005840c02c06c01610300b01b10300b01b081810c04c00b004c00b004c08300008180130818818618041800098000000002c0830,0x160430041805845809801600580260000818040c0000206106000000013002c00b004c000b002c004c02c106106,0x2c206001a01602404c00b002c013020c20c000040c02c00b0818206005881825821805804c04180041800040c00b083081841861809800002600580160098026026,0xb0000b040c0040c01601600001300098000004c00b002c013000000004c00b01301b00b01301b013000002c04c026016,0xb0016002c005800b08b002c005809002c0058458016002c008026040c0058032004c005800b0016002c0058158016002c06c0130026040c05401608b081800b01b01b081800b045840c044026004c08180ac01608b0818,0x581060418016081801600582060058106041801600b10302b005802c02c103021805800020c00340106000a000000000b000580020c0830013013000b083020c026009800b04181180d8,0xb0016002c005800b0016002c005800b0016002c0058013015804c0058023015802c005800b0016002c06c00b001609600580230016004c009800b0016002c00580130016002c00980830046004c0418,0x58016005801600580160058016002c0002c000016005801600580160058016005800001600580160058016005801600580000260260418016009810604180460098026,0x580160058016000000002c206008f00b03a1060058206005800010601030000002c00b002c00b011809802600580260418000000002c0430,0xb0016002c005800b0016002c005800b0016002c0058013015804c12c00b004603605608404c005800b0016002c06c00b001609600580230016004c009800b0016002c00580230016004c00981030016004c0098,0x2c0ac0ac016002c06c06c10805806c016036005800b01d005806c016004c12c06c016002c005800b0016036005800b08b002c011800b0026004c005800b0016002c009801302d005806c046014800b00940098,0xb01301b005802c02c013002c013004c00b004c00b002c013002c04f004c00b005805808c08c004c02c06c0160130023c013000b00b0000098020c0002c002600000980130058098258000,0xb002c00004f00b00b00b00b000001600b0000000,0xb0016002c005800b0016002c005800b0016002c0058013045810c0058083045804c005806c01604b005800b0016002c00581030106010c081800b0016002c00580830016020c00980130016002c0098,0x58016005801600000000580160058016002c0002c013002c00b002c00b002c00b002c0160160418026009802600000b002c00b002c00000b002c00b002c00008180160418206,0x16002c005800b0016056005800b08b002c00580d815810c00580ac0460a3009800b0016002c005800b02b002c00580d8026004c011828c01602b021800b08b002c00580d8026040c00581030026004c02180ac01602b0218,0x16002c005800b0016002c005800b0016002c005800b002602b009800b004602b005800b0016002c005825825808c00580130026002c005806c01601b00580130016002c00980830016004c0098,0x16002c005800b0016096005800b02b002c005800b025802c09600b002608b021800b010608b0058258016002c0ac00b00160c412c206020c02181030016096096013029802c0058013029820c12c00b01060a60098,0x5800b0016002c005800b0016002c005800b0016002c009822c086002c041822c016002c06c00b0016056005800b04b002c0058258206020c021810300160960960130016002c00980130016002c0098,0x980009804c07200580d4103103000081800b081805820c02c103001030818040c00260058016009800002600580160098206206,0x2c20600820160f404c00b002c013040c40c000206016005840c04300b040c0040c00020620618600002600580160098206206,0x16002c005800b0016002c005800b0016002c005800b002608b021800b010608b005800b0016002c00582580d840c08181030206002c00582582584500b025802c12c0130016002c00980830016020c0098,0x2c00b002c00b002c00b002c00b000002c00b002c00b0016000160058016005801608180260098206005801600580160818016081802600b002c02c12c02c02c12c02c00008180160418026,0x5845815802c005800b0016002c1e8016002c12c01301740590154051001608b005800b001608b0058458016002c22c0130206002c11610304d009800b08b002c0058458026004c081824802c1161030206116116,0x1030348106065002c083020c00b040c00b002c103005881845802c01601604300b0418118000208010c0026061002c06a020c0020c1060083000980161060960161060960260058002c00260058418258058418258098026016,0xb08b02b005800b0016002c005800b0016004c01180130026008c005822c016002c005822c016002c00580130046002c00980130016002c00580130026004c00580230206116116,0x16002c016016000b002c002c02c00b0000b004c0032802c02c01601600000000b002c00b002c005800058000016005801600581b4083020c06a000,0x2c02c01601600b001600000000980069005805802c02c0ac02c02c12c01600b00b02b00581c400b010c013005805800000001600016000000,0x980009804c043002c083000040c0206008300818004c00b002c013000000004c00b002c013020c005820c02c004c00b00b00584180d8098106106,0x2c02c00b002c00b002c01601600b00b08b005802c02c06c026081821408f040c00b0000b005805845805801601600b000580002c102001600580160058016000b0007d002c002c02c04802c01601611601303c8016075004c016016,0x461060462060001623420c02c02c0010601300988900b08300830001601600005805806820c026016016026,0xb00b002c00b002c00b005805801600580160098046009802601180160001600b00b08b00b002c02c0000000160058016005800000000b002c00b004c023002c013004c016016,0x16000b000000000580580160001600b00b00000580580000160001600b002c00b002c00000b002c00b002c00008180160418026,0x5805802c02c002c00580000000260023401601605600b005805801600b00b002c01601605600b002c00b002c00b004c00b002c013005805800000001600016000000,0x2c00b000b00b002c0002c016002c016016001300103005801600580160000058002c000000b002c00b002c016016005802c02c0ac01604180260098106000000000,0x1601600000000b0005800260010600b00b00580580d802c01601603600b00580581060058026009800002c00160000000000000,0x16002c005800b0016002c005800b0016002c005800b002608b021800b010608b00582580d802c005800b0016040c04180430206002c09600b0016002c0960830016020c00980130016002c0098,0x16005801600580000000160058016005800b0000b00580580160058016005802c02c083004c013020c00b0000b005805825805801601600000b002c00b002c00008180160418026,0xb0016002c005800b0016002c005800b0016002c0058013015804c0058023015802c005800b0016002c12c12c046002c009801300160360360130016002c00980830016004c0098,0x2c005800b0016002c005800b0016002c005800b0016004c1160130016008c11600b0016002c005800b04b04b08a046002c009801300160360360230016004c00980830016020c0098,0x5800b0016002c005845845802c0ac00b001603600980430016008c009800b001608b00580ac016002c0ac00b00160360098013004612200b015810c0058458016002c06c0130206002c08180130086056056,0x1601180460058046005801601180160418046005802c10c0ac01600b00b009805800020c20c0460013000980160058026001180460016000b000980160460360160460360260418004c002600580160098026016,0x2c005800b0016002c22c22c016002c00580130046002c056013019804c005800b045802c05600b0016002c00580130026004c00580230016002c00580130046002c00980130086056056,0x2c005800b0016002c005800b0016002c005800b0016004c1160130016008c11600b0016002c005800b01b002c03600b04b04b08a016008c00580130026002c06c00b001603600580230016004c00980830016020c0098,0xb0016002c005800b0016002c005800b0016002c0058013015804c0058023015802c005800b0016002c06c00b00d802c12c12c016008c00580130026002c005806c01601b00580130016002c00980830016004c0098,0x2c005800b0016002c005800b0016002c005800b0016004c0960230016010c09600b01b002c0058258016002c09600b0016002c0960430016008c009800b0016002c00581030086008c08180130016002c0098,0x16005801600580000160058016005800b0000b00580160058016002c0002c0160058016005800000b002c00b002c0160160418026009810600b002c00b002c00008180160218026,0x95002c08f002c1030075008180128000002c023002c043000040c020600103040c040c40c20608605600b08180580d810c086016103103022040c0818206043010c40c206206,0x81803c8040c00a400002060058264013000040c020600103040c004c0231030a300b10302b043040c0206000b103040c026081881840c40c206206116026026,0x46008c0118023020624402301f4248086010c28c02300460b40430086008c01180430206008c081804300861460118023093010c011819815840c0a8086008c24c1030206040c08181030086066056,0x10c10c023002c00b008c00b043c08f002c04608605600b00980580d810c026016000023004610310213401182185180130086021804c0230130000118004c0046008c02604612600c8004c0000046046,0xb00b0058016005805815802c016000b00b040c0040c00001600580160058016000b00000058016005801600000000980980260058026011810600026,0x1601600b002c00b00b08b005802c0016016000b002c000004600046013013002c00b002c00b002c00b002c00b004c00b004c023000005800b005805825801180009800002c00160000,0xb020c083002c023002c00b008c08604600b10308b005802c02c103009809801600b02301b081800020c02340106004f00000000058002c0010604180418020c0002c20c0830098026016,0x580160058016000b00058000016000b0002c0002c0160160058016005801600b00b002c01601609600b020c013004c083002c0002c016016096002c0058002c1030000000000,0xb0016002c005800b0016002c005800b0016002c0058013025808c0058043025802c06c00b0016096005800b0016002c00580430016008c009800b0016002c00580830086008c04180130016002c0098,0x58016005801600000580160058016002c0002c016005801600580000160058016005800000b002c00b002c0160160418026009810600b002c00b002c00004180160218026]) (by decide) (by decide) sl0_p3 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem sl0_p1 : ∀ ws ∈ sl0_L1, ¬ NormPossibleD sl0_d (target &&& sl0_d) 7 ws :=
  binLayerOK_sound (hss := [0x26004c00980130026004c00980130026004c0098013004611304180130206113011819802609600980d804612600980130026004c0098498026004c028026040c10182030206008c24c01301b004c00804606600980130026004c08180130206008c011819802603600980d8046066081849802608b081851845804c22c22c206306126,0x40c04180830206040c04180830206040c04180830206040c216083143020c08181d10b0322060660418a18106036081815040c10182030206040c60c20304060441030206080c1018103020603420301b080c04820606608181030206040c08181030206040c081819820603608180d8206066081845845840c116103093040c24c22c206126126,0x5800b0016002c005800b0016002c005800b0016002c005815801603600580d8016056009842c046002c021842c016002c005800b0016056005800b08b002c005815801603600580d8016056021800b0046004c00580d801602b00580d815802c06c0ac026002c005801300160560361030016040c0098043051802c056043051804c066,0x16002c005800b0016002c005800b001603600580d801603600580d8016002c005800b002610b009800b004610b005800b01b002c00580d801603600580d801603600580d8016036005800b08b002c011800b0026004c005815815802c06c0ac01603600580ac026002c00580130016036036023051802c036013049804c0661030016040c0098,0x26004c00980130026004c00980130026004c0098013004605301180130086053011819802603600980d804606600980130026004c0098198026004c24c013008606600980cc0460a606601301b03300980130026004c01180130026008c011819802603600980d804606608180430046040c01181980261160660b60260940cc108118198086146066,0x260360a613602609600980d80261160a61a6026004c00980130026004c0098013004601c80130406008c05601310b004c01183502b06204614614601300d804c44c06c16809806c0262260360b604608b101814804c226203045804c22c06c026004c009801304062260098203183008c011828c026116011829819808c00980130046008c24c013002611601182030046004c1018,0x16002c005800b001603600580d80d82d80580d80d82d80580d8016002c005800b0016002c005800b002602b009800b004602b009819819802c005800b0016002c06c00b0016116005802301b0330098458026033005806c01601b005806c01601b00580d84582d805806c0161161041e80580ac02611622600b0016002c00580130016002c00982030046004c1018,0x230046008c01180230046008c01180430106008c0818043025808c14c023008614609611410c0cc02304b008c06c043093008c01180230046080c48c0230406306021802301b033011828c086066011889851810c01180230086010c0ac02300460360218043033008c06c02301b010c0cc1030086008c081810301a02184580462260818498086066066,0x5800b0016002c005800b0016002c005800b0016002c005815801603600580d8016056009812c046002c021812c016002c005800b001605600580ac01611611600b01b02b021800b0046004c005800b0016002c005815801603600580d8016056009800b0016004c0058458158491030016008c0098043051802c056043051804c066,0x11603a804b01c4045804b0096022c045804b0096022c049836850c02580d20ca0c217424822c045804b011602c8183028602a808b051045804b011609a1830116060c04980930116022c0498,0xb01b002c4a8016036005891002c005800b0016002c005800b0016002c22c00b11a0058258016224013085101800b02041f401611611600b00d802c03600b00d802c03600b08b01b101806880c226203089880c1e401608b005800b001608b00586108b0ba016116005845845880c00582030026002c22c00b08b002c22c00b08b004c005800b0026080c044016183101860c02600a,0xb0016002c005800b01b002c06c00b01b002c06c00b0016002c005800b0016002c0058013015804c0058023015802c0ac0ac01601b005800b001601b00580d815802c22c00b015808c00580130026002c03600b00d802c03600b00d802c22c4e899023051802c036013089804c06600b0016002c00580130016002c00982030016004c0098,0x36006c00d801b0036006c00d801b0056012c00d808b00661621130036056854806c00d801b00360308990ba1230036044c019802b003614a01b0a101580330036006c01981830116044c0498,0x5800b0016002c005800b0016002c005815801609600580d8016116005815801609600580d8016116009842c106002c081842c016002c005800b001603605600b0c211617402c0ac00b13a1162030016080c009800b01b002c06c00b01b002c0ac00b02b002c06c22c5a80580d84582d8058158026002c005801300160560561030c1802c116103089804c1261030c1802c116103051804c126,0xb0016002c005800b01b002c00580d8016002c06c00b01b01b05b00b01b01b05b00b01b002c005800b0016004c0560130016008c05600b01b002c03600b01b01b00580d80d802c06c00b00d802c22c22c2680580230016004c009800b01b01b005800b00d802c03600b0026033005800b002603300580d8458b900b00d802c0ac22c16c02c05602301b0a305b00b00d804c0ac24c16c04c0661030016004c0098,0x580d801603600580d8016036005800b0016002c005800b0016002c005800b0016002c00980ac026002c01180ac01603603600b01b01b00580ac01601b005806c01602b00980cc01601b005806c026033005806c01603600580d80d802c06c00b001609600580230016004c009800b0016002c00580130016002c00982030016004c0098,0x5800b0016002c00580d801603600580d801603600580d8016002c06c00b0016002c005800b002602b009800b004602b00580d80d802c06c06c016036005806c016036005800b08b002c011800b0026004c00580d80d802c06c22c16c02c03600b04b1822f402c056023051802c036013089804c06600b001601b005806c016004c06600b0016004c0662030016004c0098,0x5800b0016002c005800b0016002c00580d801603600580d8016036005800b0016002c00980ac026002c01180ac01603603600b00d802c06c00b01b01b00580d801601b00584584585100b0046002c0098013001603603600b0016002c00580130016002c009800b015802c03600b00d802c056013019802c03600b00d804c0661030016004c0098,0x5600ac015802b02162a402b01f4328096012c22805600ac1880a6050c01581a2014c025810b0056042c025855805600ac26c05300a6048c3340560ab0a1810b032025802b09b044c0c9021606281130286156156,0x23015808c146023051808c056023091808c056023015808c246043085820c3740460a3081842c08605628615604602b01180d815808c14c0ac046008c011802302062b40230204348086010c28c02300460d4043008612601180d8046364043033010c01180230086010c0ac02300460360218043033008c06c28c16c08c06c28c16c10c0cc10303a0218023093040c081815040c22c1031aa0818498086066056,0x2b005600ac015810b162015810a1b404b009600ac015805300c600ac01980530096042c015810b009600ac015805300a600cc01580630216012c015811300c6042c08981130286156156,0x16002c005800b0016002c005800b0016036005822c01603611600b04b08b009842c106002c081842c016002c005800b0016116005800b112005800b08b002c06c00b1c20058158206002c10180130016002c005800b001605600580d80160360058158026002c005801300160560361030016040c00981030c1802c056103051804c126,0x2c22c22c016002c005800b0016002c005800b001609605600b02b002c116013049810c00580830dd005806c01612a00b025802c03600b00d802c03600b00d802c03600b02b01b009824c01601b005812c02602a00b0016002c005800b04b002c00588d002c041800b00e4009800b0016002c00580130016002c00980830016020c0098,0x16036005806c01603603600b01b01b005800b0016002c005800b0016002c00980ac026002c01180ac01603603600b0016002c005800b01b002c0058458016008c00580130026002c03600b00d802c03600b00d802c06c22c16c02c03600b04b1d239402c056023051802c036013049804c06600b0016002c00580130016002c00981030016004c0098,0xb01b01b00580d80d802c06c00b00d802c005806c01601b005800b0016002c0058013019804c0058023051802c06c06c0160360360b601601b00580d80d81d805806c01602b00584a802c03600b045804c06600b025802c036013049802c005800b0016002c06c00b001609600580230016004c009800b0016002c00580130016002c00980830016004c0098]) (by decide) (by decide) sl0_p2 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem sl0_p0 : ∀ ws ∈ sl0_L0, ¬ NormPossibleD sl0_d (target &&& sl0_d) 8 ws :=
  binLayerOK_sound (hss := [0x4d80c2016c05d0136016c02d809b015602c805b0154059828854c02d809a09208a020807a01c806a0c405a014825010803a00c802a00880ab003404d801202cc04d809b016600281a303260008]) (by decide) (by decide) sl0_p1 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sl0_lb : SliceLB sl0_d sl0_raw 9 :=
  SliceLB_of_notNormPossible (by decide) (by decide) (by decide) (by decide +kernel) (sl0_p0 _ (by decide))
def sl1_d : Nat := 0xf0f0f0f0f0f0f0f
def sl1_raw : List Nat := [0xf0f0f0f00000000,0xf0f00000f0f0000,0xf000f000f000f00,0xc0c0c0c0c0c0c0c,0xa0a0a0a0a0a0a0a]
def sl1_L0 : List (List Nat) := [[0xf0f0f0f,0xf0f00000f0f,0xf000f000f000f,0x303030303030303,0x505050505050505]]
def sl1_L1 : List (List Nat) := [[0x3030303,0xf0f0f0f,0xf0f00000f0f,0xf000f000f000f,0x303030303030303,0x505050505050505],[0xf0f0f0f,0xf0f00000f0f,0xf000f000f000f,0x303030303030303,0x30303030f0f0f0f,0x505050505050505],[0xf0f0f0f,0xf0f00000f0f,0xf000f000f000f,0x303030300000000,0x303030303030303,0x505050505050505],[0xc0c0c0c,0xf0f0f0f,0xf0f00000f0f,0xf000f000f000f,0x303030303030303,0x505050505050505],[0xf0f0f0f,0xc0c00000c0c,0xf000f000f000f,0x303030303030303,0x505050505050505],[0x5050505,0xf0f00000f0f,0xf000f000f000f,0x303030303030303,0x505050505050505],[0x5050505,0xf0f0f0f,0xf0f00000f0f,0xf000f000f000f,0x303030303030303,0x505050505050505],[0xf0f00000f0f,0xf000f000f000f,0x303030303030303,0x505050500000000,0x505050505050505],[0xf0f0f0f,0xf0f00000f0f,0xf000f000f000f,0x101010101010101,0x303030303030303,0x505050505050505],[0xf0f0f0f,0xf0f00000f0f,0xf000f000f000f,0x303030303030303,0x404040404040404,0x505050505050505]]
def sl1_L2 : List (List Nat) := [[0x5050505,0xf0f00000f0f,0xf000f000f000f,0x303030303030303,0x30303030f0f0f0f,0x505050505050505],[0xf0f0f0f,0xf0f00000f0f,0xf000f000f000f,0x101010105050505,0x303030303030303],[0xf0f0f0f,0xf0f00000f0f,0xf000f000f000f,0x101010105050505,0x303030303030303,0x505050505050505],[0x5050505,0xc0c00000c0c,0xf000f000f000f,0x303030303030303,0x505050505050505],[0x5050505,0xf0f0f0f,0xc0c00000c0c,0xf000f000f000f,0x303030303030303,0x505050505050505],[0xc0c00000c0c,0xf000f000f000f,0x303030303030303,0x505050500000000,0x505050505050505],[0xf0f0f0f,0xc0c00000c0c,0xf000f000f000f,0x101010101010101,0x505050505050505],[0xf0f0f0f,0xc0c00000c0c,0xf000f000f000f,0x404040404040404,0x505050505050505],[0x5050505,0xf0f00000f0f,0xf000f000a000a,0x303030303030303,0x505050505050505],[0x5050505,0xf0f00000f0f,0xf000f000f000f,0x303030303030303,0x303030307070707,0x505050505050505],[0x5050505,0xf0f00000f0f,0xf000f000f000f,0x101010101010101,0x303030303030303],[0xf0f0f0f,0xf0f00000f0f,0xf000f000a000a,0x303030303030303,0x505050505050505],[0xf0f0f0f,0xf0f00000f0f,0xf000f000f000f,0x303030303030303,0x303030307070707,0x505050505050505],[0xf0f00000f0f,0xf000f000f000f,0x303030303030303,0x404040404040404,0x505050500000000]]
def sl1_L3 : List (List Nat) := [[0x5050505,0xf0f00000f0f,0xf000f000f000f,0x101010105050505,0x303030303030303],[0x5050505,0xc0c00000c0c,0xf000f000f000f,0x101010101010101],[0x5050505,0xf0f00000f0f,0xf000f000a000a,0x101010101010101,0x303030303030303]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem sl1_p3 : ∀ ws ∈ sl1_L3, ¬ NormPossibleD sl1_d (target &&& sl1_d) 5 ws :=
  binLayerOK_sound (hss := [0x16000b000004c00260001600130002c00b000000b00b00000980130058098158000,0x5800b0016002c00580d80d808c00580130026002c005800b0016004c005812c01601b00980430016010c0098,0x580580160001600b00b04b0016002c00260058000580160016000b0000980260000016016000]) (by decide) (by decide) (next := []) (fun _ h => by cases h) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem sl1_p2 : ∀ ws ∈ sl1_L2, ¬ NormPossibleD sl1_d (target &&& sl1_d) 6 ws :=
  binLayerOK_sound (hss := [0x16026036026005802602600401600016000b002c000002c02c046046005801600580160058046009801600b00b0000098004c0002c002600000980130058098258000,0x1180130026004c00980130026004c0218298026008c0cc0230046004c0ac01300460a600980130026004c02180230046010c011801304b004c011801008c02180130106008c14c013002609601180430046004c0218,0x4c013004c0130098098026009802600980460118026021804600b01302b009804c08c00811801600980160000098004c0002c0026002c00b002c00b002c023008c00b004c016016009804c08c06c00004c00160000,0x2c03600b01b002c00580d80d80500b001601b005806c016002c00580ac01601b005801304b01b005800b0016002c00580d80d808c00580130026002c005800b0016004c005812c01601b00980430016010c0098,0xb0118008c02c0ac002c00b00043008c002c01300b01b00b00b009805800008c08c04600580260098046005802600980000160058016009802600581182580581180d80980860058026009808600580860098026016,0x2603603600b00160960960d601604b0058258016002c005800b0026004c00580230016002c005800b0016002c005800b0046002c00980130016002c005800b00260360360130086002c0218,0xb01b01b005800b0016002c005800b0016002c00980ac026096005802301b02b00a016002c005800b00160360360230016004c009800b0016002c00580130016002c00980430016004c0098,0x2c06c06c016002c03600b00d802c005800b015802c03600b0026004c12c14c1ac02c03602301b002c005800b0016002c005806c01601b00580130026002c011800b0016002c00580130016002c00980430016004c0098,0x5822c016002c005804802c005812c01604b005800b0016002c005801302b053005800b0016002c0058258016002c0cc00b0046004c00980230016002c005800b00260360360430016010c0098,0x1602603602600580260260040260130009809825800980260000016026096046046005801600580160058046011801600b00b00000980130098118198011802c01301300000980130058098258000,0x1603603600b00d802c005800b00d802c06c12c02805800b01b002c056023001601b009812c026002c005806c01601b005800b01b002c00580d8016008c005806c0260020130016002c005800b0026002c02401601b00980430016010c0098,0xb0016002c005800b001604b00580ac016002c005800b0016004c0098158016008c12c00b0016002c005800b04b002c0058198016008c00980130046002c005800b0016008c12c00b002603600980430016004c0098,0x16026013002c013013053009804c00260260013004c0000005809825804c0260118118016005801600580160118046005802600b00b004c026046036000026004c026046066004600b0009809800004c00160000,0x4c06c00b0016096005800b04b002c0058158016002c005800b0016008c00580130026002c0ac0ac016002c005800b0026004c0058023001604b005800b001604b011825831835805801308b004c0a60130046002c0418]) (by decide) (by decide) sl1_p3 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem sl1_p1 : ∀ ws ∈ sl1_L1, ¬ NormPossibleD sl1_d (target &&& sl1_d) 7 ws :=
  binLayerOK_sound (hss := [0x980130026004c00980130026004c00980130026004c0118023093004c021819804606600980d81987180980d81982d8118198026004c009801300260660098013093004c0218198026033011829819804c06c0cc026004c00980130046008c0098043004606600980d81982d80980d81982d8118198106010c0118083004606600982581982d80982581984d8118198086246066,0x4c06c14c16c04c44c01301b004c048298050130026004c00980130026004c00980230046004c021802300262160098023002011891891804c11601300d804c036013045808c116023051804c0a6043045804c22c06c026004c009801300862260098023113008c011848c026116011829819808c02180130406008c24c013002611601180430046004c0218,0x5800b0016002c00580d801603600580d8016036005800b0016002c005800b0016002c009801308b002c01180d802606606600b0016002c005800b01b002c0058458016008c06c48c02611600980cc01601b005806c01601b005806c0160360960b601601b00584581581d80580ac02611622600b0016002c00580130026002c01180430046004c0218,0x46008c01180230046008c01180230086010c01180830086008c44c0230086186021819804622601180d808618601180230046008c0418918046010c18c0430046036246023091810c0cc02311312302180830046040c0218158046008c06c043008606601184580460360218498106010c0118083010618602184580462260418498086066066,0x1b003607401b003606401b0036006c00d802b0056006c0258033022605401b0044068036006c00d801b00560760761230036044c019802b0116006c04580330116006c04981430116044c0498,0x3609b00d801b003605201b003605b00d816c03600ac015801b0096014c1ac16c036006c00d801b009603401b005607601580c3003601280330056012c00d808b0066022c08403605b04980c30116030c0498,0x1180ac046008c01180ac046008c056023015808c02180430046020c02181580460a60560b604603605602305302b01180230046008c041811008c0218318086010c30c02301b008c0080860660218618046036011831010c0cc0430106008c081804302b008c22c02301b010c24c043033008c22c28c1681180d85182d82184981061860218458046126041849810618604184581061860418498086066056,0x2982d82d812c04581a80ac0d608b009600ac015804b00a600cc01580630116042c045808b009600ac015804b00c600ac01980530116022c045808b014605408b00660b6049805300c6012c0618,0x16036005806c01603603600b01b01b005800b0016002c005800b0016002c00980ac026116005802301b02b05201603603600b00d802c005800b00d802c06c12c0c805800b01b002c0560230016004c009800b00d802c03600b00d802c03600b01b04b05b00b00d802c06c0ac16c02c056023091802c036013089804c06600b0016002c00580130016002c00980430016004c0098,0x580d80d802c06c06c016036005806c016002c03600b00d802c005800b0016002c009801308b09306a01601b01180d801603603600b00d802c03600b00d802c03600b015802c05600b00d802c096013019804c22600b00d808c18600b00d802c005800b00d802c06c12c0e805800b01b002c0560230016004c009800b0016002c00580130016002c00980430016004c0098]) (by decide) (by decide) sl1_p2 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem sl1_p0 : ∀ ws ∈ sl1_L0, ¬ NormPossibleD sl1_d (target &&& sl1_d) 8 ws :=
  binLayerOK_sound (hss := [0x26c02500b6010809b00b6016c04d80ab00d6016c06580b302a607405b00640a8236046c08d811b029604411b00d6176095801a004800a00080ab0196026c0c580b30316026c0c981c30316064c0c98]) (by decide) (by decide) sl1_p1 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sl1_lb : SliceLB sl1_d sl1_raw 9 :=
  SliceLB_of_notNormPossible (by decide) (by decide) (by decide) (by decide +kernel) (sl1_p0 _ (by decide))
def sl2_d : Nat := 0x5555555555555555
def sl2_raw : List Nat := [0x5555555500000000,0x5555000055550000,0x5500550055005500,0x5050505050505050,0x4444444444444444]
def sl2_L0 : List (List Nat) := [[0x55555555,0x555500005555,0x55005500550055,0x505050505050505,0x1111111111111111]]
def sl2_L1 : List (List Nat) := [[0x5555,0x55555555,0x555500005555,0x55005500550055,0x505050505050505,0x1111111111111111],[0x55555555,0x555500005555,0x555555555555,0x55005500550055,0x505050505050505,0x1111111111111111],[0x55555555,0x555500000000,0x555500005555,0x55005500550055,0x505050505050505,0x1111111111111111],[0x55550000,0x55555555,0x555500005555,0x55005500550055,0x505050505050505,0x1111111111111111],[0x550055,0x55555555,0x555500005555,0x55005500550055,0x505050505050505,0x1111111111111111],[0x55555555,0x555500005555,0x55005555555555,0x505050505050505,0x1111111111111111],[0x55555555,0x555500005555,0x55005500000000,0x505050505050505,0x1111111111111111],[0x55555555,0x555500005555,0x55005500000000,0x55005500550055,0x505050505050505,0x1111111111111111],[0x55555555,0x5500000055,0x555500005555,0x55005500550055,0x505050505050505,0x1111111111111111],[0x55555555,0x555500005555,0x55005500550055,0x505050555555555,0x1111111111111111],[0x55555555,0x555500005555,0x55005500550055,0x505050500000000,0x1111111111111111],[0x55555555,0x555500005555,0x5000500050005,0x55005500550055,0x1111111111111111],[0x55555555,0x555500005555,0x50005000500050,0x55005500550055,0x1111111111111111],[0x11111111,0x55555555,0x555500005555,0x55005500550055,0x505050505050505,0x1111111111111111],[0x55555555,0x555500005555,0x55005500550055,0x505050505050505,0x1111111111111111,0x1111111155555555],[0x55555555,0x555500005555,0x55005500550055,0x505050505050505,0x1111111100000000,0x1111111111111111],[0x44444444,0x55555555,0x555500005555,0x55005500550055,0x505050505050505,0x1111111111111111],[0x55555555,0x111100001111,0x555500005555,0x55005500550055,0x505050505050505,0x1111111111111111],[0x55555555,0x55005500550055,0x505050505050505,0x1111111111111111,0x1111555511115555],[0x55555555,0x444400004444,0x55005500550055,0x505050505050505,0x1111111111111111],[0x55555555,0x444400004444,0x555500005555,0x55005500550055,0x505050505050505,0x1111111111111111],[0x55555555,0x555500005555,0x11001100110011,0x55005500550055,0x505050505050505,0x1111111111111111],[0x55555555,0x555500005555,0x44004400440044,0x55005500550055,0x505050505050505,0x1111111111111111],[0x55555555,0x555500005555,0x55005500550055,0x101010101010101,0x1111111111111111],[0x55555555,0x555500005555,0x55005500550055,0x101010101010101,0x505050505050505,0x1111111111111111],[0x55555555,0x555500005555,0x55005500550055,0x1010101010101010,0x1111111111111111],[0x55555555,0x555500005555,0x55005500550055,0x404040404040404,0x505050505050505,0x1111111111111111]]
def sl2_L2 : List (List Nat) := [[0x55555555,0x555500005555,0x55005500550055,0x505050505050505,0x1111111111115555],[0x55555555,0x555500005555,0x55005500550055,0x505050505050505,0x1111111111111111,0x1111111111115555],[0x55555555,0x555500005555,0x555555555555,0x5000500050005,0x55005500550055,0x1111111111111111],[0x55555555,0x444400004444,0x555555555555,0x55005500550055,0x505050505050505,0x1111111111111111],[0x55555555,0x444444444444,0x555500005555,0x55005500550055,0x505050505050505,0x1111111111111111],[0x55555555,0x555500005555,0x555555555555,0x55005500550055,0x101010101010101,0x1111111111111111],[0x55550000,0x55555555,0x5500000055,0x55005500550055,0x505050505050505,0x1111111111111111],[0x55550000,0x55555555,0x555500005555,0x5000500050005,0x55005500550055,0x1111111111111111],[0x55555555,0x555500005555,0x55005500550055,0x505050505050505,0x1111111111111111,0x1111111155551111],[0x55550000,0x55555555,0x444400004444,0x55005500550055,0x505050505050505,0x1111111111111111],[0x55550000,0x55555555,0x555500005555,0x55005500550055,0x101010101010101,0x1111111111111111],[0x55555555,0x555500005555,0x55005500000000,0x505050505050505,0x1111111111111111],[0x55555555,0x555500005555,0x55005500550055,0x505050505050505,0x1111111111111111,0x1111111111551155],[0x55555555,0x555500005555,0x55005555555555,0x505050505050505,0x1111111111111111,0x1111111155555555],[0x55555555,0x55005555555555,0x505050505050505,0x1111111111111111,0x1111555511115555],[0x55555555,0x444400004444,0x55005555555555,0x505050505050505,0x1111111111111111],[0x55555555,0x555500005555,0x55005555555555,0x101010101010101,0x1111111111111111],[0x55555555,0x555500005555,0x55005500000000,0x505050555555555,0x1111111111111111],[0x55555555,0x555500005555,0x55005500000000,0x505050500000000,0x1111111111111111],[0x55555555,0x555500005555,0x5000500000000,0x55005500000000,0x1111111111111111],[0x55555555,0x555500005555,0x50005000000000,0x55005500000000,0x1111111111111111],[0x55555555,0x555500005555,0x55005500000000,0x505050505050505,0x1111111111111111,0x1111111155555555],[0x55555555,0x555500005555,0x55005500000000,0x505050505050505,0x1111111100000000,0x1111111111111111],[0x55555555,0x55005500000000,0x505050505050505,0x1111111111111111,0x1111555511115555],[0x55555555,0x444400004444,0x55005500000000,0x505050505050505,0x1111111111111111],[0x55555555,0x555500005555,0x55005500000000,0x101010101010101,0x1111111111111111],[0x55555555,0x555500005555,0x55005500000000,0x1010101010101010,0x1111111111111111],[0x55555555,0x555500005555,0x5000500050005,0x55005500000000,0x1111111111111111],[0x55555555,0x555500005555,0x50005000500050,0x55005500000000,0x1111111111111111],[0x55555555,0x55005500000000,0x55005500550055,0x505050505050505,0x1111111111111111,0x1111555511115555],[0x55555555,0x5555555555,0x555500005555,0x55005500550055,0x505050505050505,0x1111111111111111],[0x55555555,0x5500000055,0x555500005555,0x5000500050005,0x1111111111111111],[0x55555555,0x5500000055,0x555500005555,0x55005500550055,0x505050505050505,0x1111111111111111,0x1111111155555555],[0x55555555,0x555500005555,0x55005500550055,0x505050505050505,0x1111111111111111,0x1111115511111155],[0x55555555,0x555500005555,0x55005500550055,0x505050555555555,0x1111111111111111,0x1111111155555555],[0x55555555,0x444400004444,0x55005500550055,0x505050555555555,0x1111111111111111],[0x55555555,0x555500005555,0x55005500550055,0x101010111111111,0x1111111111111111],[0x55555555,0x555500005555,0x55005500550055,0x505050500000000,0x1111111111111111,0x1111111155555555],[0x55555555,0x55005500550055,0x505050500000000,0x1111111111111111,0x1111555511115555],[0x55555555,0x444400004444,0x55005500550055,0x505050500000000,0x1111111111111111],[0x55555555,0x555500005555,0x55005500550055,0x101010100000000,0x1111111111111111],[0x55555555,0x555500005555,0x55005500550055,0x1010101011111111,0x1111111111111111],[0x55555555,0x555500005555,0x5000500050005,0x55005500550055,0x1111111111111111,0x1111111155555555],[0x55555555,0x5000500050005,0x55005500550055,0x1111111111111111,0x1111555511115555],[0x55555555,0x444400004444,0x5000500050005,0x55005500550055,0x1111111111111111],[0x55555555,0x555500005555,0x1000100010001,0x55005500550055,0x1111111111111111],[0x55555555,0x555500005555,0x55005500550055,0x1110111011101110,0x1111111111111111],[0x55555555,0x555500005555,0x5000500050005,0x44004400440044,0x1111111111111111],[0x55555555,0x555500005555,0x50005000500050,0x55005500550055,0x1111111111111111,0x1111111155555555],[0x55555555,0x444400004444,0x50005000500050,0x55005500550055,0x1111111111111111],[0x55555555,0x555500005555,0x55005500550055,0x1101110111011101,0x1111111111111111],[0x55555555,0x55005500550055,0x505050505050505,0x1111111155555555,0x1111555511115555],[0x55555555,0x55005500550055,0x505050505050505,0x1111111111111111,0x1111111155555555,0x1111555511115555],[0x55555555,0x444400004444,0x55005500550055,0x505050505050505,0x1111111111111111,0x1111111155555555],[0x55555555,0x555500005555,0x55005500550055,0x101010101010101,0x1111111111111111,0x1111111155555555],[0x55555555,0x555500005555,0x55005500550055,0x1010101010101010,0x1111111111111111,0x1111111155555555],[0x55555555,0x555500005555,0x55005500550055,0x101010105050505,0x1111111111111111],[0x55555555,0x555500005555,0x55005500550055,0x101010105050505,0x1111111111111111,0x1111111155555555],[0x55555555,0x555500005555,0x55005500550055,0x1010101050505050,0x1111111111111111,0x1111111155555555],[0x55555555,0x555500005555,0x55005500550055,0x505050505050505,0x1111111111111111,0x1111111155555555],[0x55555555,0x444400005555,0x55005500550055,0x505050505050505,0x1111111111111111],[0x55555555,0x55005500550055,0x505050505050505,0x1111111100000000,0x1111555511115555],[0x55555555,0x555500005555,0x55005500110011,0x505050505050505,0x1111111111111111],[0x44444444,0x55555555,0x444400004444,0x55005500550055,0x505050505050505,0x1111111111111111],[0x44444444,0x55555555,0x555500005555,0x55005500550055,0x101010101010101,0x1111111111111111],[0x55555555,0x111155555555,0x555500005555,0x55005500550055,0x505050505050505,0x1111111111111111],[0x55555555,0x444400004444,0x55005500550055,0x505050505050505,0x1111111111111111],[0x55555555,0x55005500550055,0x101010101010101,0x1111111111111111,0x1111555511115555],[0x55555555,0x444400004444,0x444455555555,0x55005500550055,0x505050505050505,0x1111111111111111],[0x55551111,0x55555555,0x444400004444,0x55005500550055,0x505050505050505,0x1111111111111111],[0x55555555,0x444400004444,0x55005500550055,0x505454505054545,0x1111111111111111],[0x55555555,0x444400004444,0x55005500550055,0x505010105050101,0x1111111111111111],[0x55555555,0x444400004444,0x55005500550055,0x101010101010101,0x1111111111111111],[0x55555555,0x444400004444,0x55005500550055,0x1010101010101010,0x1111111111111111],[0x55555555,0x444455555555,0x555500005555,0x55005500550055,0x505050505050505,0x1111111111111111],[0x55555555,0x555500005555,0x11001155555555,0x55005500550055,0x505050505050505,0x1111111111111111],[0x55555555,0x555500005555,0x55005500550055,0x101010155555555,0x1111111111111111],[0x55555555,0x555500005555,0x55005500550055,0x101010101010101,0x101010155555555,0x1111111111111111],[0x54545454,0x55555555,0x555500005555,0x55005500550055,0x101010101010101,0x1111111111111111],[0x55555555,0x55005500550055,0x101010101010101,0x101555501015555,0x1111111111111111],[0x55555555,0x545400005454,0x55005500550055,0x101010101010101,0x1111111111111111],[0x55555555,0x555500005555,0x54005400540054,0x55005500550055,0x1111111111111111],[0x55555555,0x555500005555,0x55005500550055,0x101010155555555,0x505050505050505,0x1111111111111111],[0x55555555,0x555500005555,0x55005500550055,0x1010101055555555,0x1111111111111111],[0x55555555,0x555500005555,0x45004500450045,0x1111111111111111],[0x55555555,0x555500005555,0x55005500550055,0x101010101010101,0x1111111111111111]]
def sl2_L3 : List (List Nat) := [[0x55555555,0x444444444444,0x555500005555,0x5000500050005,0x55005500550055,0x1111111111111111],[0x55555555,0x555500005555,0x555555555555,0x55005500550055,0x1110111011101110,0x1111111111111111],[0x55550000,0x55555555,0x5500000055,0x5000500050005,0x1111111111111111],[0x55555555,0x5500000055,0x55005500550055,0x505050505050505,0x1111111111111111,0x1111111155551111],[0x55550000,0x55555555,0x55005500550055,0x505050505050505,0x1111111111111111,0x1111115511111155],[0x55555555,0x555500005555,0x5000500050005,0x55005500550055,0x1111111111111111,0x1111111155551111],[0x55550000,0x55555555,0x555500005555,0x55005500550055,0x1110111011101110,0x1111111111111111],[0x55555555,0x555500005555,0x55005500550055,0x101010155550101,0x1111111111111111],[0x55555555,0x11005511115555,0x505050505050505,0x1111111111111111],[0x55555555,0x555500005555,0x55005555555555,0x101010155555555,0x1111111111111111],[0x55555555,0x555500005555,0x55005500000000,0x101010111111111,0x1111111111111111],[0x55555555,0x5000500000000,0x55005500000000,0x1111111111111111,0x1111555511115555],[0x55555555,0x555500005555,0x55005500000000,0x1110111011111111,0x1111111111111111],[0x55555555,0x555500005555,0x55005500000000,0x1101110111111111,0x1111111111111111],[0x55555555,0x55005500000000,0x101010101010101,0x1111111111111111,0x1111555511115555],[0x55555555,0x555500005555,0x55005500000000,0x101010155555555,0x1111111111111111],[0x55555555,0x555500005555,0x45004500000000,0x1111111111111111],[0x55555555,0x5000500050005,0x55005500000000,0x1111111111111111,0x1111555511115555],[0x55555555,0x555500005555,0x55005500000000,0x1110111011101110,0x1111111111111111],[0x55555555,0x555500005555,0x55005500000000,0x1101110111011101,0x1111111111111111],[0x55555555,0x5555555555,0x555500005555,0x5000500050005,0x1111111111111111],[0x55555555,0x4444444444,0x555500005555,0x55005500550055,0x505050505050505,0x1111111111111111],[0x55555555,0x5500000055,0x555500005555,0x5000500050005,0x1111111111111111,0x1111111155555555],[0x55555555,0x555500005555,0x5000500050005,0x1111111111111111,0x1111115511111155],[0x55555555,0x5500000055,0x555500005555,0x1110111011101110,0x1111111111111111],[0x55555555,0x555500005555,0x55005500550055,0x505050505050505,0x1111111155555555,0x1111115511111155],[0x55555555,0x555500005555,0x55005500550055,0x505050505050505,0x1111111111111111,0x1111115500000000],[0x55555555,0x555500005555,0x55005500550055,0x101010111111111,0x1111111155555555],[0x55555555,0x555500005555,0x55005500550055,0x101010155555555,0x1111111111111111],[0x55555555,0x5000500050005,0x55005500550055,0x1111111155555555,0x1111555511115555],[0x555500005555,0x1000155555555,0x55005500550055,0x1111111111111111],[0x55555555,0x555500005555,0x1000155555555,0x55005500550055,0x1111111111111111],[0x55555555,0x555500005555,0x55005500550055,0x1110111055555555,0x1111111111111111],[0x55555555,0x555500005555,0x55005500550055,0x1101110155555555,0x1111111111111111],[0x55555555,0x55005500550055,0x101010105050505,0x1111111155555555,0x1111555511115555],[0x55555555,0x55005500550055,0x101010101010101,0x1111111155555555,0x1111555511115555],[0x55555555,0x555500005555,0x45004500450045,0x1111111111111111,0x1111111155555555],[0x55555555,0x555500005555,0x55005500550055,0x101010145454545,0x1111111111111111],[0x55555555,0x555500005555,0x45004500050005,0x1111111111111111,0x1111111155555555],[0x55555555,0x55005500550055,0x101010155555555,0x1111111111111111,0x1111555511115555],[0x55555555,0x444400004444,0x5004500050045,0x1111111111111111],[0x55555555,0x444400004444,0x55005500550055,0x101010155555555,0x1111111111111111],[0x55555555,0x444400004444,0x55005500550055,0x1010101055555555,0x1111111111111111],[0x55555555,0x444400004444,0x45004500450045,0x1111111111111111],[0x55555555,0x55005500550055,0x101010155555555,0x101555501015555,0x1111111111111111],[0x55555555,0x545400005454,0x55005500550055,0x101010155555555,0x1111111111111111]]
def sl2_L4 : List (List Nat) := [[0x55555555,0x444444444444,0x555500005555,0x55005500550055,0x1110111011101110],[0x55555555,0x5500000055,0x5000500050005,0x1111111111111111,0x1111111155551111],[0x55550000,0x55555555,0x5000500050005,0x1111111111111111,0x1111115511111155],[0x55550000,0x55555555,0x5500000055,0x1110111011101110,0x1111111111111111],[0x55550000,0x55005500550055,0x505050505050505,0x1111111111111111,0x1111115500000000],[0x55555555,0x4444444444,0x555500005555,0x5000500050005,0x1111111111111111],[0x55555555,0x5555555555,0x555500005555,0x1110111011101110,0x1111111111111111],[0x55555555,0x555500005555,0x5000500050005,0x1111111111111111,0x1111115500000000],[0x55555555,0x5500000055,0x555500005555,0x1110111055555555,0x1111111111111111]]
def sl2_L5 : List (List Nat) := [[0x55550000,0x5000500050005,0x1111111111111111,0x1111115500000000],[0x55555555,0x4444444444,0x555500005555,0x1110111011101110]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem sl2_p5 : ∀ ws ∈ sl2_L5, ¬ NormPossibleD sl2_d (target &&& sl2_d) 3 ws :=
  binLayerOK_sound (hss := [0x0,0x0]) (by decide) (by decide) (next := []) (fun _ h => by cases h) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem sl2_p4 : ∀ ws ∈ sl2_L4, ¬ NormPossibleD sl2_d (target &&& sl2_d) 4 ws :=
  binLayerOK_sound (hss := [0x0,0x460000,0x100021800460002c,0x2780,0x100,0xa000000b0000b00,0x28000000160,0x8,0x0]) (by decide) (by decide) sl2_p5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem sl2_p3 : ∀ ws ∈ sl2_L3, ¬ NormPossibleD sl2_d (target &&& sl2_d) 5 ws :=
  binLayerOK_sound (hss := [0x4004c0000580160000b00b0000b00,0x1002c0010c0000058016000,0x34010604180048000020c0014000001060418009808300584180d80083020c020c20c026026,0x430000a0000,0x4602200083010600218009000002c,0x1600b002c0160160000043000050000,0x10c00002c23c0068002c02c0,0x16000b000008c0026000000580005808c00260000b004c00118010c0023008c0008c0230,0xb0016036005800b01b002c005800b0016008c005806c026053009800b015802c005800b015804c005806c01601b00980230106020c0118,0x58002c00001300098004c00b002c01300260002600000b00b001300098016026023008c023008c,0xb00b0000058002c000260098002c0002c016000b0000580260000016016000,0x160160016000b00058002c00000b0005800058002c0043010c002c02c02601601304302b,0x5805802c02c12c005800b005805825800b00160013004c002c02c12c005800b0058002c000260098002c0002c016016000,0x580580160001600b001600b00b033000260098002c0002c016000b0000980260000016016000,0x1601600b00b04b0016000b000002c02c0016005800098026000b0000b000580260016016,0x2c00160000098004c0002c0026002c0002c00001601600000b01302b000,0x5800b0016002c0058258016002c0cc00b0046004c00980230016002c005800b00260360360430016010c0098,0x580580058002c0016000b000002c001600016000b0010c04300016016005802c01300b005800b0098218158,0x5805802c0016000b00058000002c02c12c005800b0058002c000260098002c0002c016016000,0x5805800002c005802c02c0cc000002c0002c016000b0000980260000016016000,0x6401060418010c0054009e000000000b000580020c0830041802c00161060360830058004c20c026016,0x15000580580000b0000b00,0x5802c10600b00b027800218083000020c00,0x58058005805801600b002c02c002c005800e809e000b0058002c02c12c02c02c06c005800b000581060016000b000058016001200026,0x1601600b00058002c0016000000b00058002c00160000b010800580580340004c00160190,0x160000980005800b0008300000,0xb005800b002c000000740000088,0x4c04c000000016016000013000980000000004c0130000,0x16000b000004c002600016001300160001600000b00b00000980130058098158000,0xb00058010c0086004300218008c00860418010c0020c0106021805808c04c0086021802180430218218318,0xb01b002c00580d8016004c005800b0016008c06c00b002609600980130016053005806c016004c0660130016008c0c60230106020c0118,0x2600130000b000580260083000980160058026000b013004c016008c0020c02600580982980580980d8098000016016083008c083008c,0xb00058026001300098020c0002c00260098058258013001600000b00b008c00108004c0130000,0x2c0016000009801300981181980016001300160001600000b00b00000980130058098158000,0x58002c0026001300118004c00160013004c04c001600580058058106001060013004c0004c0130,0x2c001600980980118004c00160013004c04c001600580058058106001060013004c0004c0130,0x46046005801600580160058046011801600b00b00000980130098118198011802c01301300000980130058098258000,0x16000b000004c0026000160013001600016000000b004c0000004c0130000,0x46046005801600580160058046011801600b00b00000980130098118198011802c01301300000980130058098258000,0x8c04c002c0016002300098002c0026000b013004c016004180860002c04c06c02601300160001600b00b009801301180980d8,0x5800b0016002c00580d80d808c00580130026002c005800b0016004c005812c01601b00980430016010c0098,0xb00058000026046001600130016000160023008c002c02c000026004c016026056008c00460,0xb0005800002602600160013004c02c12c009800b0011804600160160000013004c008c00460,0x5800b0016002c00580d80d808c00580130026002c005800b0016004c005812c01601b00980430016010c0098,0x4c002600016000b00000058004c0016000b00098004c0016001300160001600b00b009801301180980d8,0x16000b000004c00260001600130016000160023004c002c02c000026004c016026056004c00460]) (by decide) (by decide) sl2_p4 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem sl2_p2 : ∀ ws ∈ sl2_L2, ¬ NormPossibleD sl2_d (target &&& sl2_d) 6 ws :=
  binLayerOK_sound (hss := [0x2c0058458016002c22c00b0016002c005800b08b002c0058298016010c01180230086002c11600b0016002c11600b0016002c0058013001608b005822c026002c0058458016002c22c013001608b005822c026010c005822c08608b0098,0x13013002c01601603600b00580580d802c00b002c00b005805801600b00b01b00580860058026021801600b00b08b005802c02c22c0160058016005802c02c22c01600b00b05300580860118046009801600016000000b002c00058002c000b002c0002c00b0,0x40c0106000140206001002c083002c10300418000020c10c0162060560160058016206116103001030081820600160058016005800002060818081881808c02c1030118026026,0x43002180000860058046005804602600004180081802c00b002c00b0010c04300043010c002c00b002c00b0000010c0430043043011805808600026,0x860043000010c009808c04c0cc0118098010c04300418000100000580160860360160860360160021808600000160058016005800860218021821802c043002c10c06c0860002600980160218046,0x10c10c0000860058046005808600230000040c0040c08600580460058086002300021808600160058016005800000860218021821808c02c0430118026026,0x818040c02060103040c00440000206001a0081840c0206206024000040c10300103040c010c08c02060818009810300588180d80103040c040c40c026026,0x40c01060006402060818020c00002060058054013020c10c1030818040c40c0480818206002600588180d80588180d80980000206081800980162060360162060360260058818206013040c40c026026,0x86086005808c02c06c01602300b01b0058016005801602300b01b011804c08c00b004c00b004c043002300118000046004c0260460a600860002602180015000001180460008c00340023008c0008c0230,0x10c0086000011811800010c00b008c0130106002060043010c0010c0430013002c10c06c02c10c06c04c020601030010c0430013002c10c06c02c10c06c04c0043010c010c10c026026,0x21821800010c00460000043002c023004c08180081810c004600043010c010c00b04301b02304303a0260043008180086021800980160860360160860360260058218086013010c10c026026,0x16002c22c00b0016116005800b0016002c0058458016002c14c00b0046004c0098023001608b005800b001608b005800b0016002c009800b045802c1160130016002c005800b00260360360430016010c0098,0x13013002c01601603600b00580580d802c00b002c00b002c00b002c00b004c00b004c023000b0005800b0000b005800b005805845801180009801600016000000b002c0000002c00b0000,0x8c08c00b00980580d802c026016036013002c00b004c00b008c023002c0160160026001300260002601300260130230530023005802602600980009800004c009802c04c22c001300098016026000,0x2c22c06c016002c22c00b0016116005806c016116005800b05301b042046004c00980230016002c22c00b0016116005800b0016002c011800b045804c0a6013001608b005800b001608b009800b045802c11601301061160a6,0xb0016036005800b01b002c005800b0016002c22c22c046002c0098013001601b005800b001601b005800b00d802c03600b0026002c03600b00d804c005800b01b002c00580d80260361160430016010c0098,0xb01b01b005800b0016002c00580d8016002c22c00b0046002c0098013001601b005800b001601b00580d8016002c12c00b0046036005806c0260960941cc04c005800b01b002c00580d80260361160430016010c0098,0x5800b08b002c005829002c005800b0016002c22c00b00160a600580230026004c011800b045802c005800b045802c005800b0016004c22c22c016002c005800b00260360360430016010c0098,0xb0016146005800b08b002c005800b0016002c22c00b00160a600580230026004c011800b045802c005800b045802c005800b0016004c22c22c016002c005800b00260360360430016010c0098,0xb08b002c0058298016002c005831002c0058458016116005800b05a00580230026004c011800b08b08b005822c016002c005822c02605603600b0016002c005801308b09306b1030016040c0098,0x16002c005800b0016002c1a8016002c22c00b08b002c0058318016008c00980130046002c22c22c016002c005800b002605603600b0016002c005801308b09306b0830016020c0098,0x11811801601300b08b005804c02c22c016009802600580160118046005802c04c004c0026000980260026004c0260460a6004600b004c08c01300013000000980260000016026000,0x23023001300098002600980098013009811829801302309300b0046005804c02c22c01601300b08b0058026009801601300b08b005804c02c12c01600b013004c0004c00000260098000005805808c00460,0xb08b08b005800b053002c0058298016002c18c00b00160a601180130026008c005800b053002c005839002c005800b0016008c009814c026053011800b031802c005800b02d009800b029802c0a60130106116116,0xb0016116005800b08b002c005800b0016002c14c22c046004c0098023001608b005800b001608b005800b045802c11600b0026002c11600b045804c005800b0016002c00980d80d810c22c00b00861260098,0xb08b04b005800b0016002c0058458016002c1c8016008c00980130046002c11600b0016002c11600b08b002c0058458016008c005822c02607a0130016002c005800b00260360360430016010c0098,0x2c22c12c016002c005800b0016116005800b053002c01180130026008c00584584584100b0016116005822c016116005800b08b002c011800b045804c1260130016002c005800b00260360360430016010c0098,0x2c22c00b00160a6005800b001612400b00161160058458016002c228016008c00980130046004c00584580d802c03600b08b002c11600b0016002c11601302b01b005800b0016002c011845801608b00982584983580981030016040c0098,0x5800b0016002c005800b09a005800b08b002c22c00b00160c600580230026004c0118013001611603600b00d802c22c00b0016002c005801302b01b005800b0016002c011845801608b00982584983580980830016020c0098,0x160160016000b002c00b002c00b002c00b002c00b00000058002c00b002c00b002c00b002c00b002c0083020c002c02c18c02c00b002c02c22805805815805801600580584580058016002602600b013005841845804c016016,0x40c020601030081820600830055002c08f002c000081840c020620614400002c00b002c00b0040c10300013004c004c00b01300588180d8058002c40c0ac206013010c40c01602180162060361030058004c40c026016,0xb001618400b00161160058458016002c12c00b0016116005800b0ba0058103001602c80130016036005800b01b002c0058158016002c06c00b0026002c11600b045804c00581580d840c024016040c009824c206002c1161030510098,0xb005802c016103005805809847805800083004c32800b20000000,0x16016005802c02c06c01600b00b01b005802c02c00b005805815805805801600b00b01b0058046069023c023002c016000b00b08b005802c0016016116016016036002c0058002c0ca000b0058002c02c2e800000580160016000b000058016002200026,0x46046009804c02c06c0160130130e200b002c00b002c00b008c023002c016016009804c00260261b400004c009804c08c14c008c01600980980260002600000b01300000980130058098458000,0x2c00580d8016002c06c00b0016002c005800b01b01b011800b0026004c005806c016002c005806c016002c05600b00d802c00981580d802c005800b0016004c005822c01601b00980430016010c0098,0x2c06c06c016002c005800b0016036005800b01b002c011800b00d804c1b4026002c03600b0016002c03600b01b002c00580d8016008c005806c0260e20130016002c005800b0026002c0a401601b00980430016010c0098,0x8c08c00b009809849804c02601603600b002c00b002c00b008c023002c01601600260260360130098000026004c0260460a6004600b004c08c013000130000058098000004c0130000,0x2c22c06c016002c14c00b0016116005800b08b002c0058298046004c00980230016002c22c00b0016116005800b0016002c011800b045804c0a6013001608b005800b001608b00980d80d804c005814c01608b0098,0x2c00580d8016002c06c00b0016002c005800b08b08b011800b0026004c005806c016002c005806c016002c03600b045802c00981580d802c005800b0016004c005822c01601b00980430016010c0098,0x1603603600b0016002c005800b01b002c0058458016008c00580130026002c03600b0016002c03600b01b002c0058258016004c12c38802c005800b0016004c005822c01601b00980430016010c0098,0x2c06c06c016002c005800b0016036005800b08b002c011800b00d804c03601300160360360b6016002c06c00b00d802c06c00b00160960058023001601b009824c026002c005800b0016004c005828c01601b00980430016010c0098,0x23023009805845802c02601603600b002c02601603600b00980580d802c103020c00b005805804c0026000260013004c009840c20c3a8011802c0130130098098046001640026009800000980130058098458000,0x2c06c06c016002c12c00b0016096005800b04b002c0058258106010c02180830016116005800b04b002c005800b08b002c0058458106002c116103075009800b02b01b009800b045005822c026004c005822c01608b0098,0x2c06c00b0016036005800b0016036005800b01b002c12c06c046002c0098013001603603600b015802c005800b045804c005822c01601b009800b001601b005806c016004c005806c01601b00981030016040c0098,0x16036005800b01b002c00580d80d802c06c00b001611600580230016004c009800b01b01b00580ac016002c005822c026002c11600b00d804c00580d8016002c0ac00b0046036005806c0260561f43c80981030016040c0098,0x1603603600b01b01b005800b01b002c03600b01b002c0058458016008c00580130026002c06c06c16c02c00580d801601b00580d8016002c12c00b0046002c036013081009800b015802c005800b061009800b049005806c02600c800b00140098,0xb01b01b005800b01b01b005806c01603600580d8016002c22c00b0046002c00980130016036005806c0160360360b6016002c05600b0016002c116013001608b005806c026002c005800b0016004c005806c01601b00981030016040c0098,0x4604600580160058016005804c02c06c01601300b01b0058086021801600b00b000001300098026004c0460860c6004600b004c04c0260260000013004c0000004c0130000,0x2c005800b0016002c00580d8016002c06c00b02b01b011800b0026004c00580d80d802c005800b0016004c005822c01601b009800b001601b005806c016004c005806c01601b00980830016020c0098,0xb01b01b005806c016002c005806c016036005806c016036056076016008c00580130026002c03600b0016002c03600b01b002c00580d8016008c005806c02610a0130016002c005800b0026002c13401601b00980430016010c0098,0x11802308b004c0098298026004c14c01300260a60118083063004c0418298046004c0ac01300460a60098013053004c009889040c08180830206004c30c22c046063041801301060ea0230026053009814c046008c041814c1060530118,0x46005802600580460260026001300118004c00160013008c08c00b00980580d802c02601603600b002c00b002c016016009804c04c14c02601301311a103040c083040c0230058098618098118046002060013004c0004c0130,0x11811801601300b01b005804c02c06c016005801600580160118046009802c02c004c0026000009811829808c0160098118026000260013004c0004c01300000013004c008c00460,0x8c08c02602612600b002c00b002c00b008c023002c016016013013000009801300981188d0023005802604600980009804c002600013004c0000004c0130000,0x8c08c026026254016005801600580160118046005802c02c026026000013002601302305300230058026026013013122004c009804c002600013004c0000004c0130000,0x26002c06c00b0016036005800b0016002c00580d8016002c06c00b0046002c0098013001601b005800b001601b005800b0016002c011800b00d804c1c4026002c005800b0016004c005822c01601b00980430016010c0098,0x4604601301301b005801600580160058046011801600b00b001300098000026004c026046224008c0160098098026000260000013004c0000004c0130000,0x8c08c02602603600b002c00b002c00b008c023002c01601600260013000004c009804c08c14c008c016009809804c04c4c801300260000013004c0000004c0130000,0x8c08c00b00980580d802c02601603600b002c00b002c00b008c023002c01601600260013000004c009804c08c14c008c0160098098026000260000013004c0000004c0130000,0x2c00580d8016002c06c00b0016002c005800b01b002c03600b01b01b00980230016004c009800b00d802c005800b00d802c005806c01601b0058013001601b005806c026002c005800b0016004c005822c01601b00980430016010c0098,0x2c0cc06c016002c22c00b0016116005800b08b002c0058298046004c00980230016002c22c00b0016116005800b0016002c009861829802c11600b0016002c116013001608b005822c026004c041814c01608b0118,0x2c0058458016002c22c00b0016002c005800b08b002c0058298016008c00980130046002c11600b0016002c11600b0016002c0058013001608b005822c026002c005800b0016008c005822c02601b00980430016010c0098,0x230011800004604600b02301b011804c013023008c0008c0046011800118046002600581180d80581180d80980000046011800980160461160160460360260218010c008600580860098026026,0x4604600002300118002c08c023009802604601180011808c004600023008c004c08c4a80000118046002600581184580581180d809800008600580860098026026,0x8c00460000118013011809801180160098016000b000980230002300000580160058016001180460000016005801600580046011802180160218016000b00098026016,0x5800b01b002c00580d8016002c005800b00160360360230016004c009800b00d802c005800b00d802c005806c01601b0058013001601b005806c026002c005800b0016004c005822c01601b00980430016010c0098,0x581580d802c06c06c0ec02c0058158016002c06c0230026004c011800b01b01b005800b045802c09600b0046002c11601308d009800b045802c005800b045808c005822c02613a0130026002c0e401608b0098,0x860043000010c00b008c013008c10c0cc10c0046004180081802c00b04301b00b04301b00b0010c04300043010c002c00b002c00b0000009821849810c046021821808c02c0430118046086,0x218010c0000230230218008c00860058046009808300103002180860008602180098016086036016086036026010300818002c10c22c086013004c00b04301b00b04301b013002c10c22c086013010c10c026026,0x2c00580d8016002c06c00b0016002c005800b01b01b011800b0026004c005806c016036005800b01b01b142016036036013001608b005806c026002c005800b0016004c005822c01601b00980430016010c0098,0x2c00580d8016002c06c00b0016002c005800b01b02b011800b0026004c005806c016002c005806c016036036013001601b005822c026002c005800b0016004c005822c01601b00980430016010c0098,0x580d80d802c005800b0016002c06c0ac046002c0098013001601b005800b001601b00580d81582d811800b00d804c294026002c005800b0016004c005822c01601b00980430016010c0098,0x580d80d802c005800b0016002c06c06c046002c009801300160360362b402c00580d801601b00580d81581d811800b00d804c2a4026002c005800b0016004c005822c01601b00980430016010c0098,0x860043000010c009808c04c0cc021801601180260218008c008300103000005801608603601608603601600218086000001600580160058002c10c22c086013010c10c01602180160860360430058004c10c026016,0x260013004c00260023002c013002c0130081800058004c00980009802c04c06c02c00b002c04c06c00004c009802c04c06c009801602600b01301b00b0046002060016026126013009800b010c043002c016016000,0x230026036009801301b004c00980130026010c528026008c4e8046008c0098158026008c14c013045804c0098013045810c01180230086004c12c06c046010c009810300460a600981e804c12c1283981180430086010c0218,0x1180160098016009809800004c0026000160013008c08c00b002c00b002c00b008c023002c0160160098026009802601304316a0130098118b1011804600b01304b01302300000980130058098258000,0x460460000230011800058004c023002c013004c01180011808c0046000b023008c02600981187100000b004600b02301b002600581184580581180d809800008600580860098026026,0x580d8016002c06c00b001603603600b0016002c00580230016004c009800b02b01b005800b01b002c00580d8046002c0098013001604b005800b001604b011800b025804c2c4026004c005822c01604b0098,0x1603603600b0016002c005800b01b002c00580d8016008c00580130026002c03600b0016002c03600b01b02b011800b00d804c2d4026002c005800b0016004c005822c01601b00980430016010c0098,0x5800b01b002c00580d8016002c06c00b001603600580d8016002c22c00b0046002c0098013001603603600b0016002c0058013001608b005806c026002c005800b0016004c005822c01601b00981030016040c0098,0x980260098026011801600980160000098004c0002c0026009811802c04c016026036016026036013004c013004c023004c013008c023005809815804c026046005801600580160058046011801600b00b00000980130058098158000,0x8c00980d8026004c06c0130026004c00980431520098023053008c011801302b004c011829802612611610404c009849802608b02180230046010c00982580d808c02180130206008c009824c02609301180430086010c0218,0x36006c00d801b00962b401b005607601580c3003604880330056012c00d808b0066022c10403605b04980c30116030c0498,0x2c06c06c016002c005800b0016036005800b01b002c011800b0026004c005806c016002c005806c016036005800b01b002c011800b00d804c1c4026002c005800b0016004c005822c01601b00980430016010c0098]) (by decide) (by decide) sl2_p3 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem sl2_p1 : ∀ ws ∈ sl2_L1, ¬ NormPossibleD sl2_d (target &&& sl2_d) 7 ws :=
  binLayerOK_sound (hss := [0x26004c44c013002622600980130026004c0098898026004c28c0130106010c0218083004622600980d88984d809805113002046066009844c026004c009844c026004c00980130046004c226013089808c01181980260362261360260362261360460660098013113004c0098898046004c226013089808c01181980260362261360260362261360460660418898026113041889889804c42c44c106286226,0x86010c50c04300860542030406040c101808302202180d80861460418158106034043008614604180830086010c04180830c1880c0218203009041815808603602180d810605604180430086020c04180430a1810c286083040605604182580860361018858406020c02182030106080c2862030a1820c0418a18a1820c48c42c1061430418918106226226,0x16002c42c00b0016216005800b0016002c0058858016002c28c00b001621600580d80161460058158106010c0218083001610b005800b001610b005800b0016002c005815801603600580d8016056009800b085802c2160130016002c005800b001605600588580160360058858026002c21600b085804c009889889820c42c50c106246009844c106246286,0x10c0218a18086010c148406080c08182030106094043008614604180830086010c0418083143010c06c04304204181981061831018043040603a0830086010c04180830086143021850c106020c0cc04301b14309b04301b14309b083033080c0418a18086080c0c8106080c2862030a1820c04181984060362861364060362861361060660418858a1820c286083113020c50c50c106226226,0x1300262260098013113004c00980130026004c44c013002614600980430046008c0218023113004c06c01306201181980261130098013002611300980130026004c0118013089804c226023004606600980d88984d80980d88984d8118198026004c00980130086056009844c04603606601310b11305a106004c0418023004606600988580260960118198086066056,0x6c00d84d8036006c208036006c00d801b02160f401b01460e402b0246006c0350066006c13601b0036006c13602b0036006c0158033003609b00d826c06600ac08584d8036042c26c11309b05a1430216050c0898,0x85810b0d2045810b0ca08581130126042c085861048c05185d042c09180b202a812302160a210b0216042c134216042c085810b0226042c12421608a1130216042c085810b02261361361430216050c0898,0xb0016216005800b10b002c42c00b113002c24c00b10b002c42c00b01b002c24c00b01b002c42c00b00161d400b0046004c009802300162162161c402c42c00b10b002c42c42c3680580d88584d80580d801603600580d88584d805800b0016002c009800b085802c216013002622622600b085802c21600b085802c21602310b11300980d88984d809844c01610b005812c01602b005842c0260360362030016080c0098,0x16002c42c00b0016216005800b10b002c0058858016216005800b08b002c0058858016036005885002c0ac20300160408013001610b0058858016002c42c42c3e805800b0016002c005815801603600580d8016056009800b085802c2160130016036005806c01603603600b04b01b009800b085802c216013001605603620301900582030026113101848c01610b10183c804c066,0x36006c26c01b003624401b0036006c00d804b11a00d802b05b00ac091801b0224019801b04d806c00d801b04d80ac015801b0096044c2ac26c056012c00d810b0066042c11403609b08981430216050c0898,0xd801b14a00d801b14200d801b0036006c08589d006c05189900ac091801b0254019801b04d806c00d801b04d842c00d810b0056044c2ac26c056042c00d810b0066042c12403609b08981430216050c0898,0xd8bd006c00d82d8036006c00d8b9006c00d8b5042c588036022c568056048c00d815200cc00d84d84d80ac15610b0036042c1f4066042c1b403609b089802b0036006c0158033003609b00d826c06600e810b00240898,0x36006c00d801b0036006c648036006c26c08b18a00d804b06b00ac091801b0304019801b09b09b015808b0036042c019810b07100d826c22600ac00d801b005600cc00d826c03609b01981830216060c0898,0x26004c0cc013002606600980130026004c0098198026004c44c013008606600980cc04612606601301b03300980cc026004c00980cc026004c00980130046004c066013019808c011819802603606613602603606613604606600980130026004c0118023091804c066043004606600980d81984d80980d81984d8118198106020c0418083004606600982581984d80982581984d8118198086246066,0x11891891804c0360131d203613602601b0098e501b1c202610b009806c02601b009842c08610b011848c0460a3021842c026216036013002637401300263640130026004c00980431aa009848c04634428c668118023091804c42c023093033009860804c00980130a901180130026008c0118013095009844808c01180430026040802300260aa01303501180430086010c0218,0x2606606600b0016036005800b01b002c005800b0016002c06c00b00d802c42c28c7a805802301b1230098858026033005806c01603603613601601b00580d80d8a100b00d802c03600b00d802c03600b01b04b1e201601b00588581582d80580ac0262163b401601b005800b001601b005800b0016002c009800b00d802c0360130016002c005800b0026004c16401601b01180430086010c0218,0x46008c50c02300464040230046008c01180831fa01180430a3010c01180d891808c246043033008c76891808c2460230046008c2460430046008c02180430046123011848c086010c0cc02301b12309b02301b12309b043033010c04180230406010c011848c0461230218043033008c42c48c7c81180d89184d8218898106020c0418083010628604188581062860418898086066066,0xb0016056005800b02b002c005800b0016002c0ac00b00d802c0ac06c0160360360430016008c009800b015802c005800b015802c005800b0016002c0ac00b01b002c06c00b02b004c00580ac01602b009800b0016002c005800b02b002c06c00b01b002c0ac013001610b00580ac026002c12c0ac84841800b0106004c021848c01602b021882804c066,0x56076424036006c16c01b00360b6015808b06b006c04582d8146014c02980a30036006c16c01b003643410b0216022c08580a302161ea1a219a113005606b045801b011615a033021613201b02d844c08980ea0ba10b0390518,0x36006c928036006c908036006c00d801b00560b60761fa006c0d50066006c314036006c00d85880ac00d88e806c46405600cc00d84e806c23406600ac085801b021600cc085830806c0f422608a810b04440898,0x2c0058258016002c12c00b0016002c005800b01b01b00581580d81d80581580160560360830016010c009800b045802c005800b085802c06c00b01b002c06c00b02b002c0ac00b01b04b0ab00b01b04b09b00b02b004c005842c01604b009800b01b002c12c00b01b002c42c00b02b002c42c00b01b002c42c013001610b005842c026002c0ac0ac10604a00b085820c034026113041850c01610b041894804c226,0x16002c06c00b001603600580d801601b00580d80d802c06c06c016036005800b10b002c011800b0026004c005806c016002c005806c01603603613601603600580d80160360362d402c005800b0016004c005806c01601b009800b01b01b00580ac016002c005842c026002c21600b00d804c00580d825855805806c01605609613601602b011848c01601b009896804c0662030016080c0098,0x16002c06c00b001603600580d80d802c03600b01b002c06c06c016036005800b10b002c011800b0026004c005806c016036005800b01b01b17a01603600580d80d85580580d80d84d80580d8016002c005800b0026002c03600b00d804c00580d80d802c005800b0016004c005842c01601b009800b015802c09600b00d802c216013019802c21600b00d804c2262030016080c0098,0xd84d82d806c00d801b0036012c90803600ac868056080801b0364019801b14500d801b003616a04b28200d802b27a0158272006c2844d44c406600ac025801b021600cc085832806c104226014810b00540898,0xb01b002c06c06c16c02c06c06c01603603600b0016002c005800b01b002c00580d8016008c00580130026002c06c06c01601b005806c01601b005806c01602b005806c01601b00580ac026033005806c01601b00980cc01601b005806c01601b005806c01603609615601601b00580d81584d80580ac046123005806c026292013019802c005800b0016004c005842c01601b00980430016010c0098,0x6caa82d806c00d801b0036012c92803600ac16c02b0286006c0dd0066006c26c26ca880d801b09b006c13604b09b006c01584d8056048c00d826c22629a0330056012c00d810b0066042c1a403609b08981430216050c0898,0x1603603600b00d802c06c00b01b01b005800b0016002c00580d8016002c06c00b0046002c0098013001603603655402c03600b0016002c03600b0016002c0058013001601b005806c026002c03600b00d802c03600b00d802c05600b00d802c03600b015804c06600b00d802c036013019802c005800b0016004c005842c01601b00980430016010c0098]) (by decide) (by decide) sl2_p2 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem sl2_p0 : ∀ ws ∈ sl2_L0, ¬ NormPossibleD sl2_d (target &&& sl2_d) 8 ws :=
  binLayerOK_sound (hss := [0x69023619409b01842e816408d809b015405109a09580ab092045010403d00e4035023606211b0236046c0b425604ac08d814b0266046c0a423604a1330256052c08d804204cc01d01908d80a808801a004800a0008]) (by decide) (by decide) sl2_p1 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sl2_lb : SliceLB sl2_d sl2_raw 9 :=
  SliceLB_of_notNormPossible (by decide) (by decide) (by decide) (by decide +kernel) (sl2_p0 _ (by decide))
def sl3_d : Nat := 0xffff0000ffff
def sl3_raw : List Nat := [0xffff00000000,0xff000000ff00,0xf0f00000f0f0,0xcccc0000cccc,0xaaaa0000aaaa]
set_option maxHeartbeats 0 in
theorem sl3_lb : SliceLB sl3_d sl3_raw 8 :=
  SliceLB_of_notNormPossible (by decide) (by decide) (by decide) (by decide +kernel)
    (cliqueD_sound (vs := [0xffff,0xff000000ff,0x333300003333,0x555500005555]) (binate := true) (by decide) (by decide) (by decide +kernel))
def sl4_d : Nat := 0xffff0000ffff0000
def sl4_raw : List Nat := [0xffff000000000000,0xff000000ff000000,0xf0f00000f0f00000,0xcccc0000cccc0000,0xaaaa0000aaaa0000]
def sl4_L0 : List (List Nat) := [[0xffff0000,0xff000000ff0000,0xf0f00000f0f0000,0x3333000033330000,0x5555000055550000]]
def sl4_L1 : List (List Nat) := [[0xffff0000,0xff0000ffff0000,0xf0f00000f0f0000,0x3333000033330000,0x5555000055550000],[0x33330000,0xffff0000,0xff000000ff0000,0xf0f00000f0f0000,0x3333000033330000,0x5555000055550000],[0xffff0000,0xff000000ff0000,0xf0f00000f0f0000,0x3333000033330000,0x33330000ffff0000,0x5555000055550000],[0xffff0000,0xff000000ff0000,0xf0f00000f0f0000,0x3333000000000000,0x3333000033330000,0x5555000055550000],[0xcccc0000,0xffff0000,0xff000000ff0000,0xf0f00000f0f0000,0x3333000033330000,0x5555000055550000],[0x55550000,0xffff0000,0xff000000ff0000,0xf0f00000f0f0000,0x3333000033330000,0x5555000055550000],[0xffff0000,0xf0f00000f0f0000,0x3333000033330000,0x5500000055000000,0x5555000055550000],[0xffff0000,0xff000000ff0000,0xf0f00000f0f0000,0x1111000011110000,0x3333000033330000,0x5555000055550000]]
def sl4_L2 : List (List Nat) := [[0xffff0000,0x33000033330000,0xf0f00000f0f0000,0x3333000033330000,0x5555000055550000],[0x11110000,0xffff0000,0xff000000ff0000,0xf0f00000f0f0000,0x3333000033330000,0x5555000055550000],[0xffff0000,0xff000000ff0000,0xf0f00000f0f0000,0x3333000033330000,0x5555000044440000,0x5555000055550000],[0x55550000,0xff000000ff0000,0xf0f00000f0f0000,0x3333000033330000,0x33330000ffff0000,0x5555000055550000],[0xffff0000,0xff000000ff0000,0xf0f00000f0f0000,0x1111000011110000,0x33330000ffff0000,0x5555000055550000],[0xffff0000,0xff000000ff0000,0xf0f00000f0f0000,0x1111000011110000,0x3333000000000000,0x5555000055550000],[0x55550000,0xcccc0000,0xff000000ff0000,0xf0f00000f0f0000,0x3333000033330000,0x5555000055550000],[0xffff0000,0xff000000ff0000,0xf0f00000f0f0000,0x3333000022220000,0x3333000033330000,0x5555000055550000],[0x55550000,0xffff0000,0xff000000ff0000,0xf0f00000f0f0000,0x1111000011110000,0x3333000033330000],[0xffff0000,0xa0f00000a0f0000,0x3333000033330000,0x5555000055550000],[0xeeee0000,0xffff0000,0xff000000ff0000,0xf0f00000f0f0000,0x3333000033330000,0x5555000055550000]]
def sl4_L3 : List (List Nat) := [[0xeeee0000,0xff000000ff0000,0xf0f00000f0f0000,0x3333000000000000,0x5555000055550000],[0xcccc0000,0xff000000ff0000,0xf0f00000f0f0000,0x3333000022220000,0x5555000055550000]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem sl4_p3 : ∀ ws ∈ sl4_L3, ¬ NormPossibleD sl4_d (target &&& sl4_d) 4 ws :=
  binLayerOK_sound (hss := [0x0,0x0]) (by decide) (by decide) (next := []) (fun _ h => by cases h) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem sl4_p2 : ∀ ws ∈ sl4_L2, ¬ NormPossibleD sl4_d (target &&& sl4_d) 5 ws :=
  binLayerOK_sound (hss := [0x2c00160000000058058020c08300016000b0000002c0430,0xb00b0002c02c,0x1600b0000000,0x580016000b000580000000,0xb000001600580000000,0xb00000008000,0x16000000a000000016,0x50000b0058058000,0x58000160001600005800,0x2c005800b0016002c005800b0016004c0960230016010c09600b0016002c00580830106020c04180430016010c0098,0x100160000002c02c]) (by decide) (by decide) sl4_p3 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem sl4_p1 : ∀ ws ∈ sl4_L1, ¬ NormPossibleD sl4_d (target &&& sl4_d) 6 ws :=
  binLayerOK_sound (hss := [0x2c005800b0016002c005800b0016002c0058158016002c12c0130086002c041800b0016002c005800b0016096005800b00208181030206040c005800b04b002c0058258106002c04180130106096096,0x40c0206000009802400b0028000040c02060818103081881840c40c040c0206000009801600580260081820600260058818258058818258098206206,0x160860960160058016086096040c004400002060103008180068206206005840c02c12c01610300b04b005840c02c12c01610300b04b1031030000103008181030818206206020601030000040c1030,0x206002a0058086005810600001030081800020620600002060103040c40c206040c00b002c00b002c00b081805825802c206016096206206020601030000040c1030,0x20601030081800c802600580160098000040c02060818818206103040c40c040c0206000009801600580260081820600260058818258058818258098206206,0x40c0010820600206008601609600b0418016002c01601604300b0000083004180640034002601d002c00a008300418016000b000980161060960161060960260041810600260058418258058418258098026016,0x1609609600b0016002c005800b0016002c0058013025808c0058043025802c09600b0016002c09600b02b04b04a016002c06c00b025804c00580ac01602b009800b0016002c00581030206040c08180130016002c0098,0x2c005802c02c0160160058000580058002c009800210058058002c00b00016000b000a804400160058016005801600b00b04b005802c02c12c0a4083020c00a0016000b0000002c00b0]) (by decide) (by decide) sl4_p2 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem sl4_p0 : ∀ ws ∈ sl4_L0, ¬ NormPossibleD sl4_d (target &&& sl4_d) 7 ws :=
  binLayerOK_sound (hss := [0x8b0216012c01d0116012c025808b0116012c0c8096022c32c0930286012c0150116022c025808b0116022c32c04b011619601100340090014045808b0cb022c0458658126022c04580930126022c19608b0010498]) (by decide) (by decide) sl4_p1 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sl4_lb : SliceLB sl4_d sl4_raw 8 :=
  SliceLB_of_notNormPossible (by decide) (by decide) (by decide) (by decide +kernel) (sl4_p0 _ (by decide))
def sl5_d : Nat := 0x505050505050505
def sl5_raw : List Nat := [0x505050500000000,0x505000005050000,0x500050005000500,0x404040404040404]
def sl5_L0 : List (List Nat) := [[0x5050505,0x50500000505,0x5000500050005,0x101010101010101]]
def sl5_L1 : List (List Nat) := [[0x5050505,0x50500000505,0x5000500000000,0x101010101010101],[0x5050505,0x50500000505,0x5000500050005,0x101010101010101,0x101010105050505],[0x5050505,0x40400000404,0x5000500050005,0x101010101010101]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem sl5_p1 : ∀ ws ∈ sl5_L1, ¬ NormPossibleD sl5_d (target &&& sl5_d) 5 ws :=
  binLayerOK_sound (hss := [0x5800b0016002c0058258016002c0cc00b0046004c00980230016002c005800b00260360360430016010c0098,0x46046005801600580160058046011801600b00b00000980130098118198011802c01301300000980130058098258000,0x5800b0016002c00580d80d808c00580130026002c005800b0016004c005812c01601b00980430016010c0098]) (by decide) (by decide) (next := []) (fun _ h => by cases h) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem sl5_p0 : ∀ ws ∈ sl5_L0, ¬ NormPossibleD sl5_d (target &&& sl5_d) 6 ws :=
  binLayerOK_sound (hss := [0x36006c00d801b009602401b005607601580c3003600280330056012c00d808b0066022c00403605b04980c30116030c0498]) (by decide) (by decide) sl5_p1 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sl5_lb : SliceLB sl5_d sl5_raw 7 :=
  SliceLB_of_notNormPossible (by decide) (by decide) (by decide) (by decide +kernel) (sl5_p0 _ (by decide))
def sl6_d : Nat := 0xff00ff00ff00ff00
def sl6_raw : List Nat := [0xff00ff0000000000,0xff000000ff000000,0xf000f000f000f000,0xcc00cc00cc00cc00,0xaa00aa00aa00aa00]
set_option maxHeartbeats 0 in
theorem sl6_lb : SliceLB sl6_d sl6_raw 7 :=
  SliceLB_of_notNormPossible (by decide) (by decide) (by decide) (by decide +kernel)
    (cliqueD_sound (vs := [0xff00ff00,0x3300330033003300,0x5500550055005500]) (binate := true) (by decide) (by decide) (by decide +kernel))
def sl7_d : Nat := 0xf0f0f0f0f0f0f0f0
def sl7_raw : List Nat := [0xf0f0f0f000000000,0xf0f00000f0f00000,0xf000f000f000f000,0xc0c0c0c0c0c0c0c0,0xa0a0a0a0a0a0a0a0]
def sl7_L0 : List (List Nat) := [[0xf0f0f0f0,0xf0f00000f0f0,0xf000f000f000f0,0x3030303030303030,0x5050505050505050]]
def sl7_L1 : List (List Nat) := [[0x50505050,0xf0f0f0f0,0xf0f00000f0f0,0xf000f000f000f0,0x3030303030303030]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem sl7_p1 : ∀ ws ∈ sl7_L1, ¬ NormPossibleD sl7_d (target &&& sl7_d) 5 ws :=
  binLayerOK_sound (hss := [0x46002300118020c004600130000010c0020c00460118001180460000000026016]) (by decide) (by decide) (next := []) (fun _ h => by cases h) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem sl7_p0 : ∀ ws ∈ sl7_L0, ¬ NormPossibleD sl7_d (target &&& sl7_d) 6 ws :=
  binLayerOK_sound (hss := [0x16002c005800b0016002c005800b0016002c005800b0026033009800b004600200b01b002c00580d8016002c06c00b001609600580230016004c009800b015802c005800b025804c005812c01601b00980130016002c0098]) (by decide) (by decide) sl7_p1 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sl7_lb : SliceLB sl7_d sl7_raw 7 :=
  SliceLB_of_notNormPossible (by decide) (by decide) (by decide) (by decide +kernel) (sl7_p0 _ (by decide))
def sl8_d : Nat := 0xcccccccccccccccc
def sl8_raw : List Nat := [0xcccccccc00000000,0xcccc0000cccc0000,0xcc00cc00cc00cc00,0xc0c0c0c0c0c0c0c0,0x8888888888888888]
set_option maxHeartbeats 0 in
theorem sl8_lb : SliceLB sl8_d sl8_raw 7 :=
  SliceLB_of_notNormPossible (by decide) (by decide) (by decide) (by decide +kernel)
    (cliqueD_sound (vs := [0xcccccccc,0xcccc0000cccc,0x4444444444444444]) (binate := true) (by decide) (by decide) (by decide +kernel))
def sl9_d : Nat := 0xffffffff
def sl9_raw : List Nat := [0xffff0000,0xff00ff00,0xf0f0f0f0,0xcccccccc,0xaaaaaaaa]
def sl9_L0 : List (List Nat) := [[0xffff,0xff00ff,0xf0f0f0f,0x33333333,0x55555555]]
def sl9_L1 : List (List Nat) := [[0xff,0xffff,0xf0f0f0f,0x33333333,0x55555555],[0xffff,0xff00ff,0xf0f0f0f,0x33333333,0x55555555,0x5555ffff],[0xffff,0xff00ff,0xf0f0f0f,0x33333333,0x55550000,0x55555555],[0xffff,0xff00ff,0xa0a0a0a,0x33333333,0x55555555]]
def sl9_L2 : List (List Nat) := [[0xffff,0xf0f0f0f,0x33333333,0x55555555,0x555555ff],[0xff,0xf0f0f0f,0x33333333,0x55550000,0x55555555],[0xff,0xffff,0xa0a0a0a,0x33333333,0x55555555]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem sl9_p2 : ∀ ws ∈ sl9_L2, ¬ NormPossibleD sl9_d (target &&& sl9_d) 4 ws :=
  binLayerOK_sound (hss := [0xce0000b000000,0x0,0x0]) (by decide) (by decide) (next := []) (fun _ h => by cases h) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem sl9_p1 : ∀ ws ∈ sl9_L1, ¬ NormPossibleD sl9_d (target &&& sl9_d) 5 ws :=
  binLayerOK_sound (hss := [0x48010c00028020c083000100000418020c010600830000008300418026016,0x63802c00160830000000000,0x5802c01600b000000005,0x2c02c016000b00000000058002c001600430000b0005800001300012]) (by decide) (by decide) sl9_p2 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem sl9_p0 : ∀ ws ∈ sl9_L0, ¬ NormPossibleD sl9_d (target &&& sl9_d) 6 ws :=
  binLayerOK_sound (hss := [0xb0016002c005800b01a005800b04b002c0058458016002c12c00b0206004800a040c005800b0016002c0058458016002c22c00b020611600581030c3004c005800b08b002c0058458026040c00581030026093081800b0206002]) (by decide) (by decide) sl9_p1 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sl9_lb : SliceLB sl9_d sl9_raw 7 :=
  SliceLB_of_notNormPossible (by decide) (by decide) (by decide) (by decide +kernel) (sl9_p0 _ (by decide))
def sl10_d : Nat := 0xff000000ff000000
def sl10_raw : List Nat := [0xff00000000000000,0xf0000000f0000000,0xcc000000cc000000,0xaa000000aa000000]
set_option maxHeartbeats 0 in
theorem sl10_lb : SliceLB sl10_d sl10_raw 6 :=
  SliceLB_of_notNormPossible (by decide) (by decide) (by decide) (by decide +kernel)
    (cliqueD_sound (vs := [0xff000000,0x3300000033000000,0x5500000055000000]) (binate := true) (by decide) (by decide) (by decide +kernel))
def sl11_d : Nat := 0x5050505050505050
def sl11_raw : List Nat := [0x5050505000000000,0x5050000050500000,0x5000500050005000,0x4040404040404040]
def sl11_L0 : List (List Nat) := [[0x50505050,0x505000005050,0x50005000500050,0x1010101010101010]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem sl11_p0 : ∀ ws ∈ sl11_L0, ¬ NormPossibleD sl11_d (target &&& sl11_d) 5 ws :=
  binLayerOK_sound (hss := [0xb01b002c00580d8016002c06c00b001609600580230016004c009800b015802c005800b025804c005812c01601b00980830016020c0098]) (by decide) (by decide) (next := []) (fun _ h => by cases h) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sl11_lb : SliceLB sl11_d sl11_raw 6 :=
  SliceLB_of_notNormPossible (by decide) (by decide) (by decide) (by decide +kernel) (sl11_p0 _ (by decide))
def sl12_d : Nat := 0xf0f00000f0f
def sl12_raw : List Nat := [0xf0f00000000,0xf0000000f00,0xc0c00000c0c,0xa0a00000a0a]
set_option maxHeartbeats 0 in
theorem sl12_lb : SliceLB sl12_d sl12_raw 6 :=
  SliceLB_of_notNormPossible (by decide) (by decide) (by decide) (by decide +kernel)
    (cliqueD_sound (vs := [0xf0000000f,0x30300000303,0x50500000505]) (binate := true) (by decide) (by decide) (by decide +kernel))
def sl13_d : Nat := 0xff00ff
def sl13_raw : List Nat := [0xff0000,0xf000f0,0xcc00cc,0xaa00aa]
def sl13_L0 : List (List Nat) := [[0xff,0xf000f,0x330033,0x550055]]
def sl13_L1 : List (List Nat) := [[0xff,0xf000f,0x330033,0x550055,0x5500ff],[0xff,0xf000f,0x330033,0x550000,0x550055],[0xff,0xa000a,0x330033,0x550055]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem sl13_p1 : ∀ ws ∈ sl13_L1, ¬ NormPossibleD sl13_d (target &&& sl13_d) 4 ws :=
  binLayerOK_sound (hss := [0xce00b0000000,0x5802c000,0x5805800000002c00460000]) (by decide) (by decide) (next := []) (fun _ h => by cases h) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem sl13_p0 : ∀ ws ∈ sl13_L0, ¬ NormPossibleD sl13_d (target &&& sl13_d) 5 ws :=
  binLayerOK_sound (hss := [0x16002c005800b001602400b0016056005808300140010106002c005800b0016020c12c00b01060c600980130106002c0418]) (by decide) (by decide) sl13_p1 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sl13_lb : SliceLB sl13_d sl13_raw 6 :=
  SliceLB_of_notNormPossible (by decide) (by decide) (by decide) (by decide +kernel) (sl13_p0 _ (by decide))
def sl14_d : Nat := 0x55005500550055
def sl14_raw : List Nat := [0x55005500000000,0x55000000550000,0x50005000500050,0x44004400440044]
set_option maxHeartbeats 0 in
theorem sl14_lb : SliceLB sl14_d sl14_raw 6 :=
  SliceLB_of_notNormPossible (by decide) (by decide) (by decide) (by decide +kernel)
    (cliqueD_sound (vs := [0x550055,0x5500000055,0x11001100110011]) (binate := true) (by decide) (by decide) (by decide +kernel))
def sl15_d : Nat := 0xcc00cc00cc00cc
def sl15_raw : List Nat := [0xcc00cc00000000,0xcc000000cc0000,0xc000c000c000c0,0x88008800880088]
def sl15_L0 : List (List Nat) := [[0xcc00cc,0xcc000000cc,0xc000c000c000c,0x44004400440044]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem sl15_p0 : ∀ ws ∈ sl15_L0, ¬ NormPossibleD sl15_d (target &&& sl15_d) 5 ws :=
  binLayerOK_sound (hss := [0xb01b002c00580d8016002c005800b0016004c0560130016008c05600b001601b005806c016004c06600b0016004c0660830046004c0418]) (by decide) (by decide) (next := []) (fun _ h => by cases h) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sl15_lb : SliceLB sl15_d sl15_raw 6 :=
  SliceLB_of_notNormPossible (by decide) (by decide) (by decide) (by decide +kernel) (sl15_p0 _ (by decide))
def sl16_d : Nat := 0xff000000ff0000
def sl16_raw : List Nat := [0xff000000000000,0xf0000000f00000,0xcc000000cc0000,0xaa000000aa0000]
def sl16_L0 : List (List Nat) := [[0xff0000,0xf0000000f0000,0x33000000330000,0x55000000550000]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem sl16_p0 : ∀ ws ∈ sl16_L0, ¬ NormPossibleD sl16_d (target &&& sl16_d) 5 ws :=
  binLayerOK_sound (hss := [0x2c005800b0016002c005800b0016004c0960230016010c09600b0016002c00580830106020c04180430016010c0098]) (by decide) (by decide) (next := []) (fun _ h => by cases h) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sl16_lb : SliceLB sl16_d sl16_raw 6 :=
  SliceLB_of_notNormPossible (by decide) (by decide) (by decide) (by decide +kernel) (sl16_p0 _ (by decide))
def sl17_d : Nat := 0xffffffff00000000
def sl17_raw : List Nat := [0xffff000000000000,0xff00ff0000000000,0xf0f0f0f000000000,0xcccccccc00000000,0xaaaaaaaa00000000]
set_option maxHeartbeats 0 in
theorem sl17_lb : SliceLB sl17_d sl17_raw 6 :=
  SliceLB_of_notNormPossible (by decide) (by decide) (by decide) (by decide +kernel)
    (cliqueD_sound (vs := [0xff00ff00000000,0x3333333300000000]) (binate := true) (by decide) (by decide) (by decide +kernel))
def sl18_d : Nat := 0xff000000ff00
def sl18_raw : List Nat := [0xff0000000000,0xf0000000f000,0xcc000000cc00,0xaa000000aa00]
set_option maxHeartbeats 0 in
theorem sl18_lb : SliceLB sl18_d sl18_raw 5 :=
  SliceLB_of_notNormPossible (by decide) (by decide) (by decide) (by decide +kernel)
    (cliqueD_sound (vs := [0xff00,0x550000005500]) (binate := true) (by decide) (by decide) (by decide +kernel))
def sl19_d : Nat := 0xffff00000000
def sl19_raw : List Nat := [0xff0000000000,0xf0f000000000,0xcccc00000000,0xaaaa00000000]
set_option maxHeartbeats 0 in
theorem sl19_lb : SliceLB sl19_d sl19_raw 5 :=
  SliceLB_of_notNormPossible (by decide) (by decide) (by decide) (by decide +kernel)
    (cliqueD_sound (vs := [0xff00000000,0x333300000000]) (binate := true) (by decide) (by decide) (by decide +kernel))
def sl20_d : Nat := 0xf000f000f000f00
def sl20_raw : List Nat := [0xf000f0000000000,0xf0000000f000000,0xc000c000c000c00,0xa000a000a000a00]
set_option maxHeartbeats 0 in
theorem sl20_lb : SliceLB sl20_d sl20_raw 5 :=
  SliceLB_of_notNormPossible (by decide) (by decide) (by decide) (by decide +kernel)
    (cliqueD_sound (vs := [0xf000f00,0x300030003000300]) (binate := true) (by decide) (by decide) (by decide +kernel))
def sl21_d : Nat := 0xcccccccc
def sl21_raw : List Nat := [0xcccc0000,0xcc00cc00,0xc0c0c0c0,0x88888888]
set_option maxHeartbeats 0 in
theorem sl21_lb : SliceLB sl21_d sl21_raw 5 :=
  SliceLB_of_notNormPossible (by decide) (by decide) (by decide) (by decide +kernel)
    (cliqueD_sound (vs := [0xcccc,0x44444444]) (binate := true) (by decide) (by decide) (by decide +kernel))
def sl22_d : Nat := 0xf0000000f0000000
def sl22_raw : List Nat := [0xf000000000000000,0xc0000000c0000000,0xa0000000a0000000]
set_option maxHeartbeats 0 in
theorem sl22_lb : SliceLB sl22_d sl22_raw 4 :=
  SliceLB_of_notNormPossible (by decide) (by decide) (by decide) (by decide +kernel)
    (cliqueD_sound (vs := [0xf0000000,0x3000000030000000]) (binate := true) (by decide) (by decide) (by decide +kernel))
def sl23_d : Nat := 0x505000005050000
def sl23_raw : List Nat := [0x505000000000000,0x500000005000000,0x404000004040000]
set_option maxHeartbeats 0 in
theorem sl23_lb : SliceLB sl23_d sl23_raw 4 :=
  SliceLB_of_notNormPossible (by decide) (by decide) (by decide) (by decide +kernel)
    (cliqueD_sound (vs := [0x5050000,0x101000001010000]) (binate := true) (by decide) (by decide) (by decide +kernel))
def sl24_d : Nat := 0x5000500050005
def sl24_raw : List Nat := [0x5000500000000,0x5000000050000,0x4000400040004]
set_option maxHeartbeats 0 in
theorem sl24_lb : SliceLB sl24_d sl24_raw 4 :=
  SliceLB_of_notNormPossible (by decide) (by decide) (by decide) (by decide +kernel)
    (cliqueD_sound (vs := [0x50005,0x500000005]) (binate := true) (by decide) (by decide) (by decide +kernel))
def sl25_d : Nat := 0x5000500050005000
def sl25_raw : List Nat := [0x5000500000000000,0x5000000050000000,0x4000400040004000]
set_option maxHeartbeats 0 in
theorem sl25_lb : SliceLB sl25_d sl25_raw 4 :=
  SliceLB_of_notNormPossible (by decide) (by decide) (by decide) (by decide +kernel)
    (cliqueD_sound (vs := [0x50005000,0x1000100010001000]) (binate := true) (by decide) (by decide) (by decide +kernel))
def sl26_d : Nat := 0xc0c0c0c
def sl26_raw : List Nat := [0xc0c0000,0xc000c00,0x8080808]
set_option maxHeartbeats 0 in
theorem sl26_lb : SliceLB sl26_d sl26_raw 4 :=
  SliceLB_of_notNormPossible (by decide) (by decide) (by decide) (by decide +kernel)
    (cliqueD_sound (vs := [0xc0c,0x4040404]) (binate := true) (by decide) (by decide) (by decide +kernel))
def sl27_d : Nat := 0xaa00aa00aa00aa
def sl27_raw : List Nat := [0xaa00aa00000000,0xaa000000aa0000,0xa000a000a000a0,0x88008800880088]
set_option maxHeartbeats 0 in
theorem sl27_lb : SliceLB sl27_d sl27_raw 4 :=
  SliceLB_of_notNormPossible (by decide) (by decide) (by decide) (by decide +kernel)
    (cliqueD_sound (vs := [0x22002200220022]) (binate := true) (by decide) (by decide) (by decide +kernel))
def sl28_d : Nat := 0xcc00cc00cc00cc00
def sl28_raw : List Nat := [0xcc00cc0000000000,0xcc000000cc000000,0xc000c000c000c000,0x8800880088008800]
set_option maxHeartbeats 0 in
theorem sl28_lb : SliceLB sl28_d sl28_raw 4 :=
  SliceLB_of_notNormPossible (by decide) (by decide) (by decide) (by decide +kernel)
    (cliqueD_sound (vs := [0x4400440044004400]) (binate := true) (by decide) (by decide) (by decide +kernel))
def sl29_d : Nat := 0xf0f00000f0f0
def sl29_raw : List Nat := [0xf0f000000000,0xf0000000f000,0xc0c00000c0c0,0xa0a00000a0a0]
set_option maxHeartbeats 0 in
theorem sl29_lb : SliceLB sl29_d sl29_raw 4 :=
  SliceLB_of_notNormPossible (by decide) (by decide) (by decide) (by decide +kernel)
    (cliqueD_sound (vs := [0xf0f0]) (binate := true) (by decide) (by decide) (by decide +kernel))
def sl30_d : Nat := 0x333300003333
def sl30_raw : List Nat := [0x333300000000,0x330000003300,0x303000003030,0x222200002222]
set_option maxHeartbeats 0 in
theorem sl30_lb : SliceLB sl30_d sl30_raw 4 :=
  SliceLB_of_notNormPossible (by decide) (by decide) (by decide) (by decide +kernel)
    (cliqueD_sound (vs := [0x111100001111]) (binate := true) (by decide) (by decide) (by decide +kernel))
def sl31_d : Nat := 0xaaaa0000aaaa
def sl31_raw : List Nat := [0xaaaa00000000,0xaa000000aa00,0xa0a00000a0a0,0x888800008888]
set_option maxHeartbeats 0 in
theorem sl31_lb : SliceLB sl31_d sl31_raw 4 :=
  SliceLB_of_notNormPossible (by decide) (by decide) (by decide) (by decide +kernel)
    (cliqueD_sound (vs := [0x222200002222]) (binate := true) (by decide) (by decide) (by decide +kernel))
def sl32_d : Nat := 0xaaaaaaaa00000000
def sl32_raw : List Nat := [0xaaaa000000000000,0xaa00aa0000000000,0xa0a0a0a000000000,0x8888888800000000]
set_option maxHeartbeats 0 in
theorem sl32_lb : SliceLB sl32_d sl32_raw 4 :=
  SliceLB_of_notNormPossible (by decide) (by decide) (by decide) (by decide +kernel)
    (cliqueD_sound (vs := [0x2222222200000000]) (binate := true) (by decide) (by decide) (by decide +kernel))
def sl33_d : Nat := 0x40004000400040
def sl33_raw : List Nat := [0x40004000000000,0x40000000400000]
set_option maxHeartbeats 0 in
theorem sl33_lb : SliceLB sl33_d sl33_raw 3 :=
  SliceLB_of_notNormPossible (by decide) (by decide) (by decide) (by decide +kernel)
    (cliqueD_sound (vs := [0x400040,0x4000000040]) (binate := true) (by decide) (by decide) (by decide +kernel))
def sl34_d : Nat := 0xc000c
def sl34_raw : List Nat := [0xc0000,0x80008]
set_option maxHeartbeats 0 in
theorem sl34_lb : SliceLB sl34_d sl34_raw 3 :=
  SliceLB_of_notNormPossible (by decide) (by decide) (by decide) (by decide +kernel)
    (cliqueD_sound (vs := [0xc,0x40004]) (binate := true) (by decide) (by decide) (by decide +kernel))
def sl35_d : Nat := 0x50500000000
def sl35_raw : List Nat := [0x50000000000,0x40400000000]
set_option maxHeartbeats 0 in
theorem sl35_lb : SliceLB sl35_d sl35_raw 3 :=
  SliceLB_of_notNormPossible (by decide) (by decide) (by decide) (by decide +kernel)
    (cliqueD_sound (vs := [0x500000000,0x10100000000]) (binate := true) (by decide) (by decide) (by decide +kernel))
def sl36_d : Nat := 0x50000000500000
def sl36_raw : List Nat := [0x50000000000000,0x40000000400000]
set_option maxHeartbeats 0 in
theorem sl36_lb : SliceLB sl36_d sl36_raw 3 :=
  SliceLB_of_notNormPossible (by decide) (by decide) (by decide) (by decide +kernel)
    (cliqueD_sound (vs := [0x500000,0x10000000100000]) (binate := true) (by decide) (by decide) (by decide +kernel))
def sl37_d : Nat := 0x500000005000000
def sl37_raw : List Nat := [0x500000000000000,0x400000004000000]
set_option maxHeartbeats 0 in
theorem sl37_lb : SliceLB sl37_d sl37_raw 3 :=
  SliceLB_of_notNormPossible (by decide) (by decide) (by decide) (by decide +kernel)
    (cliqueD_sound (vs := [0x5000000,0x100000001000000]) (binate := true) (by decide) (by decide) (by decide +kernel))
def sl38_d : Nat := 0x5000000050000000
def sl38_raw : List Nat := [0x5000000000000000,0x4000000040000000]
set_option maxHeartbeats 0 in
theorem sl38_lb : SliceLB sl38_d sl38_raw 3 :=
  SliceLB_of_notNormPossible (by decide) (by decide) (by decide) (by decide +kernel)
    (cliqueD_sound (vs := [0x50000000,0x1000000010000000]) (binate := true) (by decide) (by decide) (by decide +kernel))
def sl39_d : Nat := 0x4000400040004
def sl39_raw : List Nat := [0x4000400000000,0x4000000040000]
set_option maxHeartbeats 0 in
theorem sl39_lb : SliceLB sl39_d sl39_raw 3 :=
  SliceLB_of_notNormPossible (by decide) (by decide) (by decide) (by decide +kernel)
    (cliqueD_sound (vs := [0x40004,0x400000004]) (binate := true) (by decide) (by decide) (by decide +kernel))
def sl40_d : Nat := 0x55005500000000
def sl40_raw : List Nat := [0x55000000000000,0x50005000000000,0x44004400000000]
set_option maxHeartbeats 0 in
theorem sl40_lb : SliceLB sl40_d sl40_raw 3 :=
  SliceLB_of_notNormPossible (by decide) (by decide) (by decide) (by decide +kernel)
    (cliqueD_sound (vs := [0x11001100000000]) (binate := true) (by decide) (by decide) (by decide +kernel))
def sl41_d : Nat := 0xff0000
def sl41_raw : List Nat := [0xf00000,0xcc0000,0xaa0000]
set_option maxHeartbeats 0 in
theorem sl41_lb : SliceLB sl41_d sl41_raw 3 :=
  SliceLB_of_notNormPossible (by decide) (by decide) (by decide) (by decide +kernel)
    (cliqueD_sound (vs := [0x550000]) (binate := true) (by decide) (by decide) (by decide +kernel))
def sl42_d : Nat := 0x3300000033000000
def sl42_raw : List Nat := [0x3300000000000000,0x3000000030000000,0x2200000022000000]
set_option maxHeartbeats 0 in
theorem sl42_lb : SliceLB sl42_d sl42_raw 3 :=
  SliceLB_of_notNormPossible (by decide) (by decide) (by decide) (by decide +kernel)
    (cliqueD_sound (vs := [0x1100000011000000]) (binate := true) (by decide) (by decide) (by decide +kernel))
def sl43_d : Nat := 0x330000003300
def sl43_raw : List Nat := [0x330000000000,0x300000003000,0x220000002200]
set_option maxHeartbeats 0 in
theorem sl43_lb : SliceLB sl43_d sl43_raw 3 :=
  SliceLB_of_notNormPossible (by decide) (by decide) (by decide) (by decide +kernel)
    (cliqueD_sound (vs := [0x110000001100]) (binate := true) (by decide) (by decide) (by decide +kernel))
def sl44_d : Nat := 0xcc00cc00
def sl44_raw : List Nat := [0xcc000000,0xc000c000,0x88008800]
set_option maxHeartbeats 0 in
theorem sl44_lb : SliceLB sl44_d sl44_raw 3 :=
  SliceLB_of_notNormPossible (by decide) (by decide) (by decide) (by decide +kernel)
    (cliqueD_sound (vs := [0x44004400]) (binate := true) (by decide) (by decide) (by decide +kernel))
def cuts : Array SliceCut := #[
  ⟨sl35_d,3,0,[0x500000000,0x10100000000]⟩,
  ⟨sl8_d,7,0,[0xcccccccc,0xcccc0000cccc,0xcc00cc00cc00cc,0xc0c0c0c0c0c0c0c,0x4444444444444444]⟩,
  ⟨sl21_d,5,0,[0xcccc,0xcc00cc,0xc0c0c0c,0x44444444]⟩,
  ⟨sl9_d,7,0,[0xffff,0xff00ff,0xf0f0f0f,0x33333333,0x55555555]⟩,
  ⟨sl15_d,6,0,[0xcc00cc,0xcc000000cc,0xc000c000c000c,0x44004400440044]⟩,
  ⟨sl13_d,6,0,[0xff,0xf000f,0x330033,0x550055]⟩,
  ⟨sl26_d,4,0,[0xc0c,0xc000c,0x4040404]⟩,
  ⟨sl34_d,3,0,[0xc,0x40004]⟩,
  ⟨sl10_d,6,0,[0xff000000,0xf0000000f000000,0x3300000033000000,0x5500000055000000]⟩,
  ⟨sl5_d,7,0,[0x5050505,0x50500000505,0x5000500050005,0x101010101010101]⟩,
  ⟨sl33_d,3,0,[0x400040,0x4000000040]⟩,
  ⟨sl4_d,8,0,[0xffff0000,0xff000000ff0000,0xf0f00000f0f0000,0x3333000033330000,0x5555000055550000]⟩,
  ⟨sl3_d,8,0,[0xffff,0xff000000ff,0xf0f00000f0f,0x333300003333,0x555500005555]⟩,
  ⟨sl2_d,9,1,[0x55555555,0x555500005555,0x55005500550055,0x505050505050505,0x1111111111111111,0x1111111155555555]⟩,
  ⟨sl42_d,3,0,[0x33000000,0x300000003000000,0x1100000011000000]⟩,
  ⟨sl0_d,9,0,[0xff00ff,0xff000000ff,0xf000f000f000f,0x33003300330033,0x55005500550055]⟩,
  ⟨sl2_d,9,0,[0x55555555,0x555500005555,0x55005500550055,0x505050505050505,0x1111111111111111]⟩,
  ⟨sl17_d,6,0,[0xffff00000000,0xff00ff00000000,0xf0f0f0f00000000,0x3333333300000000,0x5555555500000000]⟩,
  ⟨sl1_d,9,0,[0xf0f0f0f,0xf0f00000f0f,0xf000f000f000f,0x303030303030303,0x505050505050505]⟩,
  ⟨sl19_d,5,0,[0xff00000000,0xf0f00000000,0x333300000000,0x555500000000]⟩,
  ⟨sl2_d,9,1,[0x55555555,0x555500005555,0x55005500550055,0x505050505050505,0x1111111111111111,0x1111555511115555]⟩,
  ⟨sl22_d,4,0,[0xf0000000,0x3000000030000000,0x5000000050000000]⟩,
  ⟨sl1_d,9,1,[0xf0f0f0f,0xf0f00000f0f,0xf000f000f000f,0x303030303030303,0x505050505050505,0x30303030f0f0f0f]⟩,
  ⟨sl4_d,8,1,[0xffff0000,0xff000000ff0000,0xf0f00000f0f0000,0x3333000033330000,0x5555000055550000,0x33330000ffff0000]⟩,
  ⟨sl5_d,7,1,[0x5050505,0x50500000505,0x5000500050005,0x101010101010101,0x101010105050505]⟩,
  ⟨sl3_d,8,1,[0xffff,0xff000000ff,0xf0f00000f0f,0x333300003333,0x555500005555,0x33330000ffff]⟩,
  ⟨sl1_d,9,1,[0xf0f0f0f,0xf0f00000f0f,0xf000f000f000f,0x303030303030303,0x505050505050505,0x3030f0f03030f0f]⟩,
  ⟨sl12_d,6,0,[0xf0f,0xf0000000f,0x30300000303,0x50500000505]⟩,
  ⟨sl2_d,9,1,[0x55555555,0x555500005555,0x55005500550055,0x505050505050505,0x1111111111111111,0x11111111]⟩,
  ⟨sl7_d,7,0,[0xf0f0f0f0,0xf0f00000f0f0,0xf000f000f000f0,0x3030303030303030,0x5050505050505050]⟩,
  ⟨sl25_d,4,0,[0x50005000,0x500000005000,0x1000100010001000]⟩,
  ⟨sl11_d,6,0,[0x50505050,0x505000005050,0x50005000500050,0x1010101010101010]⟩,
  ⟨sl2_d,9,2,[0x55555555,0x555500005555,0x55005500550055,0x505050505050505,0x1111111111111111,0x1111555511115555,0x1111111155555555]⟩,
  ⟨sl37_d,3,0,[0x5000000,0x100000001000000]⟩,
  ⟨sl1_d,9,1,[0xf0f0f0f,0xf0f00000f0f,0xf000f000f000f,0x303030303030303,0x505050505050505,0x3030303]⟩,
  ⟨sl3_d,8,2,[0xffff,0xff000000ff,0xf0f00000f0f,0x333300003333,0x555500005555,0x33330000ffff,0x111100005555]⟩,
  ⟨sl0_d,9,1,[0xff00ff,0xff000000ff,0xf000f000f000f,0x33003300330033,0x55005500550055,0x3300ff003300ff]⟩,
  ⟨sl2_d,9,1,[0x55555555,0x555500005555,0x55005500550055,0x505050505050505,0x1111111111111111,0x44444444]⟩,
  ⟨sl1_d,9,2,[0xf0f0f0f,0xf0f00000f0f,0xf000f000f000f,0x303030303030303,0x505050505050505,0x30303030f0f0f0f,0x101010105050505]⟩,
  ⟨sl2_d,9,1,[0x55555555,0x555500005555,0x55005500550055,0x505050505050505,0x1111111111111111,0x5555]⟩,
  ⟨sl18_d,5,0,[0xff00,0xf0000000f00,0x330000003300,0x550000005500]⟩,
  ⟨sl4_d,8,1,[0xffff0000,0xff000000ff0000,0xf0f00000f0f0000,0x3333000033330000,0x5555000055550000,0x55550000]⟩,
  ⟨sl16_d,6,0,[0xff0000,0xf0000000f0000,0x33000000330000,0x55000000550000]⟩,
  ⟨sl2_d,9,1,[0x55555555,0x555500005555,0x55005500550055,0x505050505050505,0x1111111111111111,0x5500000055]⟩,
  ⟨sl2_d,9,1,[0x55555555,0x555500005555,0x55005500550055,0x505050505050505,0x1111111111111111,0x555555555555]⟩,
  ⟨sl14_d,6,0,[0x550055,0x5500000055,0x5000500050005,0x11001100110011]⟩,
  ⟨sl4_d,8,1,[0xffff0000,0xff000000ff0000,0xf0f00000f0f0000,0x3333000033330000,0x5555000055550000,0x1111000011110000]⟩,
  ⟨sl0_d,9,1,[0xff00ff,0xff000000ff,0xf000f000f000f,0x33003300330033,0x55005500550055,0x550055]⟩,
  ⟨sl1_d,9,1,[0xf0f0f0f,0xf0f00000f0f,0xf000f000f000f,0x303030303030303,0x505050505050505,0xf0000000f]⟩,
  ⟨sl1_d,9,1,[0xf0f0f0f,0xf0f00000f0f,0xf000f000f000f,0x303030303030303,0x505050505050505,0xf0f]⟩,
  ⟨sl0_d,9,1,[0xff00ff,0xff000000ff,0xf000f000f000f,0x33003300330033,0x55005500550055,0x5000500050005]⟩,
  ⟨sl2_d,9,1,[0x55555555,0x555500005555,0x55005500550055,0x505050505050505,0x1111111111111111,0x11001100110011]⟩,
  ⟨sl0_d,9,2,[0xff00ff,0xff000000ff,0xf000f000f000f,0x33003300330033,0x55005500550055,0x550055,0x33003300770077]⟩,
  ⟨sl2_d,9,2,[0x55555555,0x555500005555,0x55005500550055,0x505050505050505,0x1111111111111111,0x1111555511115555,0x11005500110055]⟩,
  ⟨sl2_d,9,1,[0x55555555,0x555500005555,0x55005500550055,0x505050505050505,0x1111111111111111,0x111100001111]⟩,
  ⟨sl44_d,3,0,[0xcc00,0xc000c00,0x44004400]⟩,
  ⟨sl1_d,9,1,[0xf0f0f0f,0xf0f00000f0f,0xf000f000f000f,0x303030303030303,0x505050505050505,0xf000f]⟩,
  ⟨sl39_d,3,0,[0x40004,0x400000004]⟩,
  ⟨sl1_d,9,1,[0xf0f0f0f,0xf0f00000f0f,0xf000f000f000f,0x303030303030303,0x505050505050505,0x3000300030003]⟩,
  ⟨sl1_d,9,1,[0xf0f0f0f,0xf0f00000f0f,0xf000f000f000f,0x303030303030303,0x505050505050505,0xc0c0c0c]⟩,
  ⟨sl31_d,4,0,[0xaaaa,0xaa000000aa,0xa0a00000a0a,0x222200002222]⟩,
  ⟨sl28_d,4,0,[0xcc00cc00,0xcc000000cc00,0xc000c000c000c00,0x4400440044004400]⟩,
  ⟨sl2_d,9,1,[0x55555555,0x555500005555,0x55005500550055,0x505050505050505,0x1111111111111111,0x550055]⟩,
  ⟨sl0_d,9,2,[0xff00ff,0xff000000ff,0xf000f000f000f,0x33003300330033,0x55005500550055,0x3300ff003300ff,0x3300ff]⟩,
  ⟨sl1_d,9,1,[0xf0f0f0f,0xf0f00000f0f,0xf000f000f000f,0x303030303030303,0x505050505050505,0x30300000303]⟩,
  ⟨sl2_d,9,1,[0x55555555,0x555500005555,0x55005500550055,0x505050505050505,0x1111111111111111,0x444400004444]⟩,
  ⟨sl36_d,3,0,[0x500000,0x10000000100000]⟩,
  ⟨sl4_d,8,2,[0xffff0000,0xff000000ff0000,0xf0f00000f0f0000,0x3333000033330000,0x5555000055550000,0x33330000ffff0000,0x1111000055550000]⟩,
  ⟨sl4_d,8,1,[0xffff0000,0xff000000ff0000,0xf0f00000f0f0000,0x3333000033330000,0x5555000055550000,0x33330000]⟩,
  ⟨sl2_d,9,1,[0x55555555,0x555500005555,0x55005500550055,0x505050505050505,0x1111111111111111,0x1111111100000000]⟩,
  ⟨sl2_d,9,2,[0x55555555,0x555500005555,0x55005500550055,0x505050505050505,0x1111111111111111,0x1111111155555555,0x101010105050505]⟩,
  ⟨sl23_d,4,0,[0x5050000,0x5000000050000,0x101000001010000]⟩,
  ⟨sl0_d,9,2,[0xff00ff,0xff000000ff,0xf000f000f000f,0x33003300330033,0x55005500550055,0x3300ff003300ff,0x550055]⟩,
  ⟨sl2_d,9,2,[0x55555555,0x555500005555,0x55005500550055,0x505050505050505,0x1111111111111111,0x5500000055,0x1111115511111155]⟩,
  ⟨sl1_d,9,1,[0xf0f0f0f,0xf0f00000f0f,0xf000f000f000f,0x303030303030303,0x505050505050505,0xc0c00000c0c]⟩,
  ⟨sl27_d,4,0,[0xaa00aa,0xaa000000aa,0xa000a000a000a,0x22002200220022]⟩,
  ⟨sl4_d,8,2,[0xffff0000,0xff000000ff0000,0xf0f00000f0f0000,0x3333000033330000,0x5555000055550000,0x33330000ffff0000,0x55550000]⟩,
  ⟨sl1_d,9,2,[0xf0f0f0f,0xf0f00000f0f,0xf000f000f000f,0x303030303030303,0x505050505050505,0xf0000000f,0x303030f0303030f]⟩,
  ⟨sl0_d,9,2,[0xff00ff,0xff000000ff,0xf000f000f000f,0x33003300330033,0x55005500550055,0x3300ff003300ff,0x11005500110055]⟩,
  ⟨sl5_d,7,1,[0x5050505,0x50500000505,0x5000500050005,0x101010101010101,0x101050501010505]⟩,
  ⟨sl3_d,8,1,[0xffff,0xff000000ff,0xf0f00000f0f,0x333300003333,0x555500005555,0x111100001111]⟩,
  ⟨sl41_d,3,0,[0xf0000,0x330000,0x550000]⟩,
  ⟨sl2_d,9,2,[0x55555555,0x555500005555,0x55005500550055,0x505050505050505,0x1111111111111111,0x11001100110011,0x11001155555555]⟩,
  ⟨sl2_d,9,2,[0x55555555,0x555500005555,0x55005500550055,0x505050505050505,0x1111111111111111,0x1111111155555555,0x5500000055]⟩,
  ⟨sl2_d,9,2,[0x55555555,0x555500005555,0x55005500550055,0x505050505050505,0x1111111111111111,0x5555,0x1111111111115555]⟩,
  ⟨sl2_d,9,2,[0x55555555,0x555500005555,0x55005500550055,0x505050505050505,0x1111111111111111,0x1111111155555555,0x444400004444]⟩,
  ⟨sl1_d,9,1,[0xf0f0f0f,0xf0f00000f0f,0xf000f000f000f,0x303030303030303,0x505050505050505,0x303030300000000]⟩,
  ⟨sl0_d,9,3,[0xff00ff,0xff000000ff,0xf000f000f000f,0x33003300330033,0x55005500550055,0x3300ff003300ff,0x550055,0x33003300770077]⟩,
  ⟨sl0_d,9,1,[0xff00ff,0xff000000ff,0xf000f000f000f,0x33003300330033,0x55005500550055,0xcc00cc]⟩,
  ⟨sl1_d,9,2,[0xf0f0f0f,0xf0f00000f0f,0xf000f000f000f,0x303030303030303,0x505050505050505,0xf0f,0x303030303030f0f]⟩,
  ⟨sl0_d,9,2,[0xff00ff,0xff000000ff,0xf000f000f000f,0x33003300330033,0x55005500550055,0x550055,0xf000f005f005f]⟩,
  ⟨sl6_d,7,0,[0xff00ff00,0xff000000ff00,0xf000f000f000f00,0x3300330033003300,0x5500550055005500]⟩,
  ⟨sl30_d,4,0,[0x3333,0x3300000033,0x30300000303,0x111100001111]⟩,
  ⟨sl1_d,9,2,[0xf0f0f0f,0xf0f00000f0f,0xf000f000f000f,0x303030303030303,0x505050505050505,0x5050505,0xf000f050f050f]⟩,
  ⟨sl4_d,8,1,[0xffff0000,0xff000000ff0000,0xf0f00000f0f0000,0x3333000033330000,0x5555000055550000,0xcccc0000]⟩,
  ⟨sl2_d,9,2,[0x55555555,0x555500005555,0x55005500550055,0x505050505050505,0x1111111111111111,0x1111111155555555,0x55005555555555]⟩,
  ⟨sl3_d,8,1,[0xffff,0xff000000ff,0xf0f00000f0f,0x333300003333,0x555500005555,0xff0000ffff]⟩,
  ⟨sl0_d,9,2,[0xff00ff,0xff000000ff,0xf000f000f000f,0x33003300330033,0x55005500550055,0x550055,0xff005500ff]⟩,
  ⟨sl2_d,9,2,[0x55555555,0x555500005555,0x55005500550055,0x505050505050505,0x1111111111111111,0x1111555511115555,0x5500000055]⟩,
  ⟨sl4_d,8,2,[0xffff0000,0xff000000ff0000,0xf0f00000f0f0000,0x3333000033330000,0x5555000055550000,0x1111000011110000,0x55550000]⟩,
  ⟨sl13_d,6,1,[0xff,0xf000f,0x330033,0x550055,0x5500ff]⟩,
  ⟨sl3_d,8,1,[0xffff,0xff000000ff,0xf0f00000f0f,0x333300003333,0x555500005555,0x33ff000033ff]⟩,
  ⟨sl2_d,9,2,[0x55555555,0x555500005555,0x55005500550055,0x505050505050505,0x1111111111111111,0x5500000055,0x5555555555]⟩,
  ⟨sl2_d,9,2,[0x55555555,0x555500005555,0x55005500550055,0x505050505050505,0x1111111111111111,0x444400004444,0x44444444]⟩,
  ⟨sl0_d,9,1,[0xff00ff,0xff000000ff,0xf000f000f000f,0x33003300330033,0x55005500550055,0xf000f]⟩,
  ⟨sl0_d,9,3,[0xff00ff,0xff000000ff,0xf000f000f000f,0x33003300330033,0x55005500550055,0x3300ff003300ff,0x11005500110055,0x550055]⟩,
  ⟨sl2_d,9,2,[0x55555555,0x555500005555,0x55005500550055,0x505050505050505,0x1111111111111111,0x111100001111,0x111155555555]⟩,
  ⟨sl0_d,9,2,[0xff00ff,0xff000000ff,0xf000f000f000f,0x33003300330033,0x55005500550055,0x5000500050005,0x550055]⟩,
  ⟨sl0_d,9,3,[0xff00ff,0xff000000ff,0xf000f000f000f,0x33003300330033,0x55005500550055,0x3300ff003300ff,0x550055,0x110055]⟩,
  ⟨sl10_d,6,1,[0xff000000,0xf0000000f000000,0x3300000033000000,0x5500000055000000,0x33000000]⟩,
  ⟨sl2_d,9,2,[0x55555555,0x555500005555,0x55005500550055,0x505050505050505,0x1111111111111111,0x11111111,0x555511115555]⟩,
  ⟨sl2_d,9,2,[0x55555555,0x555500005555,0x55005500550055,0x505050505050505,0x1111111111111111,0x101010101010101,0x101010155555555]⟩,
  ⟨sl2_d,9,2,[0x55555555,0x555500005555,0x55005500550055,0x505050505050505,0x1111111111111111,0x11001100110011,0x11555500115555]⟩,
  ⟨sl2_d,9,3,[0x55555555,0x555500005555,0x55005500550055,0x505050505050505,0x1111111111111111,0x1111555511115555,0x1111111155555555,0x101010105050505]⟩,
  ⟨sl2_d,9,3,[0x55555555,0x555500005555,0x55005500550055,0x505050505050505,0x1111111111111111,0x1111555511115555,0x11005500110055,0x1111115511111155]⟩,
  ⟨sl12_d,6,1,[0xf0f,0xf0000000f,0x30300000303,0x50500000505,0x30f0000030f]⟩,
  ⟨sl2_d,9,2,[0x55555555,0x555500005555,0x55005500550055,0x505050505050505,0x1111111111111111,0x550055,0x1111111111551155]⟩,
  ⟨sl2_d,9,1,[0x55555555,0x555500005555,0x55005500550055,0x505050505050505,0x1111111111111111,0x55005555555555]⟩,
  ⟨sl32_d,4,0,[0xaaaa00000000,0xaa00aa00000000,0xa0a0a0a00000000,0x2222222200000000]⟩,
  ⟨sl3_d,8,2,[0xffff,0xff000000ff,0xf0f00000f0f,0x333300003333,0x555500005555,0x33330000ffff,0x30300000f0f]⟩,
  ⟨sl40_d,3,0,[0x5500000000,0x5000500000000,0x11001100000000]⟩,
  ⟨sl0_d,9,1,[0xff00ff,0xff000000ff,0xf000f000f000f,0x33003300330033,0x55005500550055,0xcc000000cc]⟩,
  ⟨sl2_d,9,2,[0x55555555,0x555500005555,0x55005500550055,0x505050505050505,0x1111111111111111,0x1111111155555555,0x5000500050005]⟩,
  ⟨sl2_d,9,2,[0x55555555,0x555500005555,0x55005500550055,0x505050505050505,0x1111111111111111,0x1111111155555555,0x111100005555]⟩,
  ⟨sl0_d,9,2,[0xff00ff,0xff000000ff,0xf000f000f000f,0x33003300330033,0x55005500550055,0xcc00cc,0x550055]⟩,
  ⟨sl43_d,3,0,[0x3300,0x30000000300,0x110000001100]⟩,
  ⟨sl2_d,9,2,[0x55555555,0x555500005555,0x55005500550055,0x505050505050505,0x1111111111111111,0x1111555511115555,0x101010101010101]⟩,
  ⟨sl2_d,9,3,[0x55555555,0x555500005555,0x55005500550055,0x505050505050505,0x1111111111111111,0x1111111155555555,0x5000500050005,0x5500000055]⟩,
  ⟨sl0_d,9,1,[0xff00ff,0xff000000ff,0xf000f000f000f,0x33003300330033,0x55005500550055,0x3f003f003f003f]⟩,
  ⟨sl0_d,9,3,[0xff00ff,0xff000000ff,0xf000f000f000f,0x33003300330033,0x55005500550055,0x3300ff003300ff,0xcc0000,0x550055]⟩,
  ⟨sl0_d,9,2,[0xff00ff,0xff000000ff,0xf000f000f000f,0x33003300330033,0x55005500550055,0x3300ff003300ff,0xcc0000]⟩,
  ⟨sl1_d,9,2,[0xf0f0f0f,0xf0f00000f0f,0xf000f000f000f,0x303030303030303,0x505050505050505,0xf000f0f0f0f0f,0xf0000000f]⟩,
  ⟨sl2_d,9,3,[0x55555555,0x555500005555,0x55005500550055,0x505050505050505,0x1111111111111111,0x1111555511115555,0x1111111155555555,0x101010101010101]⟩,
  ⟨sl2_d,9,1,[0x55555555,0x555500005555,0x55005500550055,0x505050505050505,0x1111111111111111,0x101010101010101]⟩,
  ⟨sl20_d,5,0,[0xf000f00,0xf0000000f00,0x300030003000300,0x500050005000500]⟩,
  ⟨sl0_d,9,3,[0xff00ff,0xff000000ff,0xf000f000f000f,0x33003300330033,0x55005500550055,0x3300ff003300ff,0x550055,0x3300ff007700ff]⟩,
  ⟨sl2_d,9,2,[0x55555555,0x555500005555,0x55005500550055,0x505050505050505,0x1111111111111111,0x1111555511115555,0x5000500050005]⟩,
  ⟨sl1_d,9,1,[0xf0f0f0f,0xf0f00000f0f,0xf000f000f000f,0x303030303030303,0x505050505050505,0xf000f0f0f0f0f]⟩,
  ⟨sl2_d,9,1,[0x55555555,0x555500005555,0x55005500550055,0x505050505050505,0x1111111111111111,0x5000500050005]⟩,
  ⟨sl2_d,9,2,[0x55555555,0x555500005555,0x55005500550055,0x505050505050505,0x1111111111111111,0x5000500050005,0x5500000055]⟩,
  ⟨sl3_d,8,2,[0xffff,0xff000000ff,0xf0f00000f0f,0x333300003333,0x555500005555,0x33ff000033ff,0xff0000ffff]⟩,
  ⟨sl2_d,9,2,[0x55555555,0x555500005555,0x55005500550055,0x505050505050505,0x1111111111111111,0x1111111155555555,0x101010101010101]⟩,
  ⟨sl4_d,8,2,[0xffff0000,0xff000000ff0000,0xf0f00000f0f0000,0x3333000033330000,0x5555000055550000,0x33330000,0x11110000]⟩,
  ⟨sl2_d,9,3,[0x55555555,0x555500005555,0x55005500550055,0x505050505050505,0x1111111111111111,0x5000500050005,0x5500000055,0x1111115511111155]⟩,
  ⟨sl0_d,9,1,[0xff00ff,0xff000000ff,0xf000f000f000f,0x33003300330033,0x55005500550055,0xc000c000c000c]⟩,
  ⟨sl29_d,4,0,[0xf0f0,0xf0000000f0,0x303000003030,0x505000005050]⟩,
  ⟨sl2_d,9,3,[0x55555555,0x555500005555,0x55005500550055,0x505050505050505,0x1111111111111111,0x55005555555555,0x101010101010101,0x101010155555555]⟩,
  ⟨sl1_d,9,2,[0xf0f0f0f,0xf0f00000f0f,0xf000f000f000f,0x303030303030303,0x505050505050505,0x3000300030003,0x300030f0f0f0f]⟩,
  ⟨sl2_d,9,2,[0x55555555,0x555500005555,0x55005500550055,0x505050505050505,0x1111111111111111,0x505050555555555,0x55005555555555]⟩,
  ⟨sl4_d,8,2,[0xffff0000,0xff000000ff0000,0xf0f00000f0f0000,0x3333000033330000,0x5555000055550000,0xcccc0000,0x55550000]⟩,
  ⟨sl1_d,9,1,[0xf0f0f0f,0xf0f00000f0f,0xf000f000f000f,0x303030303030303,0x505050505050505,0x30f030f030f030f]⟩,
  ⟨sl24_d,4,0,[0x50005,0x500000005,0x1000100010001]⟩,
  ⟨sl38_d,3,0,[0x50000000,0x1000000010000000]⟩,
  ⟨sl1_d,9,2,[0xf0f0f0f,0xf0f00000f0f,0xf000f000f000f,0x303030303030303,0x505050505050505,0x3030303,0xf000f030f030f]⟩,
  ⟨sl2_d,9,2,[0x55555555,0x555500005555,0x55005500550055,0x505050505050505,0x1111111111111111,0x101010101010101,0x55005555555555]⟩,
  ⟨sl2_d,9,2,[0x55555555,0x555500005555,0x55005500550055,0x505050505050505,0x1111111111111111,0x1111111155555555,0x11001100550055]⟩,
  ⟨sl2_d,9,3,[0x55555555,0x555500005555,0x55005500550055,0x505050505050505,0x1111111111111111,0x1111555511115555,0x101010101010101,0x101010155555555]⟩,
  ⟨sl0_d,9,1,[0xff00ff,0xff000000ff,0xf000f000f000f,0x33003300330033,0x55005500550055,0xf0000000f0000]⟩,
  ⟨sl1_d,9,3,[0xf0f0f0f,0xf0f00000f0f,0xf000f000f000f,0x303030303030303,0x505050505050505,0x30303030f0f0f0f,0x101010105050505,0x10100000505]⟩]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem hcuts : ∀ i, i < cuts.size → SliceCutOK (cuts[i]?.getD ⟨0,0,0,[]⟩) := by
  intro i hi
  match i with
  | 0 => exact mkSliceCutOK' sl35_lb [] (by decide +kernel)
  | 1 => exact mkSliceCutOK' sl8_lb [] (by decide +kernel)
  | 2 => exact mkSliceCutOK' sl21_lb [] (by decide +kernel)
  | 3 => exact mkSliceCutOK' sl9_lb [] (by decide +kernel)
  | 4 => exact mkSliceCutOK' sl15_lb [] (by decide +kernel)
  | 5 => exact mkSliceCutOK' sl13_lb [] (by decide +kernel)
  | 6 => exact mkSliceCutOK' sl26_lb [] (by decide +kernel)
  | 7 => exact mkSliceCutOK' sl34_lb [] (by decide +kernel)
  | 8 => exact mkSliceCutOK' sl10_lb [] (by decide +kernel)
  | 9 => exact mkSliceCutOK' sl5_lb [] (by decide +kernel)
  | 10 => exact mkSliceCutOK' sl33_lb [] (by decide +kernel)
  | 11 => exact mkSliceCutOK' sl4_lb [] (by decide +kernel)
  | 12 => exact mkSliceCutOK' sl3_lb [] (by decide +kernel)
  | 13 => exact mkSliceCutOK' sl2_lb [(1,0,4)] (by decide +kernel)
  | 14 => exact mkSliceCutOK' sl42_lb [] (by decide +kernel)
  | 15 => exact mkSliceCutOK' sl0_lb [] (by decide +kernel)
  | 16 => exact mkSliceCutOK' sl2_lb [] (by decide +kernel)
  | 17 => exact mkSliceCutOK' sl17_lb [] (by decide +kernel)
  | 18 => exact mkSliceCutOK' sl1_lb [] (by decide +kernel)
  | 19 => exact mkSliceCutOK' sl19_lb [] (by decide +kernel)
  | 20 => exact mkSliceCutOK' sl2_lb [(1,1,4)] (by decide +kernel)
  | 21 => exact mkSliceCutOK' sl22_lb [] (by decide +kernel)
  | 22 => exact mkSliceCutOK' sl1_lb [(1,0,3)] (by decide +kernel)
  | 23 => exact mkSliceCutOK' sl4_lb [(1,0,3)] (by decide +kernel)
  | 24 => exact mkSliceCutOK' sl5_lb [(1,0,3)] (by decide +kernel)
  | 25 => exact mkSliceCutOK' sl3_lb [(1,0,3)] (by decide +kernel)
  | 26 => exact mkSliceCutOK' sl1_lb [(1,1,3)] (by decide +kernel)
  | 27 => exact mkSliceCutOK' sl12_lb [] (by decide +kernel)
  | 28 => exact mkSliceCutOK' sl2_lb [(0,0,4)] (by decide +kernel)
  | 29 => exact mkSliceCutOK' sl7_lb [] (by decide +kernel)
  | 30 => exact mkSliceCutOK' sl25_lb [] (by decide +kernel)
  | 31 => exact mkSliceCutOK' sl11_lb [] (by decide +kernel)
  | 32 => exact mkSliceCutOK' sl2_lb [(1,1,4),(1,0,4)] (by decide +kernel)
  | 33 => exact mkSliceCutOK' sl37_lb [] (by decide +kernel)
  | 34 => exact mkSliceCutOK' sl1_lb [(0,0,3)] (by decide +kernel)
  | 35 => exact mkSliceCutOK' sl3_lb [(1,0,3),(0,4,5)] (by decide +kernel)
  | 36 => exact mkSliceCutOK' sl0_lb [(1,1,3)] (by decide +kernel)
  | 37 => exact mkSliceCutOK' sl2_lb [(2,0,4)] (by decide +kernel)
  | 38 => exact mkSliceCutOK' sl1_lb [(1,0,3),(0,4,5)] (by decide +kernel)
  | 39 => exact mkSliceCutOK' sl2_lb [(0,0,1)] (by decide +kernel)
  | 40 => exact mkSliceCutOK' sl18_lb [] (by decide +kernel)
  | 41 => exact mkSliceCutOK' sl4_lb [(0,0,4)] (by decide +kernel)
  | 42 => exact mkSliceCutOK' sl16_lb [] (by decide +kernel)
  | 43 => exact mkSliceCutOK' sl2_lb [(0,1,2)] (by decide +kernel)
  | 44 => exact mkSliceCutOK' sl2_lb [(1,0,1)] (by decide +kernel)
  | 45 => exact mkSliceCutOK' sl14_lb [] (by decide +kernel)
  | 46 => exact mkSliceCutOK' sl4_lb [(0,3,4)] (by decide +kernel)
  | 47 => exact mkSliceCutOK' sl0_lb [(0,0,4)] (by decide +kernel)
  | 48 => exact mkSliceCutOK' sl1_lb [(0,1,2)] (by decide +kernel)
  | 49 => exact mkSliceCutOK' sl1_lb [(0,0,1)] (by decide +kernel)
  | 50 => exact mkSliceCutOK' sl0_lb [(0,2,4)] (by decide +kernel)
  | 51 => exact mkSliceCutOK' sl2_lb [(0,2,4)] (by decide +kernel)
  | 52 => exact mkSliceCutOK' sl0_lb [(0,0,4),(1,3,5)] (by decide +kernel)
  | 53 => exact mkSliceCutOK' sl2_lb [(1,1,4),(0,2,5)] (by decide +kernel)
  | 54 => exact mkSliceCutOK' sl2_lb [(0,1,4)] (by decide +kernel)
  | 55 => exact mkSliceCutOK' sl44_lb [] (by decide +kernel)
  | 56 => exact mkSliceCutOK' sl1_lb [(0,0,2)] (by decide +kernel)
  | 57 => exact mkSliceCutOK' sl39_lb [] (by decide +kernel)
  | 58 => exact mkSliceCutOK' sl1_lb [(0,2,3)] (by decide +kernel)
  | 59 => exact mkSliceCutOK' sl1_lb [(2,0,3)] (by decide +kernel)
  | 60 => exact mkSliceCutOK' sl31_lb [] (by decide +kernel)
  | 61 => exact mkSliceCutOK' sl28_lb [] (by decide +kernel)
  | 62 => exact mkSliceCutOK' sl2_lb [(0,0,2)] (by decide +kernel)
  | 63 => exact mkSliceCutOK' sl0_lb [(1,1,3),(0,0,5)] (by decide +kernel)
  | 64 => exact mkSliceCutOK' sl1_lb [(0,1,3)] (by decide +kernel)
  | 65 => exact mkSliceCutOK' sl2_lb [(2,1,4)] (by decide +kernel)
  | 66 => exact mkSliceCutOK' sl36_lb [] (by decide +kernel)
  | 67 => exact mkSliceCutOK' sl4_lb [(1,0,3),(0,4,5)] (by decide +kernel)
  | 68 => exact mkSliceCutOK' sl4_lb [(0,0,3)] (by decide +kernel)
  | 69 => exact mkSliceCutOK' sl2_lb [(3,0,4)] (by decide +kernel)
  | 70 => exact mkSliceCutOK' sl2_lb [(1,0,4),(0,3,5)] (by decide +kernel)
  | 71 => exact mkSliceCutOK' sl23_lb [] (by decide +kernel)
  | 72 => exact mkSliceCutOK' sl0_lb [(1,1,3),(0,0,4)] (by decide +kernel)
  | 73 => exact mkSliceCutOK' sl2_lb [(0,1,2),(1,4,5)] (by decide +kernel)
  | 74 => exact mkSliceCutOK' sl1_lb [(2,1,3)] (by decide +kernel)
  | 75 => exact mkSliceCutOK' sl27_lb [] (by decide +kernel)
  | 76 => exact mkSliceCutOK' sl4_lb [(1,0,3),(0,0,4)] (by decide +kernel)
  | 77 => exact mkSliceCutOK' sl1_lb [(0,1,2),(1,3,5)] (by decide +kernel)
  | 78 => exact mkSliceCutOK' sl0_lb [(1,1,3),(0,4,5)] (by decide +kernel)
  | 79 => exact mkSliceCutOK' sl5_lb [(1,1,3)] (by decide +kernel)
  | 80 => exact mkSliceCutOK' sl3_lb [(0,3,4)] (by decide +kernel)
  | 81 => exact mkSliceCutOK' sl41_lb [] (by decide +kernel)
  | 82 => exact mkSliceCutOK' sl2_lb [(0,2,4),(1,0,5)] (by decide +kernel)
  | 83 => exact mkSliceCutOK' sl2_lb [(1,0,4),(0,1,2)] (by decide +kernel)
  | 84 => exact mkSliceCutOK' sl2_lb [(0,0,1),(1,4,5)] (by decide +kernel)
  | 85 => exact mkSliceCutOK' sl2_lb [(1,0,4),(2,1,4)] (by decide +kernel)
  | 86 => exact mkSliceCutOK' sl1_lb [(3,0,3)] (by decide +kernel)
  | 87 => exact mkSliceCutOK' sl0_lb [(1,1,3),(0,0,4),(1,3,6)] (by decide +kernel)
  | 88 => exact mkSliceCutOK' sl0_lb [(2,0,3)] (by decide +kernel)
  | 89 => exact mkSliceCutOK' sl1_lb [(0,0,1),(1,3,5)] (by decide +kernel)
  | 90 => exact mkSliceCutOK' sl0_lb [(0,0,4),(1,2,5)] (by decide +kernel)
  | 91 => exact mkSliceCutOK' sl6_lb [] (by decide +kernel)
  | 92 => exact mkSliceCutOK' sl30_lb [] (by decide +kernel)
  | 93 => exact mkSliceCutOK' sl1_lb [(0,0,4),(1,2,5)] (by decide +kernel)
  | 94 => exact mkSliceCutOK' sl4_lb [(2,0,3)] (by decide +kernel)
  | 95 => exact mkSliceCutOK' sl2_lb [(1,0,4),(1,0,2)] (by decide +kernel)
  | 96 => exact mkSliceCutOK' sl3_lb [(1,0,1)] (by decide +kernel)
  | 97 => exact mkSliceCutOK' sl0_lb [(0,0,4),(1,1,5)] (by decide +kernel)
  | 98 => exact mkSliceCutOK' sl2_lb [(1,1,4),(0,1,2)] (by decide +kernel)
  | 99 => exact mkSliceCutOK' sl4_lb [(0,3,4),(0,0,4)] (by decide +kernel)
  | 100 => exact mkSliceCutOK' sl13_lb [(1,0,3)] (by decide +kernel)
  | 101 => exact mkSliceCutOK' sl3_lb [(1,1,3)] (by decide +kernel)
  | 102 => exact mkSliceCutOK' sl2_lb [(0,1,2),(1,0,5)] (by decide +kernel)
  | 103 => exact mkSliceCutOK' sl2_lb [(2,1,4),(2,0,4)] (by decide +kernel)
  | 104 => exact mkSliceCutOK' sl0_lb [(0,0,2)] (by decide +kernel)
  | 105 => exact mkSliceCutOK' sl0_lb [(1,1,3),(0,4,5),(0,0,4)] (by decide +kernel)
  | 106 => exact mkSliceCutOK' sl2_lb [(0,1,4),(1,0,5)] (by decide +kernel)
  | 107 => exact mkSliceCutOK' sl0_lb [(0,2,4),(0,0,4)] (by decide +kernel)
  | 108 => exact mkSliceCutOK' sl0_lb [(1,1,3),(0,0,4),(0,5,6)] (by decide +kernel)
  | 109 => exact mkSliceCutOK' sl10_lb [(0,0,2)] (by decide +kernel)
  | 110 => exact mkSliceCutOK' sl2_lb [(0,0,4),(1,1,5)] (by decide +kernel)
  | 111 => exact mkSliceCutOK' sl2_lb [(0,3,4),(1,0,5)] (by decide +kernel)
  | 112 => exact mkSliceCutOK' sl2_lb [(0,2,4),(1,1,5)] (by decide +kernel)
  | 113 => exact mkSliceCutOK' sl2_lb [(1,1,4),(1,0,4),(0,3,6)] (by decide +kernel)
  | 114 => exact mkSliceCutOK' sl2_lb [(1,1,4),(0,2,5),(1,4,6)] (by decide +kernel)
  | 115 => exact mkSliceCutOK' sl12_lb [(1,1,2)] (by decide +kernel)
  | 116 => exact mkSliceCutOK' sl2_lb [(0,0,2),(1,4,5)] (by decide +kernel)
  | 117 => exact mkSliceCutOK' sl2_lb [(1,0,2)] (by decide +kernel)
  | 118 => exact mkSliceCutOK' sl32_lb [] (by decide +kernel)
  | 119 => exact mkSliceCutOK' sl3_lb [(1,0,3),(0,2,5)] (by decide +kernel)
  | 120 => exact mkSliceCutOK' sl40_lb [] (by decide +kernel)
  | 121 => exact mkSliceCutOK' sl0_lb [(2,1,3)] (by decide +kernel)
  | 122 => exact mkSliceCutOK' sl2_lb [(1,0,4),(0,2,3)] (by decide +kernel)
  | 123 => exact mkSliceCutOK' sl2_lb [(1,0,4),(0,1,5)] (by decide +kernel)
  | 124 => exact mkSliceCutOK' sl0_lb [(2,0,3),(0,0,4)] (by decide +kernel)
  | 125 => exact mkSliceCutOK' sl43_lb [] (by decide +kernel)
  | 126 => exact mkSliceCutOK' sl2_lb [(1,1,4),(0,3,4)] (by decide +kernel)
  | 127 => exact mkSliceCutOK' sl2_lb [(1,0,4),(0,2,3),(0,1,2)] (by decide +kernel)
  | 128 => exact mkSliceCutOK' sl0_lb [(1,2,3)] (by decide +kernel)
  | 129 => exact mkSliceCutOK' sl0_lb [(1,1,3),(2,0,5),(0,0,4)] (by decide +kernel)
  | 130 => exact mkSliceCutOK' sl0_lb [(1,1,3),(2,0,5)] (by decide +kernel)
  | 131 => exact mkSliceCutOK' sl1_lb [(1,0,2),(0,1,2)] (by decide +kernel)
  | 132 => exact mkSliceCutOK' sl2_lb [(1,1,4),(1,0,4),(0,3,4)] (by decide +kernel)
  | 133 => exact mkSliceCutOK' sl2_lb [(0,3,4)] (by decide +kernel)
  | 134 => exact mkSliceCutOK' sl20_lb [] (by decide +kernel)
  | 135 => exact mkSliceCutOK' sl0_lb [(1,1,3),(0,0,4),(1,5,6)] (by decide +kernel)
  | 136 => exact mkSliceCutOK' sl2_lb [(1,1,4),(0,2,3)] (by decide +kernel)
  | 137 => exact mkSliceCutOK' sl1_lb [(1,0,2)] (by decide +kernel)
  | 138 => exact mkSliceCutOK' sl2_lb [(0,2,3)] (by decide +kernel)
  | 139 => exact mkSliceCutOK' sl2_lb [(0,2,3),(0,1,2)] (by decide +kernel)
  | 140 => exact mkSliceCutOK' sl3_lb [(1,1,3),(1,0,1)] (by decide +kernel)
  | 141 => exact mkSliceCutOK' sl2_lb [(1,0,4),(0,3,4)] (by decide +kernel)
  | 142 => exact mkSliceCutOK' sl4_lb [(0,0,3),(0,4,5)] (by decide +kernel)
  | 143 => exact mkSliceCutOK' sl2_lb [(0,2,3),(0,1,2),(1,4,6)] (by decide +kernel)
  | 144 => exact mkSliceCutOK' sl0_lb [(2,2,3)] (by decide +kernel)
  | 145 => exact mkSliceCutOK' sl29_lb [] (by decide +kernel)
  | 146 => exact mkSliceCutOK' sl2_lb [(1,0,2),(0,3,4),(1,0,6)] (by decide +kernel)
  | 147 => exact mkSliceCutOK' sl1_lb [(0,2,3),(1,0,5)] (by decide +kernel)
  | 148 => exact mkSliceCutOK' sl2_lb [(1,0,3),(1,0,2)] (by decide +kernel)
  | 149 => exact mkSliceCutOK' sl4_lb [(2,0,3),(0,0,4)] (by decide +kernel)
  | 150 => exact mkSliceCutOK' sl1_lb [(1,2,3)] (by decide +kernel)
  | 151 => exact mkSliceCutOK' sl24_lb [] (by decide +kernel)
  | 152 => exact mkSliceCutOK' sl38_lb [] (by decide +kernel)
  | 153 => exact mkSliceCutOK' sl1_lb [(0,0,3),(1,2,5)] (by decide +kernel)
  | 154 => exact mkSliceCutOK' sl2_lb [(0,3,4),(1,0,2)] (by decide +kernel)
  | 155 => exact mkSliceCutOK' sl2_lb [(1,0,4),(0,2,5)] (by decide +kernel)
  | 156 => exact mkSliceCutOK' sl2_lb [(1,1,4),(0,3,4),(1,0,6)] (by decide +kernel)
  | 157 => exact mkSliceCutOK' sl0_lb [(3,1,2)] (by decide +kernel)
  | 158 => exact mkSliceCutOK' sl1_lb [(1,0,3),(0,4,5),(0,1,6)] (by decide +kernel)
  | _ + 159 => simp [cuts] at hi
def book : Codebook := ⟨[], #[0x2fb69a0,0x2f3cb0c,0x375d348,0xb0c114,0xe3cb0c,0xb0c248,0x375d30c,0x83,0x29a2088,0xb,0x2e3cb0c,0x8b,0x4b,0x2f349a0,0xb0c288,0x93,0x43,0x29a2090,0x103,0x13,0x20b,0x130c114,0x2eb69a0,0x10b,0x107,0x7,0x87,0x47,0x29a2a88,0xf,0x365d348,0x27,0x328a0a0,0x1b,0x5b,0x9a2090,0x17,0x10f,0x2f,0x8f,0x134b288,0x207,0xb0d348,0x14b,0x53,0x11b,0x2b3cb0c,0x2eb29a0,0x113,0x2f3490c,0x2f3cb48,0x130c288,0x21b,0x2bb69a0,0x2b,0xa3,0x3f7db68,0x213,0x203,0x23,0x123,0x2f5d348,0x365d30c,0x1b688a0,0x57,0x324930c,0xaf,0x4f,0x2e349a0,0xab,0x147,0x187,0x30b,0x117,0x15b,0x18b,0x114490,0x20c114,0x3b,0x9b,0x12b,0x10c248,0x41410c,0x9a2a88,0x328aaa0,0xa7,0xc7,0x40b,0x2a8a090,0x1f,0x223,0x90c114,0x130e0a0,0x134aa88,0x2eb0c34,0x2f3cb88,0x18f,0x19b,0x22b,0x4920a0,0xb4aa88,0xe3eb8c,0x2a88248,0x659454,0xc3490c,0x1155458,0x130c934,0x2b8e9a0,0x39e3090,0x39e30d0,0x3e7db68,0xcf,0x127,0x153,0x293,0x28a0a0,0x6594d0,0x2b349a0,0x30e1868,0x3248b0c,0x335d348,0x3fb69a0,0x97,0x193,0x28b,0x2a3,0x10c288,0x90e090,0xb0c048,0xb8a090,0xc349a0,0x2a48b0c,0x2a8820c,0x2f34948,0x2f969a0,0x328a090,0x369aeb0,0x36d30e0,0x63,0x157,0x24b,0x307,0x492088,0x130e090,0x2a3cb0c,0x2f3cb68,0x335d30c,0x36920a0,0x36d30a0,0x3ff79e0,0xcb,0xd3,0x14f,0x1ab,0x283,0x31b,0x323,0x403,0xb1c658,0xe3ea88,0x13488a0,0x29a2a48,0x2aa090c,0x2ab69a0,0x2b8e1a0,0x9f,0xdb,0x13b,0x1a3,0x253,0x287,0x303,0x114458,0x9a2088,0x20a0868,0x29a0848,0x29b2e98,0x2b8f9e0,0x2e90414,0x2f369a0,0x324820c,0x33,0x37,0x5f,0x6b,0x73,0xd7,0x183,0x1c3,0x20f,0x217,0x247,0x25b,0x2ab,0x28a090,0x658414,0x658490,0x65b6d0,0x90d348,0x9488a0,0x94aa88,0x9a0848,0xb0e090,0xb688a0,0xb88248,0xc34b0c,0xe349a0,0x130c9a0,0x1348288,0x134b0a0,0x19e3090,0x1b698e0,0x21a2088,0x2a4890c,0x2a8b248,0x2aa0848,0x2b8e10c,0x2b8f1e0,0x2e98658,0x2e98690,0x2e9b6d0,0x30d3658,0x30e3a68,0x324890c,0x325d348,0x37759e0,0x37d79e0,0x37f79e0,0x39e1048,0xb3,0xc3,0xe3,0xeb,0x111,0x119,0x12f,0x133,0x143,0x197,0x243,0x313,0x493288,0x614490,0x690414,0x6920a0,0x90c248,0x9a0090,0xb0c148,0xb48288,0xb488a0,0xb4aaa0,0x1348114,0x13498a0,0x134a0a0,0x134aaa0,0x138a090,0x138a0a0,0x19e1048,0x21a2090,0x29a010c,0x29a1848,0x2a349a0,0x2a90414,0x2e1c614,0x2f34b0c,0x2f3ea88,0x2f7db68,0x2fb69e0,0x37559e0,0x375d388]⟩
def extraWords : Array Nat := #[0xffffffffaaaaaaaa,0xcccccccc00000000,0xcccc0000cccc0000,0x33333333ffffffff,0xeeeeeeeeaaaaaaaa,0xf0f0f0f0f0f0f0f,0xffccff00ffccff00,0xffffff00ffffff00,0xffccffccffccffcc,0xcccccccc88888888,0xfafafafafafafafa,0xfcfcfcfcfcfcfcfc,0xeeeeaaaaeeeeaaaa,0xcccccc00cccccc00,0xeeeeeeeeeeeeeeee,0xfcfcfcfcf0f0f0f0,0xf0f0f0f0a0a0a0a0,0x3333333333333333,0xff00ff00aa00aa00,0xfff0fff0fff0fff0,0xffffffffcccccccc,0xffffffff,0xffffffffcccc0000,0x30303030f0f0f0f0,0xffffffffeeeeaaaa,0xffffaaaaffffaaaa,0xffaaffaaffaaffaa,0xffccff0000000000,0xffffffffffff0000,0xffffccccffffcccc,0xfefefefefafafafa,0xcccccccccccc0000,0xffff3333ffff3333,0xeeee0000eeee0000,0xffff0000cccc0000,0xcccccccccccc8888,0xff00ff00ff00ff,0xffcc0000ffcc0000,0xffffffffff00ff00,0xcccccccc,0xfcfc0000fcfc0000,0xffffffff33333333,0xfffffffff0f0f0f0,0xfcfcfcfca8a8a8a8,0xffccffcc00000000,0xfffff0f0fffff0f0,0xfffffffffafafafa,0xcccc8888cccc8888,0xffff0000ffff,0xffccffccaa88aa88,0xffccff00eeccaa00,0xfefefefeaaaaaaaa,0x5555555555555555,0xf0f0f0f0a0a0a0a,0x33333333aaaaaaaa,0xffffffffeeeeeeee,0x11111111ffffffff,0xeeeeeeee00000000,0xfcfcfcfc00000000,0xffffff00aaaaaa00,0xffffccccffff0000,0xcccccccccc00cc00,0xffffccccaaaa8888,0x3030303ffffffff,0x1111111155555555,0xfff0fff000000000,0x22222222aaaaaaaa,0x30303030f0f0f0f,0xe0e0e0e0a0a0a0a,0x33332222ffffaaaa,0xffffffffffffaaaa,0xffaaffaa00000000,0xffeeffeeaaaaaaaa,0xffffff00ffaaff00,0x33003300ffccff00,0xffff0000aaaa0000,0xffffeeeeffffaaaa,0x3333ffff3333ffff,0xffffffffffaaffaa,0xffeeffaaaaaaaaaa,0xffff000000000000,0xffff0000eeee0000,0xffeeffaaffeeffaa,0xccc0ccc0ccc0ccc0,0xffffcccc00000000,0xeeeeeeeeeeeeaaaa,0xfffcfffcfffcfffc,0x33330000ffff0000,0xffffffffcccc8888,0xcccccc0000000000,0xcccc0000cccc,0x333333333f3f3f3f,0xccccccccc0c0c0c0,0xfcfcfcfca0a0a0a0,0xccccccccffffffff,0xffffaaaa00000000,0x333333ffffffffff,0x3333333300000000,0xfffff0f000000000,0xffffff0000000000,0xffffcccccccccccc,0xccccccccc8c8c8c8,0xeeeeee00eeeeee00,0x33333300ffffff00,0xffeeff00ffeeff00,0xff00ff00cc00cc00,0xf0f0f0f0c0c0c0c,0x333333ff777777ff,0xf0c0f0c0f0c0f0c,0xf0f0f000f0f0f00,0x33333333,0xffffcccceeeecccc,0xffffaaaaaaaaaaaa,0x33333333eeeeeeee,0xffccffccff88ff88,0x33333333ffffaaaa,0x33333333cccccccc,0xffffffffcc88cc88,0xffffeeeeaaaaaaaa,0xeeeeaaaa00000000,0xeeeeeeeeeeee0000,0xffffffffcccccc00,0xfffffffffcfcfcfc,0xffffffaaaaaaaaaa,0xcccccccccc88cc88,0xeeee0000aaaa0000,0xcccccc0088888800,0xcc88cc88cc88cc88,0xffffff00cccccc00,0x11115555ffffffff,0xffccffccff00ff00,0xbbbbaaaaffffaaaa,0xcccccc00cc88cc00]
def pD0 := pageBank2 extraWords 13 2 9 #[0x3f5fb]
def pD1 := pageBank2 extraWords 12 32 20 #[0x19fa017fa01ffa00df9005fb02bfb0077b02dfa02cfa063fa0637a04bba00dda025fa025ea06bf2,0xa3fa03bfa04ffa057fa005fa02bfa003fa011fa05dfa007fa0077a03dfa035fa029fa013fa037fa]
def pD2 := pageBank2 extraWords 11 189 31 #[0x404bd4054097a800062fd02a025fa0000abf400c095e801812b50210257a000086f40480b7e409062f502a025ea04204ad40081afc80a835f900306b72,0xa3f40002ffe8018163d016050fa0be059f400818fe801031bd0150637a00016ef400812ee80a825dd00304b3a00401bb40540376801806ad002025fa,0x3c01bf2068037e40a006ec80900df901801bb203c037e400005f9800009fa0001bff400801dec0004ebd00202cfa02a05bf40540b3e801816bd016051fa,0x1e00bf400407fc80400ffd02e01ffa01e08bf403c115e800022bd00f007fa01e00ef4074037e413806fc80200df902a01bf2004037e404006fc80300d79,0x3a02ff409c05fe80002ffd00b005fa02a02ff400405fc80400bfd00b0077a03c02ff402405fe82880ffd01d01ffa04e03ff403c1d7e80003afd000071fa,0x3600ef4000407e80e80cfd027019fa0180eff40001dfe80007bfd02b019da01800bf4004067e80400cfd00c0537a0000a6f403001de80d00cfd0000affa,0x100537405001de800054fd00905bfa0000b7f4024017e800809fd00904d7a00009af402004ee804803fd0090077a000123f406c017e80401bdd01b007fa,0x2e00ef400401de803803bd0070073a01a00ef40002afe80f002fd00103dfa000183f4068017e80a81afd000061fa03400ef4000217e80a002fd001029fa,0x2023f4000077e800063fd02e005fa0020bbf407401de801003fd00002ffa00200ff402001de800007fd00000fba000037f409c01de801003bd0150077a,0x9e007f400408f6817801fd001015fa00002bf40e000fe800851fd01d003fa04e007f40ac00fe800802fd001004fa02a007f4000327e804002fd015011fa,0xa00be400002fe800005f9002009f9000013f205411de800023bd0150d5ba03a057f409c0afe80a802fd015005ea02a009f4004267e823801fd001027ba,0xcbfa0001c7f4000107e80003efd0000bbfa03a00bf40ac017e81e802fd000107fa02000bf40400176800010ed005005fa]
def pD3 := pageBank2 extraWords 10 349 42 #[0x400c095a80002a0077a05400c095a8108020256a0000a810de8000210057a0040480b3e40101202ce90540480b3e40181202d790420480b5e400012051f9000010097e400000009f9054084095a80100306b72,0xc025e80000209d7a0000140b3c80100302c7a00000c145e8018160507a00001018fe400005063720000082dde80000504bb200001012ee40100304b3a000014037480100300d5a000014097c800005025e2,0x2024037e4000000dbf903a030037641380c00dd90180ec037640600200dd9002030037640400c00dd90180a4035640600300d59034030037640005700dd900203c037c400005083f200000020fc80000500773,0x41b7e40000006df9002008037e40080200cf9010008037e40080800df9000038037e4000000ddf900400c035e40080300d79002078037e40d00200df9028008037640081400dd9010050036640a00300d59,0x88015e80000701fba0000e801de80080f0077200e03c01ce80002000df90000f8037e40800200dd900a008037e40280200df1000014037e40000500df100000035fe40081300db9002028037e40000a00df9,0x204c07ec80081101fd200000402fc80000f00bf200000002fc80080f015f200203c057880000f015f200203c1d3c80080f004f200202007fc8000000cffa0001a407ee80003a0457a00203c115c83480f0453a,0x204c05ec80080b015f200202c017c80080b004f201002c017e800808017f200002c077e8058020077a00202c01dc80081e017f200202405fc8000000f3fa00003c107e80000f073f90000001cfe40000f009f9,0x30077a8000290057a00000414de80003b0077a01800801da80080c0077a00002c107e80000b07dfa000000337e80002f005fa00007c017e80800b005da016014017c80000b00bf2016008027e40000b009f9,0x2e06c01de80381b0073a0000003b7e80000c041ea0000d0067c80000c081f90000001a7e800000069f2000000207e40000c00bf2000030027e400813019ba000004167e800000059fa0000041dbe80080c004fa,0x202401fe8040090073a00002406fe80002d0077a01200801da80b8090077a00202401de8048070073a01203401de80001b009f9000020246e80401b005ba00006c076e800017037fa01006c01ce8000480077a,0x4197e800009065fa000000197e800809023da00202416be80000105afa002024013e80080904d7a000098015e80000104d7a00002016ee804009005ba00202004ee80000901dba01200801fa800017013fa,0x8187a8000000b3fa00018001de80d0020077a000050027e400814004fa000020216e804014005ba0020200a6e80001401dba00010801de8008140077a0000042a7e800049013fa00000024fe800009009f9,0x203401dc80000701b7a00001c06ce8000000effa000078027e40000107ffa0000001ffe80081e027ba00207808f68000010aafa002078013e80d010005da034014017c80d002009f9000068027e400002061fa,0x2801da8008020077a002008019e80001c0077a00e00801de80001700f7a00201c01de80381c0073a00e00801ce80001700f3a00201c01ce80380e0073a0a601c01ce8000780077a00006401de8068020077a,0xf801de8080020075a00004001d68028020077a00a00801dc8000050077a00001401dc8010030097900000c025e4000200077a02e008019e8008130073a00204401d680080a0077a00202801da80000a0077a,0x2801fa800802006fa01000801de8000170117a00202001de800007005fa00000403fe80001d00f3a00001c0e6e800007005ba00000403ee80000701dba0000000cfe80000d005fa00000406fc80000801b7a,0x41e7e800000079fa00202008f6800808015fa000004323e800808004fa000008077e80000e0b5fa0001e8077e80000101dfa0000b8027e4000010c6fa0020b8013e800005007f200000c027e400017004fa,0x9e004013e800811004da05e004013e81c001004fa0020f4013e800810004fa0020400136800805004f2002008023e400001008f900000411de800015015fa02a004013e8000000f9fa000020027e400000103fa,0x2014057c800005015f2000004295e800038015fa00000432fe800001041fa0000042efe80002b015fa002044017680e801004fa056004013e800001021da000004027e40084c004fa08e004013e800813004ba,0x54027e400001095fa000004387e800001049fa000004127a8000010fbfa00011c08f68008130239a00004c08e68000010cdfa00204c056e800013015ba0020440576800011015da0000bc057e8000010e7fa,0xf4027e400010009f90000400276400002031d9000014027e400005009f100000821fc40001d009f90000ac027e4000040b1f90000100c76400004051f900001021fc4000230d53a00008c015e80001500bf2,0x56041fa0000002b7e8000000b9f9000008227e40f810005da020008227640001000bda09a014017c80f805005f200004002f480280a005f20000143f7c80001f00bf2]
def pD4 := pageBank2 extraWords 9 267 53 #[0x1800801806a480101800c0356400000006106e40000000509d72000014208167880000a00c0b1c800005006096640000180404b3900001401806a900000a00c0958800005024059e20000281202ce100400c09016348210040480b1a400000042012f20000000300979,0x1401806b880001400c035a400802006018f20040a00200cd901005001006cc801010050036640001401c01b320040a00300d5900003010006e4800068030037440000c00a01ba20040980c00d9900000416006ec8000000b0037640080c004019b20000600e00dc9,0x2822b9000000088025e4000000060e6f2000000050077200000001045fc80000a00822fc40000000a117e20000980a00db900000005036fc8000000081b7e400813004019720000080206cf9002040010066c80100a008033c400808004019f20000080e00df9,0x17804fc80000202c027c400813016009640000081f004f20020400580269001016008023c400001016011e20000400b009f9002020058027900000202c077c80000b006012f20040580200672000004078397880000203c023c40000000219fe40000002207379,0x5c0401b9d00002e01c0dce80000006802be400000013059ba000000008407c800002030023e400000052012f2000008290047a0000001a003b900000000c205e40000c006012d20000002c0077a002030010033500000007c027e400010016013b200005805009f1,0x40480df900001002406ce80000009200ef405c048020066a00000019003bd0000020b4019e80080900400cd4024038020072a00005c048079d00101201c01ce80001901200ef4024068020076a00202406803b900001201c06ce800008036013720000004801dba,0x4048047c8000000c8135e80000004c012f2000008260047a00002004804dc8000000f004ee800808012009740000002d01dba0000040480edd00002e024013a80080900400dd4020048020072a00005c040099d00101002401ce800000032027f40000480d005ea,0x6801018ec800034014027c40000000811bf20000000008df900006802018ec8000000c0027e4000100040c39400001030009e90000002c8027d00003400c025e400001028011f200004014009b90020200a0025d000000108076e80000102803b7400000032023da,0x3401804bc80001a02801d880080d00400ce40000001900f7a00001c06802bd00000201c06dc800007038036740000001900f3a00001c068029d00000201c06cc80000701a03a740000003f027ba0000001f811ed000002078023e40000000411bf20000d010009d9,0x201c010033d0000a001c01ce80000700a00e640000380300939000000038209d00002e01c0e0e80001700e008740000380a0072a00201c0e0031d00100e008018e80001c01c00e740000b80701d3a00201c070039d00002e14c03ce80000000620af20000c8020067a,0x8339d00002602801ce80001101400eb40000980a0072a00004405003a500000a02801d8800001006012f2004098020063a002044010032d001020008019680080500400ce40040100300879000004018043c80000e00c025e40001700e008f40000081c0067a,0x40380edd000000064013e80000001a013f20000080d004f20000000c808bd000010034015e800001010036e4000080050075200a02801003b100002000c0256400002006062b2000028030097900001401804b880000400c21dc400003008062b20000180408771,0x40500ef50000000043ffe800001004039f40000080e0b4fa000004170047c80000200c023e400008006012f20000b8080047a002020010033d00000001c027e40000100e009f40000005000fba00000003804dc80000201c0e2e80000100e009740000001c01dba,0x4088046c80005e004023e400038002011f20000080406ef9000004020587c8000020100c364000010080a1f2000008230047a000054008047c800000000347e400001078009f400404011004da000004040047c800000038027e40000001c187f20000081101dda,0x42f0026d00103e0400134800810004111b200408805004d2002044010046c8000020081bbe4000000040ddf20000083d008f9000004080047c8000020400236400001004061b200000805008f1000004260047c80008e004023e4000010260117200027801008f9,0x885fd000000044127680000002209394000098110159a00004c0280ad90000220140574800000002173f200000811009d9000074008047c800056004023e400001094009f400000824004ea00204c088024d00002604401268000010a4008f400000802088f9,0xa090017880001f020013b200000005031d900013402804f880003e014027c40000000a063a20000280a009f100000042004fc80000008c02dc800000046012f2000000000ebf9]
def pD5 := pageBank2 extraWords 8 84 64 #[0xc80900f3a0000240380d0052a000000008290087900000406003008690000000081f008f10000040800b008d10000040980b008b10000040400b008f100000405803008710000000080208af10020200a00200c990000040a00e00d990000000982c00d990000001600300d590020300100300c490000140181202c61,0xe00d01d3a0000000c80701d3a0000000000508df10000000d005031d100000008030009c900000404014008b9000000008260087900000404009008b900005c040090042a002020048020062a0000000c809004ea0000000c8080133a0000200480d0052a00005c048070042a002024038020062a000064048020066a,0x40100303059000004028030087100000409803008390000040880300859000004018040305900000403803008790000000380309739000004038030083900000406803008710000000c8070047a0000000380d009790000002800701b320000000c8070383a0000000c8070043a0000000380d009390000040381c01a32,0x80e008f90000000080e0c2f9000004040030087900000000807008f900000000807008b90000000080d008f10000000c8080047a0000000400d00979000000028030315900000002803031510000140500300961000000008330383a000000000330153a000000000330152a000000008330043a0000040800300859,0x40f810008d100000408805008d10000000080506ef10000000000506ef100000000805030d10000000084a008f900000000824008e9000000000010e8f900000409811008990000000085200879000000000010e4f900000000823008790000000083c008f900000404011008d9000000000010d0f9000000000010d9f9,0x2824009e100000026805031d10000000280a031d10000000085e008d9]
def pD6 := pageBank2 extraWords 7 8 53 #[0x1412018e080501400c0c50400805006060a2000008330083900201c0184b1c80000e03425ce40c80801200854064048070042a]
namespace CpD6
def R := chunk2 book cuts 159 pD6 (fun _ => none)
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN pD6 i n := chunk2Safe hcuts noNext ok
set_option maxHeartbeats 0 in
theorem c0 : R 0 8 0x700000008c0003800000005a00000071000000000023000070000738018b00000001c00000007b2cd8c4c003e59b189800048403351900cce68bb4918270080640335199cd176923053 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
theorem safe : ∀ i t, pD6 i = some t → ¬Possible full target t := by
  apply pageAfter2
  exact (cs c0)
end CpD6
namespace CpD5
def R := chunk2 book cuts 159 pD5 pD6
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN pD5 i n := chunk2Safe hcuts CpD6.safe ok
set_option maxHeartbeats 0 in
theorem c0 : R 0 16 0xd2880b0c00700a0cb362832058a4cf0669308d001c5860022cc8066a32a9a4cc6b69730800000020000000000100000000be00000021000010000000000000c8e3328c628800000c2100014dcc3518c50180000806108000ba002800039c0039c00000000000c8017d8000380000000300c0008000000000000037398c7298063284653408ce028017b02183b9ca52a83f606607200e00000a57000043800001c0550007380010985300000010e70000000000008025000210000004c613c0000040000420080000000068c19c0c7380e4d210040300001000026800001089a4000040ae = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c16 : R 16 16 0x5f6313a00626000bac4f62931418aec81663309644102fb17d89ecb3627b1818aec816693084000000700000000e0000003800101b8000001c0001c000800700000000d2000014e0000a000000000a0e052800038000004000000000400000002d00a26163457500c400f739ce70b0c8c7c231b8806e2a9b8ac64032dd851801e2c32018b8c806673289a30cf160ec007900c51640317199cca2678b069434c05860078050659b2058a0c526783349846801e2c34599a8c8065534998d6d2e60ec0001dc0739c2c3231b8807c231b8aa6e2b1900cb76150003805864032018b8cce65134619e2c1ec00038aac5568f33798eec51648306e = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c32 : R 32 16 0x211c0000040000020002f200000817310482b3a128e20acd8401002f4120acc00000013e003800001ce700027000000000e0000000022c0e7000003180000000000c000000001e0000000401000710002000000000000000821dd90018b2898003130026ba778563007d00e727414023800b8380403811c0000000166c142898001f00000001c000002f3000000ad00000002801858c4c02f3000000008000000090001c55628b1719bcc5563bb2418348eec62601add114000001340000000e000313028eec45062c32058052602058c4c576172000002fb00002fb000ae63132058c4d496034195cc57603498630000001c5f6000bec0017d805c62e3171807262b31418accb36034986e00059b0000017982801ad80017450000000000000000000000000006c000000000189800313015cc58640b16189ec06830102c6262bb0cb = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c48 : R 48 16 0x459d0500a67482fb45115ce8280823bb00c4ca2601898010c000a18000026000000500000009c300000700000001d80000000a0c4c0000058600000001000000011a0078aac5169033798aac7764830691dd8c4c035ba0000002280000000000002f7388003800000000000001000000015c401000179004000d960039c42100e365818c2006e400acc0c01080006f20839c211dc711802006e4e0000e0000204200007000e0000e015cc62640b709ec068370aec02830ab00000000edc1bb690000003800701c013d8b0c4f60181b88162c3141805061e60000000000000068634300000000001b9804f66a3351805262db15d805061e00001c0039c0001c00380e00b8c5c62e300e4dc40b7004e014186539810b20ace8420acdc460000010001598094093 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c64 : R 64 16 0x1c66518c5128c21630858c056739cca5652b1cc601842c0000000368c4c5f6a52954aca5a50945501421200000046294ca114c5f74a12945294a5114a6518465294218d42058000a5008404010800a0114c001790005294a2014424242008484040d7050000140000000acfc4000000017d80000001c800003c4000000017d8000000180007000e701c0000000380000000d2000000010002000000000200000001cc000210000180010002000020000000002000000028000000002000400000000040000000398d0d402028000180d0dc017d80005ca17dd0626a17d81c000bec00b9c0dd8b0e7400031 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c80 : R 80 4 0x5f60e002f9c031f01ce701c00ff800000008a3008a7c5739c00fc80e700453e7380e64202181c210100370714e61080603739ce651946398c0000c0000c21067 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
theorem safe : ∀ i t, pD5 i = some t → ¬Possible full target t := by
  apply pageAfter2
  exact (appendSafe (appendSafe (cs c0) (appendSafe (cs c16) (cs c32))) (appendSafe (cs c48) (appendSafe (cs c64) (cs c80))))
end CpD5
namespace CpD4
def R := chunk2 book cuts 159 pD4 pD5
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN pD4 i n := chunk2Safe hcuts CpD5.safe ok
set_option maxHeartbeats 0 in
theorem c0 : R 0 16 0x8008000005a600001e001042121080205a60420000084260082d3010840100520000000d1804ac0840004005c0000083330000005000210cc002001e00001fae238000100420084000000b98939000010000100061080726b9c0200006000002690ee6e235b09c64285a68a6c5e636b11320000200800000c7388473800600800110489a02113482a3717ad876b1798a6c85034d1b5892a94c594d4dcdcd4d22d9135373734c65294a5294a5294a3198c59596118c595931b5a210c631ac48564218c6318c2dc0639c4201c9a0201802000001104804d01004001c5936136c8b67732000e9a2a320dac45c002008000080030040000c2209009ae7108073885936172c6e646b217ad34bd6e1b5889800200040012800822109000084000000010a4840200010000120400000420108000822420108421028440100400000039c4201c9ac01104804d6008000084db7172c8664e320c0d34ed6c1b588b10000100001000639c072690806000020134000113484001dc5eb60c0c5a650b4d281906d624ca53189bc226900072108426690a8663294a5294a5294a518cc6118421084618c4d10842107366318c6318c630b1294c594dcd266950cc65294a528c662c91863107366318c17404210840104a0408480200023083b3000000098000004b0004220800e000042100021d10004000400100200857d08630842429c20e910842108420424208423085436304221084210056543110421084201590841084214a210884108210844200ac421210c6087454e130422102121084210213184613a484108421109426290828e800002000400128008221080810840412810842100108000000021490800080000000010800104484145 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c16 : R 16 16 0x800100c20080000040300c639ce6100e179b1c06018c179818420180179b0666400c4d82f30318c01009a060af800000000000000000000000199b8586000000000ec00000033300000000000000000ccc033300000000000000000b8000000000001cc001c00008007800060000000646023002e300184000000000041008639ce0291405002f7388a3194e03a8a5294a5018052812a382a6194a5294a02002f7318e52950e000e7020a8710a82a1c4200a1898e0d4a01685ec3ec07238300000801c3830700000a80072823000e50460178000000001380e40000007200280e0003b6283084202938390e55ab802773a108414510828c210842108220884210842084228870aa296b470281fb70a501ce000004200070ccc0000014001d4a00380003880000000380e001c0600000e188400802008001000000004b00a8a80549000b4c5400001c48385402ae0000460a8a8324540000a804d484210842188421084239c2c3c9210ac84eb210842318e711442108c61066642108c3d6108c2108413e2108421884210842108e7113484eb2105862c32108c61144239c423184d10842308460ccd8421082760001c00f800070000a000e501c0000006b700000014e001c07380e7000012987d00007003e02100007a00109804200000420001472000002c3018f40021e8000fb1030008020800200040000420390032600005c800000e41cc1c403a8e010e882000846666350f6800008461e80042420fb00c0b88400150041c99004003d447008421184210800108095181eb0cb70a8aa108421d6ae3973bd5084210842108a0a8ad1c84210840aa102a8421084205687341570282ae144 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c32 : R 32 16 0x10000100001000639c072690806000020134882401084195b8656c1918e0c5369a2a320dac495000000025100020010442101004128842021084200000840000042d21002108000008400040000002089082b2800002008002198004411084040840410cc08421080080000000210001000000000010800108413520000200800000c73884039340c010002209009a4195b8656c1918bcc53641b5a68a8c45980632801b9814d3002a0e398e439806328ca328c1019459330cca68066183c18c159806ec61982b3d3182c34de398e53982b36318c16db0566c2198662ce83e182c36398b2c60b0cf58c618587a16de9c2c36505862c31898bcd944d161e6b1c2d370b0dcc72a836363282db63066745916d8acd94199b083820052800000000a570000000000000e721ce001c000014a000e03800701540500000002280010800000000d00000000000014751c005000002940000060280000045300b6e80a00000004ac0021000000001a0000000000731c8001800000ca0000030006005b6601800000020a0038000000e500000000a50140038000280000a4dce0014a00000001ec01d8000084000000000280500140001400002930019400056660000006801c0a600946028ca314a5294c2019414998c461006318043466cb031d4c17d90566c60bed82b36294a5298c1598a4d84018c620acd801bb1843180421fa0a18140005ea00a4c001b055821d41618b0c14722991400138384e4141499c8b0e80e50b8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c48 : R 48 16 0x21006000ca50000003000039800000000000005180003000065000600000000c0000c000007308000000000000064000a001c0039c0701c024d806d6e24d805960149b8596e013c315c66314403056668b1598dadc49ba0b2d829360b2d802f85bb9866280c20182b33458accc76e311b052741f5b07d6c015c305c6651946005f606298e73080a3005f03085806300570308580000350007009e0018002106814a500023800000003f601805500e731cc03080010c980600043260000132011c14159b01ca0140002681868b24d8dac9362cb1498b2c04707373000a0a6c7e636b1f98b2c5262bb1b584080000000000fc0c039807300000800000002100000000000000000000001d4000000030002018000180345b86f6023580646c1b5b003f00dac33ec6c5ce7318c21884d1094239cc610842108423184510842108421084610842108410a17d8bedce7318c21884d1094239cc61084210842118c2288421084210842108c248842115484209af6b9c0a31a1b9ce339ce739ca9d73802c314db865609b1b5b8656e149ce8dadca9310b400000005e62008002208842020081798840421084000010000010801080000084000400000001084144 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c64 : R 64 16 0x8052006107017a0038046300eed848c6c271b00a4e74576014d86720140400c2007000bd00013ae0118c03bb61231b08a0c02939d15d805361d40300041a583254e610806107e62fb151b87e62b3165b052641658bec5961d807200003800700004380000000001c0500007004f60151b84f63131418001f70a0c028311d0014a42000210508402350c05000021990000180a5280a518c0200840420018c021000000069184d9c4206005420080379004019d4470084200000118c012442100001241ba80000000800100003788420209408108084210800002100000108010000010a48400800000043d21050c00000000008020080155b85c601458072641459006f00aac3008020000200007380c2100e16d818c20d2c80b10100020fcdc3f31798a6d832320dac5e62a312a420000118200800169800433108404084040b4c0842108008000300001084008000000000084000822420a8a0020000020002d300006710842108080205a6042108000400000003000010a480000840108254000000441c000000000000000020080000040004f6e1bd8c4c5560005c828b00a8c02ab11d00000200002008001000155b8ab641458000f200ce01458055619620018ca00bec6028c0310e731820000c601842c0000ca302eccc03194015d8c21a300c539cc300cc6000003080610b0c60000ca30370cc06b40631843c6018a739803198c201842c3180c0308580000000d6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c80 : R 80 16 0xd0d434316180586014189ec79628313d8a4c50635b0ab161814e04f8b0c140211694a5294a521413d8bad148174141d0a7644b141d06b7431988a88042380080196200081624b1730962413dd88aadc51b60c8c828bb1151d05561fc0021c8077009721082c314590556e28db0aa641ddf05162ab2dd869080423800801803b0004069011c41a190626413d8b0c556e28db064641458b0c547415588e3a0c63058621898004010626e610586313155904f6e28db0de64145914c54741558840b0dcc021c8400008f711841858c4c5564145b91e6c37990a2628b145d05561ec0770097023d00739d083807771ded0403e09edc55370d6f87f320196ec39c686e1b18100eb84007f7386c60739c04b81c0730b85864637158dc28361231b8526e3c18a0c53627234300d0ddc01fc6260478058628313d8a0c4f62931ad8a2c506198d204320313021c003f8aac7762ab28d8c8c5563cb241859010e30b0000772398aaca363231558d6d15648309b1899382c31858058646b13d8dac4f63231b58dac7961562c3000fe03b8b0c14a0014a0014422d2948504f62eba0a0d14817429d912c50741add0c66248a501001b42394d7380e2814e700a615711453aa80a455000051ca835e1483a0e541c8b54380e175c1286e3cdb8526e48dce8a2e829b0ca = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c96 : R 96 16 0x185814c20a8a0100cf2018e5132144c04203442282c6a5298c522908422a8aa07e8804041c00400c008043923884209ec58628345151b84f6c149906b74141878000800002000400019e21080825000021000001080408404210840040000042d2100200000010206420a4000000000200802005c60145b85c601c9905064033c02830bb52908031d08e209788e2808e206b7ce2985484214043729154842a8a395076a2828d150801c8380391a19c9c9c8b0c5d62c313da28a8ce4506722931618d6ce4d36224002ddc2e3171a60c5c6393141818e28308183916a2fb82108441c869185a0e5c5d38200dc5d370a4d02839d1458a0c5361ef01a1bb9c17d974cba68032e98c0c50628b14184b100af271c05f908420b0c4f7c14590806e13db0aa641ad900cb761a4057816e0161900c51640317199cca2628b3c584b3b805f816e8721ce841c04fb8ef7c13da0806e2a9b86b7c3f9900cb761c481a1b9a41d708014ee7386c6e7017e070185ce70b0c8c6e2b1b0918dc28370a4dc7831418a6c4bc6863437700a7189816e01618a0c4f627b1418a4c6b628b14186389a408640586057800a700a0c4f63cb14189ec52635b14185e015e2c3027c4013da2ac80627b2a9900c6b640309b = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c112 : R 112 16 0x1c0000400000e22801c000000039c00380039f80150c337340e002f8ae338031b80e0d4c80e01dfc31b80229f01ce701c039f80000000fc00000e001c000000039c07000000000000000800000003002f80000000000000000000003a0000000000000000073800000080000000000000000040000c0009780000001c0700001000000c6003800000007380000000002e400000001dd8014e00000000200000e701ca4000000000000000000000003180000043000070000538015e00042300f2f84231618a4f806f807d605558658000070867c000000039ce7000e01be000000e00741c00d4c00000000003a4000001c0701ce004f60145f04f60181f0507c1dd8050616a00000000280e000000040000042738016dd20000000000000000000037dce7014e45140a01aee711c0751caa53280a529ce02a4c0000a9067a94a52808035d087318e03b8a5280e7700a2d5238e50ccd4e028b540001472a0fb70142e3171ab6c5c60178a0c0d714183cc1cea583a0e5410e45ad2b9ce175c0516e355b8526e15dce8a2e945361c5073b9ca551aacd5698b355804e2bb1458a0c23d8c6018c63008a8ac7000e0300c6000c6398c609ed14546313141b84f6c149b06b68a28311e = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c128 : R 128 16 0x3bb000000027e0a03835b04bc0087d18400000000000000800000840000000000000000096800000000000000001ce000000000000001b1800013d8e0c4f60529806d645b2358146623400000000c2c626017980001598080159808d644b2ad8072601b58c2c6d630b04fc036b119021004000084058600026e0e300000e301fc0000055601dd8c4c5160e3381806462ab1558090626609b8c4c003bd11680451a1a34c5167031918aac556097920c30c03431b180000001c1a1800000c4c000032c0000000cb161808d6013d8b0c6d60cb3818064601b58c4c6d62aa0000008f8000838000001fe00000000b0c1f22b3a006860049c000005d63132058c4c4f601498050628315d80c662e000210000000042000023e0000008b80000000f701fc00000000000000a0c059b205902c02931418aec06931590001170000017980077159a2800000acc5b600000000acc5b6000056601a98148640b2058052601418c2c50630b043c063318c0006c63ab00000000000005e600020e00000000002f3000000006262c3000000000283009ec81640b00a4c040b2058aec6080ff03dc5660189d11f28b4089fc890c14185c008058f38005889ec5d644b13d912ca7644b141912c57644b205844cc6630200000043800000007000e009ec58628300a8dc27b00c0dc28300a0c36c000000e70000000000000c009ec62628300a8dc27b00c0d828300a0c3805f6073002a1144010040000023980222908400004a0558000003800000007380e001c1c1800000040e000efe020001801946e029b34a2b8ca03806f901c1c1f0c6e73940729c0000000387bc0d5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c144 : R 144 16 0x26e420008f00c4c55628b1718e4c5160ab8a2c55614c0000000000007100b107c8c2c0003800049c02ebb1141914c4f60149912c576014580506240e0000e0380000dcc1c161f38e05881c00705b6e0268d4c5e632b22d8cac5e62931798a6c8662cb4d1b58a738000380040002db252b18000a3a108073881ad839c053dd00205a600000000bccb5c34b0010000000043c0025c3a0000d2e55c34b1a7800007000e0000004210841100400e1500a800003802b316d8b4cef7013d8b4c5262d31418b4c8c628314d8ac820c0000d0c000023e0611b1ce8d4dc003081ce1a9b802c3038000387062eb1c1918c706a6b1c18a4c5062bb1418a6c5e4686000380000008b839c7012ee1a9f01c0386a6070d4c00001c01598f6c5a627b13d89ec5a62931698a0c5a65631418a6c6200000000000000001ce000000000000034b0400016d80000004f633313d8052633315d80fe6014189d8000000008f80566000002b31618000700008380ae645313d914c4f6034195cc57601458050625c0000000022e0478acc0000acc0070acc02b30005e601718b8c5c601c98c2c50630b051c028b00a0c4fc16ae0f18d4c566e7200803908185b9c003fdc2eb709edc29370aee745161e31458a0c5362437a8442f508001eee9d1a9f1dc1a9827585d3b3a09d04e8b0c4f73a5639d13d8b0c5273a2bb9d2318a0c5362b034308df38003dc5662b3b118989ec4f627b1818aec51628b14186701846c60618000c2363030f0009d74e800023180ac6c228361231805273a2bb00a6c43400000000000000000000002100000000400000000000000000002000000000000000004600000008704dc008b80566000acc02ab171956c03931858aac6163bb00a2c0483102 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c160 : R 160 16 0x6c60000001d580000033e0cb8000069c0000000c780000001c2e0000000000001c0141804f640b2058052640b15d805063140000007390e70019f0000003800001c0700027b70dec030370a2c5862ab00a8c02ab111000000398e70000000000300c0000c0300013db86f60181b051631315580546015588680000000000000001c03b0000760065c000000000000000034b0000013d80ec6f601918fec556033d805562ac000000000000000070b0c00000000000000000000001a58000009ec7f637b00c8c7f62ab019ec02ab14520000200800000e771dc0705b60b100d0c000588d8c1c16d8bcc6563331958ccc6463332358ccc8d62f333d8ae81080000c000882000004a10000100000000010800388000000000800000000000107001c0001ce0031e0001c00380e000556e2ad80726e145b816f00a2c02ab0ec039c0001800000c0018060002ab7156c039360a2d80b380516015586cb9810b20acc82b37118020082b31899c2dc55b60e4c863b2030e30b31dd0e161f4e62090566e20acd840110482b316191adc55b60e4c58646b20dac80bb8c2c6d6200e6208861742508470c2dce2100c2030ec01017f20080000030b0110417718580802209046dc0b78000b3810504020007774a500e710a260055c14703a8e200803380000007e0002bffa400084000000027e020008222418e20100021dc1dd82ae8401c840840e71c19381080721081ada000e210843a08038b5c000012f03b1003a55c2ae4700009bb9ce201ce7380977381c7380e1618a2f828b709edc29370aadc3bb1558a6c44c00000000108000080000002000ae3209edc27b029cc828b0236c02ab0e2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c176 : R 176 16 0x406868bce005f62fb05889ec4f699313d8c0c57628b14185c00000001cf0015e017d805f60171805162e3171807262b31418acc776014187a00001dd8000003ae0a038e00080000000003835ba228000000000000010000018c000000000025c000000189800000b0c0000bec0400bec02e300dac8962e300e4c02831598a0c5660eb88b0108020008403e60073c1c600014e000055601dd87cc517da71b00c8c5562ab0120c4341cf1898009f45a0117b51a628b38d8c8c5562ab071c906172004d8d8c000001c04d800018980000658000161808d6013d826c6d7da70300c8c036b1898dac4bc842108421084631ce211ce16db184231841a59382c321e4dc79360c8c5e629b225ec5e62a312a410738e23b8c030834be701c211cdc32b60c8c58646be11ac80d7f0cf61ce4210842108420b4c84061c8423184211ce169b9c4710842118c6308c21490216421094185902764212841d99082d04000040005a60002fe0010842108e0385a607018c000802100020b4c002101bf06dc8460ecc0000000149101050404185908820bb9088710616e738806118c0101bf2209104401858000201048007061602008824210568842108405dc84210842199084631ce2108e710cc8e2118c2108c6118406dc842035e4e0c2c882411210844d2105a08000000200034b001040c21084211c070d2c0e01080011841d9800000004000834b211046d60009b90040008000bcc00057c84200042100e17981c4710806300020000010800000420000013f4840004e48000080010001a59084001040c2108070d2c8e2100e0108000004fd2100000000010002100012e = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c192 : R 192 16 0x1c01d8c2c0005889ec4f628b13d8c0c57628b14184f706863433280613d89ec54627b1818aec20714184e000034e8b8c5162e31c98a0c1ff1458a0c216d482fb9d1718a2c5c63933f18a2c1f714184580000001405004000000180000000001800000009b000000000000eec14003de0000800008513003ce0077c00000000000400000003ae0300001242010043b83bb07bd08039081039c70e0e04239081ada39c42108401c5ae00000e381d8801c093709c91c0e7b9c4739c05fbb8e73858628be0a2dc90370a4dc2ab70eec55629b0eb073c8002dc6262ab1458b8c72628b07bc5162ab09c7180800100f3a100409004711c03b10039020738e0c9c0c60390807108421d0038b5c0001c72e134018001718a2c5c62e31c98a0c1e714183e800000008b000000000000038818580007005d60145d88a0ce44f60149912c576014188a0002db70000700080001df4210025e00002540002db000970e8039c4039c4e5ba004000000f6cb5c2a0400000006a72ae1cd8c8000000008a00005f6000002fb0000e015cc028b3913d8c4c4f6034195cc5760141884000000002fb00bec0017d81c017d805c604c18b8c5c601c98acc5062b3077c0283107802d45f70741ca839c8020030b7380e175c0516e13db8526e15dce8a2c50629b100 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c208 : R 208 16 0x3823f70bac0420652d2d28021700000b3b0000300e7300e217300c210008400219300c60000000864c1510000a50280052d28000002800000003000000012e00046e00294000084002045e0001080000c0008020004000000000400000007b0acc566a52954aca5a50940181e2a5194aa00d4a6050868400000000d4300c630800000000c00280030140500000000400004000000050000a500840435298042002800af9000000c60014a02946518c051080840000020006918c00108980000000003500000800000000014a028c050000000000000401000000000103d4000000001000010002008017180516e1718072641419022700a0c35000d00020002270014a00000000061ed80004200003000200060014000000000800000011a5294a5294a5294107a84a0294ee70706e1de280a4294a5294a3294e738566e0729c7700e10acc1c1cd8a48d0d4021802e31718a2c5c6393141843e28308f1a1b9801718b8c5162e31c98a0c217141842843e0f15042e8a281407fc801b068037e2a083cc0503de01b501ae063a8036a011c0a457000051c89e39084181c1c183fe84210802048e71c0ab8390812384bc42108401ce77abb887027780040c6a3b95c284e719dc1c183eee739ce2388ae71c0ab439ce53b82dbe21c88398e73bd5ce701cf93bc7028ee5709b22b861634303000b113d89ec51627b1818aec5162830ab = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c224 : R 224 16 0x39ce631cc6300c159988c56663b7188d839360fad8143908fac325c6631441599a2c56697b72a8e86fb60a4d86fb604fe15aa650946328ca314a5294c231941499184318cc21a33658170e7398c7318063056649b1598dadc49b60e4c5662cb60b2d813b86739ce652b2958017d818c739cc6018c0a1d80610b1800000c2109dc0c2160760acc566a52954aca5a509400bec1e265294a050d4a0284342000035026f018c60ff52994a508635294a294a518ca5294a610c6332946529421284118c6a04ce6350c63084485f6017da85f6417d994a0505664078800a15980ca17d80c8a400006450e65300ca1286051946294a52984032802f80006118ca00ae03109880000d40ec17d8bed4a530287a6c9086a194a6505660c3929b263294a5294a3198465027f3109a54210c62331a863d30aa800a5008404010800a002fe4000c8a00000a518c65014a028840420080018c4212f98c4200108980bec5f6a529813b8bef4421826f304cea5305f62b317d8acc177218ca5294a528c660acc05f610c426097cda210da348c2db30ca000000002b300000095c00000845b000060000000bec00000018c0528000108002b3093c00159848e00000000acfc4000000017d800000039c000047ee175800f6042a8a0294000016f700005014a5280a529407000027800a035a80e700000014eaa14e000002100acc005500a0000a00000001c00000009c = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c240 : R 240 16 0x101a1a2f0060284f627b15189ec6062bb21d8a0c26c000011400000000011515c7200000000000009ec03cb4513d806062b31418acc506014188f80000000000000022800000000001151400000000000013d807968a27b00a4c5062bb00a0c4940e001ce0000e00000039ce0000003800701c013d80546e13d80606e1418acc506014188bb80a0380e1a580016e5380e739c32b2298a8dc32b70c0c5662cb70b2c8a62cb0fb6018003069601a1b9ce6300c631832b1598a8dc32b60c0c5662cb60b2c5662cb1000000e7000060180032800000c00000000000000a60080000040000000039800039c06000ca500180001800000060000039800000003000000000da00340500001598000000c000000019400180000004000000060800c0000a0300000006a5000000180020000010000000164600b8c5c628b1718e4c50612b8a0c1cc00003c40000bec02fb00bec02e300a2c5c62e300e4c566283159849e0141879800e0380e0000e0380e00b8c028b70b8c039370a0dc11f80506194073800039c070000739ce7380e039c073800701c07385a628b70b8dca2b70a0dc2eba534d893000000000200002000401002e300a2dc2e300e4c82832046e014186a29942500ca300c5294a530803198ca0a4cc620000300000334c0cb = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c256 : R 256 11 0xbec1ce018f80e73801a1f06c600b195f0797c195914c5262b3165f0597c0a7c3f4cc6319409fd8c031d1820b629ce63094610b18c610b1946518192001806300043230294060188425f0000a0005f68a006fc8021001ce00294a529405294051090909080010908084840100c0108cb1b82fb005f0017c5719ce7029f2738077f38453e739ce09cf814bf02b7c45e703f4cc60acc05f6318c4de32c58a7398c210b0858c63165946518c0ca318c631825f3189d6632946cb0a5cd960db918b2a5294a52c851e462cb081dfa210c4d6884e101afe7384539c4631840a3c842689a2105b7a26834c0000000e7000000000739c0000000000008000000031800000320002000020080038000268084031ce2100c01083732106569a2a370cad829316d8a6c82cb12200095000004000800089c421010000042100000108040842021084200210000010b4840004000000203cc8415c0180383318080180c118400080600f6c421000202000000454310800000840204810808421080004200000210001080000000000841a8 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
theorem safe : ∀ i t, pD4 i = some t → ¬Possible full target t := by
  apply pageAfter2
  exact (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (cs c16)) (appendSafe (cs c32) (cs c48))) (appendSafe (appendSafe (cs c64) (cs c80)) (appendSafe (cs c96) (cs c112)))) (appendSafe (appendSafe (appendSafe (cs c128) (cs c144)) (appendSafe (cs c160) (cs c176))) (appendSafe (appendSafe (cs c192) (cs c208)) (appendSafe (cs c224) (appendSafe (cs c240) (cs c256))))))
end CpD4
namespace CpD3
def R := chunk2 book cuts 159 pD3 pD4
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN pD3 i n := chunk2Safe hcuts CpD4.safe ok
set_option maxHeartbeats 0 in
theorem c0 : R 0 16 0x210000004a002088420210842108412a10212000230852b0000010980c12c001088201b880200043a210844007d043b60c0c835b25281a0942c42ab1db421080000010040c02c0000084000200840000000210212100420420000010800009ec027b40dec06b310aac02a300a6c609084200000018058000010800000000001084842100420420000010800100421005760375a087603fd80546014d885562fa4211082108401588422210c61304b50750842108420422108c20ecd8c108842100563b311042100ac800b8e8a8d07eb61f6c835b0158a6c42831cd26016421080100c11040200176420108000441080005da1006080207108109081080010886432190c0e62a341c4d830310a0c17629b1ac210884108210884015a10c6087444c12d41d4204242108420422108c20ecd8c10844210802b1d9908e63a2a341c4d830310a0c800780ac536386843182251003e2118c6b6b421087444733190812042318c842042120c613042318cc3192f5a1084c3185a1084610842318c6d005e2309544210842d18c61084211882d0a60c98c6b6b421d005cc6428c63410a120c6318c326419eb42618c6318da009cc65510842d18c6108c615206016421080480c118460480aa2109080004011bac4200042101cc46430190812042420421210610042000421300610042100421084212a80c4108421187a90842004030441003e210858c6300200444210840109ed081204242308408424210840802163000084260180208021084015d884216302b0ad8c63021084402202084210844001c8e2d6b590842084230441002e2108442131442108441190d08b5856162d6b5ad64204810908108484210813042630421308c21058a2108441ad884210842c525084108421088007919980641802308421180aa210842008424200010042bb1080010840731190c180590812042420421210842040108001084c04804100421084aa090082118c3d46318c6308c2108463684210842108c8431822510d6c42d68d83184210e8800f4204810908320c61084813042d68d2348c61084c16842108caa691a4630842d0fd18c6318c611846368421214c1925001c5ad1b063214812146418cc16b4691a46368465531a46918c27c4c02c842100201802001764201080000005d88424200c071084204200042108835b2280c0e62a341fad87db05d8a6c428318942000108400128080420421210842104a8408420008c20ecc000004210304b1080200440020a6d056b6138c450b20a6c94536822ab1a8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c16 : R 16 16 0x420001084200094004110848408424209508421081084000000010a48410042100000609600082242108268011d832310d6c945468229b20aac729080004210008202010810848421084210810840011841d98000008021087400211040672581800082a3410ed876b1140c82a34114d928aac7014a62ca6e6a680ae43194a5294a3198b2c218da218c6320acc36a2c9ac936c05f3b9805e0139859627a8408424210842095084204210004610a860000000080210042060960008441015c421000001000220b26c26d8801f2104c945468229b20aac70d08000401080000000108484084840108421081080000000000420001805800000027b40dec06b310aec02a300a6c02ab18242042420084210842102100000000000002108420000000300b00000000040dec04db11bac027b0168c027b009ec5b8c6318c6318c2308c6d0842318c64214a0300320251081a068d8360c63190a4090a320c64214a00800348d23180c00c8046018747442348d23181a068c6b58c6318820c6318c6318c65294a5294a62cb08c59d133537349e643186d45eb592f18b2cb662a32818e2c596272841082108840159083a840848421084210211084610766c63182108842100564f325898a0e911368389b060621519054602b4498e8a0c6ccc6318c6318c662ca6e6a6809e45298b2c2295a2294a518b264eb2f5ac972c8d646b2f598ad42cb13a318c6308c231b42108c660c92808e2d68d83194860b5a348d231948d08caa6408d2348c6520d03184f80010840012800828408420008c20ecc00001081004240818258002110404f4210800108421042c9b0b96221d900472521da095ad02ab1b2318c6318c63194a4dcd4d00fc8b2c5294a52b44596308626da10cbc6a2e58a4c9c63032e1ac8b2c4e9081084001280082000842421084209508420401098206096000844100fc840100520000000109b682e5886064191929dad049c6c1558d798c6318c6318c6318c63294c626f089a400dc8421099a41d9a94a5294a5294a531846108421184d10842106e6600bc8662a3517ad83031658a6c734c6318c6318c65298b29b9a4cd1d9a94a5294c5923083733004e38b281a8c56b25c3165942c5962cb142 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c32 : R 32 16 0x6180c4d84430084e4220c6328ca30546518c61983fb02988ac6298a631140c030e5946518c9488c3d64a4c630f492929ca6294c6118ca0a4c8c25191ac1e8641106318261eb0cc1d5a203e36406363e315214c42c88410203122084420c1099410854132421524c3d15072002a2a2a2a38b058421515169817e0102401505012010b48021800200000021402a2a0c0ae09600b4c800000e5120e20055c000082ac151501182a00005403f60700550a42908109084081200a81c090008421064210800000721080209d6842108000004210842108421004210872108421001500d31088420421084211087a421088408706227588442105442150558c12042421081090842047a21084c10842248843d02dc84212521084210986ac1cf2110811842108442011e4211081128864621085a6201fc442105682c36304810842421084210816842109821084210892210886057908424a4c0f5b077805a0157014e840054f409f3d025c0010856631b00a47b23594800200863d1498004023c1294a5294a4039000f464643d000ee494a5272887ae24a5294a5291243d391eca52248f65294a41ab9133b882a2ae15154210852108438e5ce8140aa07c6840848154010e815242a2b415a1aba484211846108421141515a3908421104210840aa108436a10840aa1084211415710c210227588441510887a4614890212104d31090842047a2108452210a82a52c10842108a4d582548408646210807f1105a6401dc8c2912042120484134d084204222108452210842150fa652c290b9b050c0400a801400a8e0c00161825294a4040a8a8002a603a584200c6e8290ac8d65200a8a8302b8a58031ba4a5294a82b48529294a5294a521594a521594a5290f9c202308f56212102110f48c1405810908808428421010a521084235108484210210854356092000e70252910ad82db62c8182db60242db948002025294a4c219802301224a52901d294885606100c2485b7294a52731446124e94a5294883d394a4493243d394a4c948864c6318c6318c6318c63194a62ca6a6e6e6a68bcc89a9b9b9aa5294a5294a5294c62cacb08c62caceb442768b6c84300be2f3165a88d6b22931658b2c770c6318c6318c65298b29a0379137354a5294a6118b2333218ee638b2d9a88d6b24e314d942c5962cb14220000200800000c73884039340c010002209009a4015dc027b003f17980de400dd3406711c = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c48 : R 48 16 0xa180c0094a5290246a004fc000000094a5290000938252948d294a4004a5200000948000025291ed2929480a0025291eca5294852729025216d80f40094a5294888000a025294a46a09b825291a5294802b2948d407bba4a40c02d2948d69494a880425291aca5294a46b2950d40294a5217a00148528006000293d080004dc0061806518c63006066018c6318c021000060000a5194a52804318c031e8000149918031802db318c694800d00738005025e001080727a0080093808540878084090b001dec30acc0000b8c042a5380e7530ca52b4a50084042c023cd2349808f834021d0a4c1a6305c602134b408b98c0219481ad681a2463294a52948043d4a70183ae1d709463595600e8eb8666e0314870eb9565587475c85380df7220a80b0d0a529c85294e50ab8526e42943131c1a94a500b4036e1fc0328e0c16b6016b011e80005a000a8b0d0000a8005a6651ed8000503740087a80a003741293280f41076025203280f4129014000000029f4006b9ca80a03e800720000526e390000da024cb5ac85183bd5c333721c616181c083b8636ef5422d6b5ad65145ad651c5ad6b5ad6b5908843d40cf422031b4221018de11018da10a2a3083bd502a8021dd2f5952831b35772d052744386362a27b422921618cce831ba1abbd652a72bbd4bbad6a09ae05b4199d287b431a924ed6b5ad61f1dad6b5ad6a42148521444214a1ad296b5a94a1ad054950f4551000100c1004000ccc0003bc0403108639026210c721c333439080300c130403f80042963183e3030033303003230004c6304f621030c199800c6116c0ff21183e30300520000940c0208184b2002144000000520001366000c6c0f7008180000001eec000148000003f400001de00000000000003f4000018ee6000000000e100000000ee00000000000191800c009ec0000000000000004400269030636010b1602110001800518200280030cc1ed8000dd030000001baa60252200f640600f4129000000000701c00100000a4c8c00013201bc3000000000020740060003a00004031ac3b600066600307400062c000000e52000b000587204802c315003809114c0383e005412900035ea528ca329485290a4294073a94e738750a037dce4294a853832c73902528c654150769c33342108521085795042908531c86214a5287f64f35294a948642a6c1fd016820e179b89e600420a7d478101858c6c0891ec8d652501463d329800a7d5280e70295254a40050f54fa06b800c774a52938646e3d94a529494a529f5ca5494a94a5274a529483a7224c813ae108420293801be33339035c54b61086210033e1084210842108409f70842108421084210878e46362a5a2a1db2d18070c8e04f3428c1c8710adc063b9ce27da04ec407c6e1180f8d084214508813ed104220534439142a594b8a4386e16c = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c64 : R 64 16 0x8400000128842001050842094421210842100008420008c2192c001084206084a000802000844105fc847340ded83232515188556405dd04536398000b6dc00010363421080006e6842000461184210840012a0a214508420072802108400084005e62eb0018a2c63627b18d8a4d028340a0e545363a08400021080017980044142108420424205e6840004608400000210840c105e600108820b38802000847340ded8323202de2155916c5468229b1c97380060082db202ce020b6c80000800100421004200000308e2108070b6c042008000bcc5364195b8656c191906d641b58bcc54633ee00008179a10840002db0005b60a21450842012a8021084000002100002548b62eb18d89ec63629340a0d02830018a2e545363296659900012c02db6000c303000005a60025dad6b5ad6b0cced6b586678b5ad6b5ad6034c20e841c884010734c200025b0545a605f82404b90ad05a66a001180526003182d31513d80096090c2c5e62a2d3a1a800972900046002596b2a085414a52948528ca5294a52948801d0801c852a16040031b84108841088211082208442007210a5294a728d40e00c8c086390852943335294a52a520048c0e203318c6318c6319863023e6318ca5318c1d630863185682c360b4d8c5214a528c63294a5294a630826698293318cc23184218c630bcc7166318c6330659b2c60fa98c636b46618da045cc660acc03ac30c4f4453185b14a428ca5294a0318c1858a4d84318cc30bcf5ad334293d08616c057d806688c218c6318c6010eb5ad3183f46318c6318c63022e6330c63194a63186cb17d914d8c218c61c1b0866c6294a5294a518c65294a5318c149b184218c6319861c5b08c055d8c63084318c63198b24006019463007b6630246018c016d98c02150c4c04201ed830313b008b6c068038300bcc042a5387f6a40c4e0a6295a1c1a940210488654a0bccd4042c221835ad00874293d6b42a0bce86a0219481ad318443010835ad034c592c530e0cca31984eb30b6ccc3198b2a1c1b165649d62d31c18bcc0ff62c8e2d8b2a5389e6a1c1a98a531658b2b229362cb00af2a5b16414f62cb0656c591e000100000d58200006024a0540000f8c4000300b21c8122884020010809201084013242102403d13400000000006b00009a30028e0400003018000035a80a52940035800a04bc0a5014a000006b501f40000000000000000a501f54e5280a500000000a70000000a4c007004f60000000958004a60001c0a380002100060600000004fc0021000841a01b5a9000000084000000000000185a8e4122000ace409005667a0000526c00b6c566090acc02db15980f4129001a010f000c000840303d001a3024000050602100b0c042018d80031b03dd80c0b0ec0000636021010b8636e63902c38034e910108085831b0488654a0c6cd41a0681a669831b010825a2a5e966831ba1a8086520681a297 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c80 : R 80 16 0xe0394e501c373700007000e0394e039c0039c0001ce039c07394e7380e701c2db165b86562db151b8656e149b8596e1658ca800e701837362c81837360000602529318c0318003a5203180632526398c64a529485b62cb60cac5b62a370cae429360b2d82cb19b02683354a5294a00dcd8b201b9eb40218c6318c6318c63194a0001da016d914a5294a503b4f404d1242db165986562db151a86562db1498b6c5962cb1658f690842108431084248847398c2269017f212c7b484231845108e710846108c61084d10832b1698a8dc32b60a4c82cb1698a6c82cb19f318c6318c63194a62ca6e6a682ce45294a5298b2c268861958e2c546a195ac8a4c59629b1658b2c4e80c7c739ce6318cd1344010842109a010849100416d90009b7388e7100493056632b20cac5662a370cad830320b2c82cb1598b2c6700070dcc001b9835a000040008404d009a00068600006c6400b0c0e711c2c301002c316d8b2c5b632b16d8a8c5a632b16d8a4c5b62cb3a58b2c720842108421084210927398c210842139c63084211ce210846308a0b2a58a8dc32b60c0c8ab320b2c7f629b156b1ed739cc63086213447398c21084210846308a21084210842488421084169a3ac5a636b7126d839320b2c80cf905962f62fb17db9ce631843109a239cc61084210842118c228842108421084210922109368eb3a58dadc49b60e4c82cb20b2c80cb8c50d0c1dae729ca1a1b88e201ce729ce938136e063c8e201ce7394e73858629b70cac13632b04d8dadc32b70a4dc2cb70b2c615cf2f28421ce71ad40843b9418f4210ea2048121084228f2f2840ced02420677042108472ba54a210ea2108152cf2f28409ec5d6f228b409ec63629318d8a2d02bbe514d90f8002db7000040d8d08420001b9a10800118461084210004a828819da108400e500421080010800bcc5d60031458c6c4f631b149a05068141ca8a6c7550800000169884200088284210842102d3109080008c000420001820b4c42108002110417f1084000802211cd037b60c8c80c38fec5462155a08a6c761ce0018020d8c80bf800020d8c802000401084000042000c2388070d4c84010800008021070629b20cadc32b60c8c836b1698a8c836b1ae7000040b4d080005b684000353051033b4210804aa0084000840008420009542003fb1758c6c4f631b149a0506003145a05072a29b1a8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c96 : R 96 16 0x5014000000000000000a000000001ef00000db0000000000500007380070000165807e60151836c7e60165805262cb15d8ca00002100084000001a0035a900000000e3924802fb3d90003f300fcc02a31858fcc02cb00a4c5662cb1598b2c58406018000018030000000000014c7124061ec80c3d00a6c03f300a8dc3f300b2c029360b2d80fb89b800e07bc003000420d0000df80000001a76005f605500e7318e030809501e703012603be49b3458dac6d649b24d908b2c845262cb16583ae0e78e6037e0a30545782aaa5068627b13d8a2c4f62831498a0c1c714d86600000280a0000723730000a0001bf04a409001b760000500072e00a6c03f3391f9806d6723f300b2c02931658aec5b4568ea3000dbb856d4a0280a5110a4294a3802a0a5112e4a94a52547525413d8bac5451741bdd05074149d0576763145d05363220000000001a74398c70000008000019400000032800000003002d30008e6e1bd805560191b0516c06bc02a300a6c5bc00000002900000000000000000000000000034e0000000000e600000008000000000029b00fcc7e637b011ac03231b58dac02a319e00000010000306e600000c7324090000010029b00fcd82cb00a8dc3f300b2c029360b2c46868607298a6318c1a5814c6300c030e58c94992629cc20b0c536c1f9a28a8d82cb70fce82cb60a4d835b14e010040000410304000037303cbc800010b4c4f2600bcc80001ce422c1c40228259340100079b1040b3cbc800417989ede451627b13d8bcc5262f31458a0c50602314d90a90800080470084b621044111d0221c02124c2024f2413dbc8a2dc27b60a4c828320a0c58628b0118a6c5248442084118421084211084d033e21090863042f31030e210842d688003211081204210908421081304210b5a248841088aa21684210892248841ce318c6318c2118c6d0842429838321982de2d68d83190a4090a320c660b5a348c6d08caa211a463184f88442084118421084210884268197108484318225102ee21084216b4400190884090210842421084204c1084216b4491244208445510b4211092248841e2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c112 : R 112 16 0x70a8aa108421ce1575ab8e5084210843a8842282a2a84210840aa102a840aa10e97ad1c734a1c89ec5d62a28b409ed02bb15021c63628b3914d8e6a1000000210800091d082542042421084200010840c1054001080023086a00084001082db1d5904f6813d928a8d832310aac81278aac536374002100003000000029000033b00800000000002470000000000038800000000000000000000001002ab009ec7b627b00a8c03231458a2c02ab1c94210001182108001a58002f34210842042420696840004230766210840c10696001082f308fc420000c008400108e681bd9023760c8c42ab1998a8c8b629b1f4420421000400069600043e2109084210840d2d08100400108000180010696021000211cd037b10aad803f9022f1998a8c5568e319c02100010227008400300020cec4000082f3000002043e00388e00004010000008000aac027b70dec828b000ee41458054601558cc80000000015058000000004055c2a00009204802b40480000242b300d4c027b024ac546f601418052630b1418c2c516014d8c6014000000040000220e73808929407524000240009ec05ab70dec028300c8dc283710ec029b12b00180001800304090000a0000050e66c062960000e731c8a401403280152800019400a9413d89ec6362a3a09ee8303a0a0e8283a0a6c6b800021006080000000031d2032926006e60141804f60151b84f60149b0506c07fc029b1161000c6501e705180154398e6080c6518c0328b2c13d8c2c546e13dd0506c149b0506c085e829b1343300c6501df21a3002aa731c60198c0308031a8ca01941a9b084630b151b8846c149d07d6c1f5b020fa0a6c568cc06b40610f1801a1a9cc700c66308031a8c590300c60d4d832b1858a8dc32b21165b052630b14db0596c081c590006000600dcc00d025a0006860210668000ed00b4d805506c6073bb5cc048c6a2c808584048868066b42d31958b4c546333195908b2c845262d314d8b2c5963f266018cd03aec6509475801598188731ce6304031a8c085c0c21618c063020fd680c19600000334103835ad0ad000c000c007fc00d00140001f7d039eca5000e3809403a00001af600000305408a0ccc032e6034ea3054042c1024432650c60301ad02433260c834000012d4b5a203 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c128 : R 128 16 0x294042088001040000070000006864c02f584013b800014580776c22ab6113d805262c315580516014d8a842101cdc20007100004ee004210c42108414510802100421019da110862100200000008002544f62eb809ee028318d8a4c6362bb61145ca8a6c72418058001081004800040020080a00000000039b000000000000000001ce000000000000a0c027b00a8dd44f601498b4c576014d8cf80802008000002a400000151500a92c00006962a003890039c2a0150008090a8009600648b4c4f62a28b1513d8aaaec540bf1698a2f251c637c421084210c421084211ce1a1e4906e64415908c610847388a2118c210833b2118c6108461083f34d58a8dc3f31658a6c82cb6016e41658db108842046108422108c351084421e8842420438310e2c42630421505485a4209021210212108421023d108422568982631849124420842108449124420f218c631846318c6318c632940c64d80000bcc803d00e6d485414a5294a5280432952843a20804030f407a03d210c27b1798a8d427b1798a0cf45262831419e8a0c804c6318c6318c65286a639b61e8b6c23f2294a5294c593d09bc8c2187e683b151a87e62cb14dac8a4c5962cb15a318c6318c61930846304be21090a60c8b4c23711e8e0cd83190a4090a320c6609832326918c63d1195442348d23185c884210862108421084239c44d20eac84630686343210845108c639c4213442318c2308421065631b151b86564165b00af18d8a6c82cb1ae21108118422108210844204ae2109081128824f1098c10b4c41178a82c3216908240848408484210840b4210844ad1304c63092248841084211092248841ec0000e099c084000e0390a7280003800700000014e001c0700000380283009ec02a3709edc2830014ee141805062ce0001c13380002101080c7a690004200000051c80129001290d0cc60000400a0c027b00a8c62627b1898a0c004f8acc50601418cb00040104090007a40008001c83193600001139000720e600738807500432952843a208023d19d98c021200f407a02104f627b2218a8c88627b2218a0cf40971418a0cf450644c0029484280420a10804a518c00005e64000c65294a52946318c6318c63180401e80f40420bcc5c62f3145a85c66097cf45262831419e8a0c6fdc420600402048e401021f511c0210802488c610849106162e31858a2dc2e320a0d8047905064095e8283152 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c144 : R 144 16 0x6180d0c4867381878c4c32f01031701c85fe28313d8a2c50627b1498d6c516283104841039b439c80c9d0e610c7dc18ba208c2210441088410842108421d475108a3085ee27b175c04f681418c6c52681adb08a2c50629b1ac161814187860e17fe298a30d02f715050a5280a500015054002888528ca5202a09ec5d6c23cba0a0e827ba14ecec6283a0d6e82831a44210421042110839b2102d7421082008c10842260839b2008177a102109081cda1021318c60854189904f6413da0a36c1918855642b1518aac5363a6210908210840b9c840b3c4210802421084210163a1042118c6308481084a054e423988556828db064641ad8a2d4462ab2dd8c70d0c839b008488318343840540abc841cd80840b9c8401004711cc215f8b0c51641dd90556e28db05264155b08a2c55629b18b161902df0084e4220c63182c320cec5c0abc840b5c042102cf21004200047102b7730814f8c4c556413d90516e28db064641458a2c54741558e2a073684420e7202c7439842bf7056e802108021108220884108751d44228c214b89ec5d68141c04f631b149a06b6c228b1418a6c67462602055e153853e0a5000150540028885294610a5d94a4054a504f6413a0aae851ba14ecec62aba0aad8479742418bba94a329485294a4290a569084509783a85051eea707068d694c2a83994199d0666812a8a75540c64290a4210a421507235a5495252b4852aa9525494a1e3842108294a5294eb0842108050f0802108421084073708420a50aa94852bc0700007285d7013dc0516a13de48a4c5062bb7514d8cea94a4006c975ae2a1c0029c54150e710a82a0aa28554a00d8d8d427be09ef828be0a0c586293e0a0d4147806c5362dd08420143c3769c472d69cb084210828a210518421084210821108421440af294a51149729e6cf3704a1c0f3631b5458c6d23631b145f28a6c70c0844014a0210442408224000000e60006109fc000050c97a00004f6013d80516c22836113d805262c315d805362d3084073700038800027f002108621084145108021084208442108010000000400009313d8bae027b80a0c63629318d8aed8451609314d8d912100008000000a11108000461084103041cd800440204240101cd801001000000040008413209edc27b60c8c82ab2158a8e829b19f = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c160 : R 160 16 0x6868b22e9139161b0387a4890c013349146164a01945862c391528e654028027291a45c34320c4c50631313d8c4c546313141c889ec6262931858d6c0262831fa2104422290377230c0e48c2508e4220c6104253884209ed1454641418b0c506e13db052641add0506286445208027223888ac210922343c22d9c7233365068616f9288ae91420e60c952923a20a82009998e74891d461194a10827b13d910c546443141c889ec8862931418d6c0262832314545161b03870300e739cc63182d30318c60180622b24c64a4c731cc60c4c506c13da28a8d8283709ed829360d6d145063060132084a8318c122905b643923084a004c8a5294a529841898a0d145464141a84f6a13db119641add05062a82c3455295060b4d821ba0c2c823194a215b283130b5c9445318c6318c6318c65294a5294a611941a5d0841fd8a0c5162a3309ed427b1fda32c50635b0098a0c7ec6160530820103672069e197902cf01080d114a5294c2108a5112c5c628b145905c6a171b07264141a837fa0a0c5a058640ddc02130c1c84418c630822105b602108401080010e48e239841898a0c827b20a0d14546e13db052641add05062fa00210000842000367420940010840c12000210212108421021000461075600084001082db1d5904f64a2a3409ed829310a0c81b78a0c5363780c020002100800002d000033b008000000000036700000000000000000000710000000000000200506013d80547c227b00a4c5062bb00a0c6fe108420a52948429442b84210840347442108421084073688420a50aa908528666e43854e50a13dc04f70145a84f63831498a0c6b628314d8dfa9484069e4a825e2150023880c9d5054388429ca1542942c31b1a84f7c13df05168141b85268141a835f1418a6c5a4586721abc18516101619c8ccd08ae45a710728aa392159c869eaa00e407219f9c80e4317393939393970c4c50631313d9c89ed1451672283391498a0c6b672283206842080d1d0e7210eb57067e8422104210842108842084210842108751d441ca296a5d32e9c100682e98c6c60681418c6c51628314d8d490822703370cbc42123880c9d8c24094e0808470848408183904f7c14588806813db0aa641adf05164032dd8ae104280d0c8d20109106301d7080a8187908420d8c042066f82608c2e0c7c802008e20b0c4f6413db08a2c8283709ed829320d6c50629b1b3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c176 : R 176 16 0x1d00000b00000000007380000000079e00000000edac000b6c000004f601e589ec4f60149878e2bb00a0c080b1af00042058004201004800002d60080200000000000003bf000000688000000000002860eb000000000000a0c027b00f2c4f627b00a4c5062bb00a0c758100000000000000088400000000008180000006010240100020000000000000008260569b86f60191905560151805362fa000000020740000002000161db7290e006a60003833b062c0e005b60011cc02abe0dec0323e0aaf81db8079602418b9294a328ca5214a529485214a0ebd08439ce1d4283a760cb9c8a7145aa839c813b4e199a9ca269aa063210a429085210a82a0c4306465525494a7214e52a4a9294404e7380a720140e7dce228c65381aa294a5294a7398a5112c5c628b145b85c6a171b80e770a0d41d7d05062a1084210528554a529442b84210840397842108421084073708420a5794a4294333038019b001ca175c04f70145a84f619b1498a0c57644314d8e3294a529480e7dcc6380e52950039ca82a1c42a0a8714e50ab94a1618d8d427be09ef828b709edc06fb8506a0e9c50629b18301c8d8e000420070d8e00016838851c90ac0a392158039f5001290241c78000000e400001c0141804f67227b00a2ce44f60035c5062bb00a0c71a10840397839ce43956ae0e3e1084210514420a308421082208842108420e40aba5477ad288a5a9aac5d704c5c0d57ea0678c6c57631b1458a0c5363b24840006108000000a5222100008821082060839b00094a08109004073608008000180010002104c827b709ed832320aac8562a3a514d8d901ce04200422000380070ced00001d4a0001c003880000000000e0000060002ab009edc27b709ec0063b8516015180556304c3072110731ce721ce701c0639c67180c7381472a4e7494e649d41b98acc4f6e13d8acc546e1bdb8646e15db887741418c109465294c304520b6c8724009924482129088318413084a004c8a52984509ed1454631314190506a13db052641add0506304631846318c6318c6318d63845b294333652c42ef251154a4215064a94185e8825294a5294a611941a5d084309ec8862a31fd8a0d427b1fd8a4c50635b0098a0c7fd4a118424214a1084252837f1084225106de212101afb1821ad886b62a714c2a8098210b421084a021a10240908421081098c531552a508421094aa2a354a1f2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c192 : R 192 16 0x318000045b11dc00060000000000000008de00000000000cb0a7c00115c021b80000000000080235804f627b13d8064601b58dac6d601e58f40b0c14f900000000467117c00008ae0a010044afcfcd012a095002833302012b2b4f9a052e005254000500019d821404ad04f64132218a2fe4e06443191910c5562ab155ca920c8d444f000000088e21f800010dc0333028ca885e14b825654000214c0029582565412b2a27b175902c81665329d994c50628315dca98cc6b0c2318c6318c6318c63030cb65215004a9417de8825280000f6c80650294a5294a010001b98084309ec7b628365151a84f63db1498a0c5060d31418eb88c21108841082108442082e2108481084c1085a1084220e2d0863043a2a0e9304b21021210842102131846130484108421109424c9083640001c2138000107c006301994d200bec0000147320001230000010027b009ec62628300a8c62627b00c0c5f628300a0c5fc8204800200002000006196ce422c012a500c7a2080265301940000067640000e7101401000010827b13d8c6c506ca2a318d89ec63630318d8a0c1a62831ea038427021000000e0390a728007000a7000003800001c013d804f6e14180546e13d80606e1418050628606083e000000039c06000c215800c001cc90240000006004f6013db05060151b84f60181b050601418a3001652940215805f60118c6318c6318c63194a00003db2000a5294a528040006e602107b62e331c8d94546a2ad8f6c726283141834c50636c2fb03980128802008023804610840105662e320a0fc4516e171b0726414190417a0a0c45cdc053655c6501c0f3c803185782bce005794a0a839b2363005908f83ebe0f2f84231618a4f83ebe080fb23eb16237340e2b8ce00c6e0382db200c6e733780229f01ce700343e0d8c01627be0a0f83cbe09ec8a62931598a0f8283e07ee2f661d073400be0bcd03ac1d0703c7100c61d1d1d07040f1d31877801dd6803bce7380161f04070703ffe000007341fb835ad0c500c01d00001600034000d4c00d002f545a6040e8e81801d0003d715d8e88000fbc3e71db18c01d1d00001db8e835a06076c0e7380d71d79000b0c000483df970541a0000096a5ad11e00060003bf00e8000002c200800e729047000003833b00000300c3b6b038016d880013d80797c13d80607c141f03d700a0c080b19b = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c208 : R 208 16 0x76000104000000019d80ec676019d898e04100cec00000033bb010455700047713d89ec4f637b03dc6462ab1558a2ccf6822ab19e0210000180011044001000000000000423800000041ed80040000400b6c00155804f6e1bd8064641459054f00a8c02ab18070a8e000a7e0414100800121c0e7102cf238027f896e075004087c0060a6e000000d3800420061600208a5e0008de2ab1558b8cab60778e4c51628b149c51f1458a2d0455644e48020001000010106000a0e444090c00046108410304221000106660830848020083002002000000080010826413db84f6c191905560831518aac5363c04020084389450f13fc0e42042710907401c439084058e84210e82108e200e70cec187420070c4c7f622fb88e7c145a04f6e191a0556e145c945162ab14d8f75edea10075ea00000068700000233b8836303af400001c2878000030dedeb80c200386c6ebd7057e003084ee07000070e0c5163831dd8e0c5177aacb1c18a4c5562ab1558a6c8b403431cd821002100840002d003833b46000119c0313141c000004ff00000070900000000e10adc000000003800115c02ab009ec8a628be113d8064628b14580516015590dc010001c00006c6083135c0012fc101cdce895f000200038736e1a5b900c020c6c6a2a2000c4c4f7038000000e00044f2158bac85627b21589ec8562931418aec10628b1418a6c8d5c000100400035325133c0012dc1ce202c770d2f90070081a5800e1a58d2ca5600000002018251a59289be000c2c8662f313bc0010fc66677b13d89ec6662931998a0c666273928a2c50629b25e1b1a880001a989be00004471b189ae00006a6267800000d8c4a70afc024b806a600005b638b2318e2cac64632318e2c52628315d8a0c536376000e6c8f60800002d0000019d898e0403000004470097e00000012dc0000000000024f856e0000000000000002db0000010dc0283009ec4f627b00a4c5062bb00a2c02832219d12be011b1a1f11c1a5da8380ab129c22624f846e033b441011380cef8819df016a33be02ac23644be2380b519df015621789ec5d631b13d8c6c60631b15d8c6c5160ab1458a0c53648f01cdc2108001c000024b80100421019dc110840677084000150000004a8012a27b175c0507013d8c6c52631b15db08a2e54536330000000000000000000008040840000000000000000000000040c000000018c0000000826e1bd806460123c82ab00a8c029b18d0010804000014800005ac0100000004870000000000e30abc00119c02238000000000000000002ab00eec4f637b00c8c5562ab00f2c04831bc0000243800000046f4702a7a3088be010fc00000030b1798000008000006162f3000180006160169800023989ec6f601918055644b155912c47f00f2c04831f4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c224 : R 224 16 0x8420004210812100000084210840908420676842108001ce0000040100c3ac00386c600384f681bdb86468155b887631b1518aac536358421084210841a590829bb18421084239ce1a5b9c42118c630810b210841a5908420bcc5c7a0c2c84737108d832321c2c82db8ccc54670b14d8e311c4610841a9907b6c7388e19d94add46119465284a0bcc8464231f1908c7c63231f19c2c9a62a33dd8a6c55440414101061642208a5e87108e185b9c06100c20bcd8c4122088030b20104801859004e0c2c847370ded83231898aac828b20b4e44b151a08aac740842108414bc842108433631ce21084211ce710cd8c2108421184171d8c20b7e4e0c2c84210cc847370cad83232358a6c836b20b3e9e31518df900001040010000008016d81ce458c1c400c4c5e60750736005280200006005a68282828241031622f30208084020805a645b13d89ec6f645b191916c55628b145916c546822ab2372388c20b6c8420b6d8e70e6dc470fec4ef60b4d8460b4c8b62ab91345a632b1958cac65607f8c8c8d629b1b58dac6d62a3188410841104420ccc84149c421090c40888411c870ccd0e42084208842118416dd8c6308c20b5e421104442104f64210666421082d38b3e4a44b21290844120b2e42104a1c4610472b1105a63bb20a9e28f8842439021ada0517139d0383420847b60822f60ccd80d7b0a458f2920e8d05044413d8aec9447f25c12c82222c388905563f448000400082060040000083a107221004204a26f820020d2c001a1d00000000200030b1798003331dd8c6c6f63331498ccc556333145928a2c55629b1e17000025000400090e0738817391c025143c944cf070041a581834b000000008026094030b21980033314589ed4c63331498ccc5563331dd928a2c55629b1ec000047b0000015dc567020000000000000151c0000000001ce0038402bf8000000000000003800000556013df08dec03231458a2c02a300aac71800711ec0000056f157c00000000000000053f00000000007300000000000000000003000000556013d89ec6f601918a2c51601518055636a070aee000056f00000000004141001050400000ec586e16180000000001002db000034300b6c00155804f63131bd806063131458c4c5560151805563b80000ec5670000000abe00000000000000082000000000003b161800000000000000000000002db00000155804f627b1bd806462ab15580cf601558eb100001104002080000000039c03b20cedc8e401c19d8280010676005280000000108820c72c0120916d041670008b627b13d8c6c6f631b1818c6c51631b1558c6c546822ab227 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c240 : R 240 16 0xcec00000000586760000000738000000000000000019ddac000b6c00000027b00a2c63627b00a4c6362bb00a2c02831d5000000080000bee018fc0001002b300032f50c5e0183c0000acc00000861598056600005e700b8c028b1718b8c03931858a0c61632b8051601418e89008421c4a3238c7e0721027109675803ae420327421d0412f1007386760c3ad60386263fb175dc4731d145a04f6e191a0556e193c945162ab14d8ea688d8d0803af50000346c00005df713440ebd0000e191c000034746f5c0d10386c6e7063e06109fc0e0000e1c18a2c7063bbd1145de9c6c7062931558aac55629b2070328e6c16b010880005a00706768c0002ef81947b6000063f000000709000000018ba800001c000b9e0155804f6ca28be113d8064628b1458051601558f2b8c04010818bc4812108254620e8700e409c6341d00710e42108421d04700e70a81c2c31b1b84f64a28be09ed027b70a4d028370c6e28314d8e26010800e46c608400840210000b41c400c7260000018bc000000a000000480caa04a4000384e4000000e00a0c027b00a2ce44f67227b00a4c5062bb00a0c7b61084210137e10842100006a60002108421000a800016dc08c638b52dc08c638b1498a0d53628314d8a1c210842000380000c2f0842108421084210041c2108421080c0f08020003855c353720001618c4e07000070e0c5d70145c04f638313d8e0c52628315d8a0c5363fc000d4dc000100400030780949400012a0182580d4e0000d4c1ce21c353e401c0200070a8d4c75600010000acc7b62db1d58b4c4f64a28b13d89ec5a62931698a0c5a630f8a0c5364780c001080003631d58200000b40000cec0800000185c00000030780000000000000000000005ff3900000000000006e60141804f6014589ec4f601498a0c5760141905421080c0f04515e238353b501c8bff084210828a210828e210842108411044210e20578015153915e2380b519d89ec5d704c9c04f631b1818c6c57631b1458a0c53641c000840b00084020004a4000016b0040000000005f70000000bbe00000000000ed0c3c000000000000141804f601e589ec4f601498a0c57601418e7180017dc000005e7175c4010000c0000470307a3080000005662db00000100c600acde40000acc0353009ec03cb13d89ec029300a0c6162831858bde01418f80018000000000001b0600003fb00000000000180000bce00005cf00000000000000a07685fe00000000240141804f601e589ec4f601498050628315d8f03c829f2000000177c5d700002e782804010f2f3f3403c81e414199810c2333a502f705012600028000cec16a00127413d904de4517f271b2218c8c8862ab1558aac126483223 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c256 : R 256 16 0x65064822c0000d8c034301994d200003578000655280a5024019dc80948c000002c3000034300a0c027b18989ec02a304589ec02931418aec02831e36530240032e4822c000028c000030caca8464822d083980247341a18cec686205994c003280001cdb2800ca0391b1e49c86ae03905980e400002cc7062eb1c189ed9454608b13d8e0c52628315d82ccd3650e0dd1b180000001ba07014c044b0037485600000353801200d0ec04a400000000114000380283009ef744f60145a289ec02931418aec02831bd1a18392244b00bed433f8ceeca00329c8d0d427b13d89ec51627b1818a0c506283108002ca52a00215805f60318c6318c6318c6318ca500001ed9000528856a5294a010001b980841ed95ccc27b6546da84f63db34195cc5760b31418e68d5e0f150d4e805066f228c65006c1a00da9431fa80361cf869ea5006d4a06fdca50b8c5c7e22e3f1145a85c60878e4c50628350d3e01b1418e239084181c1cd8cde8421d67584812075c84210e8091c25e21ce70cec0ee19c675ace7112c7f609d709ec74516813db86068141b8697e0a2c50629b1d7739dc1cd8ccee7388e229c872075ce729dc1a9a20e871cc739ce19df275ce2258fedc2eb1d145b84f6e181b8577c145b868f1418a6c6aad508b5ea110752c8a5ae8def1dc1cdbaf74417a0d1d1b5bdb5702d416b6a0b505ada89ee744f7a228bbd13d8b0c6076a2bbb51458a0c53637acacb6b70a1101a1ddeb419ff833b40cefc19d82d40cbc3ba33798667301d4770b283840a650e3ce433f5005ff03b94e65406ddd29de51b989ec4f627b13db28a2f844f60838c0c5062bb1458a2f9450650003007400600006001400065f652804507402d36081a00e8002f32d658c600e806580169b0000619600cb980a3a8c80180002433260c8180000121a9c9839b1f5002ca5280000000318c6318c6318c632940000000014a5294a50000000002005c6639180b56a53d80526ac33f1805062f600000055004018d4000000025403242fb00b8c028b00a2e82e30242e82831598cbe014188f008016d900001004000c01b981dc1fd818016d813782db226900e771c402b83634d1d582c4040300363e0b6c804d4d1a98bcc6569a36b2a58cac5e62931798a6c8662cb4d1b59180080169a00001040100c016d928eec00195c4212103a3278180169887440250076e0c12e0962590e4086b684128c6e4a30fa3884120010b4c0c00b4c000005e65241a5800200000d005ef0609704b18c000d2c44834b2af01281c000094020005f70128c8e00009480c109400039c40cdc8e070041a98183530000400acc7b62d313d928a2c4f627b1698a4c5a62831698eec50629b1f0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c272 : R 272 16 0x2100acc0a500005294072940171805c60145a85c601c98acc506a1c1c0283108001c3cfb879701081801a9c0000a7ec00bec00039cc6380e21030841260efe0010818c048847671718b8c51628b1718b8c847262831418ebe37f908a0c7980002940a0000000009500c90bec02e300b8c028ba0b8c0393a0a0c56637b8050620a000f1e0029400008400001080000c00080010000100020080171805c60145b85c601c99050641bbc028315117d805f6a17d914a0505664078a85666328c617d90c61598b8fc4517e228b50b8c5663931598a0cc3a3856c5062cea601942028ca314a5294c20194079d843198ca03be43186162e31858a8d455b60f0ec047d8a8330e7f41418ad0bec5f6a52983bfd36484529941598a6e431a9b2a529463294a611941dde84218c63188cc4663b31da8c463b78e4c7d63eb30e6fb23eb1b317d8bed4a53076717de88452982fb1598bec56629790c65294a529463305660f3b086318da21093649b1b58dad449b045c7262cb1658b2c59661c9c7685662b35294c1d7c567a208c3ab9874f52982b31858a4e4318c3a3eb4617198ca529463194a528ca31984318c39f98737d681d73109872f31b442185c6617198c6368727368da3188f071f1c5d43878e0e4237f8defa1bbc4373ea8bad434f908cbe32b8a3e20beb436f9941d7a837f52b4a31084afad039e4321b5e46d681971b3d54fc7a96a461f2060000010800000016800000cec9460100000000000d8e0000000000000000001c4000000000000080141804f601518bcc4f601498a0c57601418e880033b001d22000000000822080000000001c4438000000401044318027b009ec02a3709ec030320a0c58628300a0c5d400d08020006c70294a50000000005210a00180010400294031800218c013d804f60145a84f601819050661afc0283176318c6318c6318c6318c0c32d94a42150048e682fb19d904a5000019990005294a529402000373010861758f6c506ca2a3509ec7b62933a58aec1662831e45194a529485294a5214852869f4210e60e8e8e8d2e810ee8747543aa1add563190a438747464f40e8e8eab0ac2ac85074e8406be85051e842bca8390e071d45aa8152b885010d4a6d536a944b6e30000068a1080010800108109084204242012a510840812b51a9a1084000842000d14206c684210819da10002103831758e0c4f7a228b409ec70629340aec50629b211 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c288 : R 288 16 0x18f82fb70fbfc17db07d71898083732126b40368c000d0c5b601a1b9434317d80687a26856632b1598cac5662a31858cac5663031598b2c5662cb1598b2c7c49c2388c268841b990dad3b8ce018f9c16d916c5572713799ac73b8e2395c1b1b0566c231831319d93441958caca962a32a58caca963031658b2ca962cb2a58b2c81018000004200000005a0000033b29580400000000003c78000000000000000000710000000000000200506013d805462f313d8052628315d805063a2000cec007488000210000400882000000000003888700000000020044010027b009ec02a3709ec030320a0c56628300a0c61c040698042c0148428006000419d88c6318c6318c60000052a40900005008013d984f6414180546a13d806064141805063020012d80e69800004b003833b00097400000000acc0615998000328000000c8aa39002400009217d806e60141804f6014589ec4f601498acc5062b3145805063f00001ce0000c0300066a4090180330d200000029c001246618049300373009ec027b00a8dc27b00a4d828360f9e01418bd000c03000d6a409001a00000348000000a71240a5080930c6009ec027b00a8dc27b00c0d82831618a0c028315b0000e70180001800000000000031c00480c07d81926006e60141804f60151b84f60149b0506c1f1c0283150003405280015980000000a0014031946300863004f6014180516a13d805262b3141987bf00a0c4c800d0000529800000a00000510c6010c60204c081300a8d481300c0d828330f6e0141889802760155294a52980fb60c829b3b20218c6318c6318c63194a05003db2000a5294a52984050f40420f6c7d662118f6c546a2119e8a4c7d63eb3d1f58f0009403aa5214a5007c760c801ffd680236a9b54c630f7e6319463187b7318c61afcc6318c65280000a9e4000c03194a5294a5194630080003ee691a4630084300c691a463112000000002fb0287af000002116cc2fb0180017d805f6017d805c60151805c62e3171807262b31418acc71f00a0c5a40a50000210005663d380000001e200005f6017d805f60171805c601458b8c5c601c98acc5062b31c5c028315a00003cfb8797001ec0852940000547729400294a5294a529407294a50000f781ce5294a1718b8c51628b50b8c12f1c98a0c506a1c3c0f62831c4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c304 : R 304 16 0x1089480f10842428421304216842108c40398c616d98c6418c6608c2318c35f884242000100472b10800300c64204810908320c610042000c032498c200842118c031898c44603965542180420039045c0002d07006393000000f5e00015200ffe404a4a000003900013a0141804f67227b00a8ce44f601498a0c57601418e1008ca010b0002100001800106762310c0000845b000000014490240000002004f6013d905060151b84f601819050601418c2000353b01a5a60000fee007067600001cd00000005663d380c2b330000650000000000c94551c80009000017d806e7217d806e6013d804f601e589ec4f601818acc5062b31418050648400007560b000d2d20800001fbc0000cec0000000000001e9c0000000650000000000064a2800000000000037300a0c027b00f2c4f627b00a4c5062bb00a0c7cc1003a46000214c1c00000e6940500566030accc000000000072a39048007006e729d528027b009ec02a39113d806062b31418acc50601418df800e029800000fee3f7800000000000000001ba0000000000045450000000000000506013d807968a27b00a4c5062bb00a0c6340000003f380000000000003cf800000000530000000000039c000000000000380283009ec02a302989ec02931418aec028318e001c0001c3cb80000014c0a600008f6e0000e73800530380003581c38b1758e2c54605313d81ac52628315d888cd362ee0001d40000420a0000053520481401a869000000000550009000c00dce5400dcc027b009ec02a3a09ec0303a0a0e828300a0c64c000007e700000001ec0a03da80004880000024552200000e00dcc02fb528027b009ec02a39113d806062b31418acc50601418c9800e002940e001c800000048c8800000aee2b3b8001a1b48000739d22e448c8828070014a00007380f60401ec7df5284f627b1458a8e444f60a38c0c5062831418a0c0f628322b0000e1f9c00000042001090c8000000003914009000c00dce42fb00dcc027b009ec02a318589ec03031598a0c56628300a0c63800600006000c60240600044b0000015bc55f60002fbdd0000e731ce185a281c42061082442420010818c21048847d7215913d89ec5162a313d89ec846062831418a0c506422832360000e9105000002400000075240602431300dcc027b009ec02a3a09ec0303a0a0c58628300a0c4c9861227322a84245d23045722d38e31c9807225b7500ca722c39500a39949522e3970c4c50631313da28a8ce45067227b391498c2c6b6722831c6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c320 : R 320 16 0x18c6318c6318c6318c383318747318ca4294c60e8e8e8b4c821dd0e8e9874d85294c1d1d169907474c3a6318ca5294a519463308c1599b74c4eb31b84301ccc6dd30eacc6223318c6318c6318c6318cc31873f318ca5318c1d63182db630941619870663290a5294a5294a51946331841334c085ccc3498c2118c6041e661864c631984330c6a18f4c621c318c6318c63124cc61cdcc63294c16d8b4c5b726c880e61c598ca5294a519463308c213cc32696c90c423318f4c48b318608c6318c641d98c39798ca50b4c5af218c62759087fec19528c63294a52864848c218c63108e41798c3248b60c8b198c6318c6318dad18c617998c6368727318ca53056630b251598e8c2c5a726b5a0fdcc2f33194a5214a5294a528ca3198c185842ec26b5a081cc426211cc6d6882368d2d688430bccc6d1b46318c4dc6318c6318c39398c61c598c652983db219907e433167c861c598ca5294a51946330837610cb2620bcc6209c86d1a461959862cc6318c63188f663694a60d4c6962cb90c630eaf5a5294a318ca52984318c7a6245eb5a218da16589da90a501801d1d1698040d0074c3a61e998c6318c6318c2db3187bf318ca5280000b4c8001b06318ca5294a5194630080018068531804300c601974c61df03003aa4294c60040d001ff330c033318c6318c63198630f6e63194a0000c20006018ca5294a5194630084000d2348c6010c031a46918c36e6318c6318c630e0cc61b7cc6318463294a00004a4000c63194a5294a328c65214a01000300c5a630180169808601804a41180623d98c0d0081f1cd318c6318c8433186d7318c632942f3163c8421ef98b4c660ca94a519463294324243569984348d23198322a66318c6318c23088f6630d9e2108421084850000010576220006018c0250110a4284a428c8319085280011000300d5a6301802000221806553181a01077cc6318c6318c47b318c63694a60d4c6962c390c47b31b5a5294a328c652984348d231b5a32a9b4413a00108000420010800042100084084840840008438b1758e2c546813d8e2c526215d8a0c53624e0012a100008420006c7420001084206084a002102109084210810840011842918002008002105b640b904f64a2a3409ed829310a0c84078a0c5363a80226902e02294a5294060084d0086318c6318c6318c652800004cc042294a52940600841b99082cb30cac5b62a350cad829316d8a6c82cb1bd = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c336 : R 336 13 0x5664000566017dbc806164b6185bc806162f3797974117251402b920c9159bcdac4e00047c0008c61627b791459d8c4f630b1498c2c50630b1418c2c516023141903801920000266200056600006e6079790000216989e6c0179bc81e40045c9422c3251408a0964d0192000d4de5e6d67910004607917989ede479627b13d8bcc5262f31418a0c506023141928305b6c7318c6148d83e7b04c938636c191698f8d9418dd30cb3065cc751c86418c191e9b065821961a8c61a9ad24c23d8c018c6318c6318cc318787308c65298c60b6d8c218c615a0b0d84ac6294a529463194a5290a53184218c631986356318293318cc23184118c630bcc71663324cd31840c66318ca0eee063a3182aa731cc2318c6506a6c2118c2c546e211d07d6c149b07d6c213e829b12d318c6318c63198630ede6318ca5318c16db184318c2b4161b05a6c6294a529463194a5294a531842318c149b08c61086318c2f31c598cc1966cb183ae6318c6318c6318c6318ca53282c309d8b0c546262f325367646c6a5294a5294a5294c6528c231941a9ecec9094d9210c4231798a8d44231798a4c5e63eb1f58faf647d64386e0bec017c5719ce708572738453e739ce70687c1b1802c657c165f0797c195914c5262b3165f0597c20fc55ccc60acc1e7631378c60d0d4e639846318c60d4d832b1858a8dc32b1858b2d82931858a6d82cb6106e28a6318c6318c63294c1b18d4c6c62db171c8a5294a5306a6c20fec863c98e2c546a3c98e2c5266fb14d9becdf62c1a2109ad7082dff384e29c4731846107f64210657c151b8656c1818c2c59644cdf05964209c49c001a9828c000028c0030349a00268009a9a39b026a6802d60a3b1029346c69a3ab03185ac16206006c601a1818ec409a9a41698cad3454631b1958b4c5262d314da68b2c8662cb23a604cd8e61a83736319da7ac638687629b4cd652c7b6c45a6c72a8363639ddae6507f6c2318b2c60acd82d31958b4c5463331958b4c596b22931698a6c5962cb1fc = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
theorem safe : ∀ i t, pD3 i = some t → ¬Possible full target t := by
  apply pageAfter2
  exact (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (cs c16)) (appendSafe (cs c32) (appendSafe (cs c48) (cs c64)))) (appendSafe (appendSafe (cs c80) (appendSafe (cs c96) (cs c112))) (appendSafe (cs c128) (appendSafe (cs c144) (cs c160))))) (appendSafe (appendSafe (appendSafe (cs c176) (cs c192)) (appendSafe (cs c208) (appendSafe (cs c224) (cs c240)))) (appendSafe (appendSafe (cs c256) (appendSafe (cs c272) (cs c288))) (appendSafe (cs c304) (appendSafe (cs c320) (cs c336))))))
end CpD3
namespace CpD2
def R := chunk2 book cuts 159 pD2 pD3
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN pD2 i n := chunk2Safe hcuts CpD3.safe ok
set_option maxHeartbeats 0 in
theorem c0 : R 0 16 0x6318c6318da108c64286464d835b5a10e80ce851bc68214241824c326245eb421930098da021cc655168c0238a2ca06a3158c970cc35bd142c5062831e110b1815842f78421048842011084211814c832498c442109084949313110848421021189888421085762bb175980c54684b5a4a58cc453621418e698c6318c21084632100330198842d5d51605615908109081785010b575441223510842108045aa6175982c546821d80cc5262141ea8a6c427b1c70dc02d91e442b42414d44611954041554c0a6418144610842302aa884212115b5a20d100de212aaa88420398805f420481090810848156884aaaa210ab44aa210842552004e400fc5e62a3410eeb4606aa29b2940dc02d91e0585684829a98c65501055530299460531842302aaa00875b5a1a03b89555515a812156b44aaaaaa213d89ec4f627b1458a8c08627bad1818a0c576aa29b214420a4a4403f8858c0888884201dd0812042c630840842408a442c60444442114884442c62d6b5842108806e413410eca46078151888a6c6d90a252538c08888806f414e3184088918c088888a718b5ac21115d99ad44876527fbc140c44a162ab1558a7dac8874f48806710b171442100bf6b5ad6b6316b2202408488084280ba442c5c51085d22c510842162805e2ebb0a8d043be9181e28a6c6c6d6443a7a4057162e2dad6b5ad8b591040910e9162e2e288c862ebb0a8c296713e91818a0c5078a29b146c62d6f7bde0909090931804f011c42bb10bac040404044610bac827b00fc4f7ef0484e3001b8aeed60101c62d600bcc878c5adef7bdef7bdef7bdef7bc1212121202021212121212121212020202024009c5762bb108c28301010101010101011084f62833003e6005cd28c6318c6318461210033019eaea884216056159084204217850d5d51084122351084022d5319accc6503410ec0665c3d52858850621418d986e016c8f02c2b42414d554041554c0a651814c0aaa23090043adad5555101cc00f456a15448555515689545762bb15d9bac5162a302198aeb4b86aa29b1418a0c816d6443a7a717144007dad6b5ac882202862e28ba458a35b175d854614b3f5f49f6f1453628314189b98c6318c2308c6321432324a00388d835b5a42902378d042864460930c98917ad6846318c0202614d8a6cb66a2b58c938c53650b30a6f42831c310b1815842f78421048842311009814c832488c2318a1092922108c4c50810908108c4c44210a6c5365a31e996cd056b4927188536622831bc4289494800e2c604445052816318408948b18111111163029b2d1a895aca49c629b285e0536222ab140 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c16 : R 16 16 0x1814ca30298c21181554421200875b5a1a06f895554170073b22b50242aa3c0438568955541426b4d55440a02aaaa27b13d89ec54604313dd68c0c02715daa8a6c4f628321f318c63184610842118c8400cc0662c0b02b0842d5d54205e1084242041221085abaa2011084230baccb62a3409ec06630310a0c4283d514d8e0a0a502c630811428948b181111292911101ae2c631811115130994936c82666bc0a8c44b4627b1558a0200875b5a1a06b89555414c0b8039d915a812155064780870ad12aaa82981426b4d5544211814caa0a02aaaa27b4ad810cb275a4db1759bad54b4627b13d89ec4f64148400cc0662c0b02b0842d5d531908178421090831841221085abaa6308044210842318c4c330da0c26033181885d62335ea968cc27b1ad318c6318c611846368c63190852864646464949442360d8358d6d6b5a42902378d04290852864460930c98717ad0c8c8c8ce844a3a211804c6d0e2cc6b58c6c635ad68c913509ec645263fb145980cfd0a6ca38c631846118da3190a408de3410a42864460930c98f47ad0c8ce843a05f88c0263680c7358d8d68c61b51b0c64bc62a328198547a2d98a2c506392217bc21082442100884215ac2c1906491184631302a10212108408462629292210842313110a8c5468a341b0d24bc621519896cc7a62831b9443a7a40bf162e2dac88204885add22c5c5b5b1456b0a8d13614b389f48c0c5462a3c5449d850626e6318c2308c6d18c32324a05388d835b5a52064460930c98f47ad291a120460131b405b98c6f29062c989ecd86325cb21d98acc057e8ad6a1418e50858c0ac2091084022108503d18bc60532488c231899092922108c4c508108c4c50810842420427b13d984c7c66c34935d892d66256b40a0c704a4a40a716302222a2829163022225281112058c63181140decc26526bb21d90ef043b112b5a88aac500c631846118da3190a25025c46c1adad0c8ca046f1a085215a10c88c02636809f318c60909d68c4db149978d45cb181970cc293d138c64506382216302b085ef0842011084922093029902308c626494204211898a4a48848421021084626221818c0d1166032f1a0d7624b198938d24506378851025c58c08889494a058c61022829111148b18c604444d664db5135d8c0cff784a588938ca45562806318c630842118da108421190819191128807f108d835b5a10843a2015d0812042378d042042120432211824c3261e9eb42108645a108c02636808f1184aa210b46013c7f62a3410ec646066007f429b281 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c32 : R 32 16 0x2c38bb5ad64430707047c6c14c835f8241bc1c1b7ad6b582426d6b5ac036b5ac6a4cbb582426d6b5ad6b588376b5ad6b21108204882110860e0885333382293991609b6c429999c1c1246b0e2ed6b59a6129493b60d380040647c394adeb5ad60909b5ad6b198ed6b5a4583b582426d6b5ad6b58cc76010101b5ad694a506980080c9a65294a4097808080808080c84f7290080808092c8f8e03e3149c0f57ef7819f269c8197090986216f7818f2c5830f094024249763238024f2018160fdef7bdef7bdef04c89761212121d3091bb64183e310e2fdea9a9a91f1b051a0bfd4906ea6a61820d932c56f7883753530814cc83628d854906e10a9a90909108d41278d0110f8ea48366a0bb8841213ef7bdef7bdef7bdea9a910a3636a45271a2a925d8851b1b535257e6db05bd00b382be29310c0c15714814f0909094028e65bc027e323158cb609b8a40978484a3c2049d02912ec242640222c18489ec26420913d84848486ac247dd82f343a529134d83e310e2d820101047e44bb949053394a45db299e0b167b3158a6641b10080c8507294a5225da3c21f1a040203244a52099048a422c1ca42100808080c897722c18841212020203225d884020202025626318c6318c63294c594dcd4d041c8a5294a5316584d68c0778e2c0c75016eb204f822e087811e0438a118c6318c61184636842121432324a07f8b5a360d642902428de318645ad1824c126368465531804c0263185d60678a8d40578c8a4c01f1ade853661418f21814c832488c2118c44aa2421252442118988b02b0ac84084840bc2808916211898882449221084210088c44f62eb3058a8d027b49181885766229b10a0c7b5082068842252525206a0a10210908441082542042110a48c20ecc94950504482225c12d88224220820e4a4a4039d0053b0097100fe403fc940f741001c7a10a2525207b88444718414a04811c6305221111c604456b5b181518a8d448765294b151940c4453781558a7a1432324a07388d835b5a3190a408de3410a31864460930c99067ad18da118c211804c6d01de2108c63244cc36a2c98c936c04f011cc2ebd0a6cc2831df10b1815842f78421048842011084232a98c605318c8318c922308c6318c5084949108462626053190810908320c6108c4c4c9263084210842118c4c6109ec34546813da48c0c42bb3114d92a8858c0ac217bc21082442100884212aa1092922108c4c414c840848420c211898a4984210842313085d664b451a0c269288b10bacc4b4627b1418e8210a2a2525252524039c42c631811111111414a058c610228428a8948b181111292929291110681be216318c63022222222a237b29359806e2bbc0a8c445363ec631814c6328c630298c63084631814421090aadad0d0d12aaa9814c605c02d90a4090a320c647950ad12aaa9814c605090535551084631814c6050105550d4ada84f75a30320aed545360a27b265 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c48 : R 48 16 0x2110821046108421085ad13415ba10c60894413f884210844211e75a42048108421210842102191084211244610967ad085ad00e89a0b9c827b1458a8d027b60a4c428310a0c8183e85364a63731b9b82ff1b9c82f71b98d4c2ef0b9c2df205ae167858e420dcc8e949843057e42056e47055f21b98d4c28f20b6c267249ce511c4910957220b2c53632b1958dac54632b195823e2931658b2c5962cb285711e5e5cf2f28421ce42908421b5b42af74a9443ca02a745856421026d016d6d4210ea2308c22c8421b5b5b5081e1a3c882208421086d440a108436b6a10da27b175bc89ede4516813d94cc5268141a0506da29b2a0610146018e94983636018c9486e6e452802da16b2c2b028c14806527525290314c32c0a3252949cd2c83992948265294a5294a42f3175d0516f228ba09ee45dba0a0e828391a6c8d88400b4d0823042d31088400b6c4211111a9a10843180a084210842108888888a1024084842100030a7c4242045a213240a08422222108044404444442111fd8bac00628b409eca6629310a0c00628b10a0c445365428411820a5c4220b4c4211110a3d081204242028710908116884ca084222221084444421113d904d037b2c58c8c42ab1458a8c42ab1114d8dd20a865a543c6027f10888a0a878c6102408e305a21111c6318c08884f64133d98decf66323c0a8c5562ab1114d8b41080179a1046085e62108442005b622222db4210863014160581585610842222222284090210848421000309dd08114884213240a0888884222202222245b175800c516813d94cc526214188506003145888a6ca6508230413788421105e62222133a10240842121012fa102291084265044444211111113d904d037b20d8c8c42ab10aac5162a31114d8d5dbd6b5ac12136b5ad6095ed6b00dad6b1a932ed60909b0e2ecd308585852758b4c0ba0851c5c2c2dad6b5ad6b128ed6b5ad6b34b4c20d3069834b4c210b0b0a0b7aeaec28a4d745e70a27b85855d5d858528786216528242610353d5a824f80e2d4030279a946a583840242550f7bca5508e2d4e5014aa1a1f7a868610013ee1730a11f1c21ef7bdef7bdef7bd4343420b3dcdcd08c8ee5d4227ba1a1b9b9a1a127030b4cca31864606c1e993ccc0f783ce630c8ca81df1919192ed8ccc1bf61b02d3b681a7191418c8ca94320cfa986f287c6a18da9432323232320ab9824c123232123932f5a19149e983227b1919300847e11b845e11398c324cb19190909d686464c2803d3c132c5640f4fde10e2d252424244249181988088716923d349087c4209096010e494949251b07a64f3310248f4d2525031b49494927d807c62310248f4d25250849269a048a21092929292211898a48a4cc44923d3108c4c52524b9018059f4217f7804f39482426429390a4c20f081c038b903ff207de520909001f41294a5218183de0f380040406428394a527d075e529176c00db835e02032141ca529481977d05fc0404064fb294a52053c0404064022930101047e427b948040404040404ca2c38bb5ad6b7bde8181811f183be31b6d075e0483703036b0484dad6b581cfb5ac036b5ac6a0e3dac1213ef7ad6b5ac58bb5ad6b5ad6f7bde81063fde20dfbc41bf7bdef7a0606041476d6d81149b694ce044f70302dadb0302592a24fb2929294dd837e3e3c128c441b7293a19494949494830ea241bc162ce862241b2951292929292904df18293a18888948c8c448365227b2929c1d6f18292911112929221 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c64 : R 64 16 0x44800004a40b1ada142614d401e7800ba02baba5a02d00006002c2c2800baba02d00a96e01685852d00175740a0421614545575740000ac2c2aeaeaeaeae804f6013d812562a37b00a0e1452628315dae8a6ca59c5a00395290206b0a109a1357078ee03a80dcdcb81131312e300168685ce75b9044c4803410a1a1001ceb7313e89844c4c4c4c4c4800e450d0badcbabadc804f6013d80b571237b00a0e8464628315ddc8a6ca50d706b63535f78d606a1df9a88341680b29483b7059483456520d399d25294a9494a5294a523514189ec4f6603151994c4f721498a0c577214d8e5b00c730c00edc646580a6b41b7e8367706be02500e8c8c80347630b45662bad391419d8c8cb98c8970aeb40216099234a86a1d79a8c8c8c848c8c874e6bad6b5ad00e839fd072e27b13d8a2c54627b1bd908a0c64526283141871e1c3e85365ec00168f4d8070226258000252608d449212929262026262c031cc30015252580a189881c000680092920030c4c5c80512525cc3131001824949313131313100a0c02eb016ae837b00a0d24527415d988a6ca1c0006d86fe0948242652904c837700000db04a5294a520dbc36700035794a520067e19bca529481b6197ca44ab94859629b1f98fcc6d62a31f98fce42cb90a4c5962bb2161516d8005a01589898902802b03021af81b5b435700aca54b1ada042604d45434fa51b405b5b6262624b700b40c096910e8dadadb13e8980ac22626062624562625b41bb4440c0b6b6b6b6b689ec5d62a27b15145c489ec54507022931418aedb45366274003f4073329290d1c05a011110cfc08a0e8ca4a6942d221994c44441fb4116e003a3292929291111111111111126989ed1f627b1bdfe8aaca464628b1459d6cb562229b22160b6d802d031cc20298382c64ccc866ee89650149499635b6084e09acc80cccc96d0b700b60e09696d26665c8a430705cc999905182c1c1999999999913d8bae8283152d5d06f74141e08a4e82839914d942b055833360226258aa52a6a58c8d8d0cbe85b41e9b2913122b415a42a6a694646c6d29293046a2a909a9358d018d8d89f44c2a6a626262636369460aa6a636363636344f62eb152d5d05071251ba0a0ea452741adc68a6cae4840019084210c40d211c5c48e73184c1304b108471712208e2488c260982104221082710171238a16d8c22890211c5c485a42108e2e2e2e2e24175800c5464141b84f6c149905064141b88a6c991c803cb240a3cbc8b4c32725856790c7c825d015d5d21000647118431014845d5d1b9b9e5e5800605a7825802f322eaeb1ce5120e22eaeb21482ac22eaeaeaeaebc89ec5e627b7914589ec4f62f31498bcc506283141ae8a6cb11ce73cb24e72148522021210813a80dcdc91c84208c41908421d6e5c8431c80d4150d104210eb728423c8821084228508421d6e50875709edc27b18d8a8d027b70c8d028340a0ee45364924221042084210842d689a0afd0863042d31052e211084791085ad2102408484210212102608449118216b4210807403a2682e710b4413d8fec546813db052621419031710a0f429b241318c6318c2118c6d214c1b19b06b0bcc26f16b4851bc68204851824c6ac16b4630804c0263682dfd08c27b1458a8d427b1f18a4cc1878a0c507a14d8ee8858c0ac217bc210841212210682a10405108462628406804211898a102121021189888421418e2c5d638b151a04f638b149885766229b1b7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c80 : R 80 16 0xa090f01d9a21fb41b1a18447f1111a14c07474261c054c4074688214608808ee8408d11fb41111114088889ed1f641b155a889ec8366b320d8a2c5162a31114d9008cee08808ee833b43a99d446f75758432603c3261c1d710b3ac11044208f400510a21d425d4d5d5d5d50eaea02ebe13d8bac5162a3751bd92ec6064bb15dba8a0dd4536434e400545454549264b0ad0a130a6a2a2a34b119c8204802a5a42d23886202c2c28a90840168a8a96e05704b42c2968d2c85a0728908585711c2a05d20ac2c2c2c2c2c28082a27b16989ec545162a27b15141c282de2d3141e48a6cb4dc5ae154290a44042a109a13542102749c2a47210841908a1a172104721080d40ead10a1a142100023c88210842108754211428a1a1a1421c27b709ec54546813da0507420b3a05067229b256211084084210c8c9a8c9a8842210f50810d8c43ab10885a41519191085415120424210842042420442210c848c9a8c9a884209248843d117c4322191919108827b1998a8d027b10a0c822b8c82be21419e8a6ca58c6318c631864c2118c207a146c1ac323234b0f9c442363378d042902428c12630c922cc61049804c6113c4471910c8c8c9088c27b2798a8d427b3087e322931418a0c50629b22e10b1815842f78421080404420d05421252442202a109292210834084084840849292210850627b1758f4c546813da48c0c42bb3d14d8d69a9a9a9a9a9a9a922cd4d4d49566b291a90548e3531a9a90923d70a9a9a9a8d4c766490a9a9ab892a48d64435211908c8463d3151934c8466a3031e98facf4536404422102308432324108442080e84089441fb884323221a5883df110b482b41a18902121021210842102d08421910c848c8c90d4646464421124420c6c437209ec6662a3409ec428319055c42832085e28314d94900b402ae109d0800a9e883e7a20b9014429482426521598f0c822008e218f440f202ca523d2080e494a4e390069e87de43d94801eb925272887b29389294a4032248957294a5294a5220a0c50627b13d8a2c54627b13d9e8a0e40a78a0c50721419843882a2a5a2a2a84210a4220604550871ca05503a34585681810909813540aa03ff40a92151542108c2308b40c0a1082d15154791044108814210840aa1b508440a20606050813d8bac544f62a28b409ed028381051d02833914d96821021d58845a2a52526a2110f44810908259a10212102fd108a4a4421168a88a445252522109ec826813d885564bb15194827e21559e8a6c6f503abc60a4a43f717e87df8c610528120bf78c6318c60a445253fa213d904c99627bc0a8ca46462ab1558aac5362d284083e7108a4a476620f7c45a34b207ae240848409024209668408444211488a4a4a4a4a4422d3e989ec82681bd885565209b885564bb1518aac5363b8020054b41400a8d8c00948546860948081515000547a74b0ad290484ca401e1d045a2a2a5b815c52d29168f0e9294a8d3484a54a4a520194a5294a529484f62eb151418a8f2c544f62a2839025e533141c85065310808c22f9885081a9a88443d1605815a108420210a10108040442840421420211ad49a88427b175c05462141c04f66a093886b67a29b1b1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c96 : R 96 16 0x101d5c2108405cf840c08b8e33bdd16fe180909842013080b6f084218842108130e1084210842108181818181dd1e189ec5d7013dc0517013dc0831e28315d8a0c536420e16be03b3428c0a4a5c82d1cdb85a77130e022dc40746e1180e8d0829428c110261a205282929292929a20b488627b209906c4f6a227b29061c8362ab2c58a8c55681b2197410183838d5c8719c49370b3f083a03c3261c1d885a9044110823d009441c8357049af9c6b44380684b313d904c5162a30c18dec46632325d8aec97643b141a06c82a10108428420a5284212942af8a022498850842108421010850809821080262143d08294a60842f294a165e10140508084c6084a13dc05462141a84f7013db052621ad8a0c5364626318d0318c6108c6155cd835a1014bd901cd89ce2009c0de340c126353185e3009858f4410a1220c1306660131184f628b151984f6a13d8f8c5262831ad8a0c536410a508c21210a5084252854f1128853f10908149d8c10a1e2137c4a52a14e0864421684242048123c8821021294a628746c608425294a18d8e8d427b1458a8c4283409ed829310a0d42c38a0c5364d02c3614580b0c57f15dc56f202884a7df79f60c159ea6a6941858f0c82522a8c2af8aae40552948ac50a9e452a35143454714dc8caa7d147d9413fc4cf246c6b2443d8d8d01018d8d53ea94faa546b091b1a197c6c69050628313d89ec5162a31418a0df44f60bf8a4c50635b8d1419bb08926214210811821105471168842081885084210108508420280a10109941084f62eb10a0e02a3809ec83629310d6c50629b193c61102d1d58a7e20818a6f8c6318c6318c220812205a22d1e9840c427b175e0546a227b2658a4c5062bb1418a6c5aa108421014be01b315149d07228fc310c421084051784210c42108404f784210842108403668391539409ec5d7013dc05170141906c5262831ad8a0c5363d30242021cd885081182143c445308a0e413fc581605615a10842027bc190808428521011488421110a1014050f421084202132a69465042a46b089de27b175c05162141c04f6533149886b6c228b1418a6ca1c4273884881182137c44135c826788a4421088848809024404c7440426519410a825f89ec8262155a0a3641b1918855628b1518aac5363626318d0318c6319d4d835a1012bd901cd890f07581bc60130498d4c6308c026f2a0a5414a8308eaeaeaea61758a2c546613da84f63e31498a0c576ea29b1e9529465290a5290a4295aa12f0750a129dd4e0d8d0a52a1ad3866833ba0ced02528c6541504290a423ca8210a7215255143b3d6b48500a95a1d9a84f628b1518c6c506a13d8c6c52631b141a84b7d0a6c9fa108421012be1ba2a2538cedb5b618010184210127e10800c218842108091f0842108421086e8ab6b6b6b689ec5d7013dc05170141906c52628315db68a6c7c20c308407370842000710050049711118621885a16842108091f0fd842108404610814c2101e1c05086310842108414610f4210842022040240a088888a0440444444f62eb80a2e0283809eca662932998aed845162229b2ba = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c112 : R 112 16 0x5ea0347665a521a47b1a58e6e1a2008868d1f7a1a5a1a34b1cbc3718c0034b47377a26be3036be06b7008fe5a34bc60b400179e304a3145928c77627b1bd928c5262ab155e05162ab14d928708e4e8510d1d98071f29290d3998e2e3878e0e37f86883701a347f08683f4346f71bbc34343444444402d3f0899e1a3678d5e22222200f5c340222219f888884ce222233f8aac55627b13d89ec6f60db8c8c51628b1458a8c445565b439b1b9e03b3428c0c965a39b1b7d18c0daf2a3679694c0746a2a3014a88c07468518130d0a30131f18c2146023b96a3182d221caa31819dc4f64132c58a2d444f658b1918aac55781458aac5364d0363992cb48f635f94af181ade546af2d2618d4e263ca8d3e5a4b3c60b4ca72a12fe3033789ec5d627b13d9d0c52628315de051628314d8db7c80b4001a5c03478d0e0c60444467f2d2218104431d1fc897f8c0cef819bc4444b4a403a32d3e9e3022224d31111111088888e31813d904c4f637b3ad94eceb62ab1558aaf03cb112419285ad6318c63084630c6f6b5ac6f1a060931a98c2c1804c333dad6b588f76b59104091060982db06988c47331c8ec2a3509ec7162931418a0c50629b1d71184225221042084221062f1204210c8842d08484128e889444b825894750810908441081089824610746c6084224c90831b1d1904f621418e8a8d027b60c0c428320cbe28314d91cb28caeca3278682dac1b80db38647420360c18ff07043682fb1e18688866518dc3414343481a4dd0d20c5e1b333332e511959221ecc80cccc86ee868034347b73332c7389333332c24ccc866f3332413d89ec4f627b65141b28a8c4f627b06bc606283141cc8a0cce6d6b18c6318c6338dad601378d030498d4c6308c026c5ad6b585efb5aca82a0a8308e2e2e2e2617598e476151a84f638b1498a0c576e229b1be1d30e8e928e802c0000002dbd6b43a81d1d1d191d1d1d1d181c5ff1d10e8e98c3b61db128e8e928e928bce3a4b81db6b5a0739ce34f21ad00686090d0c546271d1eb5ad6807430fe874627b13d8e8a0c7479627b13d834e2931418a0c617183f428331000004fb0d15ac1a0c6036c0034b486c0120d01880989880c1a0a1a1a00d0068002db31310201a204900000008341a21a00d000c4c4c400a50c4c4003131313100a0c02eb00a0c03cb13d89ec053b4f98aecc450653f6b34c000181c5ff000c017dc4446d6b5ad611b5ad611c5806c23669834c1a7d0808c003c300480d44444444444440447027b175d879627b13d998c60628315d998c5062280b22db0bdf6b34c0b402f383181111b22d6b14dad611b59a60d30c621824588c0b47878c08888888e007027b209d855627b1bd998ca762ab155e0796224831e0318c6818c6a6318c62699b06b4202e7b2039b16be07b0378c12609378c6308c026269aa0a5415061ab03966a7a430bac5162a3309ed427b0e58a4c5062bb4fd8a6c8294a519465290a529485214a175dc4ae1d4285c719197390a52a14e39c81294632a0a83b4e19da10a42908f2bca8214328504a86546a323232e42a4a50ccc766a13d8a2c546e13da84f6320cfb8506a177c50629b29e016820e169b87660058414fbef3ec25209099486163c372140518f49a6e0553eaa529285d774a52706d0f54fa2dfca40169dd293859f71eca40203294a5253ebeca5294a5294a5270fec5063fb13d8a2c5467a27b7d13dc81971418aee42832f8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c128 : R 128 16 0xca43fb290ee1a0b6b06e03596d653efbcfb0010df03021a2a4338f0c350a33290be1a0aa0d6553ea95ba1aa215c354a6d04b74f594837dd656d6d01016d6d53ea83401a3efeeb6b6b6a9f45bf53e8a3ea53eb680e5b5b43576d6d0abc50628313d89ed944f6ca28b7d13d83ae2931418aedb45067416b590a30f519d909e8211cc41f924f94837b22d6b5946d6b594716f5ad64405b7442028ba3d0c0f4f844049ff5407ffea123c335e50d3f951ca023c325989ec5d76145a889ec1cf1818a0c57628b1458a0c5365316b58c6318d4c6318827b5ac126f1a0609360c6308c02627ddad6b58b6d6b2a0a82a05a6a5a6a02185d66391d8546a13d968a4c5062bb1418a6c72c74c3a3a4a3ac70c8cb01460081f1d40e8e8e8d2c7443a5a630ed876c3ba1d1d251d191919251a58e92e076c4a3a3232e631a5d07506464642464646a66a3232063242b31ed8b6c7562d313d8e8a2c7451627b13d8c976c5a6283169905e28314d9838005a5a1a0b6b06e036c0034b486c252090994803c30d000c0209c3414343401b2948040f86ca5202807a0000f640329068252906801294a54a4a5294a5294a437300a0c027b00a2c028b13d89ee45db1418aee42832abb22d6b14dad61cded6b08dacd302d0d1a586e318006b4c1a618c4303e3b4c0b46978c168002f3c62c28b2518eec4f637b2518a4c5562abc0a2c55629b1e42525251a5a03481a20d11298946a64a40390347f7420947ef2525251a5889444b825c12d86976252525179d0e40850f421d0420947d7251edd1c60869642960d2c6964ab2519251a5a081050444a6c60946976b1044616433179902e4ba251e5c66627b2514589ec4f63331498ccc506333203c9451628314d9e4e318c62d7be0581684829a8d4ec0a2000828f3f8c6317a0a5a0a353201c1400b8c0fcf8c6318c60b46c77a283804972d1a9968002db1c589ec71627bc0a2c4f627b1c58a4c5062bb1418a6c9643437180d0db5834350a21b00d0d29290d0d0d0d1e18ffe1a20d0dc6034143479f0d0d0d0d0d0d0d006868fee1a1a60d051111110d0d0d1f7c34343401a1a3db11111111003844ff0d5068f9e1a3d78888888001b20d008888044445b62202221a223c7868a0c344f61a28b13d89ec02931418aec34516222833cab11eed6428c0b47363f7a3181f9c1263efd8a6d6b28dad611b5910261a2027be3d8c22024796a3182d221824d18c0f0e27b209d8516a227b2c58c8c5562abc0a2c55629b220c62103421051840b4547d741c8f9f8c6318f6318c6318c6318c420130842d0f400610828c210518420a30816a0b454e5027b175e0517013dc04f641b1498a0c57628314d910e303e38f7f02d1d58f6e523951ebf18c6318c631824596c07a784ac0b49565a3d39509dc4f62ebc0a2c4f627b2658a4c5062bb1418a6c6c718f9016800600f3e3cb80444478fc60787c6318c630038c6318c60b46360f0c6e1f22778888968480d4b4e9622224ab11b088088888889ec5d781e589ec4f660b29d982c50628315d888a0c971c5301d9b877f80837101d9b84603b3428a1c1ae40686b8351044110325a20e40681c00203404fb13d89ec4f6a237b27d8c8c5562ab27d8a8c55629b1de4388c114ac44a34b1cbc837b8dde8720426fa10e261a06df1afd03636083df214b07463bb8ede4a33b410d1d050444b819d8e6e4111d9c75f1d5c74f251a1c4f647313d8dec1bf1918aac5563a38e7e28b1518aac53655e212144421148842111090820688a5620d0d206a102121052b420420d030021068042ab13d904d037b1f18c8c42ab2698a8c55629b1a5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c144 : R 144 16 0x28682828282ca40a0a0a4eb8282828682c14faa7d050501cac1414146760a0aa055294005511fe0aa53aa9f43434343435d6e54faa7d529f40075b903adc8dcc145060a2830513d868a8df44f601498a0c577722832ab0d2d05273c0a64e3814c9bf05395933e4cb828eac34140a60b294893f23dc165290690df29068e3e31fca529014c56794a5294a529482f71418a0c4f627b1458a8c4f627b90a4c5062bb90a0c9881434141414154fa0a0a0a4db8282828682828282d09460a0b294a40a4c7828282828282ca520523bc165290686ca41a1a1b294a54a4a5294a5294a437305141828a0c144f61a2a317989ee42931418aee42832960d1e1828cee449af91269c146760267c8499705263c14149672958682c8828084175a0505d1b5ad00eb5a0d219c3401a1a38b8e1e2fb0d0d17db2eb40185c88c2e45430b261f5ad00566090accf75a0ddf5a0b5f4167e80744bfe82ef13d89ec4f627b1458a8c4f627b083c6062831418a0c507a1419d68f0c6772233b21251f4453928f46d00eb5223c3211e18f0c7ff1c1c6ff1e18f0f03c3b6b4423c3911e1c8f87870d688478642123c335d6b5a0b1f5a01d12efa0b7c4f627b1458a8c4f627b081c6062831418a0c507a14195c02828692de0a0a0a0aa7d050505059481414143414141415080505050560eac1414141496729582828282828014148e7313131310d0d0d0d0d0d0d3131639c4313131610c4c406262405141828a0c144f61a2a317989ec02931418aecc45065ece3805b294a52a01a1a5a5a0a1a1a3c3050d31834c6318c6318c63194a0d0d0d0d0d7171318ca348c0318c4af9804ce2a5294a529847171038b89034506613d868a8cc283509ec02931418aedc45064e8bb801015db2ed94a050505902828292ae0a0ababa0202baba0a0b8c2ed940aa690580282c2c28282828cec1414c60d328c0053126e0a632ea835943434343435757540522a94ba002eae8175746e60a27b051418289ec3451627b13d8052628315dae8a0cc8d5e01f2a0fb052940aa928154a502a940202a7d050d058295ef2a00a0b43420a0a0a33b0541946328ca5194a3194a50686868686badca94a5294a739d6e40eb72e509ec14506a13d868a8d427b00c8c5062bbb9141953c824040652948143414154a050505253c141652010194814b4141540aa0618282ca412132902928e0a0a60532a5291892f0594a4a0d948343436529494c94a5291eca5294980a27b051418289ec345462f313dc860628315dc85065ac1a4a0a3aa5214a53093f1919050edf5a05118c624dcc6328c63125e63113e63194a0d0068dee4318ccbad294a518c65294a610d231e98927d6836fd68860131b41778a0c506613d8a2c546a13d83de2931418a0cc48fe850658848b921ea241c8ff2123dc8efd11ce2510ae4240f8fee3778c5e6237f5a50baea153cca52b4422039a446b919fad06cfad056e601d118e2e31718a2c5162e317183ce3931418a0c8bf22df42832653131010131118881414348af0505502a9f414141640a0a6262020262620a1a0a0aa05420141414152524141414148a72519888c0a651800a63113e6318a8343434343434c4c54e5114a31610c4c406262405141828a0c144f61a2a317989ec02931418aecc450666f6b5ac6340c6318c6217ed6b5bde378d830498d4c6308c026225ed6b5ac47bb5aca80ead505418460b6c166430bacc27bb0a8d427b1c58a4c5062bb1418a6c7cd465294a5214a5290a429442b8e8c8e8e8e909e81294632acab0ee874750a4128e928fde8561565589474750a171d08149d1e541504284a77214a50aa8746e0d7f885294a18d8e8d427b1d13d8e8a2d427b077c526283141a888f1418a6cbb108d1221d02b5908c6116423de4411028421b508518341541ba2842141a852141ae49a5108408063a3a284203408420341a2840ced08421033b421c0421028313d8baf444f7a228b409ec63629340aec50629b296 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c160 : R 160 16 0x18c6318c63118e630e2d4a60f6c86655790cc75f218c61d1a94a529463194c2a9d84318c4933153e54b90c32b1b58a8d432b08dc5262cb14d8b2c5966295c7c4c2db328c2db31b402616d98da0bbd431b5916d8b4f02dbb0bcc75718deb5a1d1a8666af0cce0a18da95a1d9ac848b4cd564637ad68397d6b403ad682e713d89ec5162a313d89ec22f1498a0c506283141e850653261d599461d5982ef3140ea1d1ac8eaca8f1d1902e3a78e8d43b350ecd43a3592a1d6443725dc2e71958cac6d62a31958cac2271498b2c5362cb1658ed18c6318c63128cc622fcc630a0d4a191698ccc747218c629ff430b9850663294a518c652946518c324318c53b98a6fd071e619314ce63688613d984f66318c52f94ae6d18a4f3188e4c523994628fcc4ff8aec5d66247c8b730a0c5d6a223c6482f203c73f197f4307946f835942efa85875096eaf1850632217e8387190928bc24c73bd060e51389ec577a01287c04c283246109050b88422d10840f310834150820288a462202a101a010841a042042420426004210a0c4f62eb1e98a8d027b1e98a4c42bb1418a6c6cb184124cb4756507881e6457e318c6318c6103b340904b32d1168f4c1e6213d8baf02a32c189ec9962931418aec50629b18210875650b884212588427510940a8428144a12815080d008420d02102121021300210850627b1758f4c546813d8f4c526215d8a0c53635e0b805c02d85652014141524141414146a6523051029882828282e300b6502a9a41600b0a0a0a0aba0a0a63069946053186a6605506e886868686868686a9ca2280c2300020289ec145060a27b0d14589ec4f601498b6c576014d96923c8f22021294a0552940a8521481294a054203492688211ef2208a14210ea841946320ca3190652101a1a8420343508421084218e421427b40a0d427b0d151a04f6e191a0576014d9220844a507884212142108644216842318c353318c8318cc318c44fa101ac10688a562118c6d10d02102408463190840982118c6618a46c60802118c630b6ca0710a0cc27b1698a8d027b60a4c4283313fe28314d94e06948c4850982008c6318c63190a0d018c1a0428c6428c6330063187a693b309ec7a62a3509ec7a629330aed27629b17710842108421084843282108c39ba0b6d08108c842042330926ca08461798e2c49532798a2d0a1b2798c0c42832518bad2a6a1319805050d1d58686822c7560a1a1a1a5a5a0a1a1a3c3050d7105057133880868286801434917057171710d0d0d0d0d0d0d7171710d50693ee1b20d006868693dee202e2e200022c586e2e2e20038b881c5c46e61a2830d13d868a8c3450627b13d8052628315db88a0ccf814154fa0a0a0a0b290282828293ce4ef82828282868eac1415a5a41600a0a0273c1414146760a0a0aba0a0a0a00505243c157575743435943434343435757400c9455d5d5d00175740baba37305141828a0c144f61a3cb13d89ec02931418aed7450662a1a3ab05690138e06b26fc149464d7934e0a8502a94a03582a890705529d54fafa1a00d1c9c64775029f54faa53e8042775006feea12b0bfc50628313d89ec5162a37d13d842e2931418aec256283271 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c176 : R 176 13 0x2b0858c1906608c2312bf8c6318b0bc210824421008858c6318c6318c210212102116d04213d8bac4283c0a8d027b36d8c0c42831418a6c6ecd67101c60ca300c0319c718c00abc42b8168480d406032158b18c6318c631850b4d431b529c4b4636e2e25fb717142d89ec5d67c3141e0b5660b13d9f0ca7628315db88a0c8a2c4abb34c00963531a58d4ca4634b30d4f0023255ed6b5ad61cded6b58737c5ad6b34c1a61069f420d300258d2c467025848d2cd40461e7808c04618f808c04ae72b7c4f627bb0a2c4f627b095c5262831418a2c51628314d961aa085414a5214a32bca5420e80f0c77f82b10b048e088221047a10441c8504a8d5c1e3848d0a01512cd427b1458a8d427b093c646283141a887628314d8f4306a6c70c8c8cb0a4632619096129ee1e18c8c8d2c746c66296a0f0c6465cc679d0750646464956321232324ab2458c8cd18c01a0f4c4f627b32d8a8c97627b19149996c50665b2b5c50629b25f5214a1d19051d1d1a582887740a3a6318c6318c61a998c49ba94a251d251a590d8360d6251d5294a318d052984318c2a61d5b000218c630b6c7563a27b309ec74516a13d8b4c5262d314198a471418a6ca0834941475485286464144cd02876e6318c6318c6618c497a9432321ac218c6150d0294a518c65294323243049864c6a3232c21a4630b6c756c13d984f62d3151a84f63230360a0cc51f8a0c5364ca6318c6318c6318c61cd98c46fa90a50e8c8e8e8e8d2c821dd0e8ea94a251d251a590c631894754a528c63414a610c630a98746c159f086318c31b1d1984f63a28b1d145a84f62d31498b4c506629fc50629b291340c6878c68194641950c42d0842108130e10840261082a1e800c21084150841c870a9ca1427b80a8e027b809ec7c63231418d6c50629b1b8318c6318c6318c631986311aea5309583a323232353630863185683435214a5294a528c63294a1919191334c0ebc64646486318c3232321d3b086318c2d3249988e6333151a84f6c2b3c642476266cc53b8a0c5365466318c6318c4933188cf52983531a58eee4318c3a3d9189d4a528c63294a6118563ec90c6318ab72a7cc42331d8a8d44232afc5263eb1f598a6f1f58a6c79cc3ab328c6a62919892750e8c9266a4ab1dbc7467a3a351aa8746a1d992acd4f4d4f4966423211932c546583211932c5263eb1f58fac5363726318c6318c636b4630bccc631b4463a94c1598c2c945663a30b1d9c86318637ad6861f529485294a318ca5294a60c8c2c3af610c630b4cc55beb5a0e7f5ad0b5ad10c6318c27b1458a8d427b08fc5262831418a0c5066297f42832d5 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
theorem safe : ∀ i t, pD2 i = some t → ¬Possible full target t := by
  apply pageAfter2
  exact (appendSafe (appendSafe (appendSafe (cs c0) (appendSafe (cs c16) (cs c32))) (appendSafe (cs c48) (appendSafe (cs c64) (cs c80)))) (appendSafe (appendSafe (cs c96) (appendSafe (cs c112) (cs c128))) (appendSafe (cs c144) (appendSafe (cs c160) (cs c176)))))
end CpD2
namespace CpD1
def R := chunk2 book cuts 159 pD1 pD2
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN pD1 i n := chunk2Safe hcuts CpD2.safe ok
set_option maxHeartbeats 0 in
theorem c0 : R 0 16 0x43985de80b9c2df0b5c41678484858e15f8a415ba02af3e5e02a70a7c5609093e5852e29051e8f08287090940906e390088af61212121212132109ec5d628b15189ec4f62831418482be2831418a0c5365066db09fe2427794a4137848484ce12f808084af12127cb12b0484982c24708fc04065e915ec242624237010194a457b0909010101010113d8bac5165ab13d8dee4283091498a0c5760229b25508bc2274043f2259842e1078820707fc402020fba01ef903ce0efe01d7073c56071c1bf10080a0dc68f08af6810080c824457b90804040404044f62eb1458a8c4f627b055c5262831418a0c5060229b27c43d836fe06bc2424246060d3833e020cb848a0c2427c0c7848484976d1060c382fe020bb848a0c2427de0905bfc0b3f8ea7ef048484848482be02021229301055c244f61212020212124966318c6308c231b4850c8c92826e2360d6d69032811bc652343223049864c48bd6b4230098da053cc09381ae067a80b719027c08701fcc0a3e80171d510b1815842f7842104884201108c0a64192446118c50849491084626292922118988846262210813f047c1171e9818e802bd24097100ee620078e6a8a89494826e2c604444a4a54458c604444a458c0888888b18043c0ef51029ca408f015c04fc025e220038aa6316b7bdef0484848498127047c11701010101f7824270087d8040718b5bdef7bdef7bde09090101090909090101041c0ff301ee0202020227b151f84f61230300dc5760229b22ff7824270077d8040716f7bdef7bde0909010109090101039c0df0101175986fc6130926d8baccd6025a313d8a0c5aad8b5bde0909035c7a602036b5b1ef7bc121212136c5ac02020203ef7bdef7bdef04848080848484848080dad6c0080808089ec5d7e13d848a4c51628b0114d8fdfbc1212067818e02036c7bdef7bdef0484808084848080d80bfc00808a8cc37e36184978c546503012d98a2c5062d58b0484816e0578080fbc12138029ec0203ef04848080fbc0203ef7bc27b30989ecd86126bb21d98ac04ad7e1418b562def013e04b80808484fbd8023ec02021213ef7bdef0080848480808c0c9b62932f1f8d763032e180938c245062d58b7bc121204380fe201dc0404403780ce02ffbc12138c00ae027dac02038c5ac023807fef7bdef7bdef7bc12121212020212121212020202020202020201b8bac5162a3f10ec246060229b259c5bde0909010100bc027f782424040716007fdef7bde01010909010115d99ac516503f18ac24b860250b1418a0c5ab16f782424017003c0407de0909c000f60101f7bdef782424040404045365a314d96cfc56b092718a6ca160228316a = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c16 : R 16 16 0xb122ec651875662fd984cfc5b16c62d8b63d839de02709d3c6302f3e00702efa8746a431a87465a8737136db8845e27b175e0547814189ec4f687b1498a0c57628314d90cdbd6b5826d6b0baf6b5806d6b122ecd30851d58b7e29fae898f6b5ad6b08af6b59a60d306984285deba13fae844f613d89ec4f7614589ec4f60db8a4c5062bb1418a6c8555802dd941205b2f9a85cf02d922d40205b2f9aa1ef79449350a6ea12ffdea18130c41785cc3def7bdea10b9ee4277b9087c4f627b13d89ec5162a3f09ec1af1918a0c57628314d91d8eaf06b6061f8d4be64ab171cd42cf9009a84de3ab1d5830c9261212122db948e425b830c746121247b4258e8e44fb09090618e8e43b309090b1c242644b326589ec4f627b2658a8cb0627b091818a0c57628314d952185bf328c2db8a5e2938a3e612bc4a75091e32233889e207879e6c0b5f6d076e321c7a835737942d3e8317190afcc122cf9cec597163f4133e81ff3008b0e2bf8aee2b789ec4f628b15189ec4f60d38a4c506283159c55f1418a6cb54bf62abe054f15902a3fbc2245a484882cf31011040e5fb14fd029ba4948c52f149c51f31127d0243a497ec95620388c43af49259a04624b34911884be6221418a0c4f62eb1458a8c4f627b067c52628315d8a0c53655228be050fb3e8a0fef09fe5f3909ee121227784de27389be26b840e267898efa25fca425b895e253893e020202fa23fc845f10fc3f70f1c040641c3be869e02020320adc0404257010107dc50628313d89ec5162a313d89ec1971498a0c57602283309b092f6b5ad6f7bd023a3123c4876d11fec136b58477b5ac036b7bdeb5ac21bdad6b7bc1bffbc19bfbc187c0855eda127b683de27b175d84f76145f84f60c78a4c5062bb1418a6c8dac237dad6b34c024244672fdc845fb7ad6b1b4ed6b00dad6b048484d8da76b582425a612804848484c81e713d8baec28bb0a2c4f627b092ed8a0c57628334d8fbe316115d449865247b113c9578c604471110ff18b086f8c58da76b1b4f18b073e5286b510cbf1ec085f8109c44307293e5e027073b1130588838f801c083e27b175e051627b13da20c52628315de051628314d94c28882e5284b103c407c07fe221fb9486eea2193e03ef0f9c442ff290a5f09eb11091c441bfc07be27b20989ec6f60c38c8c5562ab1458a8c55629b1d7b07af6b5ac88608e8c3cf14c878f6f5ad609b5ac036b5ad6b5ac6d3b591040910c114c847f32213d8baec283b0a8c4f627b05fc6062831418a0c5363b760efed6b59a61227d876e1d78080dbd6b5826d6b074f6b5ad6b5ac1cfd8040406506980080c828f0101010113d8baec283b0f2c4f627b05dca7628315d808a0c7fc74701d1872e05b2f9fbde09090e3c96720e1e1802ddbde0dfc24250d61bbc25037186de05b0a1e40205b2bdfbdef7bdef0484848484c8dc627b2098a2c54675313df84f6120b78a0c57628340d935a18e01b386be2245fbd523a30d5c51a1a7c301a3867e2b7bc19bd4c032f0c9c51b0a9091050f1a0222bdfbdef7bdea9146846f1a213d8bac5162a31418a0fc27b059c5262831ad8a0c5364a43a383a863e05b2f9fbd21d9862e4b3010175c016edef061f28060e17fc0040641205b2bdba85ee05b2bdfbdef7bdef48dc60202020227b1758a2c546753141f84f67533598a0c5760229b255 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
theorem safe : ∀ i t, pD1 i = some t → ¬Possible full target t := by
  apply pageAfter2
  exact (appendSafe (cs c0) (cs c16))
end CpD1
namespace CpD0
def R := chunk2 book cuts 159 pD0 pD1
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN pD0 i n := chunk2Safe hcuts CpD1.safe ok
set_option maxHeartbeats 0 in
theorem c0 : R 0 2 0x1fe07bf80ef09039c0df035c040cff018e1205f816e057814e0204ff8097f011fe021c2407f0101dc0406f13d8bac5162a313d89ec0671498a0c57628314d8fc62def048480be02b8080fbc12138013ec0203ef7bdef048480808080808e01f806e017f802709007c017003c04007173 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
theorem safe : ∀ i t, pD0 i = some t → ¬Possible full target t := by
  apply pageAfter2
  exact (cs c0)
end CpD0
set_option maxRecDepth 32768 in
theorem close_9_4 : ¬Possible full target (MorningSuffix.rootState 9 4) := sliceCut_sound (hcuts 15 (by decide +kernel)) (by decide +kernel)
theorem close_10_3 : ¬Possible full target (MorningSuffix.rootState 10 3) := CpD0.safe 0 _ (by decide +kernel)
theorem close_11_2 : ¬Possible full target (MorningSuffix.rootState 11 2) := CpD0.safe 1 _ (by decide +kernel)
end ExactFront

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness14 : Circuit := ⟨[⟨.and, [4, 1]⟩, ⟨.or, [5, 0]⟩, ⟨.or, [4, 3]⟩, ⟨.and, [8, 1]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [7, 6]⟩, ⟨.and, [8, 0]⟩, ⟨.and, [9, 5]⟩, ⟨.not, [12]⟩, ⟨.and, [14, 10]⟩, ⟨.not, [13]⟩, ⟨.or, [2, 15]⟩, ⟨.and, [17, 11]⟩, ⟨.and, [18, 16]⟩], 19⟩
theorem upper14 : HasCircuitSize 6 (fun x : Fin 6 → Bool => (3544387868982288552 : ℕ).testBit (tableIndex x)) 14 :=
  ⟨witness14, by simp [witness14, FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_127831__k14

open PEqualNP.Outside.V_meta_127831__k14 in
theorem PEqualNP.Outside.V_meta_127831__k14 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3544387868982288552 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3544387868982288552 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t) := by
  refine ⟨upper14, ?_⟩
  intro s ok
  obtain ⟨b,u,total,bm,um,run⟩ := Core.MorningSuffix.counts ok
  by_contra! short
  by_cases h9 : b ≤ 9
  · apply ExactFront.close_9_4
    exact ⟨b, u, by change b ≤ 9; omega, by change u ≤ 4; omega, run⟩
  ·
    by_cases h10 : b ≤ 10
    · apply ExactFront.close_10_3
      exact ⟨b, u, by change b ≤ 10; omega, by change u ≤ 3; omega, run⟩
    · apply ExactFront.close_11_2
      exact ⟨b, u, by change b ≤ 11; omega, by change u ≤ 2; omega, run⟩

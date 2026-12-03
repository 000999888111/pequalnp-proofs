import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127662__k14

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
def isStrictAsc : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => Nat.blt a b && isStrictAsc (b :: rest)
theorem blt_lt {a b : Nat} (h : Nat.blt a b = true) : a < b := Nat.le_of_ble_eq_true h
theorem ble_le {a b : Nat} (h : Nat.ble a b = true) : a ≤ b := Nat.le_of_ble_eq_true h
theorem not_isEmpty_ne_nil {l : List Nat} (h : (!l.isEmpty) = true) : l ≠ [] := by
  cases l <;> simp at h ⊢
private theorem isStrictAsc_lt_all {a : Nat} {l : List Nat} (h : isStrictAsc (a :: l) = true) :
    ∀ x ∈ l, a < x := by
  induction l generalizing a with
  | nil => intro x hx; cases hx
  | cons b rest ih =>
    simp only [isStrictAsc, Bool.and_eq_true] at h
    have hab : a < b := blt_lt h.1
    intro x hx
    cases List.mem_cons.mp hx with
    | inl eq => subst eq; exact hab
    | inr mem => exact Nat.lt_trans hab (ih h.2 x mem)
theorem isStrictAsc_nodup {l : List Nat} (h : isStrictAsc l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
    cases rest with
    | nil => exact List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩
    | cons b tail =>
      have hlt := isStrictAsc_lt_all h
      simp only [isStrictAsc, Bool.and_eq_true] at h
      exact List.nodup_cons.mpr ⟨fun mem => Nat.lt_irrefl a (hlt a mem), ih h.2⟩
theorem isStrictAsc_tail {a : Nat} {l : List Nat} (h : isStrictAsc (a :: l) = true) : isStrictAsc l = true := by
  cases l with
  | nil => rfl
  | cons b rest => simp only [isStrictAsc, Bool.and_eq_true] at h; exact h.2
theorem isStrictAsc_cons_of_lt_all {a : Nat} {l : List Nat}
    (hlt : ∀ x ∈ l, a < x) (hl : isStrictAsc l = true) : isStrictAsc (a :: l) = true := by
  cases l with
  | nil => rfl
  | cons b rest =>
    have hab : a < b := hlt b (List.mem_cons_self ..)
    have hblt : Nat.blt a b = true := Nat.ble_eq_true_of_le hab
    simp [isStrictAsc, hblt, hl]
def maskWords : List Nat → Nat → List Nat
  | [], _ => []
  | w :: ws, m => match Nat.beq m 0 with | true => [] | false => match Nat.beq (Nat.land m 1) 1 with | true => w :: maskWords ws (Nat.shiftRight m 1) | false => maskWords ws (Nat.shiftRight m 1)
theorem maskWords_sub {ws : List Nat} {m : Nat} : ∀ x ∈ maskWords ws m, x ∈ ws := by
  induction ws generalizing m with
  | nil => intro x hx; cases hx
  | cons w ws ih =>
    intro x hx
    simp only [maskWords] at hx
    split at hx
    · cases hx
    · split at hx
      · cases List.mem_cons.mp hx with
        | inl h => subst h; exact List.mem_cons_self ..
        | inr h => exact List.mem_cons_of_mem w (ih x h)
      · exact List.mem_cons_of_mem w (ih x hx)
theorem maskWords_strictAsc {ws : List Nat} {m : Nat} (h : isStrictAsc ws = true) :
    isStrictAsc (maskWords ws m) = true := by
  induction ws generalizing m with
  | nil => rfl
  | cons w ws ih =>
    simp only [maskWords]
    split
    · rfl
    · split
      · apply isStrictAsc_cons_of_lt_all
        · intro x hx; exact isStrictAsc_lt_all h x (maskWords_sub x hx)
        · exact ih (isStrictAsc_tail h)
      · exact ih (isStrictAsc_tail h)
def full : Nat := 18446744073709551615
def target : Nat := 9837269189620217653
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
def insertWordF (w : Nat) : List Nat → List Nat
  | [] => [w]
  | h :: t => match Nat.ble w h with | true => w :: h :: t | false => h :: insertWordF w t
theorem insertWordF_eq (w : Nat) (l : List Nat) : insertWordF w l = insertWord w l := by
  induction l with
  | nil => rfl
  | cons h t ih =>
    simp only [insertWordF, insertWord]
    cases hb : Nat.ble w h with
    | true =>
      have hle : w ≤ h := Nat.le_of_ble_eq_true hb
      simp [hle]
    | false =>
      have hnle : ¬(w ≤ h) := fun hle => by have := Nat.ble_eq_true_of_le hle; simp [hb] at this
      simp [hnle, ih]
def childFilter (a b : Nat) (ka kb : Bool) : List Nat → List Nat
  | [] => []
  | v :: vs =>
    match (ka || !Nat.beq v a) && (kb || !Nat.beq v b) with
    | true => v :: childFilter a b ka kb vs
    | false => childFilter a b ka kb vs
theorem childFilter_eq (a b : Nat) (ka kb : Bool) (l : List Nat) :
    childFilter a b ka kb l = l.filter (fun v => ((v != a) || ka) && ((v != b) || kb)) := by
  induction l with
  | nil => rfl
  | cons v vs ih =>
    have h1 : (ka || !Nat.beq v a) = ((v != a) || ka) := by
      have : (v != a) = !Nat.beq v a := rfl
      rw [this, Bool.or_comm]
    have h2 : (kb || !Nat.beq v b) = ((v != b) || kb) := by
      have : (v != b) = !Nat.beq v b := rfl
      rw [this, Bool.or_comm]
    simp only [childFilter, List.filter_cons, h1, h2]
    cases ((v != a) || ka) && ((v != b) || kb) <;> simp [ih]
def childF (l : List Nat) (w a b : Nat) (ka kb : Bool) : List Nat :=
  insertWordF w (childFilter a b ka kb l)
theorem childF_eq (l : List Nat) (w a b : Nat) (ka kb : Bool) :
    childF l w a b ka kb = child l w a b ka kb := by
  simp [childF, child, insertWordF_eq, childFilter_eq]
def containsNat (z : Nat) : List Nat → Bool
  | [] => false
  | v :: vs => match Nat.beq z v with | true => true | false => containsNat z vs
theorem containsNat_eq (z : Nat) (l : List Nat) : containsNat z l = l.contains z := by
  induction l with
  | nil => rfl
  | cons v vs ih =>
    have hbeq : (z == v) = Nat.beq z v := rfl
    simp only [containsNat, List.contains_cons, hbeq]
    cases Nat.beq z v <;> simp [ih]
def allowedF (d : Nat) (l : List Nat) (z : Nat) : Bool :=
  match Nat.beq z 0 with
  | true => false
  | false => match Nat.beq z d with
    | true => false
    | false => !containsNat z l
theorem allowedF_eq (d : Nat) (l : List Nat) (z : Nat) : allowedF d l z = allowed d l z := by
  have h0 : (z != 0) = !Nat.beq z 0 := rfl
  have hd : (z != d) = !Nat.beq z d := rfl
  simp only [allowedF, allowed, h0, hd, containsNat_eq]
  cases Nat.beq z 0 <;> cases Nat.beq z d <;> rfl
private theorem mem_insertWord {z x : Nat} {l : List Nat} (h : x ∈ insertWord z l) : x = z ∨ x ∈ l := by
  induction l with
  | nil => simp [insertWord] at h; exact Or.inl h
  | cons a t ih =>
    simp only [insertWord] at h
    split at h
    · cases List.mem_cons.mp h with
      | inl e => exact Or.inl e
      | inr m => exact Or.inr m
    · cases List.mem_cons.mp h with
      | inl e => exact Or.inr (e ▸ List.mem_cons_self ..)
      | inr m =>
        cases ih m with
        | inl e => exact Or.inl e
        | inr mt => exact Or.inr (List.mem_cons_of_mem _ mt)
theorem insertWord_strictAsc {z : Nat} {l : List Nat} (hl : isStrictAsc l = true) (hni : z ∉ l) :
    isStrictAsc (insertWord z l) = true := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [insertWord]
    split
    · rename_i hle
      have hne : z ≠ a := fun e => hni (e ▸ List.mem_cons_self ..)
      have hlt : z < a := Nat.lt_of_le_of_ne hle hne
      apply isStrictAsc_cons_of_lt_all _ hl
      intro x hx
      cases List.mem_cons.mp hx with
      | inl e => subst e; exact hlt
      | inr m => exact Nat.lt_trans hlt (isStrictAsc_lt_all hl x m)
    · rename_i hnle
      have hlt : a < z := Nat.lt_of_not_le hnle
      have ht_ni : z ∉ t := fun m => hni (List.mem_cons_of_mem _ m)
      apply isStrictAsc_cons_of_lt_all _ (ih (isStrictAsc_tail hl) ht_ni)
      intro x hx
      cases mem_insertWord hx with
      | inl e => subst e; exact hlt
      | inr m => exact isStrictAsc_lt_all hl x m
theorem filter_strictAsc (p : Nat → Bool) {l : List Nat} (hl : isStrictAsc l = true) :
    isStrictAsc (l.filter p) = true := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.filter_cons]
    split
    · apply isStrictAsc_cons_of_lt_all _ (ih (isStrictAsc_tail hl))
      intro x hx
      exact isStrictAsc_lt_all hl x (List.mem_filter.mp hx).1
    · exact ih (isStrictAsc_tail hl)
theorem child_strictAsc {ws : List Nat} {z a b : Nat} {ka kb : Bool}
    (hl : isStrictAsc ws = true) (hz : z ∉ ws) : isStrictAsc (child ws z a b ka kb) = true :=
  insertWord_strictAsc (filter_strictAsc _ hl) (fun hm => hz (List.mem_filter.mp hm).1)
theorem allowed_not_mem {d z : Nat} {l : List Nat} (h : allowed d l z = true) : z ∉ l := by
  simp only [allowed, Bool.and_eq_true, Bool.not_eq_true'] at h
  intro hm
  have hc : l.contains z = true := List.contains_iff_mem.mpr hm
  rw [hc] at h
  cases h.2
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
def bitAt (w r : Nat) : Bool := Nat.beq (Nat.land (Nat.shiftRight w r) 1) 1
theorem bitAt_eq (w r : Nat) : bitAt w r = w.testBit r := by
  simp [bitAt, Nat.testBit]; rfl
def successiveDropsF (out r : Nat) : List Nat → Nat
  | [] => 0
  | q :: rest => Nat.add (match bitAt out r && !bitAt out q with | true => 1 | false => 0) (successiveDropsF out q rest)
theorem successiveDropsF_eq (out r : Nat) (xs : List Nat) : successiveDropsF out r xs = successiveDrops out r xs := by
  induction xs generalizing r with
  | nil => rfl
  | cons q rest ih =>
    simp only [successiveDropsF, successiveDrops, bitAt_eq, ih]
    cases out.testBit r && !out.testBit q <;> rfl
def rowLeBF : List Nat → Nat → Nat → Bool
  | [], _, _ => true
  | w :: ws, r, q => (!bitAt w r || bitAt w q) && rowLeBF ws r q
def chainBF (d : Nat) (ws : List Nat) (r : Nat) : List Nat → Bool
  | [] => bitAt d r
  | q :: xs => bitAt d r && rowLeBF ws r q && chainBF d ws q xs
def rowLeB : List Nat → Nat → Nat → Bool
  | [], _, _ => true
  | w :: ws, r, q => (!w.testBit r || w.testBit q) && rowLeB ws r q
private theorem rowLeB_mem {ws : List Nat} {r q : Nat} (ok : rowLeB ws r q = true) :
    ∀ w ∈ ws, w.testBit r = true → w.testBit q = true := by
  induction ws with
  | nil => intro w hw; cases hw
  | cons u us ih =>
    simp only [rowLeB, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at ok
    intro w hw hr
    cases List.mem_cons.mp hw with
    | inl eq =>
      subst eq
      cases ok.1 with
      | inl h => rw [h] at hr; cases hr
      | inr h => exact h
    | inr mem => exact ih ok.2 w mem hr
def chainB (d : Nat) (ws : List Nat) (r : Nat) : List Nat → Bool
  | [] => d.testBit r
  | q :: xs => d.testBit r && rowLeB ws r q && chainB d ws q xs
theorem rowLeB_sound {ws : List Nat} {r q : Nat} (ok : rowLeB ws r q = true) :
    RowLe ws.toFinset r q := by
  intro w hw hr
  exact rowLeB_mem ok w (List.mem_toFinset.mp hw) hr
theorem rowLeBF_eq (ws : List Nat) (r q : Nat) : rowLeBF ws r q = rowLeB ws r q := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp only [rowLeBF, rowLeB, bitAt_eq, ih]
theorem chainBF_eq (d : Nat) (ws : List Nat) (r : Nat) (xs : List Nat) : chainBF d ws r xs = chainB d ws r xs := by
  induction xs generalizing r with
  | nil => simp only [chainBF, chainB, bitAt_eq]
  | cons q xs ih => simp only [chainBF, chainB, bitAt_eq, rowLeBF_eq, ih]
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
def rowGrid : Nat :=
  let a := 1 ||| (1 <<< 66)
  let b := a ||| (a <<< 132)
  let c := b ||| (b <<< 264)
  let d := c ||| (c <<< 528)
  let e := d ||| (d <<< 1056)
  e ||| (e <<< 2112)
def diagonalGrid : Nat :=
  let a := 1 ||| (1 <<< 65)
  let b := a ||| (a <<< 130)
  let c := b ||| (b <<< 260)
  let d := c ||| (c <<< 520)
  let e := d ||| (d <<< 1040)
  e ||| (e <<< 2080)
theorem rowGrid_eq : rowGrid = grid 66 := by decide +kernel
theorem diagonalGrid_eq : diagonalGrid = grid 65 := by decide +kernel
def rows (w : Nat) := rowGrid * clip w
def diagonal (w : Nat) := (diagonalGrid * clip w) &&& rowGrid
def cols (w : Nat) := diagonal w * full
private theorem clipBound (w : Nat) : clip w < 2^64 := Nat.and_lt_two_pow w (by decide)
private theorem clipBit (w r : Nat) (hr : r<64) : (clip w).testBit r = w.testBit r := by
  have f : full.testBit r = true := by rw [show full=2^64-1 by decide,Nat.testBit_two_pow_sub_one];simp [hr]
  simp [clip,Nat.testBit_and,f]
theorem diagonal_eq (w : Nat) : diagonal w = tile 66 (fun q=> if (clip w).testBit q then 1 else 0) 64 := by
  apply Nat.eq_of_testBit_eq
  intro j
  let q:=j/66
  let p:=j % 66
  have hp : p<66 := Nat.mod_lt _ (by decide)
  have pos : 66*q+p=j := by dsimp [q,p];omega
  simp only [diagonal,diagonalGrid_eq,rowGrid_eq,grid,tileMul,Nat.one_mul,Nat.testBit_and]
  rw [←pos,tileBit 66 (fun _=>1) (by intro; decide) 64 q p hp,
    tileBit 66 (fun t => if (clip w).testBit t then 1 else 0) (by intro t;split <;> decide) 64 q p hp]
  by_cases hq : q<64
  · by_cases z : p=0
    · rw [z]
      have align : 66*q+0 = 65*q+q := by omega
      rw [align,tileBit 65 (fun _=>clip w) (by intro; exact lt_trans (clipBound w) (by decide)) 64 q q (by omega)]
      cases h : (clip w).testBit q <;> simp [hq,h]
    · have one : (1 : Nat).testBit p = false := Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega))
      cases h : (clip w).testBit q <;> simp [hq,h,one]
  · simp [hq]
theorem rows_eq (w : Nat) : rows w = tile 66 (fun _=>clip w) 64 := by simp [rows,rowGrid_eq,grid,tileMul]
theorem cols_eq (w : Nat) : cols w = tile 66 (fun q=> if (clip w).testBit q then full else 0) 64 := by
  rw [cols,diagonal_eq,tileMul]
  congr 1
  funext q
  split <;> simp
end MorningSuffix.Matrix
namespace MorningSuffix.Matrix
open SixInputPrefix
def sparseTarget : Nat := rows target &&& cols (full ^^^ target)
theorem sparseTarget_eq : sparseTarget = (rows target &&& cols (full ^^^ target)) := rfl
def bad (mono : Bool) : List Nat → Nat
  | [] => 0
  | w::ws => failureMask mono (rows w) (cols w) ||| bad mono ws
def cuts (mono : Bool) (ws : List Nat) : Bool := (sparseTarget &&& bad mono ws) != sparseTarget
private theorem rbit (w q p : Nat) (hq : q<64) (hp : p<66) :
    (rows w).testBit (66*q+p) = (clip w).testBit p := by
  rw [rows_eq,tileBit 66 (fun _=>clip w) (by intro;exact lt_trans (clipBound _) (by decide)) 64 q p hp]
  simp [hq]
private theorem cbit (w q p : Nat) (hq : q<64) (hp : p<64) :
    (cols w).testBit (66*q+p) = w.testBit q := by
  rw [cols_eq,tileBit 66 (fun t=>if (clip w).testBit t then full else 0) (by intro;split <;> decide) 64 q p (by omega),clipBit _ _ hq]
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
  let q:=j/66
  let p:=j % 66
  have hp0 : p<66 := Nat.mod_lt _ (by decide)
  have eq : 66*q+p=j := by dsimp [q,p];omega
  have hit := h.1
  rw [←eq,sparseTarget_eq,Nat.testBit_and,Bool.and_eq_true_iff] at hit
  have raw := hit.1
  rw [rows_eq,tileBit 66 _ (by intro; exact lt_trans (clipBound _) (by decide)) 64 q p hp0,Bool.and_eq_true_iff,decide_eq_true_eq] at raw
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
def pairTargets : Nat := rows full &&& (rows target ^^^ cols target)
theorem pairTargets_eq : pairTargets = (rows full &&& (rows target ^^^ cols target)) := rfl
def difTable : List Nat → List (Nat × Nat)
  | [] => []
  | w :: ws => (w, rows w ^^^ cols w) :: difTable ws
theorem difTable_eq (ws : List Nat) : difTable ws = ws.map (fun w => (w, rows w ^^^ cols w)) := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [difTable, ih]
def except (i : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | p :: ps => if p.1 == i then except i ps else p.2 ||| except i ps
def sensitive (ds : List (Nat × Nat)) (i : Nat) :=
  collapse 66 6 (pairTargets ^^^ (pairTargets &&& except i ds)) &&& full
private theorem inExcept {w i p val : Nat} {ds : List (Nat × Nat)} (mem : (w,val) ∈ ds)
    (ne : w ≠ i) (h : val.testBit p=true) : (except i ds).testBit p=true := by
  induction ds with
  | nil => cases mem
  | cons cur tail ih =>
    cases List.mem_cons.mp mem with
    | inl eq =>
      subst eq
      have hne : (w == i) = false := beq_false_of_ne ne
      simp [except, hne, Nat.testBit_or, h]
    | inr later =>
      simp only [except]
      split
      · exact ih later
      · simp only [Nat.testBit_or, Bool.or_eq_true]; exact Or.inr (ih later)
theorem sens_sound {w r : Nat} {ws : List Nat}
    (hit : (sensitive (difTable ws) w).testBit r=true) : Sense full target ws.toFinset w r := by
  simp only [sensitive,Nat.testBit_and,Bool.and_eq_true_iff] at hit
  obtain ⟨q,hq,yes⟩ := collapse_witness hit.1
  have dom (i : Nat) : full.testBit i = true ↔ i<64 := by
    rw [show full=2^64-1 by decide,Nat.testBit_two_pow_sub_one]
    simp
  have hr := (dom r).mp hit.2
  change q<64 at hq
  have atBit (v : Nat) : (rows v).testBit (66*q+r)=v.testBit r ∧ (cols v).testBit (66*q+r)=v.testBit q := by
    have bound (n : Nat) : clip n < 2^64 := Nat.and_lt_two_pow _ (by decide)
    constructor
    · rw [rows_eq,tileBit 66 _ (by intro;exact lt_trans (bound _) (by decide)) 64 q r (by omega)]
      simp [hq,clip,Nat.testBit_and,hit.2]
    · rw [cols_eq,tileBit 66 _ (by intro;split <;> decide) 64 q r (by omega)]
      cases e : v.testBit q <;> simp [hq,clip,Nat.testBit_and,e,(dom q).mpr hq,hit.2]
  have good : pairTargets.testBit (66*q+r) = true ∧ (except w (difTable ws)).testBit (66*q+r) = false := by
    rw [Nat.testBit_xor,Nat.testBit_and] at yes
    cases a : pairTargets.testBit (66*q+r) <;> cases b : (except w (difTable ws)).testBit (66*q+r) <;> simp_all
  have yesPair := good.1
  simp only [pairTargets_eq,Nat.testBit_and,Nat.testBit_xor,(atBit full).1,(atBit target).1,(atBit target).2,hit.2,Bool.true_and] at yesPair
  refine ⟨hit.2,q,(dom q).mpr hq,?_,?_⟩
  · intro eq; simp [eq] at yesPair
  · intro v hv ne
    have inside : (v,rows v ^^^ cols v)∈difTable ws := by
      rw [difTable_eq]; exact List.mem_map.mpr ⟨v,List.mem_toFinset.mp hv,rfl⟩
    by_contra diff
    have d : (rows v ^^^ cols v).testBit (66*q+r) = true := by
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
def sensList (ds : List (Nat × Nat)) : List Nat → List (Nat × Nat)
  | [] => []
  | w :: ws => (w, sensitive ds w) :: sensList ds ws
def allEdge (a : Nat × Nat) : List (Nat × Nat) → Bool
  | [] => true
  | b :: bs => sensorEdge a b && allEdge a bs
def allPairs : List (Nat × Nat) → Bool
  | [] => true
  | a :: rest => allEdge a rest && allPairs rest
private theorem allEdge_sound {a : Nat × Nat} {bs : List (Nat × Nat)} (h : allEdge a bs = true) :
    ∀ b ∈ bs, sensorEdge a b = true := by
  induction bs with
  | nil => intro b hb; cases hb
  | cons b bs ih =>
    simp only [allEdge, Bool.and_eq_true] at h
    intro x hx
    cases List.mem_cons.mp hx with
    | inl eq => subst eq; exact h.1
    | inr mem => exact ih h.2 x mem
private theorem mem_sensList {ds : List (Nat × Nat)} {vs : List Nat} {w : Nat} (hw : w ∈ vs) :
    (w, sensitive ds w) ∈ sensList ds vs := by
  induction vs with
  | nil => cases hw
  | cons v vs ih =>
    cases List.mem_cons.mp hw with
    | inl eq => subst eq; exact List.mem_cons_self ..
    | inr mem => exact List.mem_cons_of_mem _ (ih mem)
private theorem allPairs_sens {ds : List (Nat × Nat)} {vs : List Nat}
    (hord : isStrictAsc vs = true) (hp : allPairs (sensList ds vs) = true) :
    ∀ i ∈ vs, ∀ j ∈ vs, i < j → sensorEdge (i, sensitive ds i) (j, sensitive ds j) = true := by
  induction vs with
  | nil => intro i hi; cases hi
  | cons v vs ih =>
    simp only [sensList, allPairs, Bool.and_eq_true] at hp
    have hlt := isStrictAsc_lt_all hord
    intro i hi j hj hij
    cases List.mem_cons.mp hi with
    | inl ei =>
      subst ei
      cases List.mem_cons.mp hj with
      | inl ej => subst ej; omega
      | inr mj => exact allEdge_sound hp.1 _ (mem_sensList mj)
    | inr mi =>
      cases List.mem_cons.mp hj with
      | inl ej => subst ej; have := hlt i mi; omega
      | inr mj => exact ih (isStrictAsc_tail hord) hp.2 i mi j mj hij
def matrixCliqueM (ws : List Nat) (mask budget : Nat) : Bool :=
  let vs := maskWords ws mask
  isStrictAsc ws && Nat.blt (budget+2) (ws.length+vs.length) &&
    allPairs (sensList (difTable ws) vs)
theorem matrixCliqueM_sound {s : State} {mask : Nat}
    (pass : matrixCliqueM s.words mask s.bin = true) : ¬Possible full target s := by
  simp only [matrixCliqueM,Bool.and_eq_true] at pass
  obtain ⟨⟨ndb,highb⟩,hp⟩ := pass
  let vs := maskWords s.words mask
  have nd := isStrictAsc_nodup ndb
  have nvb : isStrictAsc vs = true := maskWords_strictAsc ndb
  have nv := isStrictAsc_nodup nvb
  have high : s.bin + 2 < s.words.length + vs.length := blt_lt highb
  have included : ∀ i ∈ vs, i ∈ s.words := maskWords_sub
  have covered := allPairs_sens nvb hp
  rintro ⟨b,u,hb,hu,run⟩
  obtain ⟨m,⟨c,small,proper⟩,fit⟩ := run.binRun.color
  have distinct {i j : Nat} (hi : i ∈ vs) (hj : j ∈ vs) (lt : i < j) : c i ≠ c j := by
    have edge := matrixEdge_sound (Nat.ne_of_lt lt) (covered i hi j hj lt)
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
def allBinatePairs : List (Nat × Nat) → Bool
  | [] => true
  | a :: rest => bothSigns a.1 a.2 && allEdge a rest && allBinatePairs rest
private theorem allBinatePairs_sens {ds : List (Nat × Nat)} {vs : List Nat}
    (hord : isStrictAsc vs = true) (hp : allBinatePairs (sensList ds vs) = true) :
    (∀ i ∈ vs, bothSigns i (sensitive ds i) = true) ∧
    (∀ i ∈ vs, ∀ j ∈ vs, i < j → sensorEdge (i, sensitive ds i) (j, sensitive ds j) = true) := by
  induction vs with
  | nil => exact ⟨(fun _ hi => nomatch hi), (fun _ hi => nomatch hi)⟩
  | cons v vs ih =>
    simp only [sensList, allBinatePairs, Bool.and_eq_true] at hp
    have hlt := isStrictAsc_lt_all hord
    have hsub := ih (isStrictAsc_tail hord) hp.2
    refine ⟨?_, ?_⟩
    · intro i hi
      cases List.mem_cons.mp hi with
      | inl ei => subst ei; exact hp.1.1
      | inr mi => exact hsub.1 i mi
    · intro i hi j hj hij
      cases List.mem_cons.mp hi with
      | inl ei =>
        subst ei
        cases List.mem_cons.mp hj with
        | inl ej => subst ej; omega
        | inr mj => exact allEdge_sound hp.1.2 _ (mem_sensList mj)
      | inr mi =>
        cases List.mem_cons.mp hj with
        | inl ej => subst ej; have := hlt i mi; omega
        | inr mj => exact hsub.2 i mi j mj hij
def binateCliqueM (ws : List Nat) (mask budget : Nat) : Bool :=
  let vs := maskWords ws mask
  (!vs.isEmpty) && isStrictAsc ws && Nat.blt (budget+1) (ws.length+vs.length) &&
    allBinatePairs (sensList (difTable ws) vs)
theorem binateCliqueM_false {s : State} {mask b m : Nat} {c : Nat → Nat}
    (bfit : b≤s.bin)
    (small : ∀ i∈s.words.toFinset, c i < m)
    (proper : ∀ i∈s.words.toFinset, ∀ j∈s.words.toFinset, Clash full target s.words.toFinset i j → c i ≠ c j)
    (marked : ∀ i∈s.words.toFinset, (∃ r q, Sense full target s.words.toFinset i r ∧
       Sense full target s.words.toFinset i q ∧ target.testBit r=target.testBit q ∧ i.testBit r ≠ i.testBit q) → 0<c i)
    (fit : m+s.words.toFinset.card≤b+2) (pass : binateCliqueM s.words mask s.bin=true) : False := by
  simp only [binateCliqueM,Bool.and_eq_true] at pass
  obtain ⟨⟨⟨neB,ndb⟩,highb⟩,hp⟩ := pass
  let vs := maskWords s.words mask
  have notEmpty := not_isEmpty_ne_nil neB
  have nd := isStrictAsc_nodup ndb
  have nvb : isStrictAsc vs = true := maskWords_strictAsc ndb
  have nv := isStrictAsc_nodup nvb
  have high : s.bin + 1 < s.words.length + vs.length := blt_lt highb
  have included : ∀ i ∈ vs, i ∈ s.words := maskWords_sub
  obtain ⟨hboth,hcov⟩ := allBinatePairs_sens nvb hp
  have used (i : Nat) (hi : i∈vs) : 0<c i :=
    marked _ (List.mem_toFinset.mpr (included _ hi)) (bothSigns_sound (hboth i hi))
  have distinct {i j : Nat} (hi : i∈vs) (hj : j∈vs) (lt : i<j) : c i ≠ c j := by
    have edge := matrixEdge_sound (Nat.ne_of_lt lt) (hcov i hi j hj lt)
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
theorem binateCliqueM_sound {s : State} {mask : Nat} (pass : binateCliqueM s.words mask s.bin=true) : ¬Possible full target s := by
  rintro ⟨b,u,fit,_,run⟩
  obtain ⟨m,c,small,apart,pos,total⟩ := run.binRun.markedColor
  exact binateCliqueM_false fit small apart pos total pass
def rowsF (w : Nat) : Nat := Nat.mul rowGrid (Nat.land w full)
def colsF (w : Nat) : Nat := Nat.mul (Nat.land (Nat.mul diagonalGrid (Nat.land w full)) rowGrid) full
theorem rowsF_eq (w : Nat) : rowsF w = rows w := rfl
theorem colsF_eq (w : Nat) : colsF w = cols w := rfl
def variesF (scope w : Nat) : Bool :=
  let yes := Nat.land scope w
  match Nat.beq yes 0 with
  | true => false
  | false => match Nat.beq yes scope with | true => false | false => true
private theorem variesF_eq (scope w : Nat) : variesF scope w = varies scope w := by
  have h0 : (Nat.land scope w != 0) = !Nat.beq (Nat.land scope w) 0 := rfl
  have hs : (Nat.land scope w != scope) = !Nat.beq (Nat.land scope w) scope := rfl
  simp only [variesF, varies]
  change (match Nat.beq (Nat.land scope w) 0 with | true => false | false => match Nat.beq (Nat.land scope w) scope with | true => false | false => true) = ((Nat.land scope w != 0) && (Nat.land scope w != scope))
  rw [h0, hs]
  cases Nat.beq (Nat.land scope w) 0 <;> cases Nat.beq (Nat.land scope w) scope <;> rfl
def sensorEdgeF (a b : Nat × Nat) : Bool :=
  let shared := Nat.land a.2 b.2
  variesF shared a.1 || variesF shared b.1
private theorem sensorEdgeF_eq (a b : Nat × Nat) : sensorEdgeF a b = sensorEdge a b := by
  simp only [sensorEdgeF, sensorEdge, variesF_eq]; rfl
def polarityPartF (m : Nat) (pos : Bool) : Nat :=
  match pos with | true => Nat.land m target | false => Nat.xor m (Nat.land m target)
private theorem polarityPartF_eq (m : Nat) (pos : Bool) : polarityPartF m pos = polarityPart m pos := by
  cases pos <;> rfl
def bothSignsF (w m : Nat) : Bool :=
  variesF (polarityPartF m true) w || variesF (polarityPartF m false) w
private theorem bothSignsF_eq (w m : Nat) : bothSignsF w m = bothSigns w m := by
  simp only [bothSignsF, bothSigns, variesF_eq, polarityPartF_eq]
def allEdgeF (a : Nat × Nat) : List (Nat × Nat) → Bool
  | [] => true
  | b :: bs => sensorEdgeF a b && allEdgeF a bs
private theorem allEdgeF_eq (a : Nat × Nat) (bs : List (Nat × Nat)) : allEdgeF a bs = allEdge a bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [allEdgeF, allEdge, sensorEdgeF_eq, ih]
def allPairsF : List (Nat × Nat) → Bool
  | [] => true
  | a :: rest => allEdgeF a rest && allPairsF rest
private theorem allPairsF_eq (xs : List (Nat × Nat)) : allPairsF xs = allPairs xs := by
  induction xs with
  | nil => rfl
  | cons a rest ih => simp only [allPairsF, allPairs, allEdgeF_eq, ih]
def allBinatePairsF : List (Nat × Nat) → Bool
  | [] => true
  | a :: rest => bothSignsF a.1 a.2 && allEdgeF a rest && allBinatePairsF rest
private theorem allBinatePairsF_eq (xs : List (Nat × Nat)) : allBinatePairsF xs = allBinatePairs xs := by
  induction xs with
  | nil => rfl
  | cons a rest ih => simp only [allBinatePairsF, allBinatePairs, bothSignsF_eq, allEdgeF_eq, ih]
def collapse66 (x : Nat) : Nat :=
  let a := Nat.lor x (Nat.shiftRight x 66)
  let b := Nat.lor a (Nat.shiftRight a 132)
  let c := Nat.lor b (Nat.shiftRight b 264)
  let d := Nat.lor c (Nat.shiftRight c 528)
  let e := Nat.lor d (Nat.shiftRight d 1056)
  Nat.lor e (Nat.shiftRight e 2112)
private theorem collapse66_eq (x : Nat) : collapse66 x = collapse 66 6 x := rfl
private theorem lor_comm (a b : Nat) : a ||| b = b ||| a :=
  Nat.eq_of_testBit_eq fun i => by simp [Nat.testBit_or, Bool.or_comm]
private theorem lor_assoc (a b c : Nat) : (a ||| b) ||| c = a ||| (b ||| c) :=
  Nat.eq_of_testBit_eq fun i => by simp [Nat.testBit_or, Bool.or_assoc]
private theorem lor_left_comm (a b c : Nat) : a ||| (b ||| c) = b ||| (a ||| c) := by
  rw [← lor_assoc, lor_comm a b, lor_assoc]
def orAll : List (Nat × Nat) → Nat
  | [] => 0
  | p :: ps => p.2 ||| orAll ps
private theorem except_eq_orAll {i : Nat} {ds : List (Nat × Nat)} (h : ∀ p ∈ ds, p.1 ≠ i) :
    except i ds = orAll ds := by
  induction ds with
  | nil => rfl
  | cons p ps ih =>
    have hne : (p.1 == i) = false := beq_false_of_ne (h p (List.mem_cons_self ..))
    simp only [except, orAll, hne, Bool.false_eq_true, ite_false]
    rw [ih (fun q hq => h q (List.mem_cons_of_mem _ hq))]
def DifValid (ds : List (Nat × Nat)) : Prop := ∀ p ∈ ds, p.2 = rows p.1 ^^^ cols p.1
theorem difTable_valid (ws : List Nat) : DifValid (difTable ws) := by
  induction ws with
  | nil => intro p hp; cases hp
  | cons w ws ih =>
    intro p hp
    cases List.mem_cons.mp hp with
    | inl e => subst e; rfl
    | inr m => exact ih p m
def skipLt (w : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | p :: ps => match Nat.blt p.1 w with | true => skipLt w ps | false => p :: ps
private theorem skipLt_valid (w : Nat) {ps : List (Nat × Nat)} (h : DifValid ps) : DifValid (skipLt w ps) := by
  induction ps with
  | nil => exact h
  | cons p ps ih =>
    simp only [skipLt]
    split
    · exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    · exact h
def mergeSplitMask : List (Nat × Nat) → List Nat → Nat → Nat × List (Nat × Nat)
  | _, [], _ => (0, [])
  | pds, w :: ws, m =>
    match skipLt w pds with
    | (pw, pd) :: ps =>
      match Nat.beq pw w with
      | true =>
        let r := mergeSplitMask ps ws (Nat.shiftRight m 1)
        match Nat.beq (Nat.land m 1) 1 with | true => (r.1, (w, pd) :: r.2) | false => (Nat.lor r.1 pd, r.2)
      | false =>
        let d := Nat.xor (rows w) (cols w)
        let r := mergeSplitMask ((pw, pd) :: ps) ws (Nat.shiftRight m 1)
        match Nat.beq (Nat.land m 1) 1 with | true => (r.1, (w, d) :: r.2) | false => (Nat.lor r.1 d, r.2)
    | [] =>
      let d := Nat.xor (rows w) (cols w)
      let r := mergeSplitMask [] ws (Nat.shiftRight m 1)
      match Nat.beq (Nat.land m 1) 1 with | true => (r.1, (w, d) :: r.2) | false => (Nat.lor r.1 d, r.2)
private theorem mergeSplitMask_step {pds : List (Nat × Nat)} (hp : DifValid pds) (w : Nat) (ws : List Nat) (m : Nat) :
    ∃ pds', DifValid pds' ∧
      mergeSplitMask pds (w :: ws) m =
        let r := mergeSplitMask pds' ws (Nat.shiftRight m 1)
        let d := rows w ^^^ cols w
        match Nat.beq (Nat.land m 1) 1 with | true => (r.1, (w, d) :: r.2) | false => (Nat.lor r.1 d, r.2) := by
  have hsv := skipLt_valid w hp
  cases hsk : skipLt w pds with
  | nil => exact ⟨[], (fun _ h => nomatch h), by simp [mergeSplitMask, hsk]⟩
  | cons p ps =>
    rcases p with ⟨pw, pd⟩
    cases heq : Nat.beq pw w with
    | true =>
      have hpw : pw = w := Nat.eq_of_beq_eq_true heq
      have hpd : pd = rows w ^^^ cols w := by
        rw [← hpw]; exact hsv (pw, pd) (hsk ▸ List.mem_cons_self ..)
      exact ⟨ps, (fun q hq => hsv q (hsk ▸ List.mem_cons_of_mem _ hq)), by simp [mergeSplitMask, hsk, heq, hpd]⟩
    | false =>
      exact ⟨(pw, pd) :: ps, (hsk ▸ hsv), by simp [mergeSplitMask, hsk, heq]⟩
private theorem maskWords_zero (ws : List Nat) : maskWords ws 0 = [] := by
  cases ws <;> rfl
private theorem mergeSplitMask_spec {ws : List Nat} (hnd : ws.Nodup) :
    ∀ {pds : List (Nat × Nat)} (_hp : DifValid pds) (m : Nat),
      let r := mergeSplitMask pds ws m
      r.2.map Prod.fst = maskWords ws m ∧
      r.1 ||| orAll r.2 = orAll (difTable ws) ∧
      ∀ i ∈ maskWords ws m, r.1 ||| except i r.2 = except i (difTable ws) := by
  induction ws with
  | nil =>
    intro pds _ m
    exact ⟨rfl, by simp [mergeSplitMask, orAll, difTable], fun _ hi => nomatch hi⟩
  | cons w ws ih =>
    intro pds hp m
    obtain ⟨hw_ni, hnd_ws⟩ := List.nodup_cons.mp hnd
    obtain ⟨pds', hp', hstep⟩ := mergeSplitMask_step hp w ws m
    obtain ⟨ih_map, ih_or, ih_ex⟩ := ih hnd_ws hp' (Nat.shiftRight m 1)
    let r' := mergeSplitMask pds' ws (Nat.shiftRight m 1)
    let d := rows w ^^^ cols w
    rw [hstep]
    change
      let r := match Nat.beq (Nat.land m 1) 1 with | true => (r'.1, (w, d) :: r'.2) | false => (Nat.lor r'.1 d, r'.2)
      r.2.map Prod.fst = maskWords (w :: ws) m ∧
      r.1 ||| orAll r.2 = orAll (difTable (w :: ws)) ∧
      ∀ i ∈ maskWords (w :: ws) m, r.1 ||| except i r.2 = except i (difTable (w :: ws))
    cases hbit : Nat.beq (Nat.land m 1) 1 with
    | true =>
      have hm0 : Nat.beq m 0 = false := by
        cases hm : Nat.beq m 0 with
        | false => rfl
        | true => have h0 : m = 0 := Nat.eq_of_beq_eq_true hm; subst h0; simp at hbit
      simp only [maskWords, hm0, hbit, List.map_cons, orAll, difTable]
      refine ⟨congrArg (w :: ·) ih_map, ?_, ?_⟩
      · rw [lor_left_comm, ih_or]
      · intro i hi
        cases List.mem_cons.mp hi with
        | inl ei =>
          subst i
          simp only [except, beq_self_eq_true, ite_true]
          have hni_r : ∀ p ∈ r'.2, p.1 ≠ w := fun p hp' hpw =>
            hw_ni (maskWords_sub w (ih_map ▸ List.mem_map.mpr ⟨p, hp', hpw⟩))
          have hni_d : ∀ p ∈ difTable ws, p.1 ≠ w := fun p hp' hpw => by
            rw [difTable_eq] at hp'
            obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hp'
            exact hw_ni (hpw ▸ hu)
          rw [except_eq_orAll hni_r, except_eq_orAll hni_d, ih_or]
        | inr mi =>
          have hne : w ≠ i := fun h => hw_ni (h ▸ maskWords_sub i mi)
          have hbf : (w == i) = false := beq_false_of_ne hne
          simp only [except, hbf, Bool.false_eq_true, ite_false]
          rw [lor_left_comm, ih_ex i mi]
    | false =>
      simp only [difTable, orAll]
      have hmw : maskWords (w :: ws) m = maskWords ws (Nat.shiftRight m 1) := by
        simp only [maskWords]
        cases hm0 : Nat.beq m 0 with
        | true =>
          have h0 : m = 0 := Nat.eq_of_beq_eq_true hm0
          subst h0
          exact (maskWords_zero ws).symm
        | false => simp only [hbit]
      rw [hmw]
      refine ⟨ih_map, ?_, ?_⟩
      · change (r'.1 ||| d) ||| orAll r'.2 = d ||| orAll (difTable ws)
        rw [lor_comm r'.1 d, lor_assoc, ih_or]
      · intro i mi
        have hne : w ≠ i := fun h => hw_ni (h ▸ maskWords_sub i mi)
        have hbf : (w == i) = false := beq_false_of_ne hne
        simp only [except, hbf, Bool.false_eq_true, ite_false]
        change (r'.1 ||| d) ||| except i r'.2 = d ||| except i (difTable ws)
        rw [lor_comm r'.1 d, lor_assoc, ih_ex i mi]
def sensFrom (pt out : Nat) : List (Nat × Nat) → Nat × List (Nat × Nat)
  | [] => (0, [])
  | (w, d) :: rest =>
    let (suf, acc) := sensFrom pt (Nat.lor out d) rest
    let ex := Nat.lor out suf
    (Nat.lor d suf, (w, Nat.land (collapse66 (Nat.xor pt (Nat.land pt ex))) full) :: acc)
private theorem sensFrom_spec {ins ds : List (Nat × Nat)} (hnd : (ins.map Prod.fst).Nodup) :
    ∀ {out : Nat} (_h : ∀ p ∈ ins, out ||| except p.1 ins = except p.1 ds),
      (sensFrom pairTargets out ins).1 = orAll ins ∧
      (sensFrom pairTargets out ins).2 = sensList ds (ins.map Prod.fst) := by
  induction ins with
  | nil => intro out _; exact ⟨rfl, rfl⟩
  | cons p rest ih =>
    rcases p with ⟨w, d⟩
    intro out h
    obtain ⟨hw_ni, hnd_r⟩ := List.nodup_cons.mp hnd
    have hrest : ∀ q ∈ rest, (out ||| d) ||| except q.1 rest = except q.1 ds := by
      intro q hq
      have hne : w ≠ q.1 := fun heq => hw_ni (heq ▸ List.mem_map.mpr ⟨q, hq, rfl⟩)
      have hbf : (w == q.1) = false := beq_false_of_ne hne
      have h1 := h q (List.mem_cons_of_mem _ hq)
      simp only [except, hbf, Bool.false_eq_true, ite_false] at h1
      rw [lor_assoc, h1]
    obtain ⟨ih1, ih2⟩ := ih hnd_r hrest
    have hni_r : ∀ q ∈ rest, q.1 ≠ w := fun q hq heq => hw_ni (List.mem_map.mpr ⟨q, hq, heq⟩)
    have hex_w : out ||| orAll rest = except w ds := by
      have h0 := h (w, d) (List.mem_cons_self ..)
      simp only [except, beq_self_eq_true, ite_true] at h0
      rw [← except_eq_orAll hni_r, h0]
    simp only [sensFrom, orAll, sensList, List.map_cons]
    change (d ||| (sensFrom pairTargets (out ||| d) rest).1 = d ||| orAll rest) ∧
      ((w, collapse66 (pairTargets ^^^ (pairTargets &&& (out ||| (sensFrom pairTargets (out ||| d) rest).1))) &&& full) :: (sensFrom pairTargets (out ||| d) rest).2 = (w, sensitive ds w) :: sensList ds (rest.map Prod.fst))
    rw [ih1, ih2, hex_w, collapse66_eq]
    exact ⟨rfl, rfl⟩
def matrixCliqueF (pt : Nat) (pds : List (Nat × Nat)) (ws : List Nat) (mask budget : Nat) : Bool :=
  let (out, ins) := mergeSplitMask pds ws mask
  Nat.blt (Nat.add budget 2) (Nat.add ws.length ins.length) && allPairsF (sensFrom pt out ins).2
def binateCliqueF (pt : Nat) (pds : List (Nat × Nat)) (ws : List Nat) (mask budget : Nat) : Bool :=
  let (out, ins) := mergeSplitMask pds ws mask
  match ins with
  | [] => false
  | _ :: _ => Nat.blt (Nat.add budget 1) (Nat.add ws.length ins.length) && allBinatePairsF (sensFrom pt out ins).2
private theorem matrixCliqueF_eq {pds : List (Nat × Nat)} (hp : DifValid pds) {ws : List Nat} (hnd : isStrictAsc ws = true) (mask budget : Nat) :
    matrixCliqueF pairTargets pds ws mask budget = matrixCliqueM ws mask budget := by
  have nd := isStrictAsc_nodup hnd
  obtain ⟨hmap, _, hex⟩ := mergeSplitMask_spec nd hp mask
  have hnd_ins : ((mergeSplitMask pds ws mask).2.map Prod.fst).Nodup := by
    rw [hmap]; exact isStrictAsc_nodup (maskWords_strictAsc hnd)
  have hall : ∀ p ∈ (mergeSplitMask pds ws mask).2,
      (mergeSplitMask pds ws mask).1 ||| except p.1 (mergeSplitMask pds ws mask).2 = except p.1 (difTable ws) := by
    intro p hp'
    exact hex p.1 (hmap ▸ List.mem_map.mpr ⟨p, hp', rfl⟩)
  obtain ⟨_, hsens⟩ := sensFrom_spec hnd_ins hall
  have hlen : (mergeSplitMask pds ws mask).2.length = (maskWords ws mask).length := by
    rw [← hmap, List.length_map]
  simp only [matrixCliqueF, matrixCliqueM, hnd, Bool.true_and, allPairsF_eq, hlen, hsens, hmap]
  rfl
private theorem binateCliqueF_eq {pds : List (Nat × Nat)} (hp : DifValid pds) {ws : List Nat} (hnd : isStrictAsc ws = true) (mask budget : Nat) :
    binateCliqueF pairTargets pds ws mask budget = binateCliqueM ws mask budget := by
  have nd := isStrictAsc_nodup hnd
  obtain ⟨hmap, _, hex⟩ := mergeSplitMask_spec nd hp mask
  have hnd_ins : ((mergeSplitMask pds ws mask).2.map Prod.fst).Nodup := by
    rw [hmap]; exact isStrictAsc_nodup (maskWords_strictAsc hnd)
  have hall : ∀ p ∈ (mergeSplitMask pds ws mask).2,
      (mergeSplitMask pds ws mask).1 ||| except p.1 (mergeSplitMask pds ws mask).2 = except p.1 (difTable ws) := by
    intro p hp'
    exact hex p.1 (hmap ▸ List.mem_map.mpr ⟨p, hp', rfl⟩)
  obtain ⟨_, hsens⟩ := sensFrom_spec hnd_ins hall
  have hlen : (mergeSplitMask pds ws mask).2.length = (maskWords ws mask).length := by
    rw [← hmap, List.length_map]
  simp only [binateCliqueF, binateCliqueM, hnd, Bool.and_true, allBinatePairsF_eq]
  cases hins : (mergeSplitMask pds ws mask).2 with
  | nil =>
    have hmw : maskWords ws mask = [] := by rw [← hmap, hins]; rfl
    simp [hmw]
  | cons a rest =>
    have hmw : maskWords ws mask = a.1 :: rest.map Prod.fst := by rw [← hmap, hins]; rfl
    have hlen' : (a :: rest).length = (a.1 :: rest.map Prod.fst).length := by simp
    rw [hins] at hsens
    simp only [hmw, List.isEmpty_cons, Bool.not_false, Bool.true_and]
    rw [hsens, hlen']
    rfl
theorem matrixCliqueF_sound {pds : List (Nat × Nat)} {s : State} {mask : Nat}
    (hp : DifValid pds) (hnd : isStrictAsc s.words = true) (pass : matrixCliqueF pairTargets pds s.words mask s.bin = true) : ¬Possible full target s :=
  matrixCliqueM_sound (matrixCliqueF_eq hp hnd mask s.bin ▸ pass)
theorem binateCliqueF_sound {pds : List (Nat × Nat)} {s : State} {mask : Nat}
    (hp : DifValid pds) (hnd : isStrictAsc s.words = true) (pass : binateCliqueF pairTargets pds s.words mask s.bin = true) : ¬Possible full target s :=
  binateCliqueM_sound (binateCliqueF_eq hp hnd mask s.bin ▸ pass)
end MorningSuffix.Matrix
namespace MorningSuffix
open SixInputPrefix PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem rootLimits {b u : Nat} (run : TwoRun full target b u roots.toFinset) : 9 ≤ b ∧ 2 ≤ u := by
  constructor
  · by_contra! small
    have cert : Matrix.binateCliqueM (rootState 8 u).words 45 (rootState 8 u).bin = true := by
      change Matrix.binateCliqueM roots 45 8 = true
      decide +kernel
    exact Matrix.binateCliqueM_sound cert ⟨b,u,by change b ≤ 8; omega,by rfl,run⟩
  · have bound := checked_chain_bound (r := 0) (xs := [1, 5, 7]) run (by decide +kernel)
    have two : successiveDrops target 0 [1, 5, 7] = 2 := by decide +kernel
    rw [two] at bound
    by_contra! small
    have cases : u = 0 ∨ u = 1 := by omega
    rcases cases with zero|one <;> simp_all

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
  let nd := isStrictAsc ws
  pairs.filterMap fun k =>
    if nd && Nat.blt (bin+1) (count tail.length a.1 b.1 k.1 k.2) then none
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
    rw [childSize (isStrictAsc_nodup nd) ha hb fresh ka kb (inv==0)] at card
    have greater := blt_lt large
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
def gateOutF (d : Nat) (conj : Bool) (a b : Nat) : Nat :=
  match conj with | true => Nat.land (Nat.land a b) d | false => Nat.land (Nat.lor a b) d
theorem gateOutF_eq (d : Nat) (conj : Bool) (a b : Nat) : gateOutF d conj a b = gateOut d conj a b := by
  cases conj <;> rfl
def inverterF (d a : Nat) : Nat := Nat.xor d (Nat.land d a)
theorem inverterF_eq (d a : Nat) : inverterF d a = inverter d a := rfl
def failureMaskF (mono : Bool) (pos neg : Nat) : Nat :=
  match mono with | true => Nat.xor pos (Nat.land pos neg) | false => Nat.xor pos neg
theorem failureMaskF_eq (mono : Bool) (pos neg : Nat) : failureMaskF mono pos neg = failureMask mono pos neg := by
  cases mono <;> rfl
def maskF (mode : Bool) (w : Nat) : Nat := failureMaskF mode (Matrix.rowsF w) (Matrix.colsF w)
theorem maskF_eq (mode : Bool) (w : Nat) : maskF mode w = mask mode w := failureMaskF_eq mode _ _
def bankF (mode : Bool) : List Nat → List (Nat × Nat)
  | [] => []
  | w :: ws => (w, maskF mode w) :: bankF mode ws
theorem bankF_eq (mode : Bool) (ws : List Nat) : bankF mode ws = bank mode ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [bankF, bank, maskF_eq, ih]
def restCombine (a b : Nat) : List (Nat × Nat) → Nat × Nat
  | [] => (0, 0)
  | p :: ps =>
    match Nat.beq p.1 a with
    | true => restCombine a b ps
    | false => match Nat.beq p.1 b with
      | true => restCombine a b ps
      | false =>
        let (cnt, msk) := restCombine a b ps
        (Nat.add cnt 1, Nat.lor p.2 msk)
theorem restCombine_eq (a b : Nat) (ds : List (Nat × Nat)) :
    restCombine a b ds = ((rest ds a b).length, combine (rest ds a b)) := by
  induction ds with
  | nil => rfl
  | cons p ps ih =>
    have ha : (p.1 != a) = !Nat.beq p.1 a := rfl
    have hb : (p.1 != b) = !Nat.beq p.1 b := rfl
    simp only [rest] at ih
    simp only [restCombine, rest, List.filter_cons, ha, hb]
    cases Nat.beq p.1 a with
    | true => simpa using ih
    | false =>
      cases Nat.beq p.1 b with
      | true => simpa using ih
      | false =>
        simp only [Bool.not_false, Bool.and_self, ite_true, List.length_cons, combine, List.foldr_cons]
        rw [ih]
        rfl
def reserveF (pred : Bool) (x : Nat) := match pred with | true => x | false => 0
theorem reserveF_eq (pred : Bool) (x : Nat) : reserveF pred x = reserve pred x := by cases pred <;> rfl
def countF (n : Nat) (a b : Nat) (ka kb : Bool) :=
  Nat.add (Nat.add (Nat.add n 1) (ka && (!Nat.beq a b || kb)).toNat) (kb && !Nat.beq a b).toNat
theorem countF_eq (n a b : Nat) (ka kb : Bool) : countF n a b ka kb = count n a b ka kb := rfl
def flagsMaskF (base zmask amask bmask : Nat) (ka kb : Bool) :=
  Nat.lor (Nat.lor (Nat.lor base zmask) (reserveF ka amask)) (reserveF kb bmask)
theorem flagsMaskF_eq (base zmask amask bmask : Nat) (ka kb : Bool) :
    flagsMaskF base zmask amask bmask ka kb = flagsMask base zmask amask bmask ka kb := by
  simp only [flagsMaskF, flagsMask, reserveF_eq]; rfl
def bothFlagsF : List (Bool × Bool) := [(false,false),(false,true),(true,false),(true,true)]
def oneFlagsF : List (Bool × Bool) := [(false,false),(true,true)]
theorem bothFlagsF_eq : bothFlagsF = bothFlags := rfl
theorem oneFlagsF_eq : oneFlagsF = oneFlags := rfl
def flagsAuxF (st : Nat) (ws : List Nat) (bin inv tlen base zm : Nat) (a b : Nat × Nat) (z : Nat) (nd : Bool) : List (Bool × Bool) → List State
  | [] => []
  | k :: ks =>
    match nd && Nat.blt (Nat.add bin 1) (countF tlen a.1 b.1 k.1 k.2) with
    | true => flagsAuxF st ws bin inv tlen base zm a b z nd ks
    | false =>
      match Nat.beq (Nat.land st (flagsMaskF base zm a.2 b.2 k.1 k.2)) st with
      | false => flagsAuxF st ws bin inv tlen base zm a b z nd ks
      | true => ⟨childF ws z a.1 b.1 k.1 k.2, bin, inv⟩ :: flagsAuxF st ws bin inv tlen base zm a b z nd ks
theorem flagsAuxF_eq (ws : List Nat) (bin inv : Nat) (ds : List (Nat × Nat)) (a b : Nat × Nat) (z : Nat) (pairs : List (Bool × Bool)) :
    flagsAuxF Matrix.sparseTarget ws bin inv (rest ds a.1 b.1).length (combine (rest ds a.1 b.1)) (mask (inv == 0) z) a b z (isStrictAsc ws) pairs =
    flags ws bin inv ds a b z pairs := by
  induction pairs with
  | nil => rfl
  | cons k ks ih =>
    simp only [flagsAuxF, flags, List.filterMap_cons, countF_eq, flagsMaskF_eq, childF_eq] at ih ⊢
    cases h1 : (isStrictAsc ws && Nat.blt (bin + 1) (count (rest ds a.1 b.1).length a.1 b.1 k.1 k.2)) with
    | true => simpa [h1] using ih
    | false =>
      have hne : ((Matrix.sparseTarget &&& flagsMask (combine (rest ds a.1 b.1)) (mask (inv == 0) z) a.2 b.2 k.1 k.2) != Matrix.sparseTarget) =
          !Nat.beq (Nat.land Matrix.sparseTarget (flagsMask (combine (rest ds a.1 b.1)) (mask (inv == 0) z) a.2 b.2 k.1 k.2)) Matrix.sparseTarget := rfl
      cases h2 : Nat.beq (Nat.land Matrix.sparseTarget (flagsMask (combine (rest ds a.1 b.1)) (mask (inv == 0) z) a.2 b.2 k.1 k.2)) Matrix.sparseTarget with
      | false =>
        simp only [h2, hne, Bool.not_false, ite_true]
        exact ih
      | true =>
        simp only [h2, hne, Bool.not_true]
        exact congrArg _ ih
def flagsF (st : Nat) (ws : List Nat) (bin inv : Nat) (ds : List (Nat × Nat)) (a b : Nat × Nat) (z : Nat)
    (nd : Bool) (pairs : List (Bool × Bool)) : List State :=
  let (tlen, base) := restCombine a.1 b.1 ds
  let zm := maskF (Nat.beq inv 0) z
  flagsAuxF st ws bin inv tlen base zm a b z nd pairs
theorem flagsF_eq (ws : List Nat) (bin inv : Nat) (ds : List (Nat × Nat)) (a b : Nat × Nat) (z : Nat) (pairs : List (Bool × Bool)) :
    flagsF Matrix.sparseTarget ws bin inv ds a b z (isStrictAsc ws) pairs = flags ws bin inv ds a b z pairs := by
  simp only [flagsF, restCombine_eq, maskF_eq]
  exact flagsAuxF_eq ws bin inv ds a b z pairs
private theorem flagsAuxF_strictAsc {st : Nat} {ws : List Nat} {bin inv tlen base zm : Nat} {a b : Nat × Nat} {z : Nat} {nd : Bool} {pairs : List (Bool × Bool)}
    (hord : isStrictAsc ws = true) (hz : z ∉ ws) : ∀ t ∈ flagsAuxF st ws bin inv tlen base zm a b z nd pairs, isStrictAsc t.words = true := by
  induction pairs with
  | nil => intro t ht; cases ht
  | cons k ks ih =>
    intro t ht
    simp only [flagsAuxF] at ht
    split at ht
    · exact ih t ht
    · split at ht
      · exact ih t ht
      · cases List.mem_cons.mp ht with
        | inl e => subst e; simpa [childF_eq] using child_strictAsc hord hz
        | inr m => exact ih t m
def unaryLoop (st : Nat) (ws : List Nat) (bin u : Nat) (nd : Bool) (ds : List (Nat × Nat)) : List (Nat × Nat) → List State
  | [] => []
  | a :: rest =>
    let z := inverterF full a.1
    let cur := match allowedF full ws z with | true => flagsF st ws bin u ds a a z nd oneFlagsF | false => []
    cur ++ unaryLoop st ws bin u nd ds rest
theorem unaryLoop_eq (ws : List Nat) (bin u : Nat) (ds : List (Nat × Nat)) (xs : List (Nat × Nat)) :
    unaryLoop Matrix.sparseTarget ws bin u (isStrictAsc ws) ds xs =
    xs.flatMap (fun a => let z := inverter full a.1; if allowed full ws z then flags ws bin u ds a a z oneFlags else []) := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    show (match allowedF full ws (inverterF full a.1) with
      | true => flagsF Matrix.sparseTarget ws bin u ds a a (inverterF full a.1) (isStrictAsc ws) oneFlagsF
      | false => []) ++ unaryLoop Matrix.sparseTarget ws bin u (isStrictAsc ws) ds rest =
      (if allowed full ws (inverter full a.1) then flags ws bin u ds a a (inverter full a.1) oneFlags else []) ++
      rest.flatMap (fun a => let z := inverter full a.1; if allowed full ws z then flags ws bin u ds a a z oneFlags else [])
    rw [inverterF_eq, allowedF_eq, oneFlagsF_eq, flagsF_eq, ih]
    cases allowed full ws (inverter full a.1) <;> rfl
private theorem unaryLoop_strictAsc {st : Nat} {ws : List Nat} {bin u : Nat} {nd : Bool} {ds xs : List (Nat × Nat)}
    (hord : isStrictAsc ws = true) : ∀ t ∈ unaryLoop st ws bin u nd ds xs, isStrictAsc t.words = true := by
  induction xs with
  | nil => intro t ht; cases ht
  | cons a rest ih =>
    intro t ht
    simp only [unaryLoop, List.mem_append] at ht
    cases ht with
    | inl h1 =>
      cases hal : allowedF full ws (inverterF full a.1) with
      | false => simp [hal] at h1
      | true =>
        simp only [hal] at h1
        rw [allowedF_eq] at hal
        exact flagsAuxF_strictAsc hord (allowed_not_mem hal) t h1
    | inr h2 => exact ih t h2
def binInner (st : Nat) (ws : List Nat) (b1 inv : Nat) (nd : Bool) (ds : List (Nat × Nat)) (a : Nat × Nat) : List (Nat × Nat) → List State
  | [] => []
  | b :: rest =>
    match Nat.blt b.1 a.1 with
    | false => binInner st ws b1 inv nd ds a rest
    | true =>
      let z0 := gateOutF full false a.1 b.1
      let c0 := match allowedF full ws z0 with | true => flagsF st ws b1 inv ds a b z0 nd bothFlagsF | false => []
      let z1 := gateOutF full true a.1 b.1
      let c1 := match allowedF full ws z1 with | true => flagsF st ws b1 inv ds a b z1 nd bothFlagsF | false => []
      c0 ++ c1 ++ binInner st ws b1 inv nd ds a rest
theorem binInner_eq (ws : List Nat) (b1 inv : Nat) (ds : List (Nat × Nat)) (a : Nat × Nat) (xs : List (Nat × Nat)) :
    binInner Matrix.sparseTarget ws b1 inv (isStrictAsc ws) ds a xs =
    xs.flatMap (fun b => if b.1 < a.1 then keepFlags.flatMap (fun op => let z := gateOut full op a.1 b.1; if allowed full ws z then flags ws b1 inv ds a b z bothFlags else []) else []) := by
  induction xs with
  | nil => rfl
  | cons b rest ih =>
    simp only [binInner, List.flatMap_cons, ih]
    cases hlt : Nat.blt b.1 a.1 with
    | false =>
      have hnlt : ¬(b.1 < a.1) := fun h => Bool.noConfusion (hlt.symm.trans (Nat.ble_eq_true_of_le h))
      simp [hnlt]
    | true =>
      have hlt' : b.1 < a.1 := blt_lt hlt
      dsimp only
      simp only [hlt', ite_true, keepFlags, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        gateOutF_eq, allowedF_eq, bothFlagsF_eq, flagsF_eq]
      cases allowed full ws (gateOut full false a.1 b.1) <;> cases allowed full ws (gateOut full true a.1 b.1) <;> simp [List.append_assoc]
private theorem binInner_strictAsc {st : Nat} {ws : List Nat} {b1 inv : Nat} {nd : Bool} {ds xs : List (Nat × Nat)} {a : Nat × Nat}
    (hord : isStrictAsc ws = true) : ∀ t ∈ binInner st ws b1 inv nd ds a xs, isStrictAsc t.words = true := by
  induction xs with
  | nil => intro t ht; cases ht
  | cons b rest ih =>
    intro t ht
    simp only [binInner] at ht
    cases hlt : Nat.blt b.1 a.1 with
    | false => simp only [hlt] at ht; exact ih t ht
    | true =>
      simp only [hlt, List.mem_append] at ht
      rcases ht with (h0 | h1) | h2
      · cases hal : allowedF full ws (gateOutF full false a.1 b.1) with
        | false => simp [hal] at h0
        | true =>
          simp only [hal] at h0
          rw [allowedF_eq] at hal
          exact flagsAuxF_strictAsc hord (allowed_not_mem hal) t h0
      · cases hal : allowedF full ws (gateOutF full true a.1 b.1) with
        | false => simp [hal] at h1
        | true =>
          simp only [hal] at h1
          rw [allowedF_eq] at hal
          exact flagsAuxF_strictAsc hord (allowed_not_mem hal) t h1
      · exact ih t h2
def binOuter (st : Nat) (ws : List Nat) (b1 inv : Nat) (nd : Bool) (ds : List (Nat × Nat)) : List (Nat × Nat) → List State
  | [] => []
  | a :: rest => binInner st ws b1 inv nd ds a ds ++ binOuter st ws b1 inv nd ds rest
theorem binOuter_eq (ws : List Nat) (b1 inv : Nat) (ds : List (Nat × Nat)) (xs : List (Nat × Nat)) :
    binOuter Matrix.sparseTarget ws b1 inv (isStrictAsc ws) ds xs =
    xs.flatMap (fun a => ds.flatMap (fun b => if b.1 < a.1 then keepFlags.flatMap (fun op => let z := gateOut full op a.1 b.1; if allowed full ws z then flags ws b1 inv ds a b z bothFlags else []) else [])) := by
  induction xs with
  | nil => rfl
  | cons a rest ih => simp only [binOuter, List.flatMap_cons, binInner_eq, ih]
private theorem binOuter_strictAsc {st : Nat} {ws : List Nat} {b1 inv : Nat} {nd : Bool} {ds xs : List (Nat × Nat)}
    (hord : isStrictAsc ws = true) : ∀ t ∈ binOuter st ws b1 inv nd ds xs, isStrictAsc t.words = true := by
  induction xs with
  | nil => intro t ht; cases ht
  | cons a rest ih =>
    intro t ht
    simp only [binOuter, List.mem_append] at ht
    cases ht with
    | inl h1 => exact binInner_strictAsc hord t h1
    | inr h2 => exact ih t h2
def childrenF (s : State) : List State :=
  let st := Matrix.sparseTarget
  let nd := isStrictAsc s.words
  (match s.inv with
   | 0 => []
   | u+1 =>
     let ds := bankF (Nat.beq u 0) s.words
     unaryLoop st s.words s.bin u nd ds ds) ++
  (match s.bin with
   | 0 => []
   | b1+1 =>
     let ds := bankF (Nat.beq s.inv 0) s.words
     binOuter st s.words b1 s.inv nd ds ds)
theorem childrenF_eq (s : State) : childrenF s = children s := by
  simp only [childrenF, children]
  congr 1
  · cases hs : s.inv with
    | zero => rfl
    | succ u =>
      simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, bankF_eq]
      exact unaryLoop_eq s.words s.bin u (bank (u == 0) s.words) (bank (u == 0) s.words)
  · cases hs : s.bin with
    | zero => rfl
    | succ b1 =>
      simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, bankF_eq]
      exact binOuter_eq s.words b1 s.inv (bank (s.inv == 0) s.words) (bank (s.inv == 0) s.words)
theorem completeF {s : State} (pos : Possible full target s) :
    doneAt target s = true ∨ ∃ t ∈ childrenF s, Possible full target t := by
  rw [childrenF_eq]
  exact complete pos
theorem childrenF_strictAsc {s : State} (hord : isStrictAsc s.words = true) :
    ∀ t ∈ childrenF s, isStrictAsc t.words = true := by
  intro t ht
  simp only [childrenF, List.mem_append] at ht
  cases ht with
  | inl h1 =>
    cases hs : s.inv with
    | zero => simp [hs] at h1
    | succ u => simp only [hs] at h1; exact unaryLoop_strictAsc hord t h1
  | inr h2 =>
    cases hs : s.bin with
    | zero => simp [hs] at h2
    | succ b1 => simp only [hs] at h2; exact binOuter_strictAsc hord t h2
end MorningSuffix.Fused
namespace SixInputCompact
open SixInputPrefix MorningSuffix Petersen1887.LiveSensitivity
def pAux (acc : Nat) : List Nat → Nat
  | [] => acc
  | w :: ws => pAux (Nat.lor (Nat.shiftLeft acc 64) w) ws
def p (ws : List Nat) : Nat := pAux 0 ws
inductive T8 where
  | z
  | l (v : Nat)
  | n (a0 a1 a2 a3 a4 a5 a6 a7 : T8)
def T8.get : T8 → Nat → Nat
  | T8.z, _ => 0
  | T8.l v, _ => v
  | T8.n a0 a1 a2 a3 a4 a5 a6 a7, i =>
    let j := Nat.shiftRight i 3
    match Nat.beq (Nat.land i 4) 0 with
    | true =>
      match Nat.beq (Nat.land i 2) 0 with
      | true => match Nat.beq (Nat.land i 1) 0 with | true => T8.get a0 j | false => T8.get a1 j
      | false => match Nat.beq (Nat.land i 1) 0 with | true => T8.get a2 j | false => T8.get a3 j
    | false =>
      match Nat.beq (Nat.land i 2) 0 with
      | true => match Nat.beq (Nat.land i 1) 0 with | true => T8.get a4 j | false => T8.get a5 j
      | false => match Nat.beq (Nat.land i 1) 0 with | true => T8.get a6 j | false => T8.get a7 j
abbrev Z := T8.z
abbrev L := T8.l
abbrev N := T8.n
structure Codebook where
  lengths : List Nat
  symbols : T8
def extractRows : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, v => Nat.land v 63 :: extractRows k (Nat.shiftRight v 6)
def packedHint (pt : Nat) (pds : List (Nat × Nat)) (s : State) (code : Nat) : Bool :=
  let tag := Nat.land code 3
  match Nat.beq tag 1 with
  | true => Matrix.matrixCliqueF pt pds s.words (Nat.shiftRight code 2) s.bin
  | false =>
    match Nat.beq tag 3 with
    | true => Matrix.binateCliqueF pt pds s.words (Nat.shiftRight code 2) s.bin
    | false =>
      let p2 := Nat.shiftLeft 1 s.inv
      let rs := extractRows (Nat.add p2 p2) (Nat.shiftRight code 2)
      chainBF full s.words (rs.headD 0) rs.tail && Nat.ble p2 (successiveDropsF target (rs.headD 0) rs.tail)
theorem packedHint_sound {pds : List (Nat × Nat)} {s : State} {code : Nat} (hv : Matrix.DifValid pds) (hnd : isStrictAsc s.words = true) (pass : packedHint Matrix.pairTargets pds s code = true) : ¬Possible full target s := by
  unfold packedHint at pass
  dsimp only at pass
  split at pass
  · exact Matrix.matrixCliqueF_sound hv hnd pass
  · split at pass
    · exact Matrix.binateCliqueF_sound hv hnd pass
    · rintro ⟨b,u,_,ufit,run⟩
      obtain ⟨chain,high⟩ := Bool.and_eq_true_iff.mp pass
      have hp2 : Nat.shiftLeft 1 s.inv = 2^s.inv := by
        change 1 <<< s.inv = 2^s.inv
        simp [Nat.shiftLeft_eq]
      rw [chainBF_eq, hp2] at chain
      rw [successiveDropsF_eq, hp2] at high
      have lo := ble_le high
      have hi := checked_chain_bound run chain
      have le : 2^u ≤ 2^s.inv := Nat.pow_le_pow_right (by decide) ufit
      exact Nat.not_lt.mpr (Nat.le_trans le lo) hi
def eqListNat : List Nat → List Nat → Bool
  | [], [] => true
  | a :: as, b :: bs => Nat.beq a b && eqListNat as bs
  | _, _ => false
theorem eqListNat_eq {xs ys : List Nat} (h : eqListNat xs ys = true) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys with | nil => rfl | cons _ _ => simp [eqListNat] at h
  | cons a as ih =>
    cases ys with
    | nil => simp [eqListNat] at h
    | cons b bs =>
      simp only [eqListNat, Bool.and_eq_true] at h
      rw [Nat.eq_of_beq_eq_true h.1, ih h.2]
def eqOptState (o : Option State) (t : State) : Bool :=
  match o with
  | none => false
  | some s => Nat.beq s.bin t.bin && Nat.beq s.inv t.inv && eqListNat s.words t.words
theorem eqOptState_eq {o : Option State} {t : State} (h : eqOptState o t = true) : o = some t := by
  cases o with
  | none => simp [eqOptState] at h
  | some s =>
    simp only [eqOptState, Bool.and_eq_true] at h
    have hb := Nat.eq_of_beq_eq_true h.1.1
    have hu := Nat.eq_of_beq_eq_true h.1.2
    have hw := eqListNat_eq h.2
    cases s; cases t; simp_all
def edgesAux (pt : Nat) (pds : List (Nat × Nat)) (syms : T8) (next : Nat → Option State) (split ebits emask : Nat) : List State → Nat → Option Nat
  | [], s => some s
  | t :: ts, s =>
    match Nat.beq (Nat.land s 1) 0 with
    | true =>
      match packedHint pt pds t (T8.get syms (Nat.land (Nat.shiftRight s 1) 3)) with
      | true => edgesAux pt pds syms next split ebits emask ts (Nat.shiftRight s 3)
      | false => none
    | false =>
      match Nat.beq (Nat.land s 2) 0 with
      | true =>
        match packedHint pt pds t (T8.get syms (Nat.add 4 (Nat.land (Nat.shiftRight s 2) 15))) with
        | true => edgesAux pt pds syms next split ebits emask ts (Nat.shiftRight s 6)
        | false => none
      | false =>
        match Nat.beq (Nat.land s 4) 0 with
        | true =>
          match packedHint pt pds t (T8.get syms (Nat.add 20 (Nat.land (Nat.shiftRight s 3) 63))) with
          | true => edgesAux pt pds syms next split ebits emask ts (Nat.shiftRight s 9)
          | false => none
        | false =>
          let r := Nat.shiftRight s 3
          let code := Nat.land r emask
          let tail := Nat.shiftRight r ebits
          match Nat.blt code split with
          | true =>
            match eqOptState (next code) t with
            | true => edgesAux pt pds syms next split ebits emask ts tail
            | false => none
          | false =>
            match packedHint pt pds t (T8.get syms (Nat.add 84 (Nat.sub code split))) with
            | true => edgesAux pt pds syms next split ebits emask ts tail
            | false => none
theorem edgesAux_sound {pds syms next split ebits emask ts s rest}
    (hv : Matrix.DifValid pds) (hord : ∀ t ∈ ts, isStrictAsc t.words = true)
    (later : ∀ i t, next i = some t → ¬Possible full target t)
    (ok : edgesAux Matrix.pairTargets pds syms next split ebits emask ts s = some rest) : ∀ t ∈ ts, ¬Possible full target t := by
  induction ts generalizing s with
  | nil => simp
  | cons t ts ih =>
    have ht_ord : isStrictAsc t.words = true := hord t (List.mem_cons_self ..)
    have hts_ord : ∀ z ∈ ts, isStrictAsc z.words = true := fun z hz => hord z (List.mem_cons_of_mem _ hz)
    simp only [edgesAux] at ok
    split at ok
    · split at ok
      · rename_i hcut
        intro z hz
        cases List.mem_cons.mp hz with
        | inl h => subst h; exact packedHint_sound hv ht_ord hcut
        | inr tail => exact ih hts_ord ok _ tail
      · cases ok
    · split at ok
      · split at ok
        · rename_i hcut
          intro z hz
          cases List.mem_cons.mp hz with
          | inl h => subst h; exact packedHint_sound hv ht_ord hcut
          | inr tail => exact ih hts_ord ok _ tail
        · cases ok
      · split at ok
        · split at ok
          · rename_i hcut
            intro z hz
            cases List.mem_cons.mp hz with
            | inl h => subst h; exact packedHint_sound hv ht_ord hcut
            | inr tail => exact ih hts_ord ok _ tail
          · cases ok
        · split at ok
          · split at ok
            · rename_i hfound
              intro z hz
              cases List.mem_cons.mp hz with
              | inl h => subst h; exact later _ _ (eqOptState_eq hfound)
              | inr tail => exact ih hts_ord ok _ tail
            · cases ok
          · split at ok
            · rename_i hcut
              intro z hz
              cases List.mem_cons.mp hz with
              | inl h => subst h; exact packedHint_sound hv ht_ord hcut
              | inr tail => exact ih hts_ord ok _ tail
            · cases ok
theorem rowOK_sound {pds syms next split ebits emask s code rest} (hv : Matrix.DifValid pds) (hnd_s : isStrictAsc s.words = true) (past : ∀ i t, next i = some t → ¬Possible full target t) (hnd : doneAt target s = false) (ok : edgesAux Matrix.pairTargets pds syms next split ebits emask (Fused.childrenF s) code = some rest) : ¬Possible full target s := by
  intro run
  rcases Fused.completeF run with terminal | ⟨t,mem,r⟩
  · rw [terminal] at hnd; cases hnd
  · exact edgesAux_sound hv (Fused.childrenF_strictAsc hnd_s) past ok t mem r
end SixInputCompact
namespace SixInputCompact
open SixInputPrefix
def extras (dictionary : T8) : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, v => match Nat.beq v 0 with | true => [] | false => T8.get dictionary (Nat.sub (Nat.land v 511) 1) :: extras dictionary k (Nat.shiftRight v 9)
def insertAll : List Nat → List Nat → List Nat
  | [], acc => acc
  | w :: ws, acc => insertWordF w (insertAll ws acc)
def decodeState (dict : T8) (total code : Nat) : State :=
  let u := Nat.land code 7
  let xs := maskWords roots (Nat.land (Nat.shiftRight code 3) 63) ++ extras dict 6 (Nat.shiftRight code 9)
  ⟨insertAll xs [],Nat.sub total u,u⟩
def SafeN (bank : Nat → Option State) (first len : Nat) :=
  ∀ i, first ≤ i → i < first+len → ∀ t, bank i = some t → ¬Possible full target t
theorem A {bank start a b} (x : SafeN bank start a) (y : SafeN bank (start+a) b) : SafeN bank start (a+b) := by
  intro i lo hi
  by_cases cut : i < start+a
  · exact x i lo cut
  · exact y i (by omega) (by omega)
theorem noNext (_i : Nat) (_t : State) (h : (none : Option State) = some _t) : ¬Possible full target _t := by contradiction
end SixInputCompact
namespace SixInputCompact
open SixInputPrefix MorningSuffix
def fieldsAt (pages : T8) (width i : Nat) :=
  let word := T8.get pages (Nat.shiftRight i 4)
  Nat.land (Nat.shiftRight word (Nat.mul width (Nat.land i 15))) (Nat.sub (Nat.shiftLeft 1 width) 1)
def pageBank (dict : T8) (total n width : Nat) (pages : T8) (i : Nat) : Option State :=
  match Nat.blt i n with | true => some (decodeState dict total (fieldsAt pages width i)) | false => none
def chunkAux (pt : Nat) (syms : T8) (bank next : Nat → Option State) (split ebits emask : Nat) : Nat → Nat → Nat → Bool
  | _, 0, _ => true
  | start, len+1, code =>
    match bank start with
    | none => false
    | some s =>
      match doneAt target s with
      | true => false
      | false =>
        match isStrictAsc s.words with
        | false => false
        | true =>
          match edgesAux pt (Matrix.difTable s.words) syms next split ebits emask (Fused.childrenF s) code with
          | none => false
          | some rest => chunkAux pt syms bank next split ebits emask (start+1) len rest
def chunk (book : Codebook) (bank next : Nat → Option State) (split ebits : Nat) (start len code : Nat) : Bool :=
  chunkAux Matrix.pairTargets book.symbols bank next split ebits (Nat.sub (Nat.shiftLeft 1 ebits) 1) start len code
theorem chunkAuxSafe {syms bank next split ebits emask len start code}
    (later : ∀ i t, next i = some t → ¬Possible full target t)
    (pass : chunkAux Matrix.pairTargets syms bank next split ebits emask start len code = true) : SafeN bank start len := by
  induction len generalizing start code with
  | zero => intro i lo hi; omega
  | succ n ih =>
    simp only [chunkAux] at pass
    cases e : bank start with
    | none => simp [e] at pass
    | some t =>
      rw [e] at pass
      dsimp only at pass
      cases hnd : doneAt target t with
      | true => simp [hnd] at pass
      | false =>
        rw [hnd] at pass
        dsimp only at pass
        cases hord : isStrictAsc t.words with
        | false => simp [hord] at pass
        | true =>
          rw [hord] at pass
          dsimp only at pass
          cases he : edgesAux Matrix.pairTargets (Matrix.difTable t.words) syms next split ebits emask (Fused.childrenF t) code with
          | none => simp [he] at pass
          | some rest =>
            rw [he] at pass
            dsimp only at pass
            intro i lo hi z get
            by_cases eq : i=start
            · subst i
              rw [e] at get
              exact Option.some.inj get ▸ rowOK_sound (Matrix.difTable_valid t.words) hord later hnd he
            · exact ih pass _ (by omega) (by omega) _ get
theorem chunkSafe {book bank next split ebits len start code}
    (later : ∀ i t, next i = some t → ¬Possible full target t)
    (pass : chunk book bank next split ebits start len code = true) : SafeN bank start len :=
  chunkAuxSafe later pass
theorem pageAfter {dict total n width pages} (safe : SafeN (pageBank dict total n width pages) 0 n) :
    ∀ i t, pageBank dict total n width pages i = some t → ¬Possible full target t := by
  intro i t get
  cases h : Nat.blt i n with
  | true =>
    have hlt := blt_lt h
    exact safe i (by omega) (by omega) _ get
  | false => simp [pageBank,h] at get
end SixInputCompact
end Core

open Core Core.SixInputPrefix Core.SixInputCompact
namespace ExactFront
def B : Codebook := ⟨[], (N (N (N (L 0xb) (L 0x57) (L 0xb28e30) (L 0x714110) Z Z Z Z) (N (L 0x8b) (L 0x238a820) (L 0x241) (L 0x2183410) Z Z Z Z) (N (L 0xc3) (L 0x97) (L 0x2c30628) Z Z Z Z Z) (N (L 0xb3) (L 0x2693450) (L 0x8f) Z Z Z Z Z) (N (L 0xe28b24) (L 0x2a28b24) (L 0xbb) Z Z Z Z Z) (N (L 0x117) (L 0x10f) (L 0x17de180) Z Z Z Z Z) (N (L 0x1b64100) (L 0x18b) (L 0xaf) Z Z Z Z Z) (N (L 0x7b) (L 0xe32c90) (L 0x1651100) Z Z Z Z Z)) (N (N (L 0x203) (L 0x143) (L 0xe7) (L 0xb24114) Z Z Z Z) (N (L 0x43) (L 0x133) (L 0x323) (L 0x268a800) Z Z Z Z) (N (L 0x13) (L 0x253) (L 0x35df3c8) Z Z Z Z Z) (N (L 0x207) (L 0x167) (L 0x14f) Z Z Z Z Z) (N (L 0x37) (L 0x263) (L 0x1cb) Z Z Z Z Z) (N (L 0x63) (L 0xe22880) (L 0x27df3c8) Z Z Z Z Z) (N (L 0x147) (L 0x503) (L 0x26b) Z Z Z Z Z) (N (L 0x87) (L 0x3b) (L 0x238aa28) Z Z Z Z Z)) (N (N (L 0x113) (L 0xe3) (L 0x27dd650) (L 0xb25140) Z Z Z Z) (N (L 0x213) (L 0x14b) (L 0x31c2820) (L 0x2690100) Z Z Z Z) (N (L 0x153) (L 0x11b) (L 0x1ab) Z Z Z Z Z) (N (L 0x23) (L 0x22b) (L 0x2e3) Z Z Z Z Z) (N (L 0x243) (L 0x2d94100) (L 0xe32800) Z Z Z Z Z) (N (L 0x20b) (L 0x2692c30) (L 0x33dc600) Z Z Z Z Z) (N (L 0x1c3) (L 0x1e3) (L 0x2d3) Z Z Z Z Z) (N (L 0x24b) (L 0xdb) (L 0x2693440) Z Z Z Z Z)) (N (N (L 0x27) (L 0x28b) (L 0x2c30e28) (L 0xe28600) Z Z Z Z) (N (L 0x2924100) (L 0xc7) (L 0x137) (L 0x2794100) Z Z Z Z) (N (L 0x183) (L 0x127) (L 0x273) Z Z Z Z Z) (N (L 0x17) (L 0x2924b28) (L 0xe2aa88) Z Z Z Z Z) (N (L 0x9b) (L 0x3492820) (L 0x33dc714) Z Z Z Z Z) (N (L 0xd3) (L 0x2910100) (L 0x6f) Z Z Z Z Z) (N (L 0x283) (L 0x1755140) (L 0x30b) Z Z Z Z Z) (N (L 0xf3) (L 0x173) (L 0x2c10608) Z Z Z Z Z)) (N (N (L 0x83) (L 0xa3) (L 0xcf) (L 0xe28714) Z Z Z Z) (N (L 0x93) (L 0x227) (L 0x3555140) (L 0x27dc610) Z Z Z Z) (N (L 0x36dc714) (L 0x73) (L 0xb24100) Z Z Z Z Z) (N (L 0x163) (L 0x5b) (L 0x2c90600) Z Z Z Z Z) (N (L 0x3514100) (L 0x3efc714) (L 0xd7) Z Z Z Z Z) (N (L 0x107) (L 0x287) (L 0xe20100) Z Z Z Z Z) (N (L 0xab) (L 0xeb) (L 0x383) Z Z Z Z Z) (N (L 0x610100) (L 0xb2aa88) (L 0x1f) Z Z Z Z Z)) (N (N (L 0x4b) (L 0x193) (L 0x608324) (L 0xe2a800) Z Z Z Z) (N (L 0x10b) (L 0xf) (L 0x38c3410) (L 0x27dd140) Z Z Z Z) (N (L 0x53) (L 0x1b) (L 0x2388610) Z Z Z Z Z) (N (L 0x7) (L 0x17de690) (L 0x3514124) Z Z Z Z Z) (N (L 0x47) (L 0x217) (L 0x15b) Z Z Z Z Z) (N (L 0x67) (L 0x33ecb20) (L 0x268a820) Z Z Z Z Z) (N (L 0x403) (L 0x2a3) (L 0x715100) Z Z Z Z Z) (N (L 0x2c30608) (L 0x2f) (L 0x12f) Z Z Z Z Z)) (N (N (L 0x123) (L 0x303) (L 0x2cb) (L 0xf34100) Z Z Z Z) (N (L 0x103) (L 0x31c3410) (L 0x1d3) (L 0x33ecb00) Z Z Z Z) (N (L 0x12b) (L 0x2c3) (L 0x27dd640) Z Z Z Z Z) (N (L 0xcb) (L 0x77) (L 0x3555100) Z Z Z Z Z) (N (L 0x308610) (L 0x423) (L 0x2b3) Z Z Z Z Z) (N (L 0x233) (L 0x157) (L 0x2692924) Z Z Z Z Z) (N (L 0x3596180) (L 0x21b) (L 0xb24110) Z Z Z Z Z) (N (L 0x33) (L 0x187) (L 0x1a7) Z Z Z Z Z)) (N (N (L 0x714100) (L 0x413) (L 0x610124) (L 0x1650100) Z Z Z Z) (N (L 0x6b) (L 0x16b) (L 0x483) (L 0x36c8600) Z Z Z Z) (N (L 0x223) (L 0x443) (L 0x2a00610) Z Z Z Z Z) (N (L 0x2b) (L 0x13b) (L 0x3eecb24) Z Z Z Z Z) (N (L 0x293) (L 0xa7) (L 0x313) Z Z Z Z Z) (N (L 0x2a28610) (L 0x40b) (L 0x2d96180) Z Z Z Z Z) (N (L 0x1a3) (L 0xb7) (L 0xf36d94) Z Z Z Z Z) (N (L 0x33dc610) (L 0x4f) (L 0x2ab) Z Z Z Z Z)))⟩
def E : T8 := (N (N (N (L 0xffff000000000000) (L 0xaaaaaaaa00000000) (L 0xffff0000ffffffff) (L 0x3300330033) (L 0xffa0ffa000000000) (L 0xf0fffff0f0fffff) (L 0xffccffccaa88aa88) Z) (N (L 0xcccfcccfcccfcccf) (L 0xfff0fff0faf0faf0) (L 0x303030303030303) (L 0x3003300030033) (L 0xfff0f0f0fff0f0f0) (L 0x8888880000000000) (L 0xfff0ffa0fff0ffa0) Z) (N (L 0xccc0ccc0ccc0ccc0) (L 0x5f005f005f005f) (L 0xfcf0fcf0fcf0fcf0) (L 0xf0f0f0fffffffff) (L 0xfffcffccfffcffcc) (L 0xaf05af05af05af05) (L 0xfff0fff0fff0ff00) Z) (N (L 0xaaa0aaa0aaa0aaa0) (L 0xff05ff05ff05ff05) (L 0xffff0f0fffff0f0f) (L 0xa888a888a888a888) (L 0xffff3300ffff3300) (L 0xdd55dd55dd55dd55) (L 0xffff0303ffff0303) Z) (N (L 0xff55ff55ff55ff55) (L 0xeecceecceecceecc) (L 0xafafafafafafafaf) (L 0xc0cfc0cfc0cfc0cf) (L 0xffffffccffffffcc) (L 0xf0a0f0a0f0a0f0a0) (L 0xfffffcfcfffffcfc) Z) (N (L 0xaaaa000000000000) (L 0xf0fff0fff0fff0ff) (L 0xfafaf0f0fafaf0f0) (L 0xcccfcccfcdcfcdcf) (L 0x5000500050005) (L 0xfac8fac8fac8fac8) Z Z) (N (L 0xdddddddddddddddd) (L 0xf0f0c0c0f0f0c0c0) (L 0xfff0f0f0f0f0f0f0) (L 0xf0f0fffff0f0ffff) (L 0xf000f030f030f) (L 0xfcf0fcf000000000) Z Z) (N (L 0xffc0ffc0ffc0ffc0) (L 0xccccccccc0c0c0c0) (L 0xffffcccc00000000) (L 0xfaf0faf0f0f0f0f0) (L 0x330033ffffffff) (L 0xfefcfefcfefcfefc) Z Z)) (N (N (L 0xfff0fff0fff0fff0) (L 0xfff0fff0ff00ff00) (L 0xffffffffaaaaaaaa) (L 0xff000000ff) (L 0xffaaff0000000000) (L 0xfff0fff0fff0fff) (L 0xffccffccf0c0f0c0) Z) (N (L 0xfaf0faf0faf0faf0) (L 0xf000fffffffff) (L 0xc0f0c0f0c0f0c0f) (L 0x5000505050505) (L 0xfff0ffc000000000) (L 0x888c888c888c888c) (L 0xfff0fff0aaa0aaa0) Z) (N (L 0x888a888a888a888a) (L 0x7777777777777777) (L 0xfcfcfcfccccccccc) (L 0x1111111111111111) (L 0xffff0000fff00000) (L 0xaf0faf0faf0faf0f) (L 0xfff1fff1fff1fff1) Z) (N (L 0x505050505050505) (L 0xff0fff0f000f000f) (L 0xf0f00000f0f0) (L 0xa8a0a8a0a8a0a8a0) (L 0xffffa0a0ffffa0a0) (L 0xddd5ddd555555555) (L 0xffffa0a000000000) Z) (N (L 0xfff0ff0000000000) (L 0xf0f0000000000000) (L 0xcccccc0000000000) (L 0xc0f0c0f0c0f0c0f0) (L 0xfffffff0f0f0f0f0) (L 0xf0f0a0a0f0f0a0a0) (L 0xffffff00f0f0f000) Z) (N (L 0xffff000f000f000f) (L 0xfcfc0000fcfc0000) (L 0xfcccfcccfcccfccc) (L 0xcfcfcfcf00000000) (L 0xc000c000c000c) (L 0xfaf0aa00faf0aa00) Z Z) (N (L 0xcdcfcdcfcdcfcdcf) (L 0xf3f0f3f0f3f0f3f0) (L 0xfff0ffc0c0c0c0c0) (L 0xf0faf0faf0faf0fa) (L 0xf000f333f333f) (L 0xfcfc000000000000) Z Z) (N (L 0xa8a8a8a8a8a8a8a8) (L 0xecececececececec) (L 0xffffffcc00000000) (L 0xfafafafaf0f0f0f0) (L 0xf000f0f0f0f0f0) (L 0xff00000000000000) Z Z)) (N (N (L 0xff00ff0000000000) (L 0xfffff0f0f0f0f0f0) (L 0xffffffffcccccccc) (L 0xff00ff00ff) (L 0xffc8ffc8ffc8ffc8) (L 0x111f111f111f111f) (L 0xffd5ffd5ffd5ffd5) Z) (N (L 0x3333333333333333) (L 0xc8cac8cac8cac8ca) (L 0x3030303030303030) (L 0xf0000000f0000) (L 0xfff5ff55fff5ff55) (L 0x8d8f8d8f8d8f8d8f) (L 0xfff0fff0ccc0ccc0) Z) (N (L 0xffffff0000000000) (L 0xf000f0f0f0f0f) (L 0xfdfdfdfdfdfdfdfd) (L 0x3230323032303230) (L 0xffff000affff000a) (L 0xcc0fcc0fcc0fcc0f) (L 0xfff50000fff50000) Z) (N (L 0xc0c0c0c0c0c0c0c0) (L 0xfff00000f0f00000) (L 0xf003f000f003f) (L 0xa8a8a8a888888888) (L 0xffffaa00aa00aa00) (L 0xeac0eac0eac0eac0) (L 0xffffa0a0a0a0a0a0) Z) (N (L 0xffffff00ff00ff00) (L 0xffaaffaaffaaffaa) (L 0xcccccccc88888888) (L 0xccc0ccc0c8c0c8c0) (L 0xffffffff000a000a) (L 0xf0f0f000f000f000) (L 0xffffff5555555555) Z) (N (L 0xf0f00000f0f00000) (L 0xff00ff00ffffffff) (L 0xfcfcfcfcf0f0f0f0) (L 0xdddfdddfdddfdddf) (L 0xe000e000e000e) (L 0xfaf0faf0aa00aa00) Z Z) (N (L 0xffccffcccccccccc) (L 0xff000000ff000000) (L 0xfffcfffc00000000) (L 0xf1f1f1f1f1f1f1f1) (L 0xf000f555f555f) (L 0xfcfcf0f000000000) Z Z) (N (L 0xf8f8f8f8f8f8f8f8) (L 0xf8faf8faf8faf8fa) (L 0xffffffccffccffcc) (L 0xfcfcf0f0fcfcf0f0) (L 0xf500f500f500f5) (L 0xff00aa00ff00aa00) Z Z)) (N (N (L 0xf000f000f000f) (L 0x8880888088808880) (L 0xffffffffff) (L 0xf0f00000f0f) (L 0xffccff00ffccff00) (L 0x333f333f333f333f) (L 0xffe0ffe0ffe0ffe0) Z) (N (L 0xffccffccffccffcc) (L 0xff00ff00aa00aa00) (L 0x3300330033003300) (L 0xf000f00000000) (L 0xfffa0000fffa0000) (L 0xa000a000a000a000) (L 0xfff0fff0fcf0fcf0) Z) (N (L 0xcccccccc00000000) (L 0x5050505050505050) (L 0xff0fff0f00000000) (L 0x3333333300000000) (L 0xffff00ffffff00ff) (L 0xccc4ccc4ccc4ccc4) (L 0xfff5fff500000000) Z) (N (L 0xffff0000ffff) (L 0xffff555555555555) (L 0xf000f000f000f00) (L 0xaaa0aaa0a0a0a0a0) (L 0xffffaa00ffffaa00) (L 0xee00ee00ee00ee00) (L 0xffffaa0000000000) Z) (N (L 0xfcfcfcfcfcfcfcfc) (L 0xffc0ffc0c0c0c0c0) (L 0xdddddddd55555555) (L 0xccc8ccc8ccc8ccc8) (L 0xf0f0f0f0f0f) (L 0xf0f0f0f0a0a0a0a0) (L 0xffffffccff00ff00) Z) (N (L 0xfffff0f0fffff0f0) (L 0xffff0000ff000000) (L 0xff00ff00cc00cc00) (L 0xe0e0e0e0e0e0e0e0) (L 0xf000a000f000a) (L 0xfafaf0f000000000) Z Z) (N (L 0xa000a000a000a) (L 0xffffccccffffcccc) (L 0xffff0000aaaa0000) (L 0xf500f500f500f500) (L 0xf005f000f005f) (L 0xfcfcf0f0f0f0f0f0) Z Z) (N (L 0xffffffffffff) (L 0xfa00fa00fa00fa00) (L 0xfffffff000000000) (L 0xfcfcfcfc00000000) (L 0x103010301030103) (L 0xff00f000ff00f000) Z Z)) (N (N (L 0x5555555555555555) (L 0x8888000088880000) (L 0x3000300030003) (L 0xf0f0f0f0f0f0) (L 0xffccffcceecceecc) (L 0x50f050f050f050f0) (L 0xfff0aaa0fff0aaa0) Z) (N (L 0xfff0fff0f0f0f0f0) (L 0xfffff0f000000000) (L 0xaa80aa80aa80aa80) (L 0xf00ffffffffff) (L 0xfffafffa00000000) (L 0xa0a0a0a000000000) (L 0xfff0fff0ffa0ffa0) Z) (N (L 0xfff0000000000000) (L 0xccc0ccc000000000) (L 0xffccffccff00ff00) (L 0x373f373f373f373f) (L 0xffff0505ffff0505) (L 0xcccdcccdcccdcccd) (L 0xfffcfffccccccccc) Z) (N (L 0xf5f5f5f5f5f5f5f5) (L 0xffffffffff00ff00) (L 0x33333333ffffffff) (L 0xaaaa0a0aaaaa0a0a) (L 0xfffff000fffff000) (L 0xeecceecc00000000) (L 0xfffff00000000000) Z) (N (L 0x50f050f050f050f) (L 0x55005500550055) (L 0xeeeeeeeeeeeeeeee) (L 0xccccccc0ccccccc0) (L 0xf0fffffffff) (L 0xf0f0f0f0f0f00000) (L 0xffffffff000c000c) Z) (N (L 0xc8c0c8c0c8c0c8c0) (L 0xa0a0a0a0a0a0a0a) (L 0xff00ff00ff000000) (L 0xf0c0f0c0f0c0f0c0) (L 0xf000f000a000a) (L 0xfafaf0f0f0f0f0f0) Z Z) (N (L 0x555f555f555f555f) (L 0xaa00aa00aa00aa) (L 0xffff0000cccc0000) (L 0xf555f555f555f555) (L 0xf050f000f050f) (L 0xfcfcfcfca8a8a8a8) Z Z) (N (L 0xffff000fffff000f) (L 0xff00ff00f000f000) (L 0xfffffff0fffffff0) (L 0xff05ff0505050505) (L 0x10f010f010f010f) (L 0xff0fff0f0f0f0f0f) Z Z)) (N (N (L 0x8888888888888888) (L 0xfffffffff0f0f0f0) (L 0xf000f050f050f) (L 0xff000000ff00) (L 0xffddffddffddffdd) (L 0x5757575757575757) (L 0xfff0f0f000000000) Z) (N (L 0xfff00000fff00000) (L 0xcdcdcdcdcdcdcdcd) (L 0xc8cfc8cfc8cfc8cf) (L 0xfffff000fffff) (L 0xfffafffafafafafa) (L 0xaa00aa0000000000) (L 0xfff0fff0ffc0ffc0) Z) (N (L 0xffffcccccccccccc) (L 0xffc0ffc000000000) (L 0xfff0ffc0fff0ffc0) (L 0x55ff55ff55ff55ff) (L 0xffff050f050f050f) (L 0xcccfcccccccfcccc) (L 0xfffcfffcfcfcfcfc) Z) (N (L 0xcccc000000000000) (L 0x33003300330033) (L 0x88aa88aa88aa88aa) (L 0xaaaaaa0000000000) (L 0xfffff0f0ffff0000) (L 0xeee0eee0eee0eee0) (L 0xfffff000f000f000) Z) (N (L 0xaa00aa00aa00aa00) (L 0x888f888f888f888f) (L 0xf0f0f0f0c0c0c0c0) (L 0xcccccccc000c000c) (L 0xfcfc0000fcfc) (L 0xf888f888f888f888) (L 0xffffffff000f0000) Z) (N (L 0xfff5fff5fff5fff5) (L 0xcccfcccf00000000) (L 0xffaaff00ffaaff00) (L 0xf0f0f000f0f0f000) (L 0xf000f003f003f) (L 0xfc00fc00fc00fc00) Z Z) (N (L 0xffffffff000f000f) (L 0xf000f000f000f0) (L 0xffff0000f0f00000) (L 0xf5f5f5f555555555) (L 0xf555f000f555f) (L 0xfcfcfcfcf8f8f8f8) Z Z) (N (L 0xffccffcc00000000) (L 0xfff5fff555555555) (L 0xfffffffffff0fff0) (L 0xff0aff0aff0aff0a) (L 0x50fffff050fffff) (L 0xff11ff11ff11ff11) Z Z)) (N (N (L 0xfff0fff000000000) (L 0xff88ff88ff88ff88) (L 0xf00ff000f00ff) (L 0xfff00000fff0) (L 0xfff00000faf00000) (L 0x8800880088008800) (L 0xfff0faf0fff0faf0) Z) (N (L 0xf0f0f0f0f0f0f0f) (L 0xfafa0000fafa0000) (L 0xccffccffccffccff) (L 0xf0f00000f0f0000) (L 0xfffafffafffafffa) (L 0xaaaaa0a000000000) (L 0xfff0fff0fff00000) Z) (N (L 0xffffffff) (L 0xff00ffffffffff) (L 0xfff5fff5f5f5f5f5) (L 0x5f5f5f5f5f5f5f5f) (L 0xffff0f0f00000000) (L 0xcccfcccfcccccccc) (L 0xffff000cffff000c) Z) (N (L 0xcccc0000cccc0000) (L 0xaaa0aa00aaa0aa00) (L 0xaaa0aaa000000000) (L 0xaaaaaa00aaaaaa00) (L 0xffffff00ffff0000) (L 0xf000f00000000000) (L 0xfffff5f555555555) Z) (N (L 0xc8c8c8c8c8c8c8c8) (L 0xccc0ccc0c0c0c0c0) (L 0xf0f5f0f5f0f5f0f5) (L 0xccccccccccc0ccc0) (L 0x3000303030303) (L 0xf8f80000f8f80000) Z Z) (N (L 0xfaf00000faf00000) (L 0xcccfcccf000f000f) (L 0xffcfffcfffcfffcf) (L 0xf0f0f0f0f000f000) (L 0xf000f005f005f) (L 0xfcccfccc00000000) Z Z) (N (L 0x8888000000000000) (L 0x3330333033303330) (L 0xffff050fffff050f) (L 0xf8f0f8f0f8f0f8f0) (L 0xfffffffffffff) (L 0xfdf5fdf5fdf5fdf5) Z Z) (N (L 0xf000f000f000f000) (L 0xfffcfffcfffcfffc) (L 0xffffffffffff0000) (L 0xff55ff5555555555) (L 0x707070707070707) (L 0xffa0ffa0a0a0a0a0) Z Z)) (N (N (L 0xfafafafafafafafa) (L 0xfff0ff00ff00ff00) (L 0xff00ff00000000) (L 0xffff00000000) (L 0xfff00000fff0fff0) (L 0x8880888000000000) (L 0xfff0ff00f0f00000) Z) (N (L 0xff00ff00ff00ff) (L 0xff0fff0fff0fff0f) (L 0xcfcfcfcfcfcfcfcf) (L 0xf0f0f0f00000000) (L 0xfffc0000fffc0000) (L 0xaaaaa0a0a0a0a0a0) (L 0xfff0fff0fff0f0f0) Z) (N (L 0xfff0ff00fff0ff00) (L 0x8888888800000000) (L 0xffff000f00000000) (L 0x8a8a8a8a8a8a8a8a) (L 0xffff0f0f0f0f0f0f) (L 0xd5d5d5d5d5d5d5d5) (L 0xffff000fffff0000) Z) (N (L 0xffffff00ffffff00) (L 0xcc00cc00cc00cc00) (L 0xaaaaa0a0aaaaa0a0) (L 0xaaafaaafaaafaaaf) (L 0xffffff0f000f000f) (L 0xf050f050f050f050) (L 0xfffff5f5f5f5f5f5) Z) (N (L 0xf0f0f0f000000000) (L 0xccceccceccceccce) (L 0xfaf0faf000000000) (L 0xccccccccffffffff) (L 0x3000333333333) (L 0xf8f8f8f888888888) Z Z) (N (L 0xaaaa0000aaaa0000) (L 0xf0f0c0c0c0c0c0c0) (L 0xfff00000ff000000) (L 0xf0f0f0f0ffffffff) (L 0xf000f00ff00ff) (L 0xfcf00000fcf00000) Z Z) (N (L 0xa0a0a0a0a0a0a0a0) (L 0xaa88aa88aa88aa88) (L 0xffffaaaaffffaaaa) (L 0xfaf0000000000000) (L 0x1f001f001f001f) (L 0xfef0fef0fef0fef0) Z Z) (N (L 0xffa0ffa0ffa0ffa0) (L 0xffff0000000f0000) (L 0xfff0fff0) (L 0xff88ff8888888888) (L 0xf050f050f050f05) (L 0xffaaff00ff00ff00) Z Z)))
def p9u4d0 := pageBank E 13 1 9 (L 0x1fc)
def p9u4d1 := pageBank E 12 9 14 (L 0x5fcbbef97b87ee1bb7fedfdb5facbf3)
def p9u4d2 := pageBank E 11 36 23 (N (L 0x102fd6b0bba961cb52c21ea584354b07fa960fe5080bf3285de450e5c8a10f91421b2283fe4507f48a0bf10001fa) (L 0x10437700bbea01cbd402eba8072740087e840fedbc2efa7872f4f087e9e10dd3c2eda7872b4f08769e10cd001ffa) (L 0x13f620bbec41cbdf02e7a) Z Z Z Z Z)
def p9u4d3 := pageBank E 10 28 31 (N (L 0xf080133400207f6801e10fc802c09ea20585dd440b0e5a881610d5102c1fca002813e44050bbc880a1cb9101421b220283fa440505f894160ff0800005fa) (L 0x205df40040e5e8838173d10402eba20807274002086e881e176d103c395a20784334000027e802004dd003c09da) Z Z Z Z Z Z)
def p9u4d4 := pageBank E 9 3 38 (L 0x58102ee980a0b07f040000009f9)
def p10u3d0 := pageBank E 13 1 9 (L 0x1fb)
def p10u3d1 := pageBank E 12 28 15 (N (L 0x93f7c7ec8fd8dfb5ff4bbe9cfd397a43f486e8ffd1fda2ff45fa85fd0bf2) (L 0x7f60dec3fdd1fb53f707eebfdd9fbfff617eccfdcdfb) Z Z Z Z Z Z)
def p10u3d2 := pageBank E 11 246 27 (N (N (L 0x816e40302fc85005f90500bf210017e42b02fc85805f90fc0bf201017e40c02fc84205f90900bf202953e41d02fc80a0bf88000bf9) (L 0xe31af4240e5e8701cbd020397a0e26af4f10e5e80c1cbd00421fa00842f403086e85010fd05021fa00223f420086e85610fd00229fa) Z Z Z Z Z Z) (N (L 0x402fd40b45fa80405fd0300bfa13017e40010fe84805fd0e00bf204017e4002a7e8001dfd0180bf202843f20507fe40a0bfc8040bf2) (L 0x872f4200e5e8561cbd0b0397a01073f400637e8009afd001e3fa01872f4280e5e8281cbd001917a1f872f4020e5e8181cbd098397a) Z Z Z Z Z Z) (N (L 0x402ff40045fe80c0bf500417ea0082ed40305fa8500bf502da9ea1002fd42b05fa8580bf50fc17ea0102fd42605fa8168cf50e017ea) (L 0x3a3f4200bbe856177d0b02efa4085cf43f0bbe804177d0302efa1305df46b0bbe848177d0e02efa0405df4f00bbe80c177d3a02efa) Z Z Z Z Z Z) (N (L 0x1303fb40f4e768a00fed0181fda4803fb40f36f69420fed004177a0182ff41405fa800d4fd00817fa0602fd42605fe8008cfd09017ea) (L 0x401be6001dfec0052fd0042efa0085cf4030bbe850177d0502efa1005ff42c0bfe80081bd0082ffa0605ff40035fe84817fd001e1fa) Z Z Z Z Z Z) (N (L 0x1c03fb40807f680c0ffd00121fa001b7f40050fe81e10fc8041fda0083eb40307f68280fed03da1da1003fb40f67f69320fed0301fda) (L 0x832f6001f7ec1803dd80819bb0017bf400057ec000aed801adfa00892f6001d7ec0089fd00081fb0035ff4020476c001afd0080dfb) Z Z Z Z Z Z) (N (L 0x1403fb41407fe800d0fd0ac1fda1603fb40067fe80099fd0fc1fda0103ff40207f68180ffd0981ffa07a73f4004e7e80050fd0901fda) (L 0x16006f600627e80142fd00405fb0080af60003fec04077d8000efb0100f76020a7ec040ebd8001d7b01047d6000cfec0404fd00009fa) Z Z Z Z Z Z) (N (L 0xa0437410446e85610dd0b021ba8a0437424086e87010dd02021ba081db7469086e80c10dd23c21ba081d7740107fe8020fbd00c1ffa) (L 0x80cf60006fec000ded800affa018a1f600217ec00d1fd0013bfa0004ff60009bec4001bd80185fa00063f6000c6ec0141fd0009bfb) Z Z Z Z Z Z) (N (L 0x1f8437402087e80410dd03021ba130437438087e81010fd040edfa001dbf40034fe80c10fd0011ffa001d7f401086e802109d0a021ba) (L 0x23fd80079fa11806f64300dec023cbd000797a) Z Z Z Z Z Z))
def p10u3d3 := pageBank E 10 433 36 (N (N (L 0x10300bb2008900b7201014a9d2000b80bf20081417710181417f10101417f11081417f10e81417f1001480bf1000080bf9000300bf90000043f9000900bf9000003bf9000180bf1) (L 0x4c8041f5a003741fd2008301f5a000f81fda0600c1f9a00002a5da009401f5a002501fda00a401f5a003a81fda003601fd2003f81fda0303cdbd20080c167a0003417fa0003417da) (L 0x28397a00028395a000e8397a000024d7a00100397a01020395a01018397a040183972000ec397a0008c21ba11804213a0080c203a0003421ba00034219a018a020ba0010821ba) (L 0x40e7b0000095fa0000894fa0001c2a7b000340edb0001c94fa0000094fa00808063b00008afba000093bfa000099d7a000019d7a0000a89ea000006bfa0001c08fa000d804fa) Z Z Z Z) (N (L 0x600bb2001340bf2160040b72008080bf2008080b720001c0bf20101c0af20001c0af20100c0bb2010500bf2010380b72000380b72010440be2008300b72000f80bf20600c0bb2) (L 0x303c21f90023c1ff9001b421f90003cebf90003c09f90004009f90000009f90008c1fda118041f5a8c0041f5a0080c1e5a00002fbda0004c1fda0004c1eda100041f5a0045c1fda) (L 0x34395a018a0387a00108397a0001c397a0101c387a0001c387a0100c393a01050397a00009917a01044396a00064397a000098f7a000018f7a000f8397a0600c393a01030393a) (L 0x109fa0004d08fa0000108fa0004c027b00080797a00005857a000010ffa0006044bb000610fba000010fba000024bfa000b0797a00005897a0000879fa00808797a00008797a) Z Z Z Z) (N (L 0x1301417f10008417f90401417f10007417f90008c0bf2118040b72218040b720080c0a72000340bf2000340bd2018a00af2001080bf20004c0bf20004c0af2100040b72000600bf2) (L 0x1001fda010181fda040181fd2000ec1fda00005217a00001d5fa00001b1f200001fdfa00018dbf20000943da0083c21f90083c21790183c21b90a03c21f90014021f9001a41ff9) (L 0xe82efa001002efa010202eda010182efa040182ef2000ec2efa0008c397a0004c397a0004c387a00060397a00060393a00134397a00808397a0001039f900005357a00034397a) (L 0x5877a00006497a0008c797a0010c797a000058b7a000f18b7a0080c787a0000c787a00000a7fa00034a7da00000a7da00004ae7a0000275da000a0aefa0000261fa0000da2fa) Z Z Z Z) (N (L 0xe80bf20001513f9001000bf2010200bd200008a9da000005dfa010180bf2000840df2000ec0bf2000740df20007421f90301421f1000841ff9030141ff10000035f90101417f9) (L 0x100c1f9a010501fda010381f5a000381f5a010441fca000641fda010301f9a0003cbdf9000281fda003581ff9000081fda0000005fa00004a17a0000129fa008901f5a000e81fda) (L 0x30d7ba008902e7a002242ff9000602efa000602eba010382e7a000382e7a408082e7a010442eea000642efa0000980fa010302eba000282efa000282eda011ac2eba061ac2eba) (L 0x187fa) Z Z Z Z) (N (L 0xefea0002817ea0002817ca00464176a0102d19aa001c817ea001c817ca0010017ea0102017ca0002c35e90082d176a000640bf20001409f900014bdf9000280bf2000280bd2) (L 0x80c1e7a000341fda018a01eda001081fda000601fda000601f9a001341fda160041f5a000022ffa00264037a00001bbf2008081fda008081f5a0001c1fda0101c1eda0001c1eda) (L 0x1082efa0004c2efa100042e7a001342efa160042e7a008082efa008082e7a0001c2efa0100c2eba010502efa00204057a000102ff9008302e7a000f82efa0600c2eba00008d7ba) Z Z Z Z Z) (N (L 0x4c16ea10004176a0006017ea0006017aa0013417ea16004176a0080817ea00808176a0001c17ea0101c16ea0001c16ea0100c17aa01038176a00038176a0006417ea00008efea) (L 0x1e5fa00018ebf221804213a0013421ba16004213a00890213a000e821ba00840ed3a0401821b2000ec21ba00388219a0027821b2003c821ba03040ebb2218041f5a00460037a) (L 0x5137a00003337a00000a3fa0002009da0000835da0001809fa010200dd30001835f2000027ffa00008a5fa00020a5f20008c2efa118042e7a218042e7a000342efa000342eda) Z Z Z Z Z) (N (L 0xe817ea0102017da0002c35f900005177a0101817ea0401817e2000ec17ea0008c17ea11804176a21804176a0080c166a0003417ea0003417ca018a016ea0010817ea0004c17ea) (L 0x830213a000f821ba0003111ba0002821ba00028219a0010021ba0035c21f901020219a0006821f90000821ba00004ed7a0101821ba0401821f2000091fba00001c5da000013df2) (L 0x273fa00830063b00034199b00030afba0003009ba00004bd7a0000cbdba00008bdba000004bfa000285f5b000285bcb000284bda000004bda000028bda00090797a000028dfa) Z Z Z Z Z) (N (L 0x808177a0100c17ba0105017ea0006417fa0002c09f900830176a000f817ea0600c17aa0103017aa0002817fa0002817da00002337a0000919ba00000e5fa00000e5da00890176a) (L 0x4c21ba0004c20ba10004213a0006021ba00038217a0080821ba00808213a0001c21ba0101c20ba0001c20ba0105021ba0000911ba01038213a00038213a0104421aa0006421ba) (L 0x38097a000f4057a0004409ea0000813ea0000409fa00004097a0000c09ba0005009fa000d808fa000f4097a000007b7a0002409ea0000013ea0000069fa0000809f900030797a) Z Z Z Z Z))
def p10u3d4 := pageBank E 9 161 38 (N (N (L 0x41803028c8068300b9240605059c40681417f101a0505f450101417718060505ec4011480bf100021297c400074a5f10001902fc4000e80bf100000177e4010180bf100021037c4000740df1) (L 0x2041e5e400010797900203020e80015c09b90009d027e40001c08f90000e025e40004409e9018031e0e800030a79a0020c2b8e80080cbc3a0000d2f6680002a7d5a0000a6af28000bc4b5a) Z Z Z Z Z Z) (N (L 0x1a7e40301409f1000009dfe40e81821f100000a07e40001835f10320505fc40501417f10140505f460401417d102601029c80c0880ab200207029c8038540a7201a0702b490100c0a32) (L 0x131e1e8000619aba0002243ae80001c787a00001251e80001e6e7a0000729b6800054947a0000d253690100c783a004031e0e800808ae3a00036071e80001c12ea0000e04da80001079f9) Z Z Z Z Z Z) (N (L 0xb253a50100c162a000073bba800038ef6a0000204fa40000013e90000b12fa4050bc174a0000a69f280502c4bc90000b457a43902d15c90040b0d724000006bf90142f02d48050b40bc2) (L 0x5087a) Z Z Z Z Z Z) (L 0x457e4001c915d90100b027640102c35d98100605f080302c35e10000b29fa40682ca7c902601059a80c08816aa00207059a80002c95e90040b253a403854166a01a0705b280382c94e9) (L 0x3d025e40001809f900009027a4098041e5a418030786800a501e5a0000b29fe40682ca7d940403058e8000d417f90020b025e40182c09b941803058a806830178a0000b12fe40502c4bd9) (L 0xc1a087c40c0881e9a0020707968038541e5a4040307868000004bf9000014a1e90183c203900000027e4002781ff100c6d087c40000409f900001025e40000c09b900014027e4000d808f9) (L 0x142d0bb2a040182ed2030220e0e800810397901a070e16806830391a0142d0e52a04018395202601080e80081c203a00e15080e80681c209a0142f08468050b4218a0000028fe6040182192) (L 0x2d12f280002865ca0003212f28000284bd901006027480101835d200052027e401020a5d2000520d7c400002117a00081025e4068302e9a0006b026e4004202e7a0000e601e8050bc2e5a))
def p10u3d5 := pageBank E 8 20 46 (N (L 0x203020e4010182c08390080c0b0d704000c02d9aa9000020b251a4000382ca6c90002a0b251a4000682c94c90000077253a4000001c12e9000000e04da4000002865c90005e0b12d24000034c4bc900014056af0602018141631) (L 0x406041e0e4000181078390000257020e4000414809d1) Z Z Z Z Z Z)
def p11u2d0 := pageBank E 13 1 9 (L 0x1fa)
def p11u2d1 := pageBank E 12 32 17 (N (L 0x74fd187eae3f47ffa02fd307e833f44dfa63fd0dfe893f471fa08fd037ea97f40bf9) (L 0x1fd00deafff407fa5dfd147e91bf429fa83fd20fea0bf4e7fa20fd15fe8b3f43ffa) Z Z Z Z Z Z)
def p11u2d2 := pageBank E 11 323 27 (N (N (L 0x30017f20c02fe44c05fc8840bf900087f21b02fe44805fc8e00bf904017f2052a7e43a05fc8003bf903017f20602fc46205fc80063f9) (L 0x61e3f4003c7e8040cfd00819ba0089bf401135e80626dd0a04dfa0a09bf400a77e85626fd07c4dfa00473f402137e81826fd0284dfa) (L 0x3ebf4005a5e8004cfd00099ba00593f40051fe80273bd00213fa1004ff40009fe840137d00026fa10007f42000de8ba20fd11841fa) Z Z Z Z Z) (N (L 0xeff40252fe8015cfd001d9fa0034bf20102fe40205bc80c0bf914017f21402fe44005fc8ac0bf916017f21f02fe47e05fc8080bf9) (L 0x833f401065e8183efd0007dfa0600ff40c01ee8ba0cfd03051fa23033f40c0a7e81841fd20819fa00487f40c15fe81830fd001dbfa) (L 0x24bf4005b5e8007dfd000f3fa230a1f4010a5e80614fd0a029fa4a853f4004afe95614fd00157fa002d6f400567e800a6fd20c28fa) Z Z Z Z Z) (N (L 0x1601bf40022fe87e06fd0080dfa0601bf426037e8c606f90028ffa2381bf40023fe83606f50900dfa1c01bf408037e81006f90ec0dfa) (L 0x5c00bf40208fe80411f500023ea3f80bf4020cfe80019fd43c05fa010fff4021ff68043fdd00809f900013f201305e80460fd00123fa) (L 0x680fb40006fe8000ded0cc07fa000cff400367e8006cbd001dffa2e80df401147e80228bd00c51fa018a1f4008f7e88428fd00085fa) Z Z Z Z Z) (N (L 0x6023f408137e81027fd0204fea0009ff40013fa84808fd02035f90006bf201037e80206bd00c0dfa1401bf4002c7e84006fd0ac0dfa) (L 0x1107f482017e8040efd0001dfa0103af400075e97a02fd0017bfa011cff420017e84002dd00857fa1600bf4020ffe8e802fd00861fa) (L 0x10ff401bd5e84601bd004c57a21806f4010f5e82c01bd004537a002b7f400b2fe80203fd004077a0080df401019e8011ffd03407fa) Z Z Z Z Z) (N (L 0x103f4003d7e80208fd004117a01823f4080a7e81041f90209f7a0013ef4080ffe81030f9020f9fa001f3f402047e80408ed020c1fa) (L 0x80bf401015e97e02fd0080ffa0001ff40203be800077d2f805fa0100ff40201ee8ba02fd00851fa2300bf446017680414fd20c05fa) (L 0x2300fe80023fd10c03fa) Z Z Z Z Z) (N (L 0x1093f424137e8c624fd09075fa000ebf4011c7e80238bd00c71fa0a0e3f400a6fe8011afd00871fa060e3f4261c7e8014cfd10071fa) (L 0x1c7f401185e82830fd00053fa100c2f42b185e800aefd00153fa005eff400b17e8023ffd0047f7a0057ff43f0a7e8011dfd00155fa) Z Z Z Z Z Z) (N (L 0x893f401125e80624fd17449fa123f3f4007e7e88c24fd09029fa12107f482127e8486abd000d57a00687f424187e8016efd000fffa) (L 0x2e8b3f446167e85814fd0b083fa005f3f400507e8021fbd00c3ffa0007bf41f20fe8401fbd0ac3f7a00413f4007dfe800b9fd1d0037a) Z Z Z Z Z Z) (N (L 0x2bf40a13768000aed1844dfa00187f400b0fe80463fd030c7fa00197f2010dde8061bfd00837fa0106fb4001cfe80039dd06c4dfa) (L 0x10053f42020fe800eefd001bffa008aef40315fe80062fd1cc577a0c0aff4000c7e8302bdd00031ba16137f40026fe85801fd0b0037a) Z Z Z Z Z Z))
def p11u2d3 := pageBank E 10 889 34 (N (N (L 0xc052a7c4e8180bf1001d037c410c40bf9002118fe4024c0bf9001d18fe400180bf1000118de4000c63f9000218fe400020df90031137e4000127f900310dfa4002063f9) (L 0xd02fe400340bd9003302fe40001fff9062802be401080bf9009202fe40001edf90000527e4004c0bf9001302be500040b79401402fe4037c0bf1001802fe400600bb9) (L 0x213f28040c4fea00001dfe8002075f2002413fa8013c3579007c0d7e4102035d90059047e4009c35f900270d7a400209df90008277a4000435f900010d5e4000c35f9) (L 0xa16f2805e415da000a0cf6800284bd9000a30f680004c37a000330ee80002bbfa0000207e8018c33f20063027e40008cbf9000c32fe400014ff902030d9e8003437fa) (L 0x3027e4000c09b9005d027e400a009f90046027e4005009f90083027e4010409f90082027e4001199f90036027e400d808f90073027e4008009f9002b027e400b009f9) (L 0x720be80009f5da00b4015e8000315fa0002266e8000947fa0202075e800082bfa0007075e8101c1c7a0007071e802f81d7a040e0ade800082b7a040e01cea30081d5a) (L 0x1775e8080c567a0000c47e8000cc4fa0000247e8000091ba002215be80004317a0000117e8006044fa0000113e8006007ba0000075e80060e77a302215ae80004313a) Z) (N (L 0x20602fc408180b71060602fc540180bf1400602fc558180bf1580602fc5f8180bf1040602fc460180bf18e0602fc508180bf10021037c4d8180be1480602fc5d8180bf1) (L 0xaf7e8029409f90000bc7e80009d9da0000c27e80009a5f90000bf7e40001e7f9002302fe40000b9f9460102de618040b79021e02de4b0040b79005c00de4080c0a79) (L 0x40802764024411da020c045e8600c11ba180820fc80002d3fa040c04668002015da004f13de810204fda004f13da810204fca000213fe800084fda000c13fa800084fea) (L 0x16fa800284bf9000012fe450bc4d5a142d1372850984bd90001057680004155a000305668002951da000a0a76800285fda000a17d6800283fda000c0576800285bda) (L 0x7a02025e4104409e90011027e4004409e9007f027e4006409f9010f027e4114009b9046902764000813f90409027a4000813e900021a7e4000409f90001025e402fc09f9) (L 0x4603be800081bda000006f680008f3da8c0203b680808297a04070a3e8001c28fa04030a6e800092bba000255f6802d4057a0000c5fe8000959ba000253768020c0efa) (L 0x184de800030dfa002000de8008c26fa012209be8004d44fa00136f3e8004c02fa001300de9004c027a0013009e8000047fa0000d17e8011826fa00130a3e8004c82fa) Z) (N (L 0x177e400083bf9001d307e400303bf9001d137e4024c3bf900240efe400203bd9040602fe530180bf1004702fe400840df9700602fc440180bf1003b02fe400740df9) (L 0x4080374860200df28e08037c8409c0de210060d7c4001835f1043b0376800200df200011dde800ec51da003bb3de800ec57da00021df6800ec4fea00001d7e800ec71da) (L 0x202047680808115a040704368100c119a04080a768102083d2040e0456810209f5a04080ff68102061d2000205768000015da040808f68102023ca04080cf48002033da) (L 0x26027e400bc4d7a002d137a800984bf90001057e80004157a0003056e8000151fa000a14768002829fa000a17de800005f7a000a15f6800283ffa000a16fe800285bea) (L 0x2021fce8080809f90202025e4001c09f90407023e4001c08f900be027e4100c09b98c0202764105009f96c02023e4003809f9040e025e40038097900bd027e5000809b9) (L 0x701be8080807ba020201ce8080806ba0202018e8101c06ba040d01e6810cc07ba000219ee801b0057a0000217e8001c50fa00b6015e800001bfa00023eee80008f3fa) (L 0x2030a1e8003429fa000d0a76800cc29ea00920a7a800052b7a00001f7e8000319fa0000c77e8000093fa000024f68012499ba004926668041499ba0000c6fe80002edfa) Z) (N (L 0x211c7e401e80bf900000efe410200bd90021047e41014a9d900212a7e400b80bf900210efe400043bf900010ede4000c3bf9001d0a7e400743ff9001d7a7e400b83bf9) (L 0x4701ee800088fba041b0372801000dfa007a037a810200dda1026037c8001835f90208037c808200d720608037c80020b1f2104f035c800208bf2107c037c810200df2) (L 0x2080f5e8b004117a020814dc8080c107a000d0476800cc11fa02080fde800203dfa101f20fc8082061721014187c8002053f2000227de8000015fa00080cfc8002009f9) (L 0x21f6ea3008199a040c20ee81038193a040c026e4000237fa011b00de8080c4c3a0000b5fe80001f3fa00007cf6800604dba0000b57e8000339fa011c00de800384d7a) (L 0x110cfa800086bf900010cfe80004337a00030cee8005033fa00004ffe8007c33fa0019227e800646bf900001afe4043404fa010c015e80009c9ea000294fe4001c7efa) (L 0x4070abe8101c2a7a040d03b68101caafa00070abe8001c2a7a004203be800340efa000d03b68001caafa019503be8001d3efa000203be80448057a000273fa80808067a) (L 0x203141e8003451da1a0314368003450fa000026fe80478037a0001215e800000ffa000003be8010807ba004201be80109617a0000585e80005257a00006dfe801f450fa) Z) (N (L 0x210fe4003043f9041b02f6400e40bf9003902ee4008437f90000ac7e408900bf9022402de521a80b790021127e520e80bf1003a02fe400e80bf14c3802fc401000bf9) (L 0xe035e800088bfa0411037a800640dfa0002227e8101809f90006027e410300dba000a037e800280dda0061037a80018cbf100007bfe80001efda0447036e800048f7a) (L 0x11a00de800e009f9000a1c76800e0a3f90001207e80004817a000080fe8010007ba00400a7e8000005fa00000cfe8003081ba004028fe40000a3f900013d5e91804117a) (L 0x5d3e80484037a0018066e80830617a000c14fe80005db7a0202065e800087dfa040c01ee80038197a000c027e40808193a0407066e8001c19ba0407062e8001c18ba) (L 0x8c0208f281044abea040e08da80038236a043908ea8104489ea000108da8000823ea00b3013e801fc0efa0110015e801fc1d7a000242fe4001c32fa000e0cde8004433fa) (L 0x4601014e80808c57a86010156808083d7a2c01015e80808537a0000c7fe800095bba020203be808080e7a000201ee800040f7a000103be800040e7a00070ade800340fda) (L 0xd33fe80001b9fa000106d680034b75a000d33f6806581bda000d6e76804381bda0233019e8003467fa000d19f680004677a0023365e801b0067a000377bea1804515a) Z) (N (L 0x7802fc410300bb9000a02fe400280bd9006102fe4000043f9000110fe400044379002101ee4008451f900210a7e4008457f900210ffe40086c1f9002e10fe4041843f9) (L 0x4d037e960040d7a002c2c7e800048b7a00001bfe800808b7a002b22de80002cdfa0202037e808080d7a0007037e8101c0cfa0007033e8100c0dba00022c7e810380d7a) (L 0x59be800010bf90007123e80008d57a0024027e4009015da002432fe401a8757a00011d7e80004757a00631d7c8066c037a02031c1e8003471da0000bffe8000335fa) (L 0xd067680830073a020c01ae80830063a1a0c01ee86830079a000d066e80034199a006c065e8600c50ba0042066e8000305fa000c3eee8000303fa000c266e8000175fa) (L 0x202185e8105061fa000214fe800095dba000254f6800030bfa020208de8100c23ba041408fa80008abfa020208fa80808236a000708fa8101c22ea000708ba8100c23aa) (L 0x1575e8000205fa000154de80002d9fa0000c3fe8000313fa019e00de800033bfa011d00de80005557a0000b7fe80001b3fa0023016e8010c05da02020ade91804057a) (L 0x203311ea1804067a02030f1e8b004067a0203149e8000027fa000009be8047c037a020d019e8016c077a020d01968681c06da1a5b01d6800041b7a000d2dde80000b77a) Z) (N (L 0x40e02de400380b79041f02fe410440bf9041102fa410640bf1001902fe400640bf1002e017e402440bf90000acfe408300bf9020c02de400f80bf9180302ee461e00bf1) (L 0x2c01035a800046f7a0203031e800340dfa000d0376800cc0dea0000807e818a00cfa0042037e80002d1fa0013037e8004c0cfa4001035e80080b1fa0018037e800600dba) (L 0x46fe80004733a00392b6e8000873ba003946ee800e44dba000a0df680002b7fa022414de8080c487a000d12768013049ba0000bafe80092e57a0224185e8009053fa) (L 0x41a7e4000069f900e0027e4018009f9000148de80002e3fa0000b85e80001b5fa00bb00de80830537a020c1f1e8003007ba00011f5e800047cfa00011f1e80830067a) (L 0x13012e90004053a400203ee900080eba8c2001668000031ba020215de8000831ba02020fde8100c3fba00020f7e8107c83fa0002826e802e405fae801015e80008e3da) (L 0x401f20de800603f7a00180fce80005f77a0000b9fe8000349fa000138de800012dfa00004b6e8008c617a0013185e8004c607a4014185e80080537a0018185e80060613a) (L 0x230f5e80006e97a0001385e800583d6a002314de80058537a0001c05e80006db7a0000c87e8000323fa002301ee91804073a460101ae91804067a4601018e89804067a) Z) (N (L 0x4d02fe560040b79581402fe4087c0b79001e02fe5007c0b79561f02de402a80bf900007afe408080bf9020202de4001c0bf9040702be4001c0af9040302ee410500bf9) (L 0x140d7e4007c35f901150d5e4000835f900600d7e4003035f900260d7e4016435f900002cfe4009035f9004e0d7e4013835e90000277a4008c0dfa4601035ea18040d7a) (L 0xd0df680000c9fa02020dde8001c37fa00070dbe8100c37ba001b027e40808375a04070df68101c36da04030de681038375a041b027640004737a00002b7e800e407ba) (L 0x1f027e401d009f90030027e402e009f9000465fe400f409f9003d025e400fc09f90002027e4014009f90069027e4001255f90009027e4000013f90009027a4000013e9) (L 0x40e0a5e810601d3a00000ade80038077a005d075e800601d7a0018074e800081d7a00bc013e80009cbea00005e3e8004c05fa0013013e90004057a00000c7e8004c05ba) (L 0x18116e8006044ba01110c6e80060bfba002c00de80134037a0001505e8005141fa0000a7fe8008c3f7a02030f9e800343ffa000d0ff68004c3f7a00130f9e800803d7a) (L 0x8c037a004300de80005637a000158d69184c027a0001b1de80004917a0001244e80006a17a) Z))
def p11u2d4 := pageBank E 9 861 43 (N (N (L 0x1081be200001d037c4000406313c800003463f90000068c7b200020218de400000e31fc800001c62f90002018c77200000e18de400006219fc800002863f90000050c7b200000149de40008621be4800102063d9) (L 0x17047d20000da02fc402ec0205bc810600c0a39000d060173204040c02ce4001c1805dc80038300ab9000a17816b200142d02f2400283205e880000b815d900011087af2002c0110de4000442031c800006043b9) (L 0x30d7f2000e06023e400380c04bc800881809e9000022013f2000409037a400000466fc800081809f9000103012f2000606026e40000b004fc801b01808f9000022813f2007a06025e400240c04f480000240de9) (L 0x2020386cb4080e150d9680808061b0d020380c369a000001193340004150dd681038061b8d010106c095900070d813b2000e1b02364100c3604cc800706c095900020486f9200000270f64000472031d00008e4ac3a) (L 0x104812d2000609026a40024dc04f4800002599e9003604811d200003604ba4000012cbf4801e824096900001e826d200005004fa40000d209f4800484809e9000909013c200000104fa400000209b4800000c13e9) (L 0x201827720004090a7a400001c09bc800002433f900000104bf2000002097c4001c120474801b00812e9000e04812d2007a0204da40008a009d480011a413c9000101027d200020204da400000e09f4800101c12e9) (L 0x20201988750c0202018680808061e1d1600808063a0202018a47404040d01868080866031d0001034679a00000681db40404030a0e800000132fc800000267f9000d03838b40000070a9e8000890159d0001054063a) Z) (N (L 0x40602953a2005c0602fc400843a06f880008740df100010e81ae200061d037c40075e806f880170740df100001701be200041d037c400303a06f880238740df1003b0e81ba200621902fc400007405f880010180bf1) (L 0x1293f204041f02de400083c05fc82089100be100070c815e2001c1902dc400443205f880088640be100010c817e200021902dc4000c3205d8800a0640bf1001f0c817e200324402fc400005c077c80000b81d79) (L 0x9916f4000013229e800004037bd00000608b7a00000c11674580202035a800040437bd000081c0c7a00070a818f4001a070336800000f487d010100c0c3a00021981b540000072c3e800040445bd00000086ffa) (L 0x50cb9200000a1a76400000051fc8000064cbf100000129fb2001a5b0dd68000002643d000081c367a00070a86cf4001a070db680808061b1d0000008c9ba00010d812f200061b026e40000121bf48000001c3f9) (L 0x8813d2000036283e400034a047c800065c0979000104812f2000609026e40000dc04fc800485009e9000009013f2000012027c400000209bc800000c13b9000004853d2000000097e400000012f8800082409e9) (L 0x112a813d2006c11023a400f42204b4801c84409a9001122013d2000009027a4000166047c80004400979000086811f200010c025e40001c804f4800394008b90036011417200020204de400000e09fc800001c12f9) (L 0x160107ad400460214ce800580429bd23008080e3a00010100c7400020d03968101c90151d000101cceda00072405474000eb10a96800340e5b2d000681c2a5a000d0399db4000007943e408082a031d1300808063a) Z) (N (L 0x703015e208060602ec410380c05b880070180b71041103017c200044402fc410300c05d882238180bb100011081be2000221035c400840606d880238840db1041b030178200421b0378410ec0c05e880108ec0df1) (L 0x180f816720000d902fc40000b802fca3008080b3902020f016f258020202de401700202bc800081c0a790000001fbf2000e15029e400340e056c80039540af900003f01df2040403028e400086605dc80038500af9) (L 0x506bb2000000a8fe400000459dc80000e835f100000113bd20000231bde800002c37b5160080c0c6a0001018dcf4021c0d03748000003003d000004e92fa001300818f40000132c3e8006044065d000008c8b7a) (L 0xa178b69400720a16e280000153cec80000286bd9000105097b200020a12d64000c1425cc80050504bd9000a17896b200141f12f6402dc1425ac80050b44bd9000a168979200143212f6400001432ec80050c84bc9) (L 0x118012f2002830027e400005204fc800000259f90000d3011f2000156027a400013004fc801e8040979003d4c012f2000098025e400f406049c801e850097900361e810f20000361e9e400000e047c80000380979) (L 0x130101372002602022e5000404049c801001c09b900200381172007a07021e400d87a023c800384408e9000e08812d2000211025e4000c2204dc800a04409e900002a813f2000211027a400042204b4800184409a9) (L 0x130f904f40030220f8e800603e5f9d000000137f900004b429740000964dee4004d44303d0009850607a0000098a4f4003022180e8000003023d00000026bf90000004d3f20046020ace8000404489d0000808e15a) Z) (N (L 0x7f81be20c500602bc401080c05f880003d80df1001303017e200260602bc500040c05b8800c0180bf100180301762009a0602fc560040c05b880003d40df1020203017e204040602dc4001c0c05f882038180af1) (L 0x4b837b20000db02fc4004d44057c800068c26f9001300814f20000202e5e4004c28057c800c0880ab900182f8176200010b0c6e40000019ffc801187c0b7900130f816f200261f029e400803c05bc800c07c0b79) (L 0x2c89fd2000408277640008104ee480001384fe900230086af200021e0d5e40058021abc800080c347900000686bb20000330d7e4000000fdfc800087c357900000f06bf20000190d7c40004181abc800600c35b9) (L 0xa097f200001f12fe400016e25bc80000c84bf9000019097d2000000197a400286426e4800080c141a0003052a13400001805668000c142f8d0000029f15a0018050be3400142f16d680004142da500018285b8a) (L 0x3640011f2006c80021e400d806045c801b39808f9000009813f2000013023e400800204bc80008ac097900000c0137200021f025e4000c3e04dc800007809f9001f20813f20000b9027e401d00204bc80001c409d9) (L 0x116b7200047902764001c28047c8000008dff9000107012f2000015027e4001c1c043c8007054097900000a812f2001c03024e400382804bc801b03808790018070127200003d025e4000178047c800039409e9) (L 0x24c173400000097fe4000026013d0000004447a000011054f4000048112e800001a226d0000860063a00010c088740030220a8e8003430224d000044444ba00000c327720000222fae8004c3ede3d000004c3c7a) Z) (N (L 0x4003017e200f40602f8410200c05e880108200df100001701bf2003a26037c400203a06e880000ec3bd9002303017e28c020602dc618040c05b896008180b61020303014e2001a0602fc400340c05e880198180be1) (L 0x4e0306bc20004080374800000c1af88000038775a00000050ff200000095fe40000013dfc800000271f900000064bf200000279f64008c3c05bc800b0780b69000011972f204061e029e4b00406053c802e0040679) (L 0x22789eb400044f13d2800004e04fc800101c4eda00020709eb40004270276400081827c5000009c09e900020389d9400040e13d280000042de5000109c09c900028189f140004270d7640000b227fc800109c35c9) (L 0x2020601272000e0c026e4001c18045c80010f809b900020602752000009137a400006426f4800080c143a000017896f200002d12fe400005a25f4800002865f90000050cbd200000112fe400000225bc800000c4bb9) (L 0x5a812f20000ac026e400014c04ec80002d00979000026013720000a3027e40000012dfc800066009790000ab813d2000080027e400010004bc800000c09b9000073013f2006c01023e400d802043c801b05008f9) (L 0x1500bf2000215025e5180404049c8015004057900001500af2000207023e400040e043c800385408f900070a810f2001a0702364001caa047c80000d808f9000089012f20000e7027a4080806041c800380c08b9) (L 0x1068ccb4000001039e8000484031d00002c0067a0000004c7f2000000977e400000086fc80001240eda000024c1eb400004971f2800009286ec80001310db90049039313400930726468012498e3c500249310d99) Z) (N (L 0x1764ef200002eaa7a400005c19f8800007433f10000005dff200020c0ede40030061ddc80000005df9000005077b200001d1d7c400005c08ec800c8180bf1000a03017e200140602f4401840c05f0800011c43b9) (L 0x4470401b2408102703708013c0c1ab8803e01835f104080306ba200b208037c4009c0c1af080041380de100010306be20002060d5c4000c0c1af8808a818357100020306be20018060d7c4011c0c1af8802c81835f1) (L 0x202040c2a40810141874800081029e90000038155a0000050beb400000a16f2800001425ec820404489c2000704011b2001c080256400001404ec800404409d9000808813920010190274400081009ec800102013c9) (L 0x5d004f400020c025e400007c04fc800600c09b902020383074000207060e8101c2a0c1d000101cacba00070a83074001a0706268001c189f5d00008087c3a0002038f97400000d06668001c1c0c1d0001054193a) (L 0x16bf2000203026e4000406049c800080c08b900010181072001a030266400cc0604dc800016807b9000036012f20000b6025e40000fa04dc80001e409f900010a012f2000614026e40000de04fc8000000dff9) (L 0x70d6f20000111afe400002235f48000878337a001600866f40002030c8e800043e19bd00001106bf9000075867f20000011afe400000235bc800000c6bb900000a0d7f200001f1afe40001d635fc800000aabe9) (L 0x920443a00012400c74000203381e80058061e35000b00c527a001300834f48c020d01868004c020d2d0006854065a000d2d99eb400000d93f6400001acaec8000834667a) Z) (N (L 0xc817e20046010ede400034001bc80008743d79001600876f20002030e9e400000097fc80000343bd9000019877f200021d0fde400003a1efc80000045df90000008baf200002eca3e400005c03dc80000b829f9) (L 0x330401bc400020822dc800001037f9000401809f102020401ba404040803548101c10066902018200d92000204163a4081c080354810209e06a900010208bd200080501ba40810110370800081044e9020401809d1) (L 0x160407ad400460814dc800581029b901018203c7a2c0101820f4040608149c800000025fc800013c09790000000d3f20404080f568b0040408ad01010205352020201820340404080fd680008101eed020407c83d2) (L 0x18d3720000141a7e4000246347c800044c69790000340d3d2000000347a400029404fc800038069f100000054ff200000160de400017629bd0000830063a020d0600c3400020d064680034b60c8d0000124199a) (L 0xc8d3e2000002347a400005404fc800000055f9002300812f2000262025e400043c04bc800b0040979000114812f2005401025e400005401bc80000a809790000000aaf20000ad026e4000406043c800003409d9) (L 0x108b74000002112e80808061f1d0000808e35a0000004dbf2040403088e91804041195000081c226a00070a844d4001a0708b28080806111501010e4232a00022b0475400000742be400001c85bc800001c6af9) Z Z) (N (L 0x11087ef20000210f7e400001c21bc800008433f10000109e3e200008d02fc400e51a05d8800060c73b900001c8877200d43a02dc400047405f880008e80b710000108ebe200004010ee400203205e8800c814a9d1) (L 0x30d3f20000061a7c40000cc04fc8000000cdf9000003097f200142f0356800280c25ec800029c0df100012380c7400000d23e6800000c51fc801301835f12c010401ac40002081bdc8080c10063900068200dd2) (L 0x68e7340002021cce800000456dd00000e409b900001c82b3400000004fa40000d404bc80000e8cbf1000000c04f4000240018e800000004fc80000006bf9000000947f200000128de400000651dc8000050a3f9) (L 0x182752000009377a400005609f4800002461e900001f827d200000204fa400001212f4800002425e100001b0d1f2000123023e400007a34bc800044c09790000048d3d2000068027a400000234fc80000046979) (L 0x3825d200040304ea401180409e48001024dde9000007027d200040e04da400001c09b4801000813a9000004847d20000090cfa400095e09d4800102425e900020484bc20000071a3e400001c34bc800004469e9) (L 0x21103a74000422070e8000830159d0000054067a000011038f4003022070e8004c02023d000980844ba01220980934002601010e8004c04075d20008080e3a000203889748004070a8e8000030225d0000808313a) Z Z))
def p11u2d5 := pageBank E 8 356 50 (N (N (L 0x8660602e840011080c0c310058021d03584001018740c7100000097037c4000068740dd10000661d03784000008b80d7100005c03036c4000170ec0dd100000207189e400003854627900001a0718b640010100c62390000142f18d64000040c433d1) (L 0xe090df240000382436c9000806090de240000702437490000041b09704000008e4093900000056026e4000000e413a900000203288e4016018203c6a00580608149c8016010203d4a0058040814d48202018203c1ab004040304068202018205212) (L 0xe1504ba400003854126900001a0704b2400003824aae900040403048a40000380c12a900000e09373a40000083813690000001504fa400003838126900001c1504da400000054136900001c0304ca400007024dd690000300e04ca40000980812a9) Z Z Z Z Z) (N (L 0x22e018e400a178180b5100005c0a03744000050740dd100005c0803746c01018180a6100012e0d03744013008180a710060440602ac6c01010180b6100040e06029c4000001f80df1001c2a06029c400d038180ad10000fc07033c4202018180a31) (L 0x142f19524000050c85bc9000014320970400000028d1c900000202320e80010186c083900000064026e40000006c25e1000002023206800015008375900040e1b021640070a86c0859001c061b022640000a86c09590038061b02464001010243749) (L 0x7093e400000038257900000019097c400000808257100000007097c40000001c24f100000403096c400000038257100000012227c4000011ec25d100006c0e049a40001e81c126900000e5004aa40000085413690000020704ba40000081c1269) Z Z Z Z Z) (N (L 0x808061e028e6c010100c0a3901700202018e40000001d48f900043c1902dc4016008640b7100040619028c40010f8640b71001c2a0c028e40003f01c18b900002c210f5a40011080c3c3900580221018e40000b0743d690004061d0f1e40160080c3a79) (L 0x203128e4000000484bf10000641212f8400001829f01a0004060a168280000045815590004060a12864000178b44b5900005e2d12d24000050484bd10000142f195640000002825d100016e0a1952400a190484bc10000020a19524000018286589) (L 0x540108da4000000a8236900040611020a4000001bc23e900006c3d089a40011c84409290000ac11026a40000081c127900000e15049e40000681c12d900040403048e40000380c12b900000e090a3a400000054137900001c0304ce4000070242969) Z Z Z Z Z) (N (L 0xb22703784002041380dc1005802060d58400101818347100001a060d7440001981835e1000000fd037c4016018780a69000000132e1e40001117c0ab10000010b112e4000098780a790060441f028e40180f97c0b310058041e02da40000001eb4f9) (L 0x1804ea40000001c12e90000000e04da400000824256100000609096840000080c68390000002960de4001038300839001c2a0c020e40000395808b900000e3e022e40000383012a90000000a097c4000000bc65690000003216fa4000050c825e1) (L 0x2a0ade40000a80c08390000000e37de40001103809390000440e020e40000c054093900002622022e40000048004b9004c0202020e40000981c08b900800207020e40000388808b900800e15020e4000000a8237900040611020e4000000a823e9) Z Z Z Z Z) (N (L 0x2c081bd8ac01018200c62000406081b9cac01010200d42000404081bd48202018200c120004040822d48000010206fd2001c10060234400e04018095100202206027040000411009d1000810090370400001020cdd1000014060d7440021381835c1) (L 0x271025640004c00c083900040609020e400000848097100000612026c40000080c123900000001095c40000000c25b100040609020a4001048480961000c1212026840000080c12690000000d04f240000080c12a900000203048a40000680c1389) (L 0x121afc40230081c083900005401039e4000000a80ef9001c9015020e40001501c2a790000002a039e40000399c08d900042a03020e402a00808063900005402018e400000808b439000000072d2e40000001cdef90000002a075e4000240540939) Z Z Z Z Z) (N (L 0x404031b8e8000038240ce900001c09035a40000002489e900000007333e400000038cd7900000011337a401600818096900000237025e400101818083900000245025e4000000dc09f9000002061a5c40000181869b1000014061a7440000002a97d9) (L 0x5401018e40001500c08390000002a018e40010680c081900046603020e4000068cc09990000025a018e400000034b59900040614020e40000080c083900010003020e400009804087900000218024e40000008809b900000022022e40010187c0839) (L 0x441f2f8e80000042936b900040403380680160100c3c2a00580403148e8013008081a1a0004040d1986800000808443a000004220a8e80000b078336a0004061e0c8e80160080c323a0000021e1ade40000b0046b79000002031a8e40000087c6b79) Z Z Z Z Z) (N (L 0x1c2702564000010244fc900000e27023240000709c09490000048e13f24000000091dc90000044e13f240000b07835690004061e0d1e40160080c347900002c031b9a80000681995d1000000131b9e80000c0888a3a00002c021bdaac010100c0c2a) (L 0x8f609097040000001cd0e90000000e345a400000920093900000270025640000b078096900002c29025e4000000a80679000000012d1e4000000a806b9004c0203020e40010198808390004061e020e40160080c083900040629020e402a0080c0839) (L 0x1591e800000125d3c90000924c74e240000008992b9) Z Z Z Z Z) (N (L 0xa197240080891009c100000e0804b64000070201359000010090cf440000000897d900000408097440000382012c900001c0804d240000002813c90000100908f240000402433c10000040925f240000000897c900081009097040000389c08d9) (L 0x400704aa40000082423690000060908ea400000024abe900000eaf04aa40000382424e900001c09095a40000004425e9000012190978400101024256100000e09097840000382424e1000806090968400007024256100000011097840000484889e1) Z Z Z Z Z Z))
def p11u2d6 := pageBank E 7 117 59 (N (L 0x40403040dc2400001c100903304000070201206a08000000402489c1000000022581b8200b00406060d1840001107cbe0518802c02018780a2900002c1e0c816c200080c3c19028c40160080c3205188000161080c3c2900002c030e878d36008080606028840160080c3a06308000011700c0c31) (L 0xe080484982000038100909504000000089612e0800000038244ec90000000e0489e920000000e8e13b24000000391c27a480001601878346900002c02018dc540000002c37025a40160080c0c0414800001018dc083900000203030d06200005806081b9880000b0081037a1580202018200c02) (L 0x2a0386cb20000040e090d92400003854121b24800007018243689000002020d84a820000000e1b097040000001c3612608000000706c254100580403040781400b008060814848000000000e4b6c800000000389759000000070492d920000001c0925d24000000000e4b64800000000389749) (L 0x20309010620000000203090c4001018242404108000010680c1209000000001102552000004060909084000038541809148000000395812a9000000001684bc20000022c0305064000000285e12a88000010182864090000002f190b6920000285e3209504000000285a12e0800000009900839) (L 0x150484ac2000038060909484000000042212b08000000184425a100000e7b0484982000038f60909504000001ec1244e0800001019c0081900002c030f010520000580629020e4000098041a040c8000001503406190000020d1981032000000020d2d0640000000444041c800000110540839) (L 0x70499d920000042a03048a4000001202a09948000000a80c1229000000220702652000000440e048a4000000602a09948000000388812a9000040070a824520000040609088a4000038555e091480000103824246100000e1504848c20000340e09093040010100c1212108000070182424a1) (L 0x2a03920720000005415018e400000480440e1c8000001500c22390000540101844520000005403088a4000000a87211948000000a80c12390000000103848e20000000e15091c4000000340e12688000010100c24310000000701849620000000015095c400000038061298800007240541229) (L 0x809641a00002c030f064540000002c1e1ada40000080c3c351c8000160080c6a39))
def p11u2d7 := pageBank E 6 15 50 (L 0x16018786a2900002a03090c4015018242421000406110908400000ac8081900004415048a40010386c2441001c2a1b091040000392c24c100001c4b09504016018dc0829b00806081b8080000392c0cc100001c4b03506c030f0640a21)
namespace Cp9u4d4
def R := chunk B p9u4d4 (fun _ => none) 0 7
abbrev Q i w := R i 8 w = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u4d4 i n := chunkSafe noNext ok
theorem a0 : R 0 3 0x5b69ac5729b429ad148925921605128945a0892510a928b4b4211486b088088b68c110020861208c4020082005114d688a40140a08924421042040042012141a5a04000414125a240044068090941220a0d2d514 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u4d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp9u4d4
namespace Cp9u4d3
def R := chunk B p9u4d3 p9u4d4 3 7
abbrev Q i w := R i 8 w = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u4d3 i n := chunkSafe Cp9u4d4.safe ok
theorem a0 : Q 0 0x210200210105069681000105049689001101a0242884882834b5450931b26324064b6d965c901e00c0b0da30028002084105b44584509b4412008a004182c81210402c63c63c63c9f8ee57c6c01805a223184000a020a0105b445845208c412011010024289041008b663c63c63cdb66978d640621021968c042020a0121ac4000410c20a231161148050a250441045024c6c98c9019203649724d80310810cb18c200104309046201004101051188b08a40220a088281404a7ecb6c96d9203640f25d80312b030acb1830c019040694d620180410584aa587b106c80814400a14b2bb34b65976497640f15bab3018a5392c47916d445f4585386b445479142688a1b165a284d1e5903d16633026284d121a2536796799ec29a2eb9ca3c8440445b460880352201853588060104123846228201454250140022843593600f0d8eacdd803 := by decide +kernel
theorem a1 : Q 8 0x2b88348208281c8905407136a49249442a849ed25925145093da51244a156dea4ce69339f4fd0186f461b4986ccf10810cb18c200090861208c4020082020a231112229008828220a04212e365d2526499ecba4b6e1ba92912a22512924895112a2daed59259d7554944eacaac922a2704d12499e994ca39ac890df2a651a6512836894486f950951a48942a65444a251289449203a249e422022001404141a1ac08000828243d89000a01a008a1048828328a411c05d915e12f3a72b2ec80ecba0546d180140030425128ca5c53194b2d180a280a0025025421102080595fc0be89e57d672b8ecd95d02a223184a00140414025114244622904620900500800950882082413abec8aec8aecbab3a5b26b2e8440445b4600501050090d6200020860888a61188a40114228220828244d915e12f057949764d65d088088b68c110020861208c4020082011114d688a40140a088212a122becbb3a7057940f65d65d := by decide +kernel
theorem a2 : Q 16 0x6d97732db58ae53299496a8916a291487b5144965144924a24924a214d0de8c361f86c573998f1ac9a21021968c04201214024358800082184144622244520142514110411409359349d19267b28324070ddb5bb2db5cae596cb236ac916b2d1696ac96496582c92c924b2409597fc93c33e57ce69fe349776c7b9969ac57282a99496a8916a291487b5128928a01524a2492c9042afe1b4986c3f0dba736de359775c1c27136cd4c5415115015278d44924928a4b5458a8a450549449448949292d63386c3f0da4c362b9cc0649a4ba210200210090a0d2d0200020a092d1200220340484a091050696a8a1233b21f93a32526c8ae480e1bae0e207531505405407411a49249451482351244a8a29124a28859034945ad63386f461b4986c973980c901c9375c1c44ca62a0a88a80e86b4a24924a290469449451489289442c07d22545ad6930da4c36930df4ce6db240725d := by decide +kernel
theorem a3 : R 24 4 0x5b6dae572db635ad96c92c92982ca5496530892590b97692cb240544926bc9fe19f24f02e7331e34901d68b6d62b94da5aa65224a24a4112892ca4492510b206928b242292d153f0de8c36930d8ae7331e35901c6968c051b6ccb195d2d184804036c061001b01001b55460a80a96f27f8dcbfe57c531e34b66edaddb6d72bb6156cb236ac916b2d9696aca149659602a4928924905b1b867c33e899ccc78d24d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u4d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (s a0) (s a1)) (A (s a2) (s a3)))
end Cp9u4d3
namespace Cp9u4d2
def R := chunk B p9u4d2 p9u4d3 28 8
abbrev Q i w := R i 8 w = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u4d2 i n := chunkSafe Cp9u4d3.safe ok
theorem a0 : Q 0 0x233594cd653b487690ed9df20dc868bc866bb7565345f1bc590f16432990ca7690d2798cc69fd03a076cec7ceb9b3b019aedc5da53b4876f33bb7905e430990cd76da5309c6f17c88c8653e4a7690cf398cc69fc83b6d5bd2ceb9bdb0196c47208e1ae414926124472d81364262b22b24b2cdac84e730138a432426490e08c584c27987b24566d81327914464331facc60301fad2f90cd3593711a8cd7bb3590cd77311a8c26eb0990c27684dd61351a8c261321baf9e6d219e74ffdb4fe03019b72be43cd0180c55dc92730d688a48a4aee5b05479142688a48a4da284e7300f922930909c09a2439b32799c928936a2eb2792798da074d9070180d3603e36e9ac9b88d466bdd9ac866bb988f909bac264309da137598721a8c261321baf9e486433ce81fb6db0180cdbaaf21ee80c066b26e23519add66b219aee66be427684c8613e4261302e435184c27cbaf9e6d219e763fdba5a5f2be03d5790f77b60335c8ed3dda53b597688ede427684c8613e6d0980711a8c4613e547c94c876cecded9a69aebbdb767603 := by decide +kernel
theorem a1 : Q 8 0x12b030acb1830c01a9080d29ac4030082098622961ec41b2020498600a94a17d90aec8676427b211c5605d6601c266b299aca76b2ede6d26f630bfb3b7935f2132fe71d9623e4e3b2ca7c94ed79a4f44f1389a2744e99d8fb6734f3ba13b717694ed21dbcceede42becede79e6d8d9c72188f91190ca7c94f921a1744e47c8fbaea67a5ab737b6e96e070909cb4544524368c81926b2426c84c54454436cb36a21317964278a5324273924d72cac933925461b1604c521b3ab179e627eb23e47fa7334bfeb34d6e7ed51da53b4876aeed5184dd7690c276dbfb30e433584c264329f2532190d0bc4fb647c8ff4d3395f36e6a0dd14a72588f22da88be8b0a70d688a8f2284d114362cb4509a3cb211e51633026284d121a253679679f5185345d739479c5a274dba47c8fdec07a6dd35b9fb4c3da53b5976aeede426ebb48613b42661c26a33584c264329f3c84c8685d13f6dde9f4d33aaf36eebae8440445b46088035210185358806010412384622811028a84a0280409406ec82f80fe027807d6605e007 := by decide +kernel
theorem a2 : Q 16 0x69237ad9117892ff2d2637a04f0a78c9cf06f9dc8acc3dcc592f3d1b27987b61c27998b261ce3723649cc5e495decd73907d1a8f75d641d36eea4a44a88944a49225444a8b6bb5649675d552513ab2ab248a89c13449227d329947359121be54ca34ca2506d12890df2a12a34912854ca88944a251289244ba249e4e64bc7f9072ee47ce603c5fe651eb477117b17f86b0deca3c13670af651e098b995192a3cebdfb1426484c57b739461b2457fb67f61b1586c47ee7664be67a3e191f7580c37ba13659eed29da2365f369e73dc27d9dbcb2f9099c70988fc7c9ede6f3e4a7cbccffa4d269378e89d33a07719a79dd09da7bb4a76eeede4f3da7bf9ecede79e6d38e1311c6f93dbcde7c94f929a1749a4d26b5dd4cedb74dedba5b81c24272d960a482e481926b2426c84d96454416cb36a21314a6cfcc52992139c92a39498cce49519cd981314861b10e2f3ca4da69322fd39980c379a8bdcfdac1ed29dbbbb5776a8c26ebb4d613e6d30e1335a8c261375a8f92987f09a174993f49c2fe9a6701e8cd49ba2aee493986b4452612bb96c151e4509a2286c526d14273981dc91498484e04d121cd993cce7d84da8bac9e49e636e34dba1bf469b763603 := by decide +kernel
theorem a3 : Q 24 0x420432d18084024280486b1000104308288c44488a40284a2822082281231d917e488f244fb213c904f003eb732f68763b2ef08f1c43d1bc31e13deb1e2f3d68bce21c3b6de3c6b173ef65dee718710e121e388a43c487bb3497a4cbfc4f7663219b8872dda198ec597adc79d82785fb27b679c5e7ad17966d6706f06e378278e7de0df3b9c59c487090f1c71e71e4a66907499ef23fbb31facd3db2cf7694ed11b2f9b4f39eec7b3099ac87c84ce384c471be4f6f329f253e5e67fcd25e9378f134ce9fcd34f39a13b4f7694eddddbc9e7b4f7c84c27cf3cda71c26238df27b7994f929f21342e6e8d26b5c8fa674fe69bdb34b62390470d720a4930911cb604d9098ac8ac86d966d64273982dc521921324870462c2613cc3d9ce336c099223179219beb3437a4fd6832180c420432c6308002421848231008020808288c44488a40220a0882810848af64539221c913ec847240fc00f343de65cc8bd9778d64e8dc09e15f31cf621eb18ba1ee78f3cf46c5e646d8732ee78c98738dc8d92731487a36eb5ce4bc97fed13bad03c6dd := by decide +kernel
theorem a4 : R 32 4 0x1081001080485069681000105049689001101a0242504882834b545091bec8d724479221d90ce483f801c0b0da30028006084105b44584509b4412008a004182501210412c33f0dfc31f0af1d85fc0de00700b444630800140c14020b688b08a41188240220200484a20820916c67e1af85fe14ec857c0bd900ea319e53b194ed5daef9b546a37584dd7cf21338e1375a8f9c5baca7c94f9799e734d5ce9386e89da798d279a79cd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u4d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4))))
end Cp9u4d2
namespace Cp9u4d1
def R := chunk B p9u4d1 p9u4d2 36 8
abbrev Q i w := R i 8 w = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u4d1 i n := chunkSafe Cp9u4d2.safe ok
theorem a0 : Q 0 0x233594cd653b597690ed9df245c869bc87cdbab29a6f8de2c878b79f2432990c86a3c838f71ce31c53ba70ee85c1fcec039aedc5da53b5976f33bb7921e430990f9b6d2984e378be446f3e7929f24344e41c778df17e27d7b86f42e0dfb601cb62390470d720a4930911cb604d9098ac8ac86d966d64273983fc521921324870462c2613cc3d9ce336c099223179218f7f58ef16e25fd619c860bcd65dc46a335eecd6cb11dcc46a309bac264309da137584d46a30984dd7cf3c90c8689c73f6c6f8af11e7dc2f94f04e35c038abb924e61ad114984aee5b05479142688a1b149b4509ce60cf24526121381344873664f339f6136a2eb2792798d8c74d8bf16e2bd3615e3607cd65dc46a335eecd6cb11dcc47c84dd6132184ed09bace3fec461309baf9e792190d138a7ed89f12e23cfb84f29e05c438073597711a8cd6eb35b2c477335f213b4264309f2130987ffd88c2613e5d7cf3c90d13877ed86f0ce17c2b84f29e03fb601cd723b4f7694ed65dbcdbc84ed0990c27c84c2611c46a3e4f7ca8f929f2439d83fed83705e09c0f817ed80f9d807 := by decide +kernel
theorem a1 : R 8 1 0x440445b4608803522018535880601041238462282014542501400228422ec90f847e0ff833d661fe047 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u4d1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (s a0) (s a1))
end Cp9u4d1
namespace Cp9u4d0
def R := chunk B p9u4d0 p9u4d1 9 8
abbrev Q i w := R i 8 w = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u4d0 i n := chunkSafe Cp9u4d1.safe ok
theorem a0 : R 0 1 0x6b91da7bb4a76b2ed11dbc84ed0990c27cda1308e235188c27ca8f92990ed9d83fed83705e09c0f817ed80f9d807 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u4d0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp9u4d0
theorem close9u4 : ¬Possible full target (MorningSuffix.rootState 9 4) := Cp9u4d0.safe 0 _ (by decide +kernel)
namespace Cp10u3d5
def R := chunk B p10u3d5 (fun _ => none) 0 7
abbrev Q i w := R i 8 w = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u3d5 i n := chunkSafe noNext ok
theorem a0 : Q 0 0xec0030811028026002202382221182300a40a00c00201005002348800a20140041600141458028028001008011029100100121000a0cac0140140180200088c200200011518018404401d8030000440800030028aa8822a88140140184000184028100180b00288a0160420004020003b00824005b06014020830a2010000012c0180045000148028800469029 := by decide +kernel
theorem a1 : Q 8 0x76002c019824686d021009834225609908461a412343693093a83aeba8148b48a4902914a229a45308a6910522d24d20922d20aa082a934820820820820004103b00014603b540ec01d8146c151450301860a80a8028180055836000984140008980220808140006000a00180d80980008820202200a002a8d80024222200044c01104040a00001100a000a882e024200044101 := by decide +kernel
theorem a2 : R 16 4 0x186a5bd46daeaae546a2ea012aa200cc0d55440d45d46ba924822ebb6575576170175551795db6ca8b89795d45d6319eaae5555422a96f5076baaa0aa08aaea3bc1d8d5c49549c1ab8924c3a9269255a45c1d8d5555c1aa0820834d34820820820820c064041 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u3d5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (s a0) (A (s a1) (s a2)))
end Cp10u3d5
namespace Cp10u3d4
def R := chunk B p10u3d4 p10u3d5 20 8
abbrev Q i w := R i 8 w = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u3d4 i n := chunkSafe Cp10u3d5.safe ok
theorem a0 : Q 0 0xd618a280a0498482924924924c35145093da4925094a20948ae20a050281041071052492495ad24c34924962a2149b52c5282a428bac3148a520930cc8149249451249251229229289187b44a4512b24914558628a020830cc814924945124925144a289448a48a2564b290220616d182200a44020a2310001041238462246008208008a618a55588281a424ab4904894912144930d248245052a0914924b58628a028126120a4924924930d4514512494514412b8828140a041041c4149249256b4930d249258a885516290ab1 := by decide +kernel
theorem a1 : Q 8 0xc001b400683008e806004c2a2f8bbe00e36c5a5c34600b600074011002a200011041011517c45f00708f8b4b86802802800b6057a0a96c0ec000e3082d2d0254844620088c224a08090c34916c45812a2240088000000028000000005022410a0400002850002802a410a02280405011000146401146088000a320851800282da485180a051696829888c4ab015458805b00007000000a000012c0140c08008a06000028045000a29002348148001c0000000000006010a00000a14400a10011402a55588281a424ab4904894912144930d2494082952812492 := by decide +kernel
theorem a2 : Q 16 0x2d80480016c4282240a00140244411220030892820244491222c0951134a429052092492011292480492c5281015248015261a4950c2200d95005006d95180d801800ae14c6298cb60315b62d2c16681401d80360a8c06c32a3002eca85400aaa298c547e5b318adb16960b340a30180db58022001708008050150045416638638038db2dd2e1a11002380200140176a080301d80080010613182cc7080e16d96e9709a050110002200151000088202d810144c70070c70068d2e1a05180c062592e0a511a04404652053080889498cc70070071b601e970d := by decide +kernel
theorem a3 : Q 24 0x420400004c506968000082824b4001008c0128118a50a0d2da5034840a2520922524028124a00a24920922404a244a44a1080000098a0c000020a080401401180251402a9428328a5281a5029249052a492402094a824924908408000098a0c000020a08040105040144118a50a0ca08ae20a05020820e20a05249256b4962936d24928854a258e296c446b1c6954820840a48249001248044a49244842a40242a512000000000440000000000000a04402140801204482806402 := by decide +kernel
theorem a4 : Q 32 0x45808b0002010001d824120006000820830a31325d2506881725739209c2202202205010488058025940f81404122223e308844041121861108a4701708a0910c344a251742202204180410a300208020a08208020a0c0908a90412209102a8a4088088106010488440104010504104010504a0908a9bc62209102a8a43d8440140440442086028009128410442288488428440502140a82225452c5165eb0c52294824c501c924924a28924912a2c9248c509512516520c00182a20000d0014a22054411514a7c01c6dc18e2d2e1a0500500610001118400681102080c253e0c780389bc901f0d := by decide +kernel
theorem a5 : Q 40 0xd85c2eda6358b28ba32f49723a587b4723058ab08b180c06258d4532b14caf165802574d20534cac0169a5d76550f2a0e575874b74d08b00600100808b006a55040c0100500828b00504115176507e8a0d17586b9d106e116022c0008800440a4400020080a2c046028a3138ec41c7586b9e505e11011141b8c11006a44025141788060104122c311a820249425014002298635b91b70bb687482cd24c8c92435c8293e3c1101101102808283002502808282227b088440410a304422a0444450500aa2251118c001860a8000db01a9a47615ca8570b131507281f15dd4b14d := by decide +kernel
theorem a6 : Q 48 0x840182a00a00d82a0b606c00555015c2a8f15d2da0c57752c5340a00ec01b0546036c15058005d950aaa02aa8ae8a37cb619c57752c5346180c06c15021000bb2a00c0221554055515d142fca8315dd4b2d9a05142f8c25028144140a05070464800000220a20a7b0009841460011261011051a404160544ff8c00ec0030425128ca5c0fc652cb40a280a0025025425102080407600db02001d81b65401801402080082284f15d45062bba965b3460300300401b2a00d81008028070ae8a15d108e2a0f52d1340a284f18000004214616c6251281422284702815612800281221101042cb40ed0428ca1553 := by decide +kernel
theorem a7 : Q 56 0x140800a300085060041004141041004141841596228a091050696a820140800a300085060041004141041004141841596228a20a0d3c6a094a06914a052482492402952c92487612512490f84925124a94a914a0424824920924900a548949241bc242a4940924282a820aa4d34820820820820834b7f4ea43e906837a2bea86ae20a05020e20a0502924ad6924b14837a492510a944b1c50a2a1715162050001450280085061400281404141053d8142202810a30140ab0444150428c544484404450ae0500054214644d630a7bc0a00082146449f844220508ac300a042861a0911922b1 := by decide +kernel
theorem a8 : Q 64 0x258035201140005200a29002348135750774834ea00f4aa41410292092410492492092491210a92494489a507706914804522ea0ebaea01148a0820523b270ec0a4523b14d229845348060a29169269041245069169a43ba0691480854820920944a00821d8482812082152494406000542a00c4e209c880293090aaa01248ae8a8325062ba4d2c53416c0c00040200a00542a0004104020187020e31395d97a72a0f1a58a6d29034841049041042a40208052848a4912140904850854904a242d2a9069082090ed208208948041048761229243b0a2091211292494489 := by decide +kernel
theorem a9 : Q 72 0x210200210090a0d2d0200020240044068090941220a0d2d514a5034840a2520922524105120a54ab6828900922529525122442040042012141a5a04000414125a2400440680909408c528514108030000a00a36000180c15002a016e305ba5b4982ddcdb14d0016000a8009c4044004c032a002402dd27a64b8c16e92db86803b000c00c21006000a0603054120900b74971929305bb9b70d052041008412482082152014a8121008761229243b0a048244842a492512155550ec1542a1042a43b48208215248761229243b0a00a5409082092210a92494485 := by decide +kernel
theorem a10 : Q 80 0x840800840242834b40800082824b44800880d012128244141a5aa28050200288400428300208020a08208020a0c20ab1c45144141a78d412940d2814924924920a54124904925124a5400108006000ec00066012281801001001980a0180000d401860a88607f0002c0241308d0da072c0058033048a343688610072c9034225609908461a41228d0da4c24c221843f8104201210d2d020002084104025486818612824410d2d510000186000c30000115000129c00235202808c011081001080480200020a092d1200220340484a04620a0d2d514 := by decide +kernel
theorem a11 : Q 88 0x14a06940a4924926ee92482250492b5a0894804922501401d8028d800016f6001600da808aa150a805ba0b4996d260b7736c53402c02c0840c00c21006806005c0054120905b7497192931dbb9b70d108032a00a002c0ca80881cbc0004020105b7196dd2da4c76ee6dc26805805805b006609184221270609151009848469048a0910bae929325c6eba4b6e1a2102010420121418010401050496882009283024444a8244141a5aa2806000db2a02200d30000b000a8015029b0d86c7457600d6bb52d9383d7554944ea5b54915128949244a848b94a8956b44ab5a84f8d244a15288944a2522490fe89 := by decide +kernel
theorem a12 : Q 96 0xc15180028d82a11036a065400a8059a0b3724c1683c032d9a016016060300300281a12301a12150062402cd24dc9305a0f00e1a0220654100b005032a022060410080302016682cdc9305a0f00e1342202200c000342401a0201000a0884d252649b0a0f00e1a0014000804502104c24000c046040201109a4a4c9361419203868058000040288108009048060288060230231349349d1e28324070d1081000012141808000828208008a01a0094504414194501541055a6924104104020820d26a3556d377483483543 := by decide +kernel
theorem a13 : Q 104 0xec01812300281b4021d090ac2413b1b8dc3bc1713c53e134154664ba69a69a41069a69a4966a1de8d43bd37f543a68600a00a0aac022801101554114000820804022804506134166c2ec2eaacc629baa2402351755020a20a6a9540a83514600004aa5b006606a011a8ba8d41d49241175045000cac440006062200460001104d9270d86c7718d1342200001008a00009808a01008040201051349499299e174945f0d18000604e000a06d00d09842b0904e14dc6e42e0b770c78683492e9a69a69041a4534d20d485d1a9b69d543543 := by decide +kernel
theorem a14 : Q 112 0x2b88281408208388281492495ad258a4db4924a215289638a912d888c6140140180200440c20020020001109b08bc3638e541c0188511001080485069681040020a092d1200220340484a091050696a8a0440006008140035208a3004020100ec6e71e89c313c8bc5344204804201210d00800082104800882820242502310434b54400ec00302611800300110340150482766ff8dce305c4f18e13401d8006048840030021034015048276371b9c60b22f98bc245c0005032a00a07636a08032a081410080763724f1b0c4f14f14d := by decide +kernel
theorem a15 : Q 120 0x581080010080002402210210601818118410511de4a1727463be9929be1a0500500600800223080080004546006110b4791be68e2bf25d80300b02100020100004804420030006560107069325264a4c7605c957f01388408042210090a01401224c401050487b1040125022230fa6222544141a027514041041a69a410410410410410691de90baada6da43e843aa182a820aa4d208208208208208348ef4db4db4ddd06f4db543a5034840a252092252412242414a90874a048049244a494a9289120aa082a934d20820820820c005343543421d20d36d15f543 := by decide +kernel
theorem a16 : Q 128 0x2ec018400881b00060410080403b34fc6e7617722f14d180000200c00048021040008001045718a9327a63be9920386800b000c150043b0261c40d00ec2a15048059a4a0f38c1683c03868000008046005009811140060205040d8114185a7928327a70a0c95df0d18014000804014004800006020103604116262a6727a78a0c923f0d108000c09840006801604234261ca824138166926929305bb863c3402c084000804000760904800b60c0280410614410518992e928347a6480f24d10803b0060001081a000680585504884924b69325279263b03f9b70d := by decide +kernel
theorem a17 : Q 136 0x35d44f8046a2eaacc3515fa8db5d55c0ab86a28000255c1803303554578046a2ea35075249045d41176c25f6db5cae576dad560bb6caea2bd5d85c05d55e5e576db2b53c4bcaed45d6319eaae572aa84552dc36803b001600cc123436810804c1a112b04c84230d2091a1b4984913e25c911e4a4c3ba8724070dd7078311e092483a905505582a071223492492891287692254c60694c92512149b1a48954d208090229175d40229141069589029a695a0149301148b4aa410540691442001400090a0165a20020090465a24002280460442502310504ae037514108100108048500b08b810001012cb44800880d012128118828187017a8a084080084024280587b0200020a090f62400440680909412201872d514 := by decide +kernel
theorem a18 : Q 144 0x440006008140034245c00b800080403a134949e36108f8c70d000a00140028033000cc0228001140d4022804b13513fa9babbaba333181d81761a8ee1b18007606d422061b51dea88258d46bb097c6e75d7718cd3402c02c00580331a8c21109383048b8302826424e0c522904834d244792e341a0c901c340a00a00c0100220610010010000884d845e45f893948bc018140180040200a004691001440280082c002828b08ab783be11f8afd17600c0a00a00040200440a4400400484002832b10b47831e68e2bf95d803d76d76008d45430d4b7aed755702ae1a8a48000095800cc04ac008d45d46a0ea90335045 := by decide +kernel
theorem a19 : Q 152 0xc00001008a280280a8045000208201008a0114184d059b0bb0baab318a681d8000a360a81d803b0077b0545140da8c150a85702cd059b9260b0cf8c65b3416c000500aac0205005015546c00208205040230228309a0b36149c237d568fc534600220654144500008e03003020e0080403b1b8dce82ddc63059a04206001008d80007648245000301c01008041059a49a4b8c1617c931c340ec008819505114000b780c00c0838020100e059b8dce82ddc63059a01600030021000d06c002f00010080412da4f24f24c7615f00e1a042022002081700016c904c20006038020100820b3493497182c27926384d := by decide +kernel
theorem a20 : R 160 1 0x60001402ab036005015008a00041040201008309a0b36171c2a3d566314d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u3d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4)))) (A (A (s a5) (s a6)) (A (s a7) (A (s a8) (s a9))))) (A (A (A (s a10) (s a11)) (A (s a12) (A (s a13) (s a14)))) (A (A (s a15) (A (s a16) (s a17))) (A (s a18) (A (s a19) (s a20))))))
end Cp10u3d4
namespace Cp10u3d3
def R := chunk B p10u3d3 p10u3d4 161 9
abbrev Q i w := R i 8 w = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u3d3 i n := chunkSafe Cp10u3d4.safe ok
theorem a0 : Q 0 0x3ea497a85497ab15e82bd04540d28822d20d2fb0456bd0697d822a252cd242b42b4944735e8b6af51d9a659e54a4f2bd5ea262654abdf5d6bd517be81baaee64938fb8e24e373c6dc712437886f10de2430d84f10d9cc11f124e623242789207f890fdf79279f7d037c79e71e7121eb128c88d45125125122a4475659e632b567590bd466cc454d456a63ca8a1205ea5813509e54b007d48932a295452af528a5803509354a805d4aa215aa4a44a88949248951124e5595594a82a82a82c93912ae4ca8892576a409a249e548a349944e2b28895124ca59a152cd12b22565173dc87b96c3da32a24c9204d1b6322b4436cb28ca539407e08e28e1ec464cb243dc0992cc94900f2418925144925122a445034b2c88e334c54155988a80b2a28924a26544ca84813a6672a13ca6628d425452a8a55eaca2c294c594544a62da88be8b0a62a22a3c8a134457d8acecc594f7280fa32c59c159e6551c21f2ccb086894fd007455773249c7dc71271b9e36e38921bc437886f12186c27886ce602f893888c951e24807e243f71e7d01fbe803e3ce243c48643 := by decide +kernel
theorem a1 : Q 8 0x22c01d8b63005006041404a00c020809608c2960404a2841402049131a2636406898d16da34b64d128028c061000051dda3019580223010012108828e02686344c70070071b68d2e1a210201000821840040104040840220a041404c47b2632406480d9a592692db088185b460880290808288c400041048e11880208202048a86364c70070071b6b3a5c01f241bc514516d14d788b0da2da48a28a2da2b1be22c368a6b1415c5b45a5e24c22314d62da8d2e1f613192bbc5962db0db8dcc1248378028a0500910a0890880090280036194150d864004f1841696812a4223100a1106705f185b4417e69944a8c84c414d60902b4916c45812a22402b805b460605009e001452c4a82598440ab3b40a00a0059815a1aacc0ac2cc5b40ac5f9ac42cd2cd909894509845102b02b4696828c80c0ac0ad1d9815a652644a8bad0ac2cd4408e09005028240009111289088140a000036194150d8642216630b6882fcd4642620a130061113141012194932222728c12a224903f := by decide +kernel
theorem a2 : Q 16 0x8a210e00a30146a420050060104122320881422922c058810250c6c98e00e00e36c13e970da72da9040c0eca92c520ed4838680d20820a00ca0a00a21520c60c60060061b62960c68d028b0302814014002821042e35815402812808200515094050081284c6c80d931b20365b6b3a5b26e35e445db6828b294f6da138592c4623058abb4c7698c0603e5b76d2f934220222da050880352101853588060104140882494250140204a18d931c01c01c6dacda1e1a343d8c3407f006c48186000d89030c4c23008bdb018004e14c6298c531920315b62d2c9346c7b006186d890308001812041061b690983002e006001385318a6314c6480c56d8b4b24d1b03f8030c36400000410032100c65077510080090ad2e2b4b8aeae480c56d8b4b24d := by decide +kernel
theorem a3 : Q 24 0x18d787614fb6da614a7b6ccbd340f4bb4964b0588bb4c7698cc6d4fcb6eda5f268c30800d80206d68820c30db080c180186008030030001c298c5318a6384062b6c5a5c268c30440180202236c30308c00c3604018018000e14c6280c531c20315b5c5a5c268000ec0088030180180258800c0400600625a406c150005403183183180180186d8a5ea6846509f182328438035220185358c060312c970528e358d2108814581160538810894c3198cc70070071b60af4b868447613e05088146185d8232044614d620006100811180a8dbb0920440807602a008ac3182cc70c70071b65ba5c34222c0c0a05006001082175a05500a05004a8200515014040b02049131a20364c6880d16da34b64d1d84b8a28b85c2c151170a11fa592e16236388c28c1662233198cc62301aedb703a588cd := by decide +kernel
theorem a4 : Q 32 0x220222da30005146542030a6b100028c82020456114088142284a02c4222045286364c70070070060cf4b86eb70a11f85d8e98554fc2e45e985471d119283bc1662bb31f2630180f90182fd2f9340000180210005036430028088a023ad480400400485318a0314068b6c5318b4b64d088088b68c11c00d82030a6b100c02080c1158450418212808009431b2638638038db2dd2e1a360af1841861b6195830dad1041861b6d158301401b0546036006002b85318a6314c65b018adb16960b37057e9b6da6853da6ddc90f7a581c92490598c663e4c61301f2db09d2f9346c15e30440182a061b61958461001b6546036006002b85318a6314c65b018adb16960b340ec01d8b63184a30182034a6b100a88c02c1094608ac22820c25504a209500122d98d931b2636406cb6cb74b64d := by decide +kernel
theorem a5 : Q 40 0x140140005180a05410a30000146028150045180028251289428c0501b0280c7142fd242880516d028a1342b02a24942b21301b1486854730480281412000488922422050280000d86550a86c32110b3185b4417e68905a8c84c4142600c222412a08090ca49911124d2c644a849ec1f5248942a4bd58af415e822a06946d613045a41a5f608ad7a0d2fb04544a2520b742b42b4944735e8b6af49e562caf59b5224f2bd5eac57a9952af7d75af545efb4307d492f50a92f562bd4bd04540d28822d20d2fb04574bec1a5f608a894b3490ad0ad2511cd7a2dabd4766b16532cf2a52795eaf562bd4ca957bec23af57aa7a531b1ec6180d00182036b44184584504191002c10c06400400485318a6314c6c80c56d8b4b64d1b0578c30eed0060a8186d86561186440db2a301b0030015c298c5318a632d80c56d8b4ba99a30c11030c010111b6181846006db0200d80008001c298c5018a638406280c5a5c26c1ddb07615f91c3b83bd2843c80ff21ef4a53924d2c9663198f5603d580c06db06fa5eacd := by decide +kernel
theorem a6 : Q 48 0x440005182201080024b68825082020802280091d688a08a40822945b7454be00e00e00d1a5c355c4140a05020820e20a492492b5a498692492c5442a8b148558fab6efb71f0e7587f5df5b7ec23fa06fac4a28a28924a2510aa6aceacc67590bd466cc19b3055208d48b0ea28894ca25442a8a12a121dea587b49451452a0e749952a8a2b6b48e6b149256b5614aab5a250ad51582a82a82735594a838aa1b5ea5875ea39a17d21a87309af512735874ca42a89073a7da25128558a39a14558936a398a2358b2434731008208041004940888050032190066140c89391236c122284a8486f89604c4100504504a036222544b30a00da8203ea497ab1497a08a815eac5034bec115d20d2fb04540ac410da15a6da48951259a39a39a67de57a89f486a7a035eaf7d6da2522b15eb3b348a2b126d5e93caf7d0d75e82d772493d8495dc27986d8cb2cbed90df2c936b213e647236c964984f30f7ec279e6429f3e86bc26df487cc8c9e794a9f5249208280d38820c2c970b0842f54b148369067844a5884b34bd4a249215808244a4bd4120b74994928952c215a42b096692cd289449d := by decide +kernel
theorem a7 : Q 56 0x5618a280820c3320524925144924945128a2512292289592ca4256dc36a5e4ac392dbf696480c9341252492489511208a8906140d20820821b04544822a241649e52490aa225444a889c5225444a8a12bd5112854c928924268927944936a249742202230440148404100c020801422b08a0440a10c8228081286364c70070c71b6b3a5c342200a02200d48488028009128412202289ec244244220514212a091c6d0a448a8b6eca97c01c01c6d85bd2e1a2102010004843080080208081120088281050246126b2692f0e49acba480c934220616d182200a44020a2310001041238462246008208008a6188b6ecb8fc0ff8b0f1b6b3a5c01d2aac4140d21255a48244a4890a249869241228295048a492496de16a5e83dd2c3a6daa5a04746eb0c51405024c24149249249261a8a28a24928a2882256dc3707e49a4ac3acdb64d2c903f := by decide +kernel
theorem a8 : Q 64 0x972b06945829860d20ea6560a0522d2590ed261a4930d87634986c3498696c9202a4c342a4c39626b37655479507288f8ae96e9a294c594544544a62fa2cb4535a22a22a3b315f62cb450994d57d19447e5161ce5b2a8d1b6d4599517594fd44a68baca72df4865355f153000008208a3000000aa08a3000020b008a145c0045141c40228c29ae189c2eaad070ba8d2e1751775862914a412619902924928a24924a245245251230f68948a2564922892b6e1b52f2561c96d867d2c9019268cc94894964912a224985124c2488d0cf0cc9858cd50d92ca2466ca2466c93cad9241b44a889514c856912a1203449cde1d45320f75112966895e92bb4492034493ca249e512488b836b48e692495ad441b04541b06140820820821b04541b0450710594836b1c521512816894486d248a65329941b511cd0a836855036896426890df28966d4486d761101100518602d210000b294c41844101022304500123846228115045022945b7654be00e00e00c31e970d1daa78b0f62e170b0593087cd24c8c9261079119846b6fab52f1180c06db0bfa588cd := by decide +kernel
theorem a9 : Q 72 0x332f30d9785d8e9a4161324165264931829ee127b29c4f56eead06537776e9e1315712b018600a30c0174840002e2988308820209460c34804c358a61c3d889869860904a52c4d66eca839453e574574b74d1dd8e196305e05e84905c9851e684ccc3d098c3619227f09d038984dd09a0c4dfa7fba5ba6eb1e88edb405c9a69269607a4911724d0389f2d9e1341f2ebae961334220222da00140414020000410d2060282002a82282208491365d8ddf1d9696c9aca0c0a00a00a30c0160840002883088202094612a0028b142c3d88a2c5482250c4d975941b225ecbbed2d13477634658d1c0bd0c05c9a692697492630f72681c4c26e84d0624fd3b9d2ed344ac0c306180290808201804100289530c450418280409220252c4d97595476506cba2ba5accd := by decide +kernel
theorem a10 : Q 80 0x6c35e301d8c30db6195844ac6c6b100030540825180b8d7b68ac108180442aa80aaa2c4c57451a795062bba965b3464569c608b0060010084c3190b08b78c11600c92036400a1245802a48ba8aa3acc67d141a2e8ae9689b865f222edb4228ec5d863f6858785d91b5187145187111ba30e2fe234194ddddd2e066895cac5dc0458c051a914808b0060104130c261e2cb03061a420498600a94b1359bb2b77ca8395d15d2dd3464569c22116022c0181082618ca582ce301280820364040922c095246268aa3b2ea28345d15d2d666e35e1da3b6d0762ca53db684e97684c45c1622ed89daea0d07cbacba5da692e560a618281a41a70390292492ca249244aca509261b0d44c361d8c249444cb1359bb2a0e574574b15d2dd344ac0958a2de3061800b748404b28b38804a020826188364040930c095296589b2eb2a8eca0d97456e9eb315f := by decide +kernel
theorem a11 : Q 88 0xc37fa23b6d0b70a7b4dbb921ef4b03d2488b9266f76f7e5d09a0f975d74b099a361bf184200c15030db0ca82c61001b05416c0d800aaa02b85898aa8e2ba5b418aeea58a681d803b16c6301d8c06080d29ac402ca300b0425184ab08a083095612880548048b71365d6551d941b2eea596cdc6bc3b1b7db6d30a53db665e9a07a5da131170588bb6276baa8ea8fcbacba5da68c30800d80206c6b1041861b6101830030c1500600020800e16262ba2ba8a0c57752c5346184200c010051b6181c46006182a00c00041001c2c4c5745751418aeea58a68006004ac0180c00c012c6a00c04004a009496102580ae0002581130e8742a3841874974b068cc31af184ad862ee00d48a40c8b358c016c02d92c6a29958d4caf1658c36a4044534cac0169a6589baecaa8f2a0e575874b74d := by decide +kernel
theorem a12 : Q 96 0x187637e301d8ed9600c15030db0ca82c608c206c1505b00b7800aaa02b8171305aa382dd2da0c16eea58a68c30958180201005181458c0e230036542a002d8200041001045898ae8aea28315d45d2c5360ed9707637fa57a1a9a8be618bbe5a784c0e661eef42630d875384e75d09a0c268375dfdd2dd346036658c00d86542a06c6b100186410104a916b2820c18680442cb005815216262ba28e7ca8315d15d2dd371af0a31f85db6385b1edb605e15878760b271c45b45c75b13b5d1c7e994d06cba5ba68000030c01000a06cb0028036007799690090090090ae8a8315068ba2bba9629a076061596301de006c101a535880601040612ac22820c1010240252c4d97595476506cbba965b346c37e30830c36c32b00ec6c6b104128c36c22b002c0a00d82a301b0015540570b1315bdc574b68315dd4b14d := by decide +kernel
theorem a13 : Q 104 0x571050281041070390292492ca24925165024b1510a854a251696267376541caefb4bf5df4da5214834a092492011292480492c528101520054877d249151385ba87bd20d0f3a0b707d4924bd42af52f41853208a81a41a5f608b4bec1a5f60b299045f6d4879d4a966922532b144a454ab1252f545efabdf475d22a196a17db57a89f7948fa9926d50fb682d8000040228c00000201146000a15008a07605028208228088a08a0c22db0b8e174168385d85df4c62bb4aab1050348495692082891214489490414a921df4130c249251385ba9a1d20d3aa969d46ab88281041408388281497a9256b4925121df49258c11a51289638fb137dba8341fa3afebbea0fda181400051860084001314c41820808200c348044ac50b0458a42815286270bb2a0e176177da5a268c89ec603b007700182025c6b106116114102308016084a04a800900902e26caa3b2eb28365dd4b14d := by decide +kernel
theorem a14 : Q 112 0xa00a2aa7802800b608404a00c020809608c2085100a28410b12c401528626cbacb77b28365d15d2d13400000000110000000000000281120850200481120a01900944f57520d107a7506382d80480016c42a8448140028048882244006112504048892244448c8950171305ba0b41903f4ce617f953f4db6d0e934d24c8c0e492482938466f2684cde5d09bbc80c0a00b2d004200214020000410d20620a230808284a2822025152849ac9a4c1b92eb2e9203868440440146186044000144184410102230450011304100a89c6b10408a10d44d86c1ff8ea2ec01e35e86bdb6d0e934d24c8c92635c8893ad36d342668fba4ed7446030c300518004020002e358c00201005180a4000e205045141041140a0830c4e176541c2ec2efb4b44d := by decide +kernel
theorem a15 : Q 120 0x5b0011f8000005000009600a06a40045030000140228005148011a408a27aba88bd20d3a815c023f0000000000001904280000285100284004500944f575113a41a75027800b600400140000140948008a00000a08005a45200513d5d4a8e9069d4eaa5836954820840a482490412492411292491210a9242a5144e16ea41a75067a237d48bd2227490ed2a3a892669853348acdab5675a75675661748cd9d594cea2b2134cb29329965bbd244e8374ca1594cb2a34ca43de995195af44b29a1d329996a15909a65129958a64909a659b469e31843087c0048240c0b6000a854014627118985100524130815554024926260b74941928305ba4d2c5346de3006186049206100030540820c36c21306005c090aaa01248b1315d15064a0c57752c53443887c0180a09048000010400c890a1200a290ba4844804898982dd25064a0c16e934b14d := by decide +kernel
theorem a16 : Q 128 0x1cb0051800402000282d80080408416c0a2900022e2a1e05045008a2822171c2ea8ba4e176177d6da2e8140006c0014002880600082018000502ec2024404020110a4e174b693c9385dcdb44d2da87a30a22a38c38a320b09920b09926324245b9a4f977e693e5d21b6f9744204180009880820002080c222445040140a052841084a4d974966f2526cba4b6e3aae20a041041c4140a052495ad2492492494a94485890a2a589223f526fb752693f5df5df5df5b600a00a002d8517542a5b03b008fc610521f40b0a422310044611250404861a48b62224644a80b74168305a0dd74e60de0044000000014000000002811208502000014280014015208501140251305d449e9069d40ce05011000146040228c11000146410a3000505b490a30140a290ba0a622312ac4642a90c4e17491fa70a0f105f := by decide +kernel
theorem a17 : Q 136 0xec610803000420760503bc3bca1e30800a36020030015002a016e305ba0b74b69305bb9b62ba3b50f46222a3a12519059a49a6926324245b9a4f9742693e5d21b6f9740ecb7e31816d864be005400302d8002a0057118220b636a40442a00544ae305bb2f4e54982dd61b6c5340ec77e3006005c00146100030004100a25d840288060305400a895260b76549ca9305bb9b629a0b65b25f0060150016c000040044804818240519001095c60b765e9cae305ba2b6d8a6e50fd32389d0e92584c9099249248492237190dd11a4f66e90cd11b6c43095c61000482461816c0015048c0505b27118024122e54122824625c60b7497494982dd25b71d10c24ae00806006820800080020830954101205968080c1041025260b74949929305bb9b70d := by decide +kernel
theorem a18 : Q 144 0x1d8ec99c603b1da878030000a0b7b0c3105b08c2051b0000c00ec2a005402dc60b4982dd2da4c16ee6d8a681d8c39600542a881082d81416d52de2a1e30140142aab0a8a0b035006542a1500b7182dd05baa2e9305baab6d8aec1da87c1d933f2f97a127979864bf969e13039987a130a6c384f2c925d74269309b8dd77f6db74dd6e170bb68749a6920b6c9249a124e5da4f974266f29309bbcb6c0ec764ce1110220508ec21048440ef1ac4104028976100a20140146c00030182a005402d260b4982dd2da4c16ee6d8a68ec99d1888a8e8494614d114a735ce49a690f71872424549a4f9742693e5d21b6f9340ec764ce3084018000503bd861881d8800a36000180c15002a016e305a4c16e96d260b7736c5340ec2220011c00c0778d620820144bb0809100a00a36001600c005400a805a4c169305ba5b4982ddcdb14d := by decide +kernel
theorem a19 : Q 152 0x49008949244b0217aa5690429525bf4924ca592252f5215a0c84956d09522527da02b4924734922af49329225225225225227748e620100820820082830011028459118140a428308246d8245028150509e44a0924862451888ad7888951424adc45091ff02c09a0a01593fb5041992912b249225225444a8b0cf0cc9858cd50d928919b2a86c965644a15a0da39ac893990d42575d244a2542512a22af48942a0da88944a2490ff449223d4948948944a49225444a8b5d59259d7554944eaca2491512894912b22545326512836894486f9509ada65225328951128944921fe89279d4948948944a4922544492292bb5aed59259d7554944eaca275149e513826894994912a651a99328941b44a84a8d244a65129125768944a2513a92912a25924912a224984909a275675275d552556496513ab2484d62426894ca651cd12a12a34ca48944a9946a64932a2250a484d128944a24a9ca7e42979258ca3e12613cc36943c8e32a365959b21b649b590993fb8e73cc259d193204d461b5af84cadc3da8c9de136acff64de2ae487f93c81da223180ec0900180024118805116104104800a1600008081001005a4d949b2eb29365dcdb14d := by decide +kernel
theorem a20 : Q 160 0xae20a05020820e20a05249256b4924924930d0a9458ac714b0a9132df5c6fb74abf47ebbebbebbe803eb0c9229290499898a24a24924a250944a4a289202a48934366929324d59ba49a4b6c99aa2700a8d4122e5b6b86a5b0496f5d55255448d4b60ab08245cb6bab2356412cebaaa4aa891ab20aac82451b6baadfabaab95541630ec054660aa0b0076a8040cc6a35d4a9c15454486cb1c9c8925144a25124c2892452576b6a3bd4b64e0f5d552513a96d58491513a0689259bd0ed0ed5ad644daee6a6d1a9512ad68944dadd509f1a48942a85444a251289449253e892447a924963a44c49a25129224984911a2545b5da86c90debaaa4a275655251382689cb7e85699596449cc86a651a994a8947344a39a84a8d244a15288944a25224929744a548092082d40d754200a5496fd24856932925085cb0101502524a101868209244842a4c851041228f4851008208201004141840c8819000198d451848050ca2445092bf1272202432891022128a09604d0428954104020104104010502200a11028643200cc2819120939100150504b026111112228495f80d8889510506504 := by decide +kernel
theorem a21 : Q 168 0x108108c200090808201004100288891141008a042208210949b2e92932526cba4b6e1b4aab10552014916920922d20b248b0a20820a24020924a271c2dd4934b7e9d4db4ea355c41408208208388281497a9256b49259249225628558e290a94f5c6fb76b75bf607fd77d77da181400051800428001214c401050082009218414462225450549411444b8e1749ad92ec2e9203868c00186070200006181c08006181c00076076440074368c0e205718ae8ba345d15d15d840630000a01d81000030808040030808001830380070381846040a68a68a6a2e8a68aec203d6e470bb687482cd24c8e924905272edc7cba13d1f2e84dde4c611020c001488041000104061141141004505020022986238d976077c5d78eacdd803 := by decide +kernel
theorem a22 : Q 176 0x840800a30048500a0090a62008282082009281110511888951425050651425c61b749d1929375d24070dd494894b2c924895112a2d75c4ed7554955924544eacac894929113112a215a251cd128939f2a651a4a151128544928944a2492d74493c88408658c610004843090462010041010511888911480441411050210971b2e9293256fd97496dc34220222da304401a9100c29ac4030082091c23114100a2a1280a0011421ac9b0afe1b1d59bb006362cf184a00ca8806180032b95036986908c30160015c0045511c62bb0d9a38e8aec018d8b3c01861b08041000104041061b28a082002a00200210d14d86c363a2bb00620028c00201000151358058008040144201200071028228a0804502820949c2e929325d85d25b70d57105020820820e0720524925944924a2ca049458a890a8948542fa9339ba7349faefadbf5d24d := by decide +kernel
theorem a23 : Q 184 0x43096f81060090868200200820208890a1200a9208c3da0a04212e30dba4a4c971bae92db868039600008028000028005025200000800a42044b4a71eaea49a5bf4ea7536c1a016888c22016040002101441446222445201004100220a088281098371b29365d656fd97436db64dc6bd11176c4e90a62cd24d34911724245b5276ba9349f2e90db7c9a2102196308880024218482310080208224452011050441408425c6cba4b6c95bf65d25b70d19e0c14483482a82ae0720524925944924a2ca249245a892251289448b6b499cdd39a4dd74e6db39a4c9340a00a2b3380280010861001004101208c08284148828220a04242e365d6526cb37b2e86db689a0c29429328949250a89904540c6416602a82990452590454ca65966f4cb2924c86f942a1594ca6506d06d32cf2a32bb49328551941b48a251289642699679 := by decide +kernel
theorem a24 : Q 192 0x6184030c32a06d68820c30db68ac2201401b60a82c01801800a814d14d14d2d9a2ba2ba0b018c30440182a02230db6195d0da30800db6541600c00c00540ae314d15d2daeb8ae8ae82c07add36db43a41669264649248293976e3e5d09aebf2e84dde4c60003b004200c002c005b006609006020020033080c06033000006bab8f577577549eab7faba336d834430bbc610c2df001209186059ac02c02d8033048c2114d62127063122a200a4824502d20914122125c6eba4a4c966f75d25b70d108ecbbc0a201472c0bb0841230b68c0b35880018002080510ed20146c00b800a82412094996dd25264a4c76ee6dc3422888c0a016002d800840446c62224450910009218015050441408485d85261b71c2b7f0ba1b6da268ecb9c582a22e149164e5cd0916dc8b33e84cc61289249edd49a4cf693f1bb736daecd := by decide +kernel
theorem a25 : Q 200 0x140140ec4200cc280762090b7c08890a12231288200928250c31112a20a0ca08eba1b2c70db8dd74360310810cb18c000485069689046200020a0c208051112a28281105022828116a084b8c36e9293256fdd74901c340000a00c000240055802401258c04861804868820842ec2930da4f3b0bb9b689a21021963184800c00c24118804010000a22c2083011002208204a4d974949929365dcdb8681d803b16c630830180024118824104a1600014458410418458410441040b69365d6526ca4d97736d9371af0ecbdf0bb627429c14a7332e482cd2445c90916d49daea4d27cba436df26805814400600900178d6208201413b0820c0018000b03000100020169305ba0b74b69305bb9b629a0163084018000500b02805ec30288a00180100c0004000805b8c16e82dd2dd6c16ee6d714d := by decide +kernel
theorem a26 : Q 208 0x12e560d20a06906995828148b4924986824c35944a54a212a08294d599a2b6a715d6c568315a0cda18840846108009080904620800400105118889504104c1128121201024d0d9a4adf935b15a0c901c37287e8519763a4324b09921309924d25b09b99a4335468351a4c8603119a5b50f44584547186287c320b09920b0392498c920b73379374693e506430184cd108106000262804100010400a228a28200a250294209126b2692b7e4d6d941920386ab8c408301054050292492492892492952485890b12c608fd3436686d27ea0fd41b26b2b0e0163084000805100500b0280582ab18144500054028805800803020100805b8c16e82ddc1d6c16eaac0629a30c07606182a02230db6195d0da30140c36d95058036002a00540ae314d15d2de8c5745741603 := by decide +kernel
theorem a27 : Q 216 0x2202200a3014880010401040610045041410402a0204c310d64d86c0df95b59a0e00c60c0240002a0a0000020800028091302424830d0d92261eed66b26b26b293650673419201e0163044018020160500bd8600b180a28180006040ec02000402cd05e8c166ead82d0780709a0160503018022100bc6b104100a09d84104028030000c0800800100b3416682cdc9305a0f00e13402c6000c01180a017b0c01630800c000302002000402cd05e8c166ead82d0780709a21180009048846059ac02c001500132b1802c61b130054004824d059a4b5f929305a0c901c355958281041041070390292492ca04894945140928b150251088994d399a2b498ad062b58715ac392681800151835416316cd600ec00150a8a016050016c91700a854502aaaaa88c0b341668ba32da0c50192693a3 := by decide +kernel
theorem a28 : Q 224 0x1992912b24922522498512a2c33c3326163354364a2466c921354364b2b22495bf42b41b47359122b21a8484d244929425127321a88bfd2250a484d06d444928944a249e512488c420432d18084024280486b1000104308288c44488a40284a282208228126b2693a3256fd9419203868800058008045185b4000160020114602814024044502806420804518114184936134934976174901c7695562083484922d2092c520b25885100a548c1d051201249446c2cd5a34b7e906961d20d1b4a06940a492482c92307492412250495ad249236166a2ff55b483483088185b401822011001400251904023923ad08290461480015221086a26cd1c6dc35141c01e54fd32389d0e92584c9099208e49241608cd219a233766e90dd1180f2a7e87bdb6d0e934d24c8c926f1c8893846684cd099a56e9309a0c4603 := by decide +kernel
theorem a29 : Q 232 0x1d92231800150a96c16c605b000542a00a21570ca8a2814d206542a28c5500b3416682d063b4982d076b0192681d8ec4600a0017056103080018002080504ec22b06035206542a1500b3416682cdc9305a0f00c93416c0c30002a00000410022c14180480c8282200b35935941b2eb2e86e2dc93442042308210090a0121ac410401040417c622254504028889511222082049a1b349d193a341a0c901c34b6a1f08b08a0bc6124470c31f82c26130531784c266309848b7334866e8d26834190c0623344204230001214020800082184100a222445200945020822a224d64d27464a4d941926386ea4a44a89249225444a8b6bb5275d5525124b2ab248ab225329947359121be54ca349291121b44a8922544ca889251289449261e89279d61924921a412618a451289251242a9046944a129425414469451183a48548934366935b256fd068324070d := by decide +kernel
theorem a30 : Q 240 0x228f8c0a01600001008c20b688891142408024a00284a2822080a8426c2b0e1b3615bf85061b01a268eccbc5145145c2a22c864e2cd098519a133188cb49cbb34d3569d26bb41dcc0623340028000005000200a00140948000025200348408451ba9ab4696fd20d1a8060d108106021009020000410c208890a0c0509450441045024d64d2575c975974901c3402d1f184402c0028008500829ac44488a40004109412128a088202a183359d1b26b2b7eca0c360364dc6bd30bb690c82cd242993249117249ad36d35469351a0d960334d10810cb42204201214024358800082191222900a128a088208a049ac9a4e8c95bf6506480e1a33c18281a4154157039120a4924b289249425450911a492c544944a2d6b34e669cd2683419cd61ce7a324d := by decide +kernel
theorem a31 : Q 248 0x1d8eccfc2220840a11d842ac1081de35882080504ec22b06000a360a8840da8195002a016682cd059b9260b41e0196cd1d99fa321151d0c86414a735ce4823d2490f6c392414d379354693e506430184cd03b1d99f8c00182a301402c0a077b0caa2280051b0544036a065400a8059a0b34166e4982d078065b3416c02d8b68c000a8506121ac4000a112141a1ac4100a2224452009282541419410166b26b26b29365061b01b2688408110002428051040004140288201444488024a045050650424d64d2526ca0c9018000ec0000c002c0006635030180800800cc2030180cc0035006a6ea6ea6eba3d56ff5418cc060d10c337180058048261108c0b35805800b006635184229ac424e0c62452d814132124502d22908920934d349d192cde83419203868847666e05104840a05d8424922118166b10003000402c1181413b484c180d090a803120934166926e4982d078070d := by decide +kernel
theorem a32 : Q 256 0x11182200c1402080401200416d116514823104c164844904a1b8d8ec763b94bd1340ed1118c0b6000150a0824358820805116114800142242820090190410059ac9ac9aca4d94186c06c9a0765b33f1800150a96c16c0a0160505b570caa2280050aaac2a88840d75032a150a8059a0b341668ed260b41aac065b3616ccfc58452daae105c2a9f22ec524990da6b16130987bb5c05c81922314d34866963a4d06832180f5668840865a3090420608090d620820080005116514180a22ca224440045024d0d9a4adfe5bf41a0f00e1b8d785327845db130cb1c16682c16684c38c165a4eb4db4d5bf49a0d064301f26800014000880090092d0121a00921804961904055043613624e1b106480c534420432d18080121410486b1000104308201444488a401250208640935934934949b28324070d := by decide +kernel
theorem a33 : Q 264 0x4011184180c1402082080240082da22ca29046201445944488820916cdc6e52fcebaee52f64d823c2e176c488f49a682c14d3e68488e22e12293ad34866b3fa4dd7486a5fab356581c0e076cb64924a2ca04b24a28a249458a8924a2c29a7334e6eb0dd39a979cdd0d9b05828a2e1608c5934d24164927b20b340cde4d8dbbcba4331f2e8058c20000c140208051161141040045008004a20820916cdca5f8dceb2ee31b26eb0c526b0525d387714d548234a253251291251204a5115da51234749250b66e67fc6e6dbaee52f64d069f414092c24b1482c962144bd4920828029523474140120692d4bc96692dd25ba4b52f25bb0b350348281a41a6560af414b2468e92412f565ea48a5124925eca69a6b0d4bd86eb0dd61d0df743 := by decide +kernel
theorem a34 : Q 272 0x5a223184000a06020b688b08a41188240220200484a21104122d9ba33f1b9d65dc0364d00b444630800140c140b08a41188240220200484a20820916cdca5f8dceb2ee31b26ad9625e572bb65b24925165024929945308d24962a24928b0a69ccd39baeba7352f39a9786cd00b444605100028182804144622c2090088080121288208245b37297e373acbb8c6cb8e0b05145c2c118b269a482c924f64166819bc9b1b779748663e5c60610018100e184104100a3038406014044054000020820100804114d84d059b0bb0ba8b318a68180a00042c3011608008c35702848001241041214d85b3c166c2ec2e9cda5c534228c0c044002814850092d020a105009020a00484a2082094359d1c6cf8ec74366344d := by decide +kernel
theorem a35 : Q 280 0x1135f160a88b8525762c88cd095dcd0d5f4266309449d03359fd271b35d763663e4d011020a00bb0000900904606040024800920441104d0dc6c761b1dc6314d00b444630900100c1402080511611482310400440400248208240b371b8dceb2ee31b268811104840a11d842082e08c02c410408c5d8140bb2b0105c118140011c00030208040201c0b371b8dce82ddc63059a11144611d8231182308884000b03031102220238084044490c1488268a5f8d86c763b8c689b11909af8a8e8608c1711d207a484c924f6416634de4d8dbbcba433188cd108c11028182820822c1402080229080221288208245b3733fe373aebb8c6c9a00a000000280050212c082800002000084b258401baa97ea6eaeeaeea692cc60d := by decide +kernel
theorem a36 : Q 288 0x20b05145558b0462c8531613208e0b2493d90462c119269bc9b1b779748663e4d05b444630805000542804100a22c229041040288891149688024820a05102cd64d64d65d65d0d98d934b66de2c145171165a2c82c264b6132493192d1614c95d9a69b1b7576ec6cc769a2000503004582302082080502ec2022c180030000c08228040201d09b09b8dcec2ee318a6800b004014000a04004004006600005033001140c00008a06a002589a9ba9ba9b3ea6eaeeae8ccc60dd4d9d4d436b544ea954ab3a8acdaab3ac3aed596427ab3aed59d5954e7ae5590daef5159e75659d55d59575d4565525909eacaaceaa8cc37ab2caaceb217aaacea2b213559d566ab2ae2ab2a92a92cf2ab2cda20000040228c200201402ab030a000a804503b001041008a30228308b6c26c2682cd85d85d5598c57402e1118c00900a060a01040288b28a41188208044000888b28891104122d9b99ff1b9d75dc6364d := by decide +kernel
theorem a37 : Q 296 0xb6c0e0703b65b24925165025925165024a2c5449244ac8b34e669cd26c3899cd6dce6b6e49a30c00a00182104100a22c2224410002a8008025004104b1ba09f1b9263b89e31c375862d417a8ee12f5c3b8b58a411a512992894892f520a288aed2252377492531b955f1b955e2713cb6f0d069c4104961258a4164b10a258a490414417a91bba0a0012259a4b557259a4b7192e264b5b725c4d1a81a5860d20d20d32b0503ea592377492097ab24914a20924bd619a69ac355761b8d871361d0fda18034a23182200c1082080401200416d116511220982c80892094371b155e38e44f2dbc340a288c6120000042804100a22c22906020082820092082814509ac9ac9acbacba1b318a68805100a050282ab02822c118144104100a05070808b06005015008a00041040201140228309b09a0b36176175566314d := by decide +kernel
theorem a38 : Q 304 0xb0da300280060845845091188240076801060940484104b1b955f1b9c63b89e31c356d89795caed96c924945940b2494cb29846124b15124912b22cd399a7349c4e26735b739adb92681dc271e300280060841051188b08240114008304a024208258dcaaf8dce31dabfe77f8afe0760014003041103bd6808e08244608a2104111825e884208250dcaaf2271c72278c689a00441623180a30182104104100480820b688b288910611650122208258dc6e557ce389c4f2dbc36614e1f0bb62708e4db41608c537f9a1311709149ccb34866aaba4e271321adb88cd108005000c10824b40822c1424090008a0304a024208258dcaaf8dce31dc4f18e1a00000182028d2d004582149006048a10012010412c6e89e3738e189e69714d := by decide +kernel
theorem a39 : Q 312 0xc04184806c4800001040446d006500114380080080a68a68b1324d15d15d2563c008ca23028002a02304100010502244448820a9208209434166c64f8939130d98e1a0930b27839607280e501251cc1c89ccb04526d40c06020828904525768904524269249225444a8894524a128951242928942a25128944a249b5124aec0a3bb4608c0280051b0540ec0a20146d8454764da30140ec608ec211081d81b50150a8576371b8dc9305c4f18cb66a223145145298bae62c22da28ec51702e1b47791d0a28e28c22c397669a6f8d26bb89dccc769a2116d10ec2126124e3c4200ec0030244224200ef0021186908829048276557c6e3738c7713c6384d83b118a28a2e84916d90e1de84cd34266309149cbb34d37c6935dc4ee663b4d03b84e5c6005088030105b44584509b4412008a004182501210412c6e557c6e718ee278c70d := by decide +kernel
theorem a40 : Q 320 0x21000a00182820822c1426d020802290d022128a1210412c6e557c6e71c4e278c70d005000000a0014088042800001100011241003537562fd4dd5c7ac4f5361663068451088b63182200d48804a29db880602841048e1188a080515094050008a10d64d875f0d8e359a0e00f5258bd8bc9c89caae4e5894740d317924a399391399648a4dab52dea4ebaaa4a2751495da2756493af4492925174942512a1273ea54912a128990351244a1495da252cd128944a25124da8924d028140000040d80a22244429368140440a2a08502809208209426c313059b0b8e1899ccc629a0518000004280510602880519122098044041080248508219284d84d059b0a4e1899ccc629a00000008506022c112004513a7182420a0248508209426c313059b0b8e1899cda5c5342200a304701a910014018041008a368488ca0028a1014050008a10d64d873f0d8eacdd863 := by decide +kernel
theorem a41 : Q 328 0x161b46005000c1082080511611414410008a0a08024304104b1b8dc6e4982e278c70d028b68c20140a05028c09230d840001402ab008a20a7b00501500c12800820c02820114604506426c2682cd85270c4d566314d028140a050490282293681440001402ab036005015008a00041040201008309b09a0b36171c3135598c5340a2da30805100a051812461b0005000201105b4000900c000301028201008249b09a49a4a4e189926314d100a05028248141240a001400081b000120114000c04020100824b03c2692692e38626498c5340140140028000cc2011005030005000a00cc0000a0660022800003507537537562fd4dd5c7ac4c6663068161b40a00a00a00cc046082da22244509b4412008a0a081109444841048d3436c5e1b3436e389c4c3663868161b460000010a01658c4104122ec0a2225402c0004505022024a65d8150506514059a0b3416686d260b8986cc70d := by decide +kernel
theorem a42 : Q 336 0x50001400085060040020a092d02009282082844a1224a0d1450955785d256fc976174901c36955620a069092ad24122524a2448512482812c523c70a00100144e16ea3cf4834ea75023a355c4140820a041041c41497a92495ad25123c749258a889156290a90a2fb437dd0d0683f4effd77d41fb43028b68c05180a36c30305184800028d80205005030060140c080080403b1b8dc6e49c313c6314d028140a050490282293681448001402ab030a00a02a01140a0020820100804184d84d059b0b8e189aacc629a20140a05049028248140105001030a00a0120114000c04404020104971c2692692e38626498c5340b0da30011028182104100a22ca284882080228001111651425762208258dce3c6e71c4e278c70d44462c151170a48abb9119a12bb9913a7d0998c251275ccd71a4e366c4e271b31aecd := by decide +kernel
theorem a43 : Q 344 0x100000201146000001008a30b68001201146028a01811141030a08a0c24b27c2e92d7e4bb0ba480e1badd36db43a41669264649248293976e3e4d09baff2e84dde406210200002428301000105041001140340128a08828328a1304eca9793a32526caa3920386eb0c52490d20930c40c4a28925125148928922628c3b1a51447be928a284aab86d9fc9ad92db1ef54724070dd6192452520930c40e5125125125144a12945128928a23d74a28a42555c36db25b64adf8f388f92db86d281a4205129049129208289052a47be82890092252952512252abc2d4bd68d24d343a0f7479e8d055041549a69041041041069377468e8f7d183a3d743be8f1d5c4140a041041c4140a4924ad692c523d74924a215289638a5b111ac71f555df6a5e5fed4fec0ffa3afe9dffb43 := by decide +kernel
theorem a44 : Q 352 0x42040208402428300208020a092d104012506048889504882834b545095570da9793a3252641e29e480e1a300060a8540006800a51102a20540a70f0c7e203c4171451e0878140140180200088c2003408810022137f869f0c5e1ff9281f041c4204021108048500a009101c401050487b1040125022230cffc444a8828343f75142555c36cfe4e8c81c4dc9018eec70cb1c32b05e84905c8c39a133c7a684c61c25867de493034984d261349f4fa7fb6d9f39a3bb1a311151d0c8641669269a498c924819bc9a1337974860321ba07602230006124180a001801b0d1186c630da5302a209a1b8d8ec763b8c689aac3145010418a03924924945124928a28a24915144b28b29095b70dba4ac392efae920324d := by decide +kernel
theorem a45 : Q 360 0x28a23000a05006040305000001008a200280a8060800208304040228c08a0c84d84d059b0a4e141aacc629a06000d95006908011d00c00240a87f109e217c25f1487e03f8c016c000e0404400a88000441002053a786af10de20f8a42f01dc16c7685e00c05002a1580b0000104008b044e2024076220850802cd059a0b418edc60b419cc0649a39600ec01081485040200020841204141012128244141125175576746ce8d949b2dde1b01b268149427000008045185b40000040228c00a30a15036001041140a081b022830c31385edc168387a70a0ed66314d028a84e00a00040230000082000b107c0a1210501242203651431385b3c168387a70a0ce6eae29a0500516d004200214020000410c20a105040284a282201189431365b3d9d1b2cdeca0c366344d := by decide +kernel
theorem a46 : Q 368 0x8408008402401000105049689001101a024250231050696a8a12aaeca9792bae4a4d9547240715fc42040042012141a5a04000404800880d012128244141a5aa284aabb2a5e4e8c949b2a8e480e38f5ba6db687482cd24c8c924905272edc7c9a135d7e5261375fe406210200210090a0d2d0200020a092d1200220340484a04629428a12aaeca9793a32526caa3920382bfadc8db85db43a4166926464921ae4149f1e5dbd784dc7c26baebb72709babb0188408000098a0d2d000010504968002011802502314a141a5a4adbb2e3e4e8c949b34b2407007c402228ae208008020a0462bf865944f0c80c8000cc280571c622cd11c4448824019404b1d60361282585341402b82bea2836358c3643f000008060a05028386061028088c2aa00001041008040208a6c2f6e0b36176175166314d := by decide +kernel
theorem a47 : Q 376 0x108100108048500b127c0800080965a2400440680909408c4140c3891ea284aabb2a5e4e8c949b2a8e480d934220222da304401a910094535818041048e3d88a080515094050008a11c6c9b09fe2c3c6dacdd7e00c420400420121402c3d810001050487b1200220340484a09100c396a8a12aaeca9793a325b6caa39203868440445497182200d48804a2a4788060104122c311a820249425014002298623d7b2e3f09be2c3c6dacdd803000840030007600033009140c00800800cc0500c00006a00c3057562fd4d9f5487d747aa4f55471980c1a2188de000580482611a1b40e5800b00660914686d10c200e59206844ac132108c3482451a1b4984984962f47f47727464a4c8bd51c901c34430a378104201210d2d020002084104025486818612824410d2d5112aae1b67f2519c949913b779203868000186000c30000115000129c00235202808c014c5faa97ad1a49a54748be8060d := by decide +kernel
theorem a48 : Q 384 0x218529c083082100904cc20000410c208890a120509450911841045024d0d9a4a3392e341a0c901c34005b000000028000028a40045020000300a403000123753522fa353a9d46306805a2bb088800140c14020b688b08a411890088080121288208245b35952fc6e7597718d9362305145d0cb45934d25b0992498c82ccbb34d3636eaedd8d98ed344ac0c2b2c22186002dd2101a53588012020826188a587b1b2020498600a94b1365d6551d941b2e8ada1d666eb0c52294824c501c924924a28924912a2c9248c5095125165212b6e1b52f27464a4c8de96480c93442001400090a0165a20020090465a24002280460442502310504ae24ba8a452f0daabc5878938a8e480d134220222da11006a440251527c4030082091c7b114100a4a1280a0011421acabfc2878b0f1b6b357f803 := by decide +kernel
theorem a49 : Q 392 0x5180c06daaa02200170800805015002a0169cf137e19bc2ef2d8d7c09f1082d37c6104220908144209221060a0000020114486d0002d920983000c066101008a30308309341669269293058d3926386805c3631801d80060841053588b08a13689001da0041825012104122d9a1b557c6e718ec67f18d934220047004002802ed5500603b0010002214c705a6bc265f097396c65e10970280880010080151000088202d800844d7e267c4bf864e88c7c08f00b8531c60000010a01658c41041225f814444a80005b4140880929976054141945016682cd0da4c1630e1b31cc2e176c4e35c9b32be84cd3426d88b848a4eb4d659ab4e93b18bfb2cc669a05180c062592f514a23484008ca40a610023484b74af88df129e16f91f8bbc087 := by decide +kernel
theorem a50 : Q 400 0x16c02d8a9de30002a141a1ac486b10002844850686b10402888910049412a0a0ca280b35935949b2a8e1b31e35e985db4c6b90566799972435e92488b9059ad36d35469351aa3b2da9cd340a30800c0020182800500020114414000900c180060304040228c08a0c24d84d24d25d85d24c629a05186000180305180a0502ec3022c20018000604180100807426c2ee373b0bb8c629a20000040228c00800040c28001201146001805141008a302283092c0f0ba4e8c9761749018a68000058007600005005000a00033000028198008a040000601a8060082d4dd4dd521f537577574666306800b0025b81ac005005000a00140198005033001140c00008a06a011402589a9baa3fea6eaeeae8ccc60163b4e7180ec7695e00140c3585b03b16d02ec36a3b86c60508a202380840446d477ac2096351ae2d9b91df1b9d75dc6334d := by decide +kernel
theorem a51 : Q 408 0x51541c6180a0502814605563030518000500aac0228980140540306001041805040228c08a0c84d84d059b0a4e16f75598c5340a2a838c30140a05028c0aac6088000a015580451053d80280a8060940041060141008a3022832134166c29385bdd5663c23c2e1599f665e871ac51dd8f6d851deda1451458b08b0e659acb37c693b1b7bb2cc669a11006ca8028036ca82c01b003001502a838a9fe5b33f1499c51bf0585781454ff186000008060a05028140a0e18114500501500c000208201008a0114184d84d059b0bb0baab318a68800001008a30b68800028055606c00a02a06c00208228141008a3022830c26c2682cd85270aa3aacc629a0b6041800150a0d2d1208001422428241040288891068024a08828328a02cd64d64d6526caa386cc6c9a05007600d82a0b006c32a0b000bb6a15002a0536f153bcb69ee297b8a36e0b0a7 := by decide +kernel
theorem a52 : Q 416 0x840024108008506800820082824b441008828304588895048828328a12e30db3f92b7e4a4c93c73c901c3442043133c420004850696890d6200020a0d206208116222540220a04505022d45097186d9fc95bf2471c724078d7a428bdb120b35c88b9a0b3c7a21be84c45c17964936a4ed49fed27d3e9b2c06e33616ec62c2296d57082e1b644a714942f26e709b6d1613095a796b80b848a69a4335c6e341a0c8603d59a3bb1a311151d0c8641669269a482361c92130337935466f2e90c0613740000a00c01004024005582848090c30090c32082109b09b9278d850780629a210240040090a0d00800082824b440044068024a08828328a126b2692692936551c931c340000030500100156009180900486180494c8208426c2682cd85d85dc6314d := by decide +kernel
theorem a53 : Q 424 0xa5b5d8000040228c2da360001402ab036005015036001041140a0804518114186136134166c2938551d566314d100140008045180028a00040c28028048045180060145040228c08a0c24b8e1749d192ec2e920314d028a9fe3014b763000008064205028140a0e181145005015008a05001041008045008a0c26c2682cd85d85d5598c5340a301d8028030064230140a05d86045840140c00030208a05040201d09b0bb8dcec2ee318a682d8028001008a30440140a0500e0c0c280280a804503b001041008a30228308b6c26c2682cd85d85dc198c5755058330301041064061074d6180820838104554b72124c47030186022c14184105107436926e0cd25d25db598e13617460296ec63014b69fe0503b0282daaab1804b70055416159088c0ec044057556422303b035d552d89550a96c654b6ac059a0b35d7416eaacc628ed2bf643fccbc2da5b1477e3db616d2d8a3bc3b058ed16282c505e659acb35d75d75966334d := by decide +kernel
theorem a54 : R 432 1 0x1409800002141a09000050890a0900802034012500a828328a426b26b26b2936551c366314d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u3d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (A (s a0) (A (s a1) (s a2))) (A (s a3) (A (s a4) (s a5)))) (A (A (s a6) (A (s a7) (s a8))) (A (A (s a9) (s a10)) (A (s a11) (s a12))))) (A (A (A (s a13) (A (s a14) (s a15))) (A (A (s a16) (s a17)) (A (s a18) (s a19)))) (A (A (s a20) (A (s a21) (s a22))) (A (A (s a23) (s a24)) (A (s a25) (s a26)))))) (A (A (A (A (s a27) (A (s a28) (s a29))) (A (A (s a30) (s a31)) (A (s a32) (s a33)))) (A (A (s a34) (A (s a35) (s a36))) (A (A (s a37) (s a38)) (A (s a39) (s a40))))) (A (A (A (s a41) (A (s a42) (s a43))) (A (A (s a44) (s a45)) (A (s a46) (s a47)))) (A (A (s a48) (A (s a49) (s a50))) (A (A (s a51) (s a52)) (A (s a53) (s a54)))))))
end Cp10u3d3
namespace Cp10u3d2
def R := chunk B p10u3d2 p10u3d3 433 10
abbrev Q i w := R i 8 w = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u3d2 i n := chunkSafe Cp10u3d3.safe ok
theorem a0 : Q 0 0x1ce0df46506b833c18e8db282fd1951b416e8c445613057829d1b651584c5688ac570562b04f90dd4f2a8e732819e50984e0ac0ff2565d72c037cb056633198cc6030180c06036d813e9602f37025e4047cb6021f6da13b04f04e6db627675e5193cc51e1581ff724326664559938c6636df98db7e636df80c06db6dfd2c04e6b65cf721ee5b0f68ca8932230268db1915a21b6633294e5033c11c51932c9027c92cc961ec9d598da6636998da60301b6c08f4b69807c7607792a3294e5b2a3a4459659e5472346d15a3998cb27b6547a58cc6672ca8fde7992cc6331decc6dbf01dec077b6ddee960173455dc92444524526d16d82a22a229229368a13900de48a4c26d87b464e7925126d44871b31a6cc60301a6e1ee9ba5c6cd8db7bc5298b28a894c5b5117d1614c5445479142688afb1614c594f72819d1962ce4acf32a8d99673cc29fb8b31a6cc60301a6c069b6d80fe969b007da05fb40af6deed29d2ed6efbced5d80ed91c0e66539994fb76b79de76a6fb76b79e6604f29f6db7f4b79811fd603b5e8e53eddee969b01fa6cc70372fbcdb6e53eda6e76f301bb63e77cb4c469b11bcc46439df32321cec472311b4d36d36cfb4ee6ec711c8c873b69b79f901790c04e4301f2de721ceda601f79805e36634d80e366a6c01ef3003f3db21cede6db7 := by decide +kernel
theorem a1 : Q 8 0x3d851ed29dacbb44769ec2af6853d966b119ae060df11825c467b6581dd765311b2e76633198c060301b6c0bf4b9d9a3b3d9ec28f11b4f7825e8e4623199cb213c8e6633a505fc808790f7827294c27e1379cc51ce61ef4b259b56636998da6036980c06db02bd2da66e29ec12fc2db6fba0bb0b85b704c57a61651427824f349599622cf39472d44a73dc598d36630180d36db4d98ef74b4d9b997b6f76b5978edb1d8ec5978278e4582df1d8f39462938ec79c5347dc71c79c596533194cc6030180db653a594cc6f337047cf611796e087c676da33b3af5b887826cf3ad679e76cebcce09e1584f6659cc8a2b38c6636998da6636980e66db99d2da66eb76c2e16dd6e399da0785b6dc7779916d14562db820f683fd9c28ad915a28b3cee45b51e59c4a6632998c06034db6ca66329d2d366e07bcb703be23b6d19c89ef5b887ad679c13170b6dbb33b23b328e445159c6331b4c06d331b4c07337abcce96d33740f6c2e1427ad45e9b6170b6e098af4d284c2734259d119ce51cb4929c15f2634d98f901a6db7c80e674be4d := by decide +kernel
theorem a2 : Q 16 0x5298b28a894c5b5117d1614c544547981c8c5b5115f62c298b29ec509a32879e2ce4be94c8723479843e599610d129c29fb8b71ba6db5e0301a6c069b0185be969b3455dc924445261368b6c151151143629368a13903be48a4c26d87b4613cc21fb09b5121c2990e366a6cd34d4dba9b7636038d9a294c594544a62da88be8b0a62a22a3c8a134457d8acecc594f72875d1962ce0acf32a8e10f966584344a7e86dd1c5b8dd36f9f0d7b81d36ea6db6167a5a6c06abb9924e3ee38938dcf1b71c490de21bc437890c3613c436730e7e24e22325478921c7c487ee3cfa1bff7d0dbe3ce243c4864379b8ddb3edaf0d3b81c32edb79d2de6037799aab21921b2192cb0d92fb271219223c486488f12192230d90d57c3c192f6755e2df72447890d56d3c6e6488c371b0db81f1799ce0af890de6030db4c86ea7c486eb6db86da643703bec36733186c067334361af39ba5c36d37d869c37ce2437dccdf6d9f0df3890c8663c486439de24321cef12190cdc1c6c90d924c6c965e4c939c6c9e4e71b2576738d93c938325c4e4f0dcef83b5ba5c95d9ce3783999cee7836993c30db6ce6e1f3980c37c9ce361b0cf9cc861bf5dadb3e1b6d9ce36f36d929b8d80ce69b79ba4a6e36dbc9865c94d9ce3793bd9cde64a6ce71b8d80ce71b8db7bce71b8d863ce71b4dbb8bcf139e393c7d79e2cbf5e78dbebcf1b7d79e22339b69fd6d3fad9fc597eb67f1b7d79e36fad9fc5a6fb0c3faeb39d2df617fc487ebcce61777d90f16fbfaf3c9d2f277bc985bf269bc9859f26e9739c6fd79bce97e94dd7dbf5e6eb6dbfa5379f6fd79a6fb7e90de73bf4869b9dfaf379bbadb4767bdb6c0bc29ef043f5b81df9978d60b11e358bce0afeb704f32f1ac17ce35e073ec0b6cbe1d8a282f5a63b4c7698c060301b6eda5b63cd := by decide +kernel
theorem a3 : Q 24 0x22f7788af1f577888fdc7ddde3ee22b158af9713b77f1098ac562b75e2fb158ad462b118ac5623f158ae515faebe5bbfef3ef3ca3efbebadcdf13bdba8341dec46f7b75c9f4b74d1445f2a71115117dc59e4535b22a22a2286c566d14268b2731437ab659e59f9a28b3cf3ef28b3ca243e5bbf1389a6dd6fba0d36edee969b7536eeb128c88d45125125122a4475659e632b567590bd466cc454d456a63ca8a1222752c09a84f2a581d75224ca8a5514abd4a296079d4243bea541cf52a88561b71bb87db5e1b10f86dc0e1b6d861e96a92912a2252492254449395655652a0aa0aa0b24e44ab932a22495da9026892795228d265138aca22544932966854b344ac8958e6e376d3b6bce621739c15dc3edb39d2f08e411c91178911cb49d3338e789e704c9d21385e61ec3709e6083c4620726122367f649ce1ecf64371bb7ddb5e430180db617fa590c064335b2e7b90f72d87b46544992409a36c6456886d965194a72875e08e28e1ec464cb243dc0992cc9490e393ab71bb4e17ed335a6e070cfb6c2ef4b6980c18925144925122a445034b2c88e334c54155988a80b2a28924a26544ca8487fd3339509e533146a12a295452af565160db8ddb4edaf0db81c361f70db6f274b05aee4927b093ccb498632cb22b649e590992cc84b24f303de4cf612438432798eb27d84329c6cc77b3198dc0f1b6ddee971b01c6cd := by decide +kernel
theorem a4 : Q 32 0xc3073d8bfe08f0bde332eda323bcebc13cebc13679c13679e76cebcce09e1584f32cb2c8ac5159d1389b4db8ed375a68399bbc3a5cccdd6ed85c2db8d78e67681e16db71dde645b45158b6e177da2e705e14564568a2cf3b916d47967129c4ca6ea0d069b74a6eeee9653370b7e08f0b5e33b6d19c2a8f04f3af04d9e704c5c2db6eccec2bd91659158a2b3a271369bad375a68399bbc3a5cccdce27db0b8509e35a2f33b6170b6e098af33856eb7582f0a2b22b449679dc8bc93cb22bd9c4d36eccd069b7536ebae97333459e2c795862bf15b8abe5358ac54f28ad86cb61b0d9958ac2629f14b8ac262b1584c562b158ad9158ac51e2b11b2287d589fc561315badd62b15b225f15b22b11fb22bd9b22b89c4dd75b8edc741a0dd76974b74dce27dbf7817917857abc6b39ed817857857ce099cf02c5784613149158ac57c8ac4effb1379cc9398ac50982edd9c4e66eccd06ebaeba5bad06e9a0b81c24270544524368c09a26b2591511510db32d6426131338ac897c5249e4272ca1bd59339644ae1312786c58131486136eff313f5bbca0dd76674bf59b334182f7705719c7dc7de7135fb8b2cb2c8ad9f7964261b6596456cfbcb2247959f79e5167df51e59b5cdf13bdba8341dedd727d2dc9eea6cd := by decide +kernel
theorem a5 : Q 40 0x3ea491285497ab15ea5e822a06946d613045a41a5f608ae97d834bec1151289486ee8568569288e6bd16d5e93caf59b5224f2bd5ea262654abdf46aebd5ea9e94f271373bba8341e4c6df93772616f146cf0b71114517d8cf22da88a88a28a1b159b45098ac8a131416cb3cb2a34486890d967dd98a8a8c86cf3ef3cc8dc6e34dbbeb41a6dd4dbae9731a6dd55dcc9271f71c49c6e789af1c490de21bc71c4861b09e21b398d7ce6488f12193f33993efa357c79f469feecc9c79c487890c86f389b67dd41a0dd75e74b79baf3371aed1df8f6db02f0b63c2f7d6e16be65e3582db1f8d62f23b1a3eb704f32f1ac17c96dd6f859fb02cb60b458a282f5b13b5db5d41a0dd75974bb4df18cbcd7bb35b2cd77335d8c67f68cdd966b6c7baddc4e2c771388e06eb7ddeec45ebbb9b2dd1f1375d41a0dd75def4b74d1df8fc632f909ad47862f0e84c3199cb213cce6436ce158a9f7ee121398262b758c9c63fb57046484e6ac562ba9c2704e26dbf74268309a0dd77874b74ddbbd862f8535dbee645d85c2db8262bcce1456284f0c3c1785159f51459e7722f28f2cfae6f89a6dd41a0d36ea6dd727d2ef6682ee7098ce38e389aee64b2cb38b38b38f2c84d964e6486c90d84c951fbefa4fbc92bbc71c6e7890de713b9badf741baebce96bb357713 := by decide +kernel
theorem a6 : Q 48 0x24920b8028a0500910a089088009028003619542a1b0c803f71841478e81614844620142240f2038c2da20bf34ca254642620a6b04815a48b62224644a80b8982dd05a0c168375d39815c5b45245145c4585762da48a28a2da284f11611451f78b68aa3059308a2da8bae1f61271b98b68b69ae1c577135dba8341baeaedd79d2ca668b68a48a28a294c535e229228a28a2e22b368a13156628a0b2590992a315167d67924a788a2da6b66dc795d9abb37d66baeaedd7980ca6681ff805b46060503f7000a07de25412cc220559da05005002cc0ae1635598158598b68158bf343e704a59b213128a1308a205605688efd05191cf815815a3b302b486ee9912a2eb435f02b4b3522713cdbb9b1efe6d079b7430e04f2d8f5e41e7c35c1e3c22c24c2616426c84e322b21b65964509b3f327770264f21314563bf2613cce5915b30926271369bad341b4d06ebb4ba5b6fcd5416902d24816b249942a05ab0a54154105ab815532a8a082d565240b44a262251281683692650edc163af40b511cd02d422b21a14161340b44a25909a14521bee278375f68375d7d85fdf6831447208c59051498484c5b60a28a28a1b149b450984c74f20e7c5218bc930509c2613cc1cb84c71e7382a8f924264f2139190cdf59a4335d77d6e90c07c9a28e1e0ac547770d688be8ac8a88a8f3f36ef8a134450d8ac8a8a8c5f9a22b0db2c8be8dfd1e5921f2cfac90d1b59f627134dbad341a6dd4dbb4ba5decd := by decide +kernel
theorem a7 : Q 56 0x19c4fb7ef0ef22f651e358bb615e15edce098b8561bc23098a48af67586dc5f286ce6731426731190c8afb349ccdd99a4dd75d6db75a4dd34b7038484e4b05241725b0d64b21365915105b32d64262b3f314927909ca4c6672ceece6cc098a43e526d377949b6fdd99b6dd3426932d913e4223c11c82c24c265b026c84e322b21b64964575b21324870262b24c279099ce121314917569349faddf5ba9349fadd6fbb6e66ea2f7788af1f71f71f77789afdc4562b158ac5788add62b09a22b158ac562bfd8add62b717ca73f5d65347dd9fa41ff5109fbcb9bd277b752693727bae4f6db93dd74d1487f3971121bc11a22fb21888a8f2284d114362b22b2a314268ecc50db2c8bef243217a3cfbb3459b79f5149a4d36eba7d269b7536eba5db69b75577324927dc71b993893884c911921b7d86f121e3886f1b436133986ce649cc93984c9213fa41f27df7d09fbce36daf349b67dd49a4dd75e6db8dbb1b6d8b73149151151658a23c458452454454486284f115915114e7fb1426732591756cf24f3e92ca38db6bcd269b7526934dba9b75e6db8d9a4905c514516d14d788b0da2da48a28a2da2badf1161b45358a3ff16d147ae0b261118a6b16d4470f0fb08d9c95de37316d86dc446bb89aedd41a0dd75e605f := by decide +kernel
theorem a8 : Q 64 0x3c64af35eecd6cb35dccd76325fbb9ddaecb35da4b771391bdc4e2381913f76bb2990fee773747b8dd75269375d77bb6dd3477e3f192be426b51b0e1d0987c7199cb21315b399259c2b22fefdc2427310c56e2fca382326d85309929c5709e592484d26dbf74269309a4dd7786db74d17762b0c514d6cbf4584544544545dce284e562a22a22a24315463b45ca2fa8a28fbbb47946d479f513da4cf6ea4d27e377c6ebb7db6e9a0bb9924930e2293888ed2417082c5c7105e3682c26282c524164e3692a3f49f61c6d85c5f8c3884c521bcd26eba9349baebcdb71b3636931d927c464978231d923e330597405c15d6c84f10d909b3cb213679e45d9b3886cb2ce6732c84d9158ac8a1b152693f5a4fd6eb6fd27eb7786db999a2db0988c145c6436c1192ca228a2b3cf22b228a0b261b4909a2486d986d479c5986d1486234988dd49a4e06e94db69b34f6e8ec90f0463b23fc660b2e80b8ca8d9098aeb64278264323bb213179645d9b3886cb3cf399ccb2c8ac56450d8a9349faddf5badbf49fadde1b6e66e96c8df0b646786b15917e0b2b0e02e32136426cb22b21b6596437736426cdcd9098ac26130db2cfcd9158ac8a1b15269374fbae9fe9ba7d26e1775b6db74d := by decide +kernel
theorem a9 : Q 72 0x5dce132198938f249af184b2cb38b38f2c84f165964e64e3c9257f0d93e938f24ecfd67121b24364864379a4db3eea4d26e9775e6db79ba9b3416bb9245dc11fb092bb84c8cb3c88dbbec84df6c86f96496628e08c964984c09fbcbadbbf3927921fa56f84b24f24f31b71ba5ddadd6e36db75d8d80d36683ea497ab14925e822af56281a5f608ae90690697d822ac410da15a2bba491cd12a239a39a47d75af57abdf4ade89f7953d2b3a45158af5175af7d29faf5624dabd279c9b8dceee93ff47937726197c9bb8abfb64722557d6fba1db2391b704c5799c88ac5613c1315baf0a2b3cf2cf38868a2cbaf92a7a36faeb45c6e34dbb33d1a6dd4dbb3375360305aee4927b092bb8484e5b196597db21be5926d6427212c930911c2a3fb09e6730a7cfa53f84dacbae36e374bba4efd1c6dd75d8d80d3600f05aee4927b092239693232cb22b6437cb3686d990a6e4b2488e04c99ec27921924384346d96fb2366decd34d8dbb7b76366c6dbde52f293921b28f92e270da4c981945c9399273349119cdd25761be1e6f879b4992dbfcde6db4e49ccdcdb4db4e9b26661b09f0d261b777b8fdc7e7370be6f4673d186f867321b8fcd0d943f87a3cdba7c36e9f39a4c375b39a6dddee86ca0e134993fc3673f5e6e66da74d86c9ee732779ccd39939ce71b39937c9ae4cf39a6c866e35da3bf1e176c0bc2d8c7648f15dcf8d79978d62da3b23f8bc8ec98e2bb9f04f32f1ac5b4b613c5bd8b65b458a28aab16d49daedaea4d27637596db74d := by decide +kernel
theorem a10 : Q 80 0x201115d8820104010502205679028028643200cc28056223c8889114242624e40450504b1d60362225441402b5040db8f36e86c9be1b71fe6dd0d80cc4e61f90c2e60f303c35c2ffc2fbc24c265ac84cbde5e764271909acd90db24b2b32efbadd4f0464975e08c9e4264b25cf2613cce4aef09d9b249253771b8dd75b693777b8fdd75b6db74d028028805005100410a30140a00143200210a30151e43304689110a484c61426050ca25cf02a282259098c0502a6532821464c866171c2ec25c7cde8e175c3e03d494894b2c924895112a2d75c4ed7554944ea2a27565644a4a444a88568947344a2772a125bf49129144a1512894492234493c9cdc6da774e7a375d3980ce65b7d4948948944a49225444a8b5dab24b3aeaa9289d5944ea2a2704d129329298269944a0da25424b5e92250a8948a251289449cdc6da774e6e3f70fba730186ca0e5b11c823920b0930911cb632131591590db24dac84e733914909930584c85a7e4e709b45659223279219beb34866baefadd2180da66e2cfec597d6cb85d6a2f4d8278272e170af33850984e10f04e73826284e575cd2565d72c14267315c6e399bb3334a1fa399bb3377d60314b1f248bb86b44526122c151e5c5eddf142688a1b1491628e08c914984c24b0f3926de7d84da890c92526934dbae9f49a6dd4dbadb6ddecd := by decide +kernel
theorem a11 : Q 88 0x1577219be222e84c6e5b05479142688b852459cc333e17426621cd9ee6732d11fb094492636934dba9349a6dd4dbb1b6da6cd08800220502a282146002205002205a421460882fb800902a08508b0884422890c447950af50428f57a22149b47a8bad7a3d8e38e945f471d8ee4c062aee493170d628a4c828a28a286c526d142720a2930911c51a30992d35fb09b45fd92132798d9a69a69b1b75d763603c59a2d8e3311e61ad117486238b1517378ba362a27b14268f2c997f932be1732c8b8868baf72cf2284c26fb459443689ed267b7526934dba9b75c4edb4d9a0b327c118ecc8f1982cba02e0aa364262bad909e21b213642768ac8ace65909b213cce65964562b2286c571b8fd6efadd6dfd6fd6ef0deaf33345b64920a29309b65b0514a6284c517116414526136c09a3098284c278c26d14864da4f2bb353669a6a6dd4dbb730188cdc63f96e31bc676da02e327bc1314276e21e09b213e4c5fad15478509e09e75e679d857b32ce64514379c6e3699ad375a6e5799bb3375a60317c7249cc35a22e84c82ce4509a22e149170ba1213813c434767b99cc0984c57094492426934dba1349a6dd4dbbc36da6cd := by decide +kernel
theorem a12 : Q 96 0xb66c78492cb6cbc1490d92c84c935b2cb2c8acb2cb36b213154648a484c9e426b3259259e49d986ce6c84c5219a6b4cd99e8db7e839980cd35b7fa32d88e411c11c82c24c24471909b2131591590db2cb21315d7026490e08c584c279099ce3302648a4337d6690cdd1a4fd6832180da66a2f7788af1f71f71f77789afdc4562b158ac5788add62b09a38faeb158ac566bff79159add6673f5d65347df4d2fea3cfa437379b7b374693727a0dc9ee07727a0cd3455dc922ee08d114984aee222a3c88dbbe284d114362b2293fb119abe04d1d9c26130264f243353ce7d8cdbc924c6cd4d9ba349a6cd4da0e3603e4d55dce124fb31271b9938f2488d9659671671671b5909b2486c90d921b099269ff4d2e4fa4fbc93ce36daf335b3e6e8d268341bcdc0e433486e07028a20028c00201146100a0546c60762991c220507060504526d18531b880502a3c82d8a13088141c18141149b4614260506270351a96c602814105820b040228c082c02e171c2ec2e94bf470bb8301c33f8b17629ad11491495d8b6c151b18a68f445c18a4da29a1e78e187c91498488e167d1ddc2c793738bbf6136a255f25764aee36e375d293e8dd7636031219fc090444cde2008281187b004028643200cc281910485ff0054485091189449c890cee0902a2545091189604c0ac444a8828328206dc6e1f743651f0db8dd743603 := by decide +kernel
theorem a13 : Q 104 0x5dd8a88a29ad97e8b08a88a88a8bb9c509cac544544544862a8c76c36cb8bea28a3eeed1e51e51e7d44f669ecdd1a4fc683f19aedf019a682ee7092619893888ed659659c59c59c6d6426c921b2436488f1099223f49f495de3c92bbc6e70e3cc243799a69ba349a0d06f30190cd219a2d8e231151c35a22e8cc679e517178bbf6ca22a8f3399645c431427b964468da2da13918ad9451671ecd3d9bc349f0cdf1a0f860334d059b9e08c766df82c149d1982bad909e21b2136796426cf3c8ace659673399659158ac8ace34df5e8fd66f0eb7eb41f0c06d33416d8f8231db63e0b052746632a364262bad909e21b2131546c8ace659b6dcce659642788ac8ac8b7336e66facde1a4fd683b980c46696cdaf278e08e41492613190984dbbec84d96456436cb2c926cf8132798131584c264c260ae330914d37d66fade7ee1749fad06e0701b6fcdce279b0ee22f6e71ac37b6670af6e704c5cc938462314915edc93b30d921b158a130df3b336666bad27c341badc0eebd19a68efc7208e08e461c3bc7098c84d46ddf6426cb22b6728d90db22b51badbbf0264f3047a61188c909c159afe06e138266b6fcde1bf5f875b41a0f860334d := by decide +kernel
theorem a14 : Q 112 0x29cbe49258d114984f32d82a22a2286c566d1427399c922932169f94487099cbee336c7593c93c9a6a6cd34d4dba9b75d2e0399ba3b3dc87b461ee5b91c8c91909b3ca213c8e6594704c27827294e451c98870f704739d2c949dab35a66b4cd699a50749b6fd06d301ab6b48e6b1492495ad5855ad12856a8ac154154154139aac838aa1b5ea393af51cd7a8915fed13e90d43984d1cd2471f44a89f689428ab147347364deeb158936a3992237d9af67349fe937da0df61a77da0f40f609e170b03d6a2f4db0b85b5d723c1315e670b29c5e08f99cee613393d9c3f1ec57fbd25813119c1c5b4e62f26cccde4d27ba4f9366683e4075311c823925ac92613ccb632cb2736436c936b21390924911c11c0988c370984f30dfe7337bc26d813219adf734866939d26834190cc6d300fe35da2e176c0bc6b16c63b36f8aee7c6bccbc6b16d1db63c5518ed462bb9f04f32f1ac5b4b613c5bc3b2d96d1628a2aaf5a6da6da6e8d276341b2c0669be335eecd6cb35dccd6ddfb19bbddceed7659aed6c7eecdaee27f19b1c47bb5db73d777365ba3cd34dd1a4d068377b80cd345f1c84d6a3445d0917c688a8a8c509a22e159174d099887027b982324270262b8cc2704cd6df9bc349f0cd70ba0f860334d := by decide +kernel
theorem a15 : Q 120 0x1577249cc35a22e84c4459c8a13445c2b22e9a1213813c431427b982381309fb1984931b35366f0d269b3536838d80f93440222231041008020a04432c9f7c3220640006635642220a1311122284f224e41219448811094504b0a682644aa081b3736686c9ae1b777e6d061b019f5cf9f21f1cf7e7b782391b1e7af849849e9e326b3cf9e5d909b2cacd90db2cb213599e3dd6ea781324f0f0264f2130dece130e8e4f339393c661c5c924d34d35c0fa371fb8fd068370380cd34b677f849dde08c582936b8c9dbc96426c84c56456436cb2c8aa364261b713921366de45659659254673159b4509b229a6facdf5a0f4693f5a0e0ae036df9a0bb9924930e38938f249af1b993082e105e38e3c82c278e309273271e493b390cebe7327d27121c3b3f49c487090e12190de66b67cdd1a4d06837980de6690cdd4948951249244a889516d76a4ebaaa4a24965564915644a65328e6b22772a1275749488951244a8995112894493ca249099ccd6d39a7349b87d0673319cce9fac4a28a28924a2510aa6aceacb2138ceb217a8cd9833660aa411a9026a290e8e894ca25450511a8a121348ce5252284f2a5471f49952a8a06cd70f9a1b39f86eb6834186c07a92912a25924912a225444eacea4ebaaa4aac922aac92cac484d12994ca39a25424e6e994912a6e524ca89951128944a24e66b69cd39bbbdc3e833980c3650f := by decide +kernel
theorem a16 : Q 128 0x1047ab413c26b908b0930922386d11c8e08cb682f16114b6ab84176c2dcf8bb87cf16e649dfc9b9c118b09849cbe1eed70176c81922314464334d34a4e9341a0c86032d88c468279101f058498490e5b026c84c56456436c82d99cce503e8171486484c9e608e5a2316130987b39c05c09922314866b7dcd219a51f49a0d064301b4cd10082a03c4120082834298805000a19001008a3082093912201c12054488024a0c051112a284f2343da08502a82426c2686d2709b0a0c3603028028140048a82146028140000a19040228c1107af088140a890c12284d421160014449223208508b56b110acda117026ad63184d84d28ba4e141c26bec065b11c86b86b9058499191591590db2cdac84e43d38a49dbc9b9c969ac584c27987bb5c66d8eb279179219a69a4335d75d748603d59a3b3ff88cfef0463b3f7c160a4e8cc1546c84c575b213c436426c84ed1591766ce21b2c84d909e6732cb213158ac8ac8a69beb37d66f0d27eb41f0c06d3340a00a20005100040228c0515460510508804360114615d6110c888f21914fce11028308640d75d51180a1904956022b368d0f6080450282c866136137369384d85078301e6e7cb7373e23b6d218884f915d7827887826cf3ad44278279d7b66764427b328e4451437846688cd699a2336669399a0c4603 := by decide +kernel
theorem a17 : Q 136 0x5905905149b4526d16d8cc6e0a28acdb6c82924f309b662d184c26d9b324526d1486bb34a66bcddd74bba5331a6cdb4d664be396cb0527481345909a213159c8e662390dec84e04f9433b2139426138cc64e62c16634df59beb7604eefadd6d798ef66e93488bc4f3ad2637a68c9cf13ce42f8acc9846232630e13ccd99309398bc93ceccd34d75baf3775d66375ba9b35990472d91870ef1c27170b26b6798ca15f339925961e2ca73b8132717ccee04c96708c464c61a11e13932762c2669a6fedb5ffb75d77f6daf4d9a0b909931249e6127986d8cc671649e5926d64272124c09f2fb84f309b66cc9e71279c487ccecd35b3e6bcddd74bbad9f31a6cd4dbacc82396c82a3a411a33946d8ce47331114a70270870264b32409f36b9059b934d37935e6eef2e90cc62334e78b0f1f71f71f7778dbebcf17da13fd39bef121fa433984d1c7d799cd86c3423fbcb0d07efbb5fa5329fbefbefbcfaf37379a69aebaedf75dbedaf76fbad9f3442882dc118c000a854b63426b1a08c0ecb67ef028840a0b6aaac42a8a0bb4685b9e340982db2837028640a036aaac32a8acda332a30283eb81416d5058c06baea281daa1514656a6302cd059a0b34a5e9305a0d5603 := by decide +kernel
theorem a18 : Q 144 0x35a23151ef05da02cd78d62b28cfd911f88785645e59c5a41d1ff887827b9dc8b6b368ace6416c9cc5058a0bd69acb35966baebaeb2cc6d334547bc46d29a22e93162c66722a3bf0b9982932c9212431427398239cc11b0e4466099a69bfb77f66c09ddfd98d3668a2a228b694fd1614c54518e88a890c509c38c151151218b8b8c382fa8c47ddda3cce5129cf71669a6baee2ddc59aedf3194cd35db8bb4a76b2ede517e430990f9b4265309c6f17c88de7cf253e486e8f34d35d75ebeeb9fc07db345924e65a88ba4e45679e70b9982922c926218a139cc11cb672fb9119a066a6cd79bba9b3536eb89cc69b34768e746fa35e5aca33e332c68c79746517e3b59a2dca73b6427915ecf2ca29f944fb36b3cf399443e6598db21b737b39942bb2ca13d96566ce34d6d7b6bcd35d75d75b5e6334dc89796e447c160b9171909e1716284c36e27d6b3c8b68aca21c5b6d05e159151659651398ac8ac86cd37d6f4ff59aebbeb75b5e636df9b887b68763b1e75b890f6d082f7368a0b871cf63ce43f90d0ef8e7dec4870ecf1871c45b71e4a66eecd75d75dddb6bf766b7dcd := by decide +kernel
theorem a19 : Q 152 0xb7ab145145171161b799d8b6a2131529e294c5e45298b6e37316d16db4548f8a282c17088c5358a8c30c290f46c788b0da2b2e1b7111aecd5d9a69aebabb76e663b4d1528e2349fcb5982c14555c679145c58bc8a531790d90c5b59e6d159e451416cb3cb3c8a8b2cb289cc5679159e43669a9b37d66a6dd4dbadf731b4cd16490a72d445264298b199c8a93729a4bd11616662c52599273206490c509ce608e40c47ec853462ec98d9a69af3776366e2dd8d98ca668a92796b305828ba33c8a884c5e45298bce218b6b3cf22b385ccb228a8e659e51e4e62b22b38d3536efacd4dba9b75bee63699a123e2005a223103200800cc6ac8440acda056790c8159e432190b30c8cc36190c8b6814661b0ceacb3c8945098451011d46b19e40ac2235d59d5912c2c6ac815eac8ce1a6e6d22f9b3736ee6dd70f98c511c9241452613c8b6ce45e45c58a28a1b14509f327228a4c161309e63ace709b457593c93c90cd4d9a433536ea6dd2180c4668a90f8cc160a2aae33c8b6a213151e45e45d98a1b218a284f915914505b2cf2ca8c545964e62b368aeb6790df3cc8cd35366facd4dba9b75bee6369ba2d8c594545d62db85c2c151175b03d03142785645c131427a582b82ee51e6728f2ccb117da223344669a688cd4dbb03744603 := by decide +kernel
theorem a20 : Q 160 0x1b6d0ec76243c6bc710f6876e6d1710e1c73d890f267c86997173ef6243cee7c61c7116dc487bb37766b8d271389eedc6fbb34866b2231d9ad91d8b051de80b1deac5e59358a430d9af10d9b456531e286d30f886c82edb7339905b2731416282f1a6b7dcd6fb9ae349c4e26df731eacddb08dc5f3b86b960bb499daf8d7b9159db68ce4bfe11c21e35cb0329c66328b160b328cdb19aa3767a8d26a389b8dcc669b34d322f65de3593a3734c73d88792ee2e9308c462c61ccbb8ee726127316d2636eb34d35d693fdc4dd66375b8e366c8608f99dcb6461c3bc7098716c9ad9e63296fc3bcc92cb0f16539dc119243823cce1188c98c34afc27264ec5fecd34dfdb75ff6e389c4ff6e37c59b1185386b90547488e2c5e5935c6723998c8a5386b8cb8232599208c279390598d34d35e6e6bcdd271389bcdcc78b34e68bf517ee3ee3eeef1b7dc5e6c34b3fa737de243f4867376ba273f5e68b61b0d2bfeaed869579727e94ca7efbefbe90fd79bb7cd34d71a4ddbf1376fb8dddbf13799a28a88a894c5b5117d160a534796890c535a22c38c151298a6b44599382faf3479f5185321cf7166f8cd71a4f166e2e2708f3194cd := by decide +kernel
theorem a21 : Q 168 0x332f6deec596f3c5e7adc76d8ec4878278ec70ac562b11e09e385271e714f1c8fb8dcf1b71c4a6694cd999ae34994cd29c4de60317c78d6294f1af32f5b09ac873bc6bc13118b85773eccbd0e358a3bb1edb0a3bdb428a28b161161ccb35966b2cdf1a4ec7136598cd36722a3c94d17178ba368c14a707739153ce534efe174305d2c926218b038bb823843853f64466519a69aa349a8cd51c4e3663299b0d78d6294f1af32f5a490f1ae6479298bb6271ae4db41669a1311709149ccb743b2cd659be371d8e26cb319a69acd6533594ed65dbca71c86ed721f36eaca6ed78de2c878b79f2432990c86ef734d35c6e3807c4dcfe639d9a28b24e4535a22e905e59b1d8f0b9982e1649310c576bc21c11cb672c391199466f8cd51a4d466a8e27fb31f268eed4eba73e1ad91dd8c773963bd0363b4e3f2d37e536efb3ce4dbb3c86d35e439db26b66c763c3b4d3e6436ca63f3ebd9cca5bc371b652cec86f961bc69add76eb9a6b8dc71389b8dcc669badc6bd85c2eda1ced717c7b9d1bd6c243c6b14769a716db761436987db0ee144e62c22c3ac66d8e276335c693b1c4dc6e6334d := by decide +kernel
theorem a22 : Q 176 0x28aa7702eb40a2a9bc6180a05028146055630140a05028248141149b46142624000a015580451850980280a804502b001041140a0804518114166136134166c2938626ab3181455338175a05154be30805100a05181246100a05028248141149b46142600828008045185098001201142200301140a08045181141649743c2692692e38626498cd723919eed29dacbb44769ec27684c8613e6d09a8bc46a31184f951f25321db3b37b669a6b8dc7db41cec062295d49e208ca91c0b2d11951f881902c5d851b8883620161b40a00a000330a015c517882da22244509b44b0262401141412c503844251425762541402b51434d0da89c36686dc7138986cc6051543e3014550b8175a05ca0f028140a05191cc6028140000042146154605111222149b4414260220515042882a7fc0490a0768214642a2613618982cd85270c4ce6631d9ed187b3dc3da36e47231187b1584e0af23856ca39d7284e08e04e73027a5503c89ff8239a59293b5669a6eacdd59aebaebbab31888a7dc40c882338b02cb4322014441b10008ca23028002a140cc5188200020a095122284da1985310549412a0a0ca290d059b13df1272261b318a531651714ca78a62db8582a22eb4509e170ac8b826284f4b07705c4344a71768f30cb11f51c59a69a69b8b37169341a0f1603 := by decide +kernel
theorem a23 : Q 184 0x2b88281041408208388292f52492b5a4a24acf49258a8b14a2f52befb4239c7cd7feab1fd2b7fa357f555e1100014608804400092da2094208082008a002475a22805520502112ae8a0fe1ade2afe159d11a7c0dfaaee64938fb8e24e24e373c6d2437886f10de38e2430d84ce6ab7c493992233988c909e243f7df555fef24f38e36db8f36e36daf389b67dd41a0dd75e6ebcc06ef3351118aa6f14a62a97c5298b6e37316d84862db6c8d1118aaa714a62d8c5298b6e37316d16db4552b8a282c170da5b151861851c458458715d9abb34d35c6935dc4ee663b4d11aa7ca6a9729db73b6d91cef952790d43e43e4873bd594d3ef1bc590f16f3e486532190cd34d35c6e389c4dcfe639d9bb611e358b05da02cd78d62b2a3fd941f88785b593d8bcb38b547aa1f10f3b5f10f72c9ef562b39905ead9398a0b14179966b2cd659ae349c4e26cb31eacd82c90a70d688ba41717199c8aa7f445cccc58b999210e14f14c576bc65c11c29e2d87223328cd34d51a4d466a8e27fb31e2cd14544544544a62dbe8b0529a2a37445448629ae1c60a88a894c5c5cc9c17d4610d179faf347945e6539ee2cd34d71a4f1713c59b08f3194cd := by decide +kernel
theorem a24 : Q 192 0x940146030800028eed180ca820223010012102828e001113ee8ac3e1b5e2bfe163d11c3c03bab0c51404106030cc924924a289249451451248a8914b2256252fe1b437926cf24b0fe8dfc90ff92b07155ff249051498484c5b60a88a28a1b149b450984d5ef20a29309b628d1b6d84c9c84fd82bac26484c9e53deecf4dbbeb79fa6dd4dba1f701decd088088c1100522010403008200508ac2282014219408008a112eeca17e2bbe1d5e15fd6624781ef15772491114984aee5b054454450d8a4da2db2122930909c09a3099cf24f3cfb09b614c9e798db8d36e9d3f469b7536ec6c069b342200a02200d48888028009128414a02289ec2442460028a1095048e3684acf112deca15e2b9e1d1e2b7c6ee23f81e705aee4927b092bb84f30db196597db21be5926d6427cc8e456f92c9309e61efd84f3cc853e7d563c26df487cc8c9e798db75dd2edaf39fbf5e36db1b788de36034d9b4aab1050348495692091292512242892402452c52567809101259e1684f4ad747274577435f41cf4ab7 := by decide +kernel
theorem a25 : Q 200 0x687b1868b77006c48186000d95030c4c23008bdb01800481543e2ae1c55ab9277f148de28f5c904b8d8f600c30db1206100030540820c36d21308800b801800481542e2a25c55bf92777148ce28f3c90478d96ee00c30d8900000208019400632adbd440200202a83c54478ab4f256ce2917c51e39208708b00762d8c0140181041025006010404b04614b020251420a00254114d3a2887656be8ad1d12e7a23bf640fe2ad5e12b4f82c145b5c67916d2451451450d8acda284c56568e2db68a0b2493584c5459659e49299cc514261364261be62713f5bd3fd6832e3f4fd68310b98db7e68440440146180b4880002ca53106110404088c1140048e1188a015411408a1133eca1fe1d9e2cfe16fc76e277820f1db73c587b170b85845932cde6926464932cbe4449c234cbead0ee233afac9d63e3af13788c40e5b11c823920a4930911cb6322b22b21b64176b2139052498130993cda2c2613cfed62f0f67380bb604c91188c866b7dcd219a5b749a0d06430190cd := by decide +kernel
theorem a26 : Q 208 0x8a2c47005180a3522002803008209119400508a48b0162004508a3f6519f179f187f0bfe3f7153c05fd396d48206076549629076a41c34a7020828032828028d3480a3708c70bc707af05f703ef0c3740b7028b03028140140028201085c6b02a805025010400a2a1280a00054214ebb2bff6585ec9e7d92f7acc53ec82bf1af222edb4228b294f6da0b8592c262305558b6a73ed6139f7cf2fc979ed14bf20a7088088b68142200d4880614d620180410504049284a0280045089bf6516f17df0f1f0bbeb360fc04feb0c52294824c26199249249451249225448a49231448c3da4895894db86d15e49e1c92eb8f9c51e4889c960b88044581e208008020a046301c32caffc32032000330a015c5fb88b35f78889104803280963ac06c2504b0a682805717cea281b6ebe6db5e1b70386db79b6e386c06bdf5ebc8bcf9258d78f09309e61b577f238ca8d96566c86d926d6426bb75d7ce7984b2b5f26409a8c36e2f84c573c3da8d5af09b567fb5d3ae7c95cb93ca89dbae9176d7935f464df498f7db8e21f01ae3cd := by decide +kernel
theorem a27 : Q 216 0xc30440180202236c30308c00c36540180180008154be2b27c5653c26df14c8e28b5e10778ac9f924828a4c27916d82a3cf228a286c51427cc828a4c26d8a3161323af939c26d15d64f24f2e87743a6ddf5e8d36ea6dd6fb80da668a23924828a4c24472d828a28a286c566d1427273c8a2930909f22c2613cf2738cdb0264f22f2433536690cd4dba9b748603e4d0001d801100603003004b1a80301001801896b50361a8002a0295c247c325c2f7c1f5c189c0b3f5073846563f8c119588e00d4880614d630180c4b25ea29471ac6908440a2c08b029c4008d22293d91ec878bd787cf861f1ff8b1e037c223b63f814220518617608c805185358800182a04088c0546dd8490880403b015002a2291c168e78c7787c786172d8afe035c222c0c0a0500600100842eb40aa0140a00950400a2a028081600150451be8b03d9637a27bf44c1e88add90678ed8ce28a2e170b08a88b8562fe960b8588d8e230a305c4511a35d8aec4f119edd76607818abc460c7 := by decide +kernel
theorem a28 : Q 224 0x6cce71841861b6195058c36b44106186db4561100a00d82a0b006c00c00540aa77159fe2a51cb67ff1493e28c1c1611fcce7d36db02f429ed36ee411cd2c0e4924829399eecefe527e133fbf2497098bff908b8d99ce30440182a061b61958461001b6541600d801800a8154de2b35c566f96cfde2923c517b82c21e2b35e3305828aab8cf22dbcc8d9e42628a28bb314364314509f22b3c8a282d96427c8a8b2cb3ca253398acda2bad9e437c9a6a6cdf59a9b49a6db8edf731b4cd03b00762d8c6128c061a81a53588054460160a01822b08a083095412880540040b69e76526ecb33d93f3b265f2d8bbd9083e35e1db31f6db02f0a53db665e8bbda5da132582aac5b53bf6a4bd97ecb7e4caf68b9f907f8b6c660b0517190db2d444628a2db68a531718d8acdabb15914505b2c84d46ddf14268a2cb2cf3ce28b368b6e3c8bcaecd4d9a69a9b7536edccc653346184006c01036b44106186d840611001860a803003000102a99c56578a92784dce2993c516fc20f7 := by decide +kernel
theorem a29 : Q 232 0x10776c1db39f2387753474ac47916ef04734a53924d2c949cd4f6a3ead04fab69399fc95e417197eac28e1101116d180028a32a201853588001464101022b08a0240a11425016211102284547b29078d3f881f86772078c9e04ff5b8562fe1763a1c2b73f0b917a6151c74464ab6f82e22aed50fca3fda6ed2fe502e40718ff21372d88c46d279211188e345e0b093091190e322b22b21b64176b2139187e292b67248709b6d161309e7f6d1f87b39c05db026488c5e4866b7dcd219ae349a0d064301b4cd0000060080400281b218400222808eb52010010010151ee2a03c568ba266f15a0e28c5d90978440445b4608e006c2018535880601040608ac22820c109404004229fd9477c687c403c33396c61f024e2aee4683c8288ed1452612bb8dc145145143629368a139051498484e04d184c26db7d84da284c9e45e6366a6cd34d4dba9b7636634d9a2da29228a28a288edc4586d5d9228a28a2e22c368a131586e28a0b261118a6b15187d879279c4586db61b71e5766aecd34d75d5dbaf33194cd := by decide +kernel
theorem a30 : R 240 6 0xd8f630c06800c15036b44184584504191002c140064004004055538ad871529eca0dc52638a347642be2da2db696cd628a28a2e22c36da888c566f8a531594e294c5b71b98b6c36da2b25c514160b8426284c5461861e51e71161b4521c36e3caecd5d9a69aebabb76e663b4d1b339c6187768030540c36c32b08c32206d95a98036006002a0554f8ad7f15ade5b4178a4bf1467f530ab8c30440c30040446d860611801b6ca8036000200040aa9715aee2b59e13778a68f1466f0853cb6d4f145145171161b5773b44462b5bc5298ad6714a62db8dcc5b456478a282c17088c5358a8c30c2d5f46c788b0da2b2e1b7111aecd34d75d5dbb73319ada8f6f8ed29dacbb5773b747d8d90e535c3b2cd76da53587b89fc6d5711eeca6bb29aed96e8f34d35d75d75dee6334d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u3d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (s a0) (A (s a1) (s a2))) (A (A (s a3) (s a4)) (A (s a5) (s a6)))) (A (A (A (s a7) (s a8)) (A (s a9) (s a10))) (A (A (s a11) (s a12)) (A (s a13) (s a14))))) (A (A (A (A (s a15) (s a16)) (A (s a17) (s a18))) (A (A (s a19) (s a20)) (A (s a21) (s a22)))) (A (A (A (s a23) (s a24)) (A (s a25) (s a26))) (A (A (s a27) (s a28)) (A (s a29) (s a30))))))
end Cp10u3d2
namespace Cp10u3d1
def R := chunk B p10u3d1 p10u3d2 246 9
abbrev Q i w := R i 8 w = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u3d1 i n := chunkSafe Cp10u3d2.safe ok
theorem a0 : Q 0 0x88e87e1369a1b88e01d0bc4684e132188c8683e2391b4e5bda682e81ed399b4e07c47ebed88d01f93ff3f73ef21cefbf39f390cf7da719f337e73d73cf3c73bf699db9d7f3ebedf274e4339f21cecd34d3493d26834184f80ce5ce3e01ce1e01cdfe01e47e01cdde01cdbcd9e77e5bdf7e01fb66bf3be6ae69e68e67e66e65f10f47e64e63efbe69a69ba349a0d0705e0334d31730fe4c1d769b2ff5dc0397baee37cc6cbbf991a6e669b2e79996fdee6717ebb4d96bcccb3d3658e57e56f7b2af2a7e4a7ca5e6651f7b9dfbd943a6c9fd364ee4de9b4df6d364cf1b25f8d92bb8dc6eba49fa375d0970192391fc0391bc03917c03c8fc03913c03c4390fcefcb7befc0390b907cef9038ffc678fb8f78f3c43d1f8ef8eb8e7a4d26eba9349baeb6db6e9b68e3da37f6deed298dbdb00ef3b57635f6c8e073329ccca7dbb603df1ed4df6ed80f998d394fb6fce33e32e43f58c7db2de53eddec61d362fe9b17781c43bcc5bca7db4df6de73b89c4ea9dd41a0dd7423c03c59c57e01c55e01c53e01e47e01c51e01e21c4fc4dc4bdf7e01e3be03c49c47c45e33c43e03c41c3fc3de8fe3bdf7e271375d41a0dd76974b74d7b79df2d311a6c46f31190e77cc8c873b11c8c46d34db4df1da7738ef11c8c873b69c07f21de430e72186ff301e439db4c35de619f1b0c74d85fc6c2dd3615ef30a7e7b6439dbcdf7e29e17e79df5c27e0bc25db611f4b08707f9183bc8c1be460cf239dc8e21c17c15c13df7e03e7701e08e07efbe06f3b02f7df02701f0179dbef98cc6633180c06036d807d2c01cd := by decide +kernel
theorem a1 : Q 8 0x76c7f2546529cb6547488b2cb3ca8e468da2b4732ca2c9ed951e9633198c6ecf3ef3cc97dcb1ea5f7b4777e7357bdb17deca1ef630e19e04e2aee4922229309e65b054454450d8a4da284e42452613cc627464e79f6136c75c6d49d368de7ae69e9b27f4d883c6c31d36c3e294c594544a62da88be8b0a62a22a3cc0e462da88afb159d98b29ec509a32b0bc59c17d2990e468f2ccb39e7d5ff4716a3e9b4673cf3474db07a6c9dc5fc3fd3617eabb9924e3ee38938938dcf1b490de21bc4378e3890c361339b03e249cc911e3692a3c487efbeaffe36fabef8db6bcd43df1d13cebccbc9bc79de62def30a779af7db3b5e75dfb677ab5d7b6778b5cfb676535c7b676438a7b676235bf29adb94edb9da439ddb01f3b5afe569c86b3e43e4873bd5acb94d63e378b21cef16b0ef3e4873b29abf90e76439d9a69a6b8d271389c5398e33d5dd5bd59e4de01e47e7714f00eabeaaea9f26ea8ea7f00f14ea6f26ea5ea4ea3f14ea2ea1f26f14ea0f14f14e69a69ae349c4e270be6334db53fed9db4ed4dda53b6e76a6fb76c8c4734ed34f729a77b4d39ca743f6f6ee714f6f6d369be537e781f69a6d35ed80f29ded369b4da6788d31df1ca69bed94df7d37dbb9cecd34d35d76a9dd9e731a5fc03a5bc03a57c03c8fcee29d29e01d27d25e87d23d21e01d1ffb743e8ee8de8ce8be8ae89f30f14f43f14f14e69a69aebaebafae6334d := by decide +kernel
theorem a2 : Q 16 0x665edbddad65e3b6c763b165e09e3916d6f8ec79ca3149c763ce29a3ee38e373c6d29ae394d2bd09cdfcbdc8bca636e5374779833e73f3db9bcb7397c676da02e675eb710f04d9e75acf3ced9d799e761584f6659cc8a286f2dfabbb4dc9da69eed34179990fccc4fda60bfaddb0b85b75b8e87681e16db71dde657628a2b16dce3f6b8bb38515915a28b3cee45b51e7144a6ade534ef40f36f4d97394dc3ca626e9b057ce0f2dcdff11db690c44f7adc43d6b3ceb45c2db6eccec8ecca3911450de5b756769b7bb4d39da66cf332df99897b4c13f40f6c2e1427ad45e9b6170b6e098af33a50984e684b3a2339ca39c93c9cc5e555d3693fc9ffa6cb1f96ef99893f208edcedbe8cadaed9ed8e8db2b5fa32a36b5ba3111584dabda9d1b651584c5688ac56ca22b69f21c67caa38d2f284e50984e0ad99e4acbae592b0bb03cab4ea9e9be92ed1ed0e7ee7de57e56e34e23e1de07f99fe467796c66fdb684cc13c139b6d99d9d79464aee04f0ad99f72432666455993967d51df9d23df9d97df9cf9cabc81df9c67c39c0dcb62390472414926121396c6456456436c936b2139052604c262c2613cc65711b279ce1368bfb21a9fc0fa4390cf7ca9c7fc65c45c861be43647 := by decide +kernel
theorem a3 : R 24 4 0x35b68ecf7b6d817853de72fd6e6ffccbc6b05bdbeb45e73d7eb704f32f1ac16f6fadcdcfb16cb787628aabd6af3da9ff6bd3a239cb98b923da2cef6e10e7b77fb4a76b2ed11da7b79fb5e5d966b7b7b606dbe2367f1188d96c7ebb29dced9daefbc7bc3a1f9c798791f8e38afcec1fc767b3dbbfc46d3de75f4723246672c84f2399651d2b5fc8cdf047304e529bbbbb7ce628e04e04f4b25276ad75da697ed343769bb398391b8df8abb4c1df14f675fc2db6fba0bb0b85b704c5799c2ca284f3abcd0566588b3ce51ce51e7d4716b9e9b4b742f3874d97fa6dd3ef629e9b06f = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u3d1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (s a0) (s a1)) (A (s a2) (s a3)))
end Cp10u3d1
namespace Cp10u3d0
def R := chunk B p10u3d0 p10u3d1 28 8
abbrev Q i w := R i 8 w = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u3d0 i n := chunkSafe Cp10u3d1.safe ok
theorem a0 : R 0 1 0x37c6bc8c67c8c63c8c5fc8e772336e2dc578a721e4fd0fc8c4f89721e23c4393f21e1fc3b86f0cfdb0be15c2784707e0dc1782703e05c07807 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u3d0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp10u3d0
theorem close10u3 : ¬Possible full target (MorningSuffix.rootState 10 3) := Cp10u3d0.safe 0 _ (by decide +kernel)
namespace Cp11u2d7
def R := chunk B p11u2d7 (fun _ => none) 0 7
abbrev Q i w := R i 8 w = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d7 i n := chunkSafe noNext ok
theorem a0 : Q 0 0x33570cf12c9633198cc67a8cd55555466a8cd5555575ade76b7436dd0c67a8cd55555466a8cd5555575 := by decide +kernel
theorem a1 : R 8 7 0x4b1992c66aaaaab95549633258cd5555572a15546180033007600c0760025eba8258cf5d55542b95 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d7 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (s a0) (s a1))
end Cp11u2d7
namespace Cp11u2d6
def R := chunk B p11u2d6 p11u2d7 15 8
abbrev Q i w := R i 8 w = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d6 i n := chunkSafe Cp11u2d7.safe ok
theorem a0 : Q 0 0x7d7500f86a003ebb5d497950aea4b3183192c966325aa4b070381041041 := by decide +kernel
theorem a1 : Q 8 0x3303f43add0db64de86a8cc1541041041041040baa0aa08208208203d505504104105554102e0aa08203c10410411bedb00aaae19820e041041055540392c060c64b := by decide +kernel
theorem a2 : Q 16 0xfba09cd74c66827d75adea3504ead6c6258275456c2aa800020800823004603ee9b431beed0c0f9aed6cd6dd0c0fbb43add0db743 := by decide +kernel
theorem a3 : Q 24 0xa8cc1541041041041041baa0aa0820820820bd554106e0aa0820bc1041041055c080010410705410400410705466080010096c1070541040008045041c356dea37f5 := by decide +kernel
theorem a4 : Q 32 0x12f503eed6cd6d9a0303eed6e86db26f435466a854104004004b6082082081700aa0aa150410080082082080f00aa33542a0820020025b041041b8042a0aa150410080082082f00805b00087542a5b0050080450082d820106e016c0142a152d8005040228040a0804178 := by decide +kernel
theorem a5 : Q 40 0xc0100e008208215180230070208208470a820b0a96f50aaaaaa0fc2aa82f004025b041c150423aa0a2d5549633daea15555549611f2a0ec0e0712c67b5541542aaaa4b07f81c3b072b81d81041041070070041b92f6076072b8105160820820838028b0082f := by decide +kernel
theorem a6 : Q 48 0x2a08208208c0804002edaea3b006c08008a01008075041070ec1040021c6d75006c08008a0b04023b008cc100800823b00ea0820823b0550550411d8208201000180000041000230 := by decide +kernel
theorem a7 : Q 56 0x618007000504100618020e576c3b576076c3b0083810083b000618007000504100105b000ed5ca8041601008380070013c00aa2c2a0b0008725ed42b8005b570072bb61dabb03b61d8041d810080280000150a8028000008201 := by decide +kernel
theorem a8 : Q 64 0x30c0602b7a804f8603356b609d500000760019803b1a8180ec0000ed5ca8040201070008000c3000b001c0118104600b6001dab95000201008380040000cc0c001a80a8c00000cc0c3500960278 := by decide +kernel
theorem a9 : Q 72 0x5410cea92c664b555572aaaa19c1041041041c0aa085f542a30555542f82082082c600aa3305504104104104106ea82a82082082082f541541041041000cc0c0057000200c30 := by decide +kernel
theorem a10 : Q 80 0x2780012f5d412c02592c020e1803b0041042f8200140000542aaed8960838104104104108e0aa086719aa4b1992d555555507eaaa33d41041c0820824b5433ed89608217c1c0820820a2c15550cf81041041070208381 := by decide +kernel
theorem a11 : Q 88 0x54660800820838000004b25ea001801897b503504b0027825eba8258013c02d92c97a800b60820020b000a08670004f0012c6a0004bd7504b013c005b25aba800145804160105800505160009e097aea096004f0012f500087258d401b504b := by decide +kernel
theorem a12 : Q 96 0x15db12c1070208208208211c105504378cd5258cc96aaaaaaa83f5555467a82083b02082092d50dfb62582085fc0e0410410516082aaa1bf020820820e04107020aa086f54963325aaaab955555437820820820838104009e0004bd7504b := by decide +kernel
theorem a13 : Q 104 0x36a060000400012f500600625ed40d40002ba8000a097aea0964b25e04107020804020804004bd400096aea000002592f5000a0820020014100002825aa4b2585410402010416010410de08 := by decide +kernel
theorem a14 : R 112 5 0x4bd40d4960d015c38c3ba80f574d74d00e1dc3be0efb501df0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d6 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (s a0) (A (s a1) (s a2))) (A (A (s a3) (s a4)) (A (s a5) (s a6)))) (A (A (A (s a7) (s a8)) (A (s a9) (s a10))) (A (A (s a11) (s a12)) (A (s a13) (s a14)))))
end Cp11u2d6
namespace Cp11u2d5
def R := chunk B p11u2d5 p11u2d6 117 8
abbrev Q i w := R i 8 w = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d5 i n := chunkSafe Cp11u2d6.safe ok
theorem a0 : Q 0 0x20807555541c0e041041041541055a69041041041c08386b81c0004055555514ab8020e1a80080082082015410a8541000208208072a092c12e91b53a9a40a45288a41869a69a42aaaa1502914aa15555008348041040 := by decide +kernel
theorem a1 : Q 8 0xaa0820aa08208201041041060335198233d79633d69a403930cc4a33134e24c44990930d22901e3319aa33570cd53192c0cc1540798e9a403d2aab4d34d34d229a4520aa0ab4820c06020820aa082ad208208208208208201041a4100820806906900e0aa4b070381041 := by decide +kernel
theorem a2 : Q 16 0x11982a82630aaaaaa15d95c0ea331a8c152daaaaaaaba817d46a63d496082083aaa090550aea4180116910022ab1555506904157580830180820d2a8201155041d551a83802282300450410410415410a8201169042a0c00a20c041041575555a55a55569a69a69a41055040b98c52ad215d4d201e9a60a51a4028c14a34d329a69 := by decide +kernel
theorem a3 : Q 24 0xa300012c97a8a511a230808ca40a4008d201c2aaaa15815d4d2a8551a5514c555541541055a69060301041041041a6904104104104106080aa082ad34820820820eba89aeba8ccc7a817d46bcb575003f5d41569055a69041c0e041041049d550ae041d5504c615570d460aabb6 := by decide +kernel
theorem a4 : Q 32 0x52a82011482a8040201008001008200ec00000a80a80053b5db5d413edaaa4bd950aebae19aba8cc1392f41b0201d60806633030c35035888da8cc138cc97950aebaf2c0fab95572aaea4bcaaa1555554c60e03e4b02031800003e632580f := by decide +kernel
theorem a5 : Q 40 0x84780dc97200c18c42583ac100473192c1792c0600b92c018001104b035000c012c00350a80700700010302aaaa83707f9500bf50403f575d66ba820dc178cc1c4eb2424d24c44988d30988c2fbc9c1c469989a6228d34cca8 := by decide +kernel
theorem a6 : Q 48 0x180006cae005006c15c0b036002a00546b5354154109ea82ab54154160aa0b5555551d83abb704104114166b04114107020abb0c03b7002a8b0a82c0195195c0b00b633da85400ae0a8381c082a8cc0cc1040208208208263041041c08208208213d50550516aaaaaaa82330410082082082098c10410516a8213d5072b2906957520820ab882ad34aa11d5541feaa92c060c64b070541c15015015055555 := by decide +kernel
theorem a7 : Q 56 0x820d2082082082ab0410402a8201549a6900c2082010410410ae33198198cd581e336d8198cf60550af03e9a696daaaca61a69a69129a7530d3482a820ab4820804104104107020e041041a41001141055601076041a60208305c0830820aa3319ea33d423ab95da8d46609c1576a352580c01f198ccc78678663b := by decide +kernel
theorem a8 : Q 64 0xab482082ad2082082082082082087704145820820d34d3482082082082082086f04145820820d34d208208208208208208301141041069a690410410410410410ce082082a877041a550df4d348208208219c10410410be082aa2c106955174d34820822820820820820820820d3482083010410703082082a820aa4d20820820820820aac1041045 := by decide +kernel
theorem a9 : Q 72 0x12ea88f54d55d34d5607aaeab4312e21dda19b430aeed0d512e1fe866d0e07ba83a188711e6bb43ad9adba187f1988f36875b35b719e86a8cf510e1fc1041041041a1d0e9add343a5b74c67a68608209b43ad9adb8cf43199b43ad9adb8cf43 := by decide +kernel
theorem a10 : Q 80 0x14ea92c5baa2b6150a92c115e29c2b4e34d349229855a4528d34d6c914c24d20034e34d227c9069c690ad3485456c2a155496a8ad8542a009f040001001046008c009f000008200208c01181041069a41041041041041c0820c208208229a52648100041841041001c08a0830c := by decide +kernel
theorem a11 : Q 88 0x2a2fc00fe0d14e6bae98cd0550402aab480410400450410410ee0022820104114ab480400450410410de002282010411480400702082086700114100aa0805555500820820020828b04145800804104504145c04104114aaa804104100104145820a2c004020822820cae02082088a8901040808381828101041041c0832b82bf51a8b7d6b635 := by decide +kernel
theorem a12 : Q 96 0x118f9b734d03c6060d463c0fd5b7a857d75d45f8cf5546a25c66e8ccd199aeba33318ccd05504156904100820820820e041c083aaa1504d54d05d05d04c609aaaa0aaa83aea3355504d54d05d05d04c609ba8bfd7511e6ba2dcd74c6692c5f88774d15e6ba05dd := by decide +kernel
theorem a13 : Q 104 0x2a00108180201040df8080410551ce082052a8dfd48070391040074041070001600a98008044221001306840058300b08301035e10610402c084000804420420130684084180584180819f083082082a8d7041008a5519f4d21500e074201801d0028820e008180440c0100808801154400e86083000e00aa082002a9348a4100820800a30104100818ea8ca8cae6d8d5555555556078cae555 := by decide +kernel
theorem a14 : Q 112 0x28028001008a004422291110041002291720e011ee00a00a00c01000446100100008a8880184020804114d34800004504107220c14104338140140008045000445222200820045e9804338041548f820800d2a917a6914820820a2083d300146020823bc0200a00a890f0050080450114483801154444038414408c008ef0082a8ff07034aa3de9a690418410450410ce0820820823bc000000020000b001008041039e0201 := by decide +kernel
theorem a15 : Q 120 0xa00a00c01000446100100008a8c00c201041069a690410410410410410ce082282ad2080415452290403002282092f0411ce0105160821dc0208201a69148a44008249c1046f80414582086f008208069a45220041040201043380415497820800aaa927a550a820104005180820e041042f804020aa8b07034aa8ba69a4106104114104104104107020814005b088040228028011a4444014402c008a47c878047f8 := by decide +kernel
theorem a16 : Q 128 0xec0006609180840260d0804c44908d20918984925ea4ff512ee9a68c774d0193712ee9b4381eea0e864fc97a88f35dad9adb34064dc08f35dad9adb8cf43549fe0a80fe6d6cd6dba680c9609f937d408774dad9adb7406002d804dc00000ffad0f5adeb43d5b719e33eb43 := by decide +kernel
theorem a17 : Q 136 0x752ee082096706904100d20eaa82c604698600e040208209571a96f0415702a82a8208259d5a4106946954104160820b00828b4594f04022820c20aa59c0a5505880e0402014410656350582082c1041055041921a6030980c06422032b45947820a4b2be08255f14f04195820aa0ab4cae5651d50691d834d348208a0832b00cac023bc0840030000c00000040008c01021000180000001001180c06000a0e040002a20180384130005070 := by decide +kernel
theorem a18 : Q 144 0x2d80076ae54038604020820145814d87a62a0c57610182083497f0698403b557004000820820003505fc095810820002902905de52001830016a803505fc000100105bc1040030600040001608058041678080060c00580350001800402c10400306005400210400402e02003497700d308076aa82c600e04004104104af8 := by decide +kernel
theorem a19 : Q 152 0x44001db8198d4000230014a267e0469105265c0208201008a6933e291480081002882082098f008d4760823b04107020ab25265e684cc0e8242098f441040a00a00c01000446100100008a20061000000040040008341870830e876901800054420000c3aa00549c0023126523000c380001800000000018000461b6076076070381caec0e57020cac10700403802ab := by decide +kernel
theorem a20 : Q 160 0x2102a600541200840849848c0130230ab019f8498490000a809302084000103a601040c21041a466a8198a4082956954cf8a55148a6935e291a8ec104760820e041564a4d7cd09981d0484131f01041d0814014018020008a384440100008a8c00c200002a05c702084000103a60820820544d3803004001db8daea00c000450582011d8028a69c0446008002230800d010011618011d8 := by decide +kernel
theorem a21 : Q 168 0x7601600cc1234368844201309184ac424e908461a41234369309200030020c0018044020c006180200030020c0018044020c001005032b8019bb71a8572a15029b53498a68ae82c060076e36ba803604160020105b361361e996dd84060500544db8028c01000176d751d803600022804020003ba9a4c02c019826103b84db884420130984222195f4c424e0e43482611a134e4c24c20000000010aa00182a095419f562a15 := by decide +kernel
theorem a22 : Q 176 0x420000014000004000839e01021000006000028a40a41c7004200000000000a29001028073c0180040201c70016e90690051402281410082c002828b00820e041a6995ca6020e04104137f010410657002084402d80150a801102000046910484408ab2b0082080402290a8a40040801d30136008a0104137e0100820e041a6995ca6020e04104137e0820832b801 := by decide +kernel
theorem a23 : Q 184 0x301b1df002a15011002a8b12100522098008ab80140180040200a004691001440280082c002828b005005000201002205220020024200141958070ecebe076c0ec0e576c3b5760760083b0201db1d7c0e3b6070395db2bb03b61d8041d810080000330491a1b40840260461009908461a44f824686d055041055041041041c08200000140840000005200040a01 := by decide +kernel
theorem a24 : Q 192 0x396002c01982611a1b40840260d08c182642118693de098498403de00c3000618003003a608200201ef006180c3000220e002208200211180c06d7503046618423008ca40a6100523b0300881802010110022a880600c22083000e011180a36c30308c06028d95006d80070001c11c2ed817b2279f6851c4d688a2e275f0d8f38088040202200455100308820380070 := by decide +kernel
theorem a25 : Q 200 0x840000198180000040c300076002c019824686d021009834225609908461a41234369309200000c3000054012b0060c5380a4ff8a4024500807fc0186000c300060074c104018600807fc0186030c00088380088208030c01d81c0ec0ed81c0d28b576576c15076441c71af220107627dc107107038767df03b6076072bb61dabb03b0041c08041db6c7df038ed81c0e576caec0ed87601070201076 := by decide +kernel
theorem a26 : Q 208 0x18600002154000434e008d4824118003b001600cc123436810804c1a112b04c84230d2091a1b498490076002c019824686d021009834225609908461a41234369309204200030000198030000d40035006186a020f000c00033006000035002a3054041e0003b006601030006600000d4054601038002201c18040a054c019aa3220500820b028a080422c53be08a08088000c30000540029c011a9048230 := by decide +kernel
theorem a27 : Q 216 0x301b6ca82c0446028db6ca82c6036c02a005401cb001600cc010804c1a118304c84230d20984686d261261470bb605ec8a27da1461445171c016016022f0066091a144e25609908c0b010f930230a17a41211709e7261240006180841209c30087c0a7014c14e180087c0030c0000420220e008c08230030006572a00da6c2100228a17980570011540d90b8088030201011002a20001104070008 := by decide +kernel
theorem a28 : Q 224 0x30006572a064401a600608c002b8008aa06180c06ca8088c051b61a42301a6015002a0000b0090481800066060022f035d401a8186000006600a00083c01a80013001d82050072c0011fe1800042a800086b780230a704823000048e0904e180011fa37c30c056f502bf0c30cf0cf2370151982c67a920670aa3357519d6c9033875c29c0233058cc904660b0072c000b0066001cb0002c0198048a001a8030c15 := by decide +kernel
theorem a29 : Q 232 0x41552f8381a554af4d34820c20822820a4f0410410411de05006001008028011a44005100a0020b000a0a2c014014000804008814880080090800506560041e00180006600c00006a005460a8091c0058000cc0c00000200c30011f8186006180180adea05b8c30551baa3319ab5b16eaaa11180c06d7503046618423008ca40a40148 := by decide +kernel
theorem a30 : Q 240 0x41075330201041041061008a0e04180e06954f81a547e0496aa7fdb12c1053782082082082095f04125aa70410543820e0690690496aa7f98107020820e070208208208255c125a9f0415702082a82a82a1d505552f4834d20a2d504145805160a2d1653c100a5f04151e0aaa1f2ba9553bec08299c104104107020832b04969fc1053b820820820aa0d32ba55a69a6905504100cac195caca382014ae4b4de08299c1041041055069a55a69a6904104195804507020114106104107530104020e04104149e01061 := by decide +kernel
theorem a31 : Q 248 0xcb1cef802854654057e0055161505801db92c6a15c002dab8034ab7180200c4b25e0301803b600ec010414de010082adc100102900104400ec01d80208299c100820004b00400ed00228208202af006001008071c005ba41a401450450082c002828b00aa08208055a55a40208208008a0828b041047f8008a08208208208a6956900820022820a2c10411ee00228208208208229549008208101041828101041041045 := by decide +kernel
theorem a32 : Q 256 0xa00009635000c00c4b9a8d412c0a00a00141008011029100144088121000a0cac0000a0059e012c6a0008801125d3a8d412c0a8ae7000201002ef00b64b25ea000400082c002829fc01455ce00a0100801102910008c0400416001414ee010402592c400c0082080b7c55ae02cf0012c6a00a4400532b12112100234cac0c06c77c002ab95032200551624229d0c130011570 := by decide +kernel
theorem a33 : Q 264 0x57e012c6a00140005000a4b575006a096054573800b6080400c1c02d92c97a8028042af0012de0014153e00a016c00edd50a8088557f8811088a441016c0554b804964b14d202b4c148b48229169a69017b8ab9c603018964bd4528ab7908c0232902984008d2a3c01455ce00c0020100508d22002846028b0012ce0014150e01549629a40a46c0830022d208041a6900001100503000004ba75000c012c6a3504b := by decide +kernel
theorem a34 : Q 272 0x4107530104020e04104020c20820aa8b07034aa8ba69a41061041141041041041070208140140008040088148800800908005065600a00c00201005002348800a2014004160014145802803000804014008d220028b00b0020b000a0a2c00bdc00002592f5000c00c4bda8d412c0000c012c6a0018018004b575006006a09605180c062592f501146d002348800a20140a4bb8005a5538 := by decide +kernel
theorem a35 : Q 280 0xaa08208055a5554020820800820a2c1041458008208208208a08208208a6955500820020828b0410516002082082082282083a998100820820c201070208301c0d2cff034b27c092d562fb625820a6fc08208208208257c104125b3f041058f820e0690690496ab1798107020820e060208208208255c10496cdc1055c0820aa0aa0b1f5415597d2ad34828b54105160145828b4594f04028b04145820b2705563f95d4aac3f60414cf8104104107020832b04125b1704161e082082082a834cae9569a69a4154104032b06568b28e0805160832b := by decide +kernel
theorem a36 : Q 288 0x1a5a3ab802096ae2592c960e00820139e0820104b78041059b80402a8cc10a8555042a0aff0aaa08a440ac0a96d5559785412c168f9504964b2592e9a69a55b8da9d4ca6534d308a6984534d2c9c520105a3aa0805514805504145c00a2c1008259c02082c7c100aa4b14d20523604180116904020d34806968f802096ae2592c97802010402082c02082c5c020105a38201148a42a0c008041058041058782010402592c400c008208 := by decide +kernel
theorem a37 : Q 296 0x280d7c00312f500004b25ea00180a0545ab80010080002592f500021a780080050401cb001600cc121afc2d5c084026046112b04c84230d202b786d261241046008a00c00800300c36070200a00a00040200029100102204000a0802100005800069e00001001180204200001600000008008c01ca838964b25d3b5385201801801155a453497700d34b3f148 := by decide +kernel
theorem a38 : Q 304 0x1078000c072c0033006039606606a060a8c35000140000c072c0198004200ce0035015180083c0000000cc0c001a80a8c0040e00033000a98033540c00030d4025858e0040e00000000cc0c35009615f8c0834b6704020964b25e040c01c0804020804000004b0d9c0005200958025629c2904d215bd229180005000088180c001a9d400012c6a00 := by decide +kernel
theorem a39 : Q 312 0x501bb80000312f5000c00c4bda8006a0040e002c019821bbc36800b0098118460c132108c348243478573930920838022804bc20801070208a08010380002c0198800ec0000006600d402585be02070002c019821b7a20044138300514222484228d22095a2b5e2248081c0007600000198186a0025859e0101078000ec0198040c072c0198004200ce0035015180c06c00aae5404400aa2c48452888260022a8 := by decide +kernel
theorem a40 : Q 320 0xe58001600cc1203770020f004200ce0180035009617b800018018964bd400ddc0c00c00c4b25ea012daf8d40d406ee28180c4b25ea2945b3b571a423008ca40a61002348028030181541011d4a220034040061002208028000040200011a4400680a2c004160014100ab8534e1b000830020e00d20ea41169000140002200c060000353a8006009635000d40081c0007600000198186a002585de01 := by decide +kernel
theorem a41 : Q 328 0x1041c0c008c0020404182e030083c0000000198030006a00546100180000c4bd400300300312c97a8030006a00440140180000caea00000c012c6a00c001a8010380076000001980dfc6a0025860e010050000312f5003770006fe0044964bd40035005180c062592f501146d002348800a288050292fe00169000000200001008217fc040 := by decide +kernel
theorem a42 : Q 336 0x1a804bd7501038341a1d0eea0373faea6ba6ba683f72ee7f034d75d341bb8fd439fd5d34d75d05ee1dc7b9707387d410e5f69aea0b8f70e33049d74909349311266a61311849c1c46984d389861a6980e := by decide +kernel
theorem a43 : Q 344 0x55555c0820e04104104da5d05d04d042782682d8000a01c18040a00a02aa8c88008208141008c2822820004bd40d4074e0825834247068743ba80c978964b25e73e4b55527e2fc3a11f8343a0d08e03d49b8bf751b9aeba6334000960004bd40d700683422f0e30eea0319e19e2592c1c0e040381041041a10f871841876901800025ea06a3500d083c1a1d0eea03 := by decide +kernel
theorem a44 : R 352 4 0x97a800074e0004b068718343a1dd406300881802010110022a880600e86083000e0300881802010110022a8801d0c106001c016c000500e0c0205005015540ec5001041028206141141 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4)))) (A (A (s a5) (A (s a6) (s a7))) (A (s a8) (A (s a9) (s a10))))) (A (A (A (s a11) (s a12)) (A (s a13) (A (s a14) (s a15)))) (A (A (s a16) (A (s a17) (s a18))) (A (s a19) (A (s a20) (s a21)))))) (A (A (A (A (s a22) (s a23)) (A (s a24) (A (s a25) (s a26)))) (A (A (s a27) (A (s a28) (s a29))) (A (s a30) (A (s a31) (s a32))))) (A (A (A (s a33) (A (s a34) (s a35))) (A (s a36) (A (s a37) (s a38)))) (A (A (s a39) (A (s a40) (s a41))) (A (s a42) (A (s a43) (s a44)))))))
end Cp11u2d5
namespace Cp11u2d4
def R := chunk B p11u2d4 p11u2d5 356 9
abbrev Q i w := R i 8 w = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d4 i n := chunkSafe Cp11u2d5.safe ok
theorem a0 : Q 0 0xa6901759034849041649240248b091096292415558281408381141041052f52590a92492c9148242a45441255aad2ad0b4aa603924924125124801c25924894a2492d4a072d484bd49209240248b0a244a482442894412486d96cae576155cae49007a594492496512091aa22524b12b2c25005180c20000a3bb46032a08088c040044610510003885719482e2c6020a0418a24a24924a249449409638842d290348a524824b2092007480491a962950d0 := by decide +kernel
theorem a1 : Q 8 0x358628a028126120a4924924930d4514512494514412b8828140a041041c4149249256b4930d249258a885516290ab15b2d95caec8ab876ae4805d65340d2c05497ab2894094aa544a096256595556392055092ad2482495ac289129248041221229628249057104101f05020e20e04104158349245ac9249235658a490a914b109638ac50aaa02fd4a0170690a82abca824b04ba41c36a4155ea70208008a5114838d34d34855502f050290396008a8140aa0aad6092056381c140502800405555550a813828104107022820820a4900fac8549249648a58848548a8504b1c56285 := by decide +kernel
theorem a2 : Q 16 0x4b047069458280fc140d20d20a61a4924924c35130d4492498698682037a55588281a52b5a4924c34ad692b5a4924920926184aaa0a0554924a2492090482a690552924928924930d24920904ae20a04105020820e20a4bd4924ad692480dd24962962962962a954c0724924924a2492c9244a5125924958628a020830cc814924945124925144a289448a48a2564b292955620a069092ad24122524485124c3492091414a82452492 := by decide +kernel
theorem a3 : Q 24 0x294a900a48240248281209401201d2aac4154840a44a4124894912144122904122124914952814a52924928930d24930d049241251009040834aaa82a82082082aaa098d549248119a25504c6896aaa15542b4833820820820820e20e20aa0820820aa0de098d5a69047069055069071071045071071041141c69a419c1495292480fd249205f4902ba4813d2482415281a5249248249249054aab10520694ad692495ad256b492498680482 := by decide +kernel
theorem a4 : Q 32 0x833590eb019a8cc119ea33d52492198528cd12f5c30d7590190c07706904904906180cd46608cf5e58cf5a6904726198946626926128c84986914eb0c20ef1034a2c124124149249249203f5145144b14914a2882d619218a204984829249249289249261a8944a2086200a06200041404a002404105288830c095412a18a531b5418ac66b0c40a80a0502482924924924c35145144b14a28a050294aab140d21255a48244a512242406e92412292c52492a5520aa52892494480dd2092412512512 := by decide +kernel
theorem a5 : Q 40 0x1509f05020820820e208a814920974918d4a9047a4962a2471b5285229448e36ce962a2c5638d34843a05034849049048a407e9240fe8245058a09149248106d6082810424ab492ac21524c3482492085414a8215249255560a05020820aac1c814bd4924ab59225249448aacd6930d4a9448aac0695ad44ab4ab55d2aac4140d21255a4824485124c3492091414a8245249229254aab10503484956920912924c3492091414a8245249020ac4104104248244a48249052a0a54924a95563483484956904894a2448498692414a82452492 := by decide +kernel
theorem a6 : Q 48 0x5556a8cc2fd54a82a82ab572557a9258a4abc4c6b24ab4924ab52a4c342a514aab81a56b5122d22d160828104038157149240a04155851020aa300460083b604124100e0410415582082ab00e0415aaa300460083b656188151020c06105249249449449251258a8a28a28944ad21505531855248c6155412c00aa0af069410e0d22945505560aa085b98c520aad5a41558551069a411c104182946900e30528d34ca69a55542bc140a40a0554630aa29554155a542481588295055615ca95429c1815469102a8ab15555541b5820aa084b1496210a9245a482492085410a82152492 := by decide +kernel
theorem a7 : Q 56 0x1ac3102815412613082924924a24a240bea28a28924a28a24810424920b248b492c520820a5482492a55588292a424ab4904924890a24a2482450412292495c6520a05020820e20a49249289289249258a8a28a2c528895550c7252a9504954131857255557149240eaa2a0e215c81041541318555c35182aaed950c7252a9504984131ab92a892525ea44fa63512252b5a4a289442a514a95ad4596caaa18e092a85702082aaa0e215c08281d5504c615570d460aabb6198cc1c182951984956924923184924912144944924a052a49861052a492 := by decide +kernel
theorem a8 : Q 64 0x55524155254258a4924890a249248c612410412492aa86382a8cf1542b810415550710ae041249075541318555c35182aaed8106904100e0410415582082ab00e041041d5500e00804020edb5d750d7d55d55a9eb53575575545d5587557557556a6ab31eaaeb53542dd5d55d796aaaaaa0deaec8678a19863ab4aa330d754c6331da19a410e912a284dd3a5090774bd4a28a1374e9444a514a9033a8b2d9555620a40aa1255a49049225244859240be92412282c5250245240ae924ae208212e0a041041c41c815834924956b2492c52c5229067a58a891c6e9d2c5458ac71d6192205024c20a052492512492152891481fd4492292409ea4 := by decide +kernel
theorem a9 : Q 72 0xa550552124824924485124c349048a4c30824524921800000080000004000004000285020a05b529034840a4904922520920df492091492c5249149528152529251249241be930d049241251214aab105520d21225248244a4922428920914920df01229529034a4920924930d24920e7492492155c4140820a041041c41497a92495ad24906fa492c7158a58a510440000c01111000940c1052800045040222da1221220552048c588 := by decide +kernel
theorem a10 : Q 80 0x2202200180b48888004a0611052800614228201116d08a442440aa08918839c0440000008828000010428011010412222144488428456202200a02200a444401400250829404513da4424600820910837c528106905249249441244a4a2490c9244a51261a54a04140d212f524824920914912922421524c308949409149073a490cf060a241541541570608a814907ba4912a24924a284f8d288948948a41dea2cb6180c00001c000000800000a04060820a05b0440440800244000800410125a004141004548148800a0 := by decide +kernel
theorem a11 : Q 88 0x614f60502802800100842e118150b000104004104001530c0440c2da050880291008288c400041048c0104100114c30110050110052200280004104880104100114c3011011000148828000010428088440410410a11410a1156b011000146001100024a531004101022020824708c448c50008a618005000a00000000a06004140000c00015005000a0000003008500094200008220616d182200a44020a2310001041238462246008208008a618 := by decide +kernel
theorem a12 : Q 96 0x2a02b1554049201088401214249248249027ad810082b2d92aad6084283897003a038614110020820826300ec083a9da9041c4b401c818340420082082098c00060022060300012c6a00c0400025ad40d80d412c694d1823287f8029100c29ac60002592f514a38d6344610208290023482381853d8c05000008042175a0542c0280104004104001522c04510ff005180a2910014000208244648c0114804004501f8a72da90303b12c520ed4838694d28214d348 := by decide +kernel
theorem a13 : Q 104 0x35862914a412619902924928a24924a245245251230f68948a2564922880280050000281800408280000402630060000a8c30440180380446d86074200c365700300010002043f6041d4ed4aa088b83897003a038614110020820826300083ab95540540b86540a15828572a088baa098f525e5550aaaaaa0de00a00a076110043c41f5318104b287f812a02a80412812a482c2552c414a2540ce0220616d180015111020a231000105281022b08918020820822817c044014000514654444014000519052800222da114122090284509505884523102b8 := by decide +kernel
theorem a14 : Q 112 0x4204204230048248004100410125a200a05040289548229100140a538c5010418622814924945128924a2894522510a90a89592ca40418a88a82082aaa082c03815524814a820b0a2570015015180901808208308381062a0820aa082c1c0ab202a83a220c44116030c44188838cc083a22884400110052200000104004508a08020a08a0014011011005005220000c02080465a0041222014508644c4001530c6b0c52494824c40a4a24924924924524544a1292400e9144678305120d20aa0a0502924924924944a249249291487b := by decide +kernel
theorem a15 : Q 120 0x32d866891982764b550661404960e80e1b0220055806633033d867b0cd519824b072060d010802aa033198088088142200a4403014094041002815408a46008244128009860220008802910000008201108a0a044041408a0022a00880040012200000104004541141004141100141ac3148a2a0930cc8149249451249251496a8a24a2461ed24512b24a4d70709c1c515055c1cc814924945124944a28928a58034a544ac92904206184200241240820002080144aa61188a40140a08800a0 := by decide +kernel
theorem a16 : Q 128 0x52030105c0550417328ae4928928a5514aa2514aa2952514aa29507ba954401fac314922a0930c1540454944928a28a25128a28a28a245448a2512a2275862924a4126182a0525124a289249289149151225228959248a21101116d9c0a1100522220414f620025082942471ec448c01041221221141de30cf6198cc49f619aba8cc4bc12583a0386c08801560198cc01b5db5d447f5c36180035888db5198978cd525eca8575d75e5c46d965e5b4449c47ea68cb287fc90387b1193294e4909964a483b922cbc0b2f16d9c01460066350250054460130c2804b2d12808294402895402a962002618 := by decide +kernel
theorem a17 : Q 136 0x220222da050880291008288c400041048c0109504004530c2b0c5140410619902924928a24924a24524544a24608d129144ac924515550582aeb0aa150082a8308072a0c201c0aa098c2a15cae002a00542b955614a830154105cca2b928a12bb5145240d28928a28a24a215442a2565165718082e0301041c66501ca2492516516492514aa295452a8a558a9545882a1054041008055041008a49c4106914804104020104038804500804104184140a40a0415080450542011410402090540550a804020100020105513f06030104106104550822a4902d2595e8550a13749429150a45250a45229158a4542b1 := by decide +kernel
theorem a18 : Q 144 0x107590aa26ba8228faaa330580713aa49663a54660b0a2d700a8d476330a80243053c180d209308389066ba822be2ae33058389d6426927444988d30986230db3938388d2ab989a6228eb0c229f2494824cc8149249249289248a48a49230f68948a59248a34d20d20ecc740e495a69481a69d4d20820d2ab05654d348a3acc7041c92492492492592492252c9254a041a414924925104912928921924c349860516d028140180040210bad02a16014012a08014202a0816001522c0145818140a00a00040210b8d60542c02501040041050002a618 := by decide +kernel
theorem a19 : Q 152 0x14aa859f520d22954155e549629055634a4155ea4904100114a201a6954d34828149020c147c092e00c18c42582082082b31f024b48060c6112e955620a069092ad24124c3492091414a82452492d6188105c94824c30540a8928928854a551250a8914915834a2465b3a2522b148a485175862914a4126182a0528924a215295249448a48a25289180344a452ad2292145a5520d2083924924924a24924925924894b249129229261a5ac3148a520930c1502924928a249251448a48a4a2461ed129144a45261a451 := by decide +kernel
theorem a20 : Q 160 0x881a5b46000544440a30a6b1000150a96c08201422ae1223081040a88150a712030180820c208a0c208b35841061055041608a0c2a96e020d227e4e88830c44180c305061828213f050610409e492440820830c154045492514aa295249442a8854816a215442a09742a8807c1041072c9249249285209251209249231a42a51218703b44d028140002a152d8088140a05468154b00005414a05010137410410478d6190ad417ac845fc5dc666388a9a8b7a8a2848a7a95452c0ff4a24a295452a2528a5803509354a821d4aa2017050208208281492492492492492496210a9207f49245820820e59249289249250a41249209249231a42a512167 := by decide +kernel
theorem a21 : Q 168 0x5467c140820838820e20e588392496290cba55ac530d2497abd48af562b158ac563898d62b158e3bb5618a280820c3320524925144924945128a2512292289592ca400005b0000110016c08000882581a805b0060000a96c6a000a855505cd66aa8542ba82e02aaa15135d41541318542bb5d46a15542a5b0a96c2a1554117f04118f04182bf8125c8030631096a8bbaa0abac102a31e6325aa2afaaa4b0180b72580016c002de0005b030002209606a016c01802580152d8d400150ac3215ac0640550417115152da8928928a5514a9250a8a5514a92885510a82bd0aa202f := by decide +kernel
theorem a22 : Q 176 0xd6a735a982c6de28ad2a82e65aa892432e942576b251249452a4a29600d2952ad6494b28b2f030b68c2cbf0d78006635034a6b184a004c30a0028956194b00414a094004c3030c30000c01c06d68820805136101d08030c15c00c00040008041f52041cb24924924904904924918d24b2050208208234e082098f03815ee0724aa24140e07020aa330330410082082082098c10410720502083830469c104c60e5e8392f5244a48b44a1512924bd5ea457abd5eaf57abdf4c6bd5eaf7ddd8208d38381c0820e07029519819820804104104104c60820839556d681555cb249249249249245a5e842a4c348249248c6924c3 := by decide +kernel
theorem a23 : Q 184 0x11030b68c2500522220616d184a00414a00a11588c9180209108a12a0833c2b0c5140410610720524925144924945128a2512292289592ca4055041c0e5410411a7408263c0e070292a33033481040208208208263056054041c36346106028db0cae058c00036570c05006c15c0b318036002a00546b150550550416ae0416aed62a0aa08d3aa082d566357020b5702c6fc1d4160aaaed6cbd52deb65e082082c11411411410c707020b070d86fc0c000305701b5a00a30cae184006c15c0b036002a005402a820aa0c070390208234e8104c781c0e05254660669020804104104104c60ac0a808381855d6a6a82a8233ea820b5598d5c082d5c0bd770550582a82c105aac6dd5c082d5c0b1af055855555a9aa5b0417ad97820820b045045045042fc114105828b := by decide +kernel
theorem a24 : Q 192 0x440445b460880291008288c400041048e1188a080212808008a618088088b68088035220048b0300601040222da12222100a28425014000a986010469c1541c0e04107038125519819820804104104104c608208395546638ea82a82ab5702ab5702a82a82ab5702ab570231e0aaae56a6096c6625e0820a2c1018228222e0aad56630702ab072acd6361bf030187600c15c06d68028c32b86191006c15d53036002a005402a82a8d382335471d5cae17f052062a0a2c66066a893d2334818a8cc0cd22580c087aaaaaaaaa98d5595515572575850cf5833535888cd4d622aaa335471c66a98f519ea331d8bbab95da8d46623e0ed46a4b018107198cc35f0cf0cc7620c8da20444a11d823a8eea6061d8187637e0b636a3bd47611005bf0c0b600176a06a00198 := by decide +kernel
theorem a25 : Q 200 0x15c4140a041041c4144839249256b48953111a4db49244a8854a258e2b1c41541055269a41041041041a4d54355b46a6dabdf543571050281041071050292492b5a4b149b69249442a512c714b622358e23000004020044221510010000e100205361b0d8e8aec0188408000090a0c000020a08001105060128a08910a0d14504204000048506968000082824b4002203401282452850696a8a0840800840242830000082824b440044141812128244141a5aa28210200002428301000105041001140340128a0882834514 := by decide +kernel
theorem a26 : Q 208 0x20d2aaa0aa0820aaa8370ea82aa49023344aa0dc3a4ab6f50aaaae572aad23ce082082083883882082a82082a8f78370ea82ae20d2db055069069841141061041c71041d89ac1c71a691e7052a524924db4928921df490eba4921cf0924a24ae20a05020820e20a05249256b4936d24928854a258e296c446b1c6955620a40d295ad24924ad692b5a4930d249261852a4924930d25550502aa4924928962920924a254d20aa524924924a24db4925024928952815480524128926da49258a482492512 := by decide +kernel
theorem a27 : Q 216 0x2a820aa4d348208208208349aa86ab69069b6af7d50c1541055269a410410410410693550d56d1a881d5efaa1a069c414082083882814926da492512497a95af148a512c714b62bb58e34a40d29249629249107a49250249289529520d2814926da492e474883d24920df4b14924b14881d2487dd294a0540694928924920df4924944b1490ffa415c4140a041041c4140a4924ad692c52207492487fd0a944b1c563888d638daae20a041841c8104107105253d5da8924ad6945121f749258e2b14a2 := by decide +kernel
theorem a28 : Q 224 0x3482a8cf5247041041041069368743a6b749b4b6e9bdfa6860aaaaa0aaaaaad34d2082aaa09a88dd50d1a9b6af7d50c1a75d69a69a41a41a69a4666aada3536d50d5efaa1927ab4923d24d383a69a69a49569a4d3550d56d1a9b6af7d50c1041a69a602082010693550d1a883d56d5efaa182a820aa4d348208041041041a4d543445e8d4db57bea860aa082a934d20820820820d26aa1a22746a6dabdf543a69447e0aa502bb5d22374924975fa49117a4889d2492b5a492443e92217 := by decide +kernel
theorem a29 : Q 232 0x1055a4100804155aa6a3520d1a875d3aa874aa0aa082335706aaa49ea804d068669a0dc382e82830686aaa082a923aa0134134d341b8705d05060d0e9481a502b1492492c50492492094a82952492496292c4119927d349239b43a1d6cd6ddefd0e90692570415467a93392f8208208208349b43a1d35ba4da5b74defd3430551982a82aaaaaaad34aaaaaa8343447e8d46a6dabdf543041257569055269a4104104104155820d26aa1aadaa1a6dabdf543 := by decide +kernel
theorem a30 : Q 240 0x30006ca80361a4200474830009029b1070d8e8aecba71804400080404400a8800044008d00205361b1c71062bb2e9e954840a41249041448248289009252a4a244d29034a49249049107a4920964944986913b8cc66aaaa8cd527f04cea9aabaad0cd3551ef55d56864dea8208cd527f25f54026834334d06e1c17414183430551993b937d329a495d5569a69a69148a1d0d1aa86879d3a906a860aa082aab4820820820e041042a6aa1a71a350efabdf543 := by decide +kernel
theorem a31 : Q 248 0x14aa41a4140a25041244a082890096eba4a24024894a244829f00a5c000520a12800008212800212861ca25096eb861ca86952265f1d281a4205129049129208289052a55b4144820a24894a5494a95c415882810410410710724924922544924a28a2c632d258a8a244a25626d4493e3529481a4205241244a4905120a5492ada44851201244a52a4a242aaaaa1554057534aa15469540009a8d49346a7507ba76954834840a4934824894920a24930d24ab6930c280248948a3d251228757105028140820820a4924924930d261a492c540b158a0b1 := by decide +kernel
theorem a32 : Q 256 0x528adc1a4530820d3892c12c72bf00ab4e20834824530ab48a6574d35b24530934800834e34d253e08248a0d38d3495ba06900a2520924b46905120986956d0512012c5229749634d20820d3892ca9c02ad38820d285315a69a69ada14c269041a71a41054069c6940d348482489490414482952ada0a24024894a54944892af5495384aa25261a4922524828924ab68289248949289134a06908144a4824820a2414a956d051201244a52a4a244d281a4205129049129208289052a55b4144904a549448957105620a041041041c41c924924895124928a2889892c5448a256 := by decide +kernel
theorem a33 : Q 264 0x14aa4140a49249448249289241215252a512d4834840ac5248528949041448245223f4144804917ba48a4a245bf4a069081572e8209129208289052a446e828900922ef4a549448b5e940d21028948248949041448295222f4144804144894a549448b3e940d21028948248949041448295222741448248b9d295244d34a2f705034848bbd24122525122e70a24900914b14887c048a14d28b7c140d2122d749048b3d24a244a4900854986910b808509245261aa42a4b2af00aa922a709502b615015 := by decide +kernel
theorem a34 : Q 272 0x2955504022820eaaaa0104004504100114004d04d54d05d05d0427c17415410ad208045541008200288009a9268d46a7504ba74154034aa02a2aa02a2826a351a9d4ea31a34105504c1cbfc52ad34d215d4d34814a34838d3492b814a201a6a2b746a753a821d3a0aa0820aa082082082082ab041351ab469069d40fe9d05500d2a857020022aa0022826a351a9d4ea31a355a42aad21554024f069a55e6bae98cd555555540247069a54e6bae98cd := by decide +kernel
theorem a35 : Q 280 0x24104104104154131f055075261555542a09a09aa9a0ba0ba098c13490410410416082098faa0d38824aa48229208208388208209a6dacdf5df5df4c7e9aaaa63e0aaa8541341355341741741318268cc1c18208cc1269241a4105504020d20aa6a351a9d4ea31a346662e082082082082ab541a41555541c69041041c41071041c4d34df5dc5dc4c789ba983ea4bd4c3c6a4ce6ba69639ae85bbaa97faaa987aaa804be0d34afcd75d319a082083aaa09069542b81a4004555500114004d46a353a9d415e9d := by decide +kernel
theorem a36 : Q 288 0xa8cd51998faba8cccbcbfd55405703aea00cd126f01535535535d75575531aa682ad20ab4d20e040208208349aa868c9d38d1aaf7d50c0c001b5d404401a40023848460012496cd88386c749765d3aba82082a8263e150150013413553417417413182693aaa15c083a82a8263e15d4055500004d04d54d05d05d0431c1755d550ae04105504c7c2a02a0026826aa682e82e826304d0466082a8262e15541ca85703aea330aaa02a5b0013413553417417410bf05d541c41055049549542a09a8d46a753a8c68d := by decide +kernel
theorem a37 : Q 296 0x1ac31492520930c5011525124a251487b4a24928a289425246220f4a2d0f6a4d618a45290549898924928a2494494512890891809422c9869450220222da02200d48800a00c02080465a12212220145084a828001530c2b0c5140410618814924944944a24925144a248c58a4b4b5481101116d182200d4880122c0c403008209124462282014542501400229861554c7c11982aaa1504d04d54d05d05d04c609baeba997eaaeaaeaaeaaeaaeaa9878cf557555527f555559aab74d35d755663559baea4b1aea33d46665e60e331aaa3527719ba33346668ccd75d1986b8cdd := by decide +kernel
theorem a38 : Q 304 0x1ac3248a2a0930c501d2d5124928945a5a9449425289189449442cb50efa51632d522aa82aaa324904a24925105128962824924875c25120881060005444408200020a502083045151450601146d4104140873c2041041192555ac15540460736c183030104104100838106e1e0045041c08208230348208c0e6da432408208208041c08370e82808381075862914a412618814924944944a24925128a28918ad6928a4554055515015555015c0c5418600610aea41c41040260555195caaaaab225405100a24a00a2510090482512 := by decide +kernel
theorem a39 : Q 312 0x440440a1100522220610001052818228a82550601146d425409414810ff8a52069148a52482092c8209240295052a58a469e12a18487dc04401404401a91110050012250829404513d848848c00514212a09134fb50fb8571050281071045070381c4149248b516515ad2469eb29545125122a2450a2a58928558922342aaa82c157585500104155506104030857480aa0dc380aed55a980aaa15546572aa99f823034aa09a3823039b60c181808208208041c08370f0022820e0415413375551a2a082a8308201172b9504d1d506e1c65736c6aaaaaaaaaa3de32b95556b0ad417ac33f33719dc3c5351dc3da5236d28894a290f694492514a929129621e74a2d0f6a4 := by decide +kernel
theorem a40 : Q 320 0x1402d802cbd50a855108c84044522080b602a0166c36f86c35d7600c0a016c0442a150aa211908011a44102202a0166c36786c35d7600c6011030040202200455104106001029b0d9d3868aec018840861b788440012141a5a243671008020a0d206230fa62225402241190349406bf0d5d450600b60600e04044008aa20180384100205361b2b71062bb0074a548348348052492412c524920924a24a04b14881d051234f49b6924a9595230a524104920b052a502812588082890400487fc2506b0c92292904986280e5125125128b4b544a129448c4a24a2465a881d234f8a4 := by decide +kernel
theorem a41 : Q 328 0x1a46633029a452ad20028ca69029001a2b60d068743a8060501102cbc0cc6a0222944484008c0881488291533656e1b0d75d8030000001860000004300001001100090200481124100a218a41443240aa33542a1545554156900054b715540068387068343a1d4030555550150aa2aaa0d348001462aa800d06fe0d068743a8060038700000118806fe000104580c30200c30900200822d00a206ee8208b48600b60600e04044008aa20180384100205361b2b71062bb0062102010420121402cb408208020a092d1208044868091112a091250632d514 := by decide +kernel
theorem a42 : Q 336 0xd6188105c9290498620628928928a231489285248c50e1cdbd28a223f491f7c3c7514d618a4921a412618818945124a252c5224a24898a1bf9b3a514446e923e7877ea28210200210090a0161ec082001050487b1200224118230fa6128244141a1dba8a528520d20d29249248249449449061a418690488bd248ebd22274925ac31492434824c3103128a24944945224a24898a30fa694511fba475f14535862924a412618818945124a24a28928922628944889d247bf0e9d494d28fbd0348a45291f3a482092c92475e123df49042a0a548f5c246ee123cf0910f8088088a78e02200d48888128a77e00944a1052808a276e12275e91874e01248425412273e72e11c78 := by decide +kernel
theorem a43 : Q 344 0x4400022052000000093f5375a1eb5bd4dd5b77bf7bfad0d50091cda1d6cd6ddefd0e86000016c000000123ea6eb43d6b7a9bab6ef7ef7f5a18140140180200446184004000228801109b0d86c4996dd803180030542a00034005288815102a05361b1270d15d80302802803004001118400681102004426c361b3a64bb00621020108840242805004893100414121ec41004940888c3e9888951050687fea280aa082a934d20820820d26aa1a3f746a6dabdf543 := by decide +kernel
theorem a44 : Q 352 0x21020000262834b40000414125a0008046009408c52850696a0baa84f82a097cd36b66b6dd340681e096109d07f504ce6ba6d6cd6dba0300203800b6020f80000097f5375a1eb5bd4dd5b77bf7bfad0c0a002d8b2f1905d03f540701146d9c528888c20046530528e368a495c1a6cadc3636dd7600e9569182a49e69b5b35b6e9a03570541239a6d6cd6dba680d5048e6d0eb66b6ef7e8743 := by decide +kernel
theorem a45 : Q 360 0x86eae555051795d754275765550aaa4fe09a0ba69a09a382e82682030050000016c2a09a09ba9a0dc382e8283068610bd500841f555549fc134174d341b8705d05060d0c1c86f905c0d81379a69a67eeba680c12c0d50dd0bf540fd49ddd34d34cddd740600028010bc0080e0000026fd687a9bad0f5b87d5d41a0f5a18840804108048506004100414125a208024a0c091112a091050696a8a08002c0180042805968104800880160100494125a090941220a0d2d514 := by decide +kernel
theorem a46 : Q 368 0x30180daaa02200170800834446002a0166c361b1d2dbb2e9c0c0600964bd4008d23484008ca60a4008d20d3621fc363aebb2e9c42040042012141a5a04000414125a240044068090941220a0d2d514d618a45290498a03924924945124922545924918a12a24a2ca400084018003b000198048a060040001980a0180d40000c308621f8000241308d0da072c000660914610803964c206840262248a11a41228c4c24e10c287e04001210c04000410104025510d004a2110432880006000c0002454000600d202808c01 := by decide +kernel
theorem a47 : Q 376 0x3005b000381011002a20001100386801029b0d8e388315d803007600440180036008000040341a115c20c3a1da40602200000001001040341a113c1a1d0ed20308ae022780210290a0d0d6040004141240c48041101a0242504882831888ea28016002c018104001118400644419110020b66c3620e36c97600f5b91b70bb687482cd24c8c92435c8293e3c2000b0060010a005c3d81048008809600020a090f60909402c4141a78d4504200000062000002080002804820490451210ca4 := by decide +kernel
theorem a48 : Q 384 0x12bc0093e000042820462024b800061800010aa8100014814847f9480129c0028002a104424f8000890c4910223045010a291084ad14774a095a2914012024f8001188091e004116030c20008822c0411bd208b0824b8091e000016a8409009000404244048c09404254a1061928ce940492895aa43ca51fc168ef3246f948281d4c52233a894492494c895145145024c361a2fa09155172905c48b808281c0c512512492511f1a5224a28a28128a261a085030180daea0047223484008e80600120b66c41c363a4bb006060301b5d4008e8462610063a123000905b34941926bae92e9203 := by decide +kernel
theorem a49 : Q 392 0x1505507514d34d20c229445329a40342578341a1d0ea01aaa82a820b0a96f50158aaa02538341a0d0e874101ea0b0415702a82ae04106198980820c4614bf101c6082a2693d324d45d25d24060aaa82f2aa82150a96d500d093e0d068743a806364bf00b60007020220054400e1a004180155814d86ce9c418aec01aaa820b0a8aaaa0ea0020aaa8068497068343a1d04060aaa82c2aa83010aa2a806848f068343a1d403012bc00481080462024b8006a12dc09585400052016052121e5211629 := by decide +kernel
theorem a50 : Q 400 0xa55c0114157054038023b008040068341a1d0e87410182ac0aaa08202b02a5b540068718341a1d0ea01820aba83052ad3298294df104a400684d7068743a1d4030137c0000000001000208001068342678418743a806026b800084618000054620000008aea8015a700011893291802026b8088030c000000000133d001240218a4860ae31631407020a80e0624a28928a24a28a2514b111c252015458e298e8442ed168b2b94d958944925144945145145204a28a450251696a61a116 := by decide +kernel
theorem a51 : Q 408 0x3b50f151507151170b08b24a9ff3493232489ee6f4e224a77ed618a4929049862808b0f6928925128a43da49249187b5128a246228f4a2d139c42040000485060200020a08200228068025141105065141080000018800000820000a008c012882289082902200a00a00d48800a00c02080445b42442444028a1095050002a618055824055800302a8aa003438c1a0d0e87500c0c06036ba8088840c7424018a6fa5fe84605b1a914026105b34941926bae92e920307020c1a9c1546900c0a8ec2a15001a0d068743a1d403 := by decide +kernel
theorem a52 : Q 416 0x2003b108a980150a0c20804012504a22a3a9f8889500484b0f682814be27fa8a00000300396000860000806180186044821900a21921081008442012140280244980a01040125022230fb1c444a88283451f514000000180547000010c000008101124028827ba486484204021108048500a00914fc40105048e31040224a04512a2413de1ffa8a0000000c024c00004300000100c303a604482537080512db2da9caec2abb0aae49297a594594492594514096c93df74d44962549d644ac210201088402428050049a7e2008282451f1040125022274fa6895128b8514 := by decide +kernel
theorem a53 : Q 424 0x44002cbc0cc6a00440460440908a44148a99b0d8a7f0d75d80300b001600ca8200088c2003410020b66c3620e74c97600c4204000048500a00800414121ec0012504120484880d0ffd4535862924a41262808a9289249451249225448a89246284a4a2ca40008400000076002c019804c200ec0007604006602800ec0000e5819ea301deba8862a7810805804826102800775349805803304c20770aab884420130984222195f4c424e0e43482611a150f26126110c2a9e043126210090a0165b380244988020a090f6208024a044461f4c444a88283450751400000603960018600014812b004ac094d2151a9014546a69 := by decide +kernel
theorem a54 : Q 432 0x140c2ab38542a001401660294440a8815029b0d893868aec0181d803b1d9ac0186a022061b09080308294441482d9b0d86c4996dd8030281855670a85400281a60294440a8815029b0d893868aec018d959c00a8540006540033b2f1a8572a15029a29b53498a68ae82c0636b40030542a0054414a220570908540a6c3624e1a2bb00748cc661514d20414a2295690a8a42a01a0d0a8e0d0e87500c0a8aaf8030141000b2f1b5d401b00580080442696cd84d87a65b76101814555f011180200088c20034908100221361b0d9d325d803 := by decide +kernel
theorem a55 : Q 440 0xc00030c00015000c04a69c00235202808c010000060072c0010c000100060224804320144304210201042012141801040140208024a0c091112a091050696a8a0000000c00000430000010048100240892012bb8402810840804108048506004100414125a208024a0c091112a0912b78514d6e46dc2eda1d20b3493232490d720a4f8f08408000090a0140100082820002904892c141911de567170eea62e46dd0c28e55f46147078d34466aa7a4dd744603 := by decide +kernel
theorem a56 : Q 448 0x4001604108008500ec08208024a0944100484b2d048889500b105030e2cba8a0000000c000004300000204012040090224820144163d24324210201042012140280208020a09206208044941812222541224163e5aa294aa72d48a424c349208249008259258f0a24940a25028124b3e10088088088c1102d220004b2acb882511040221118228009158f11a8055045022961c000420000003b001600cc02450300040200330140300001aea00c30544315fc08402c0241228c001d8058033048a3436884420130984612b109383908461a41228d0da4c24c221855fc0862ec4201210d2d0041004108208024860c31165048821a5aa2 := by decide +kernel
theorem a57 : Q 456 0x5c70040004581a30000116022b80396290000051481880422c5202e38016bc00016020122022c0d180001d8089e00100a500000052000422c2a16fc002800121220546c616dc000b01208b81144209108a21109421145048895a2b4e915081005af0000022c0e5800014044f0072c5200000458a4014021162908b01162ad3808b00604104094018041012e4470a58809650a512a0a002548b021020000242830000082820002904092811876eb050610810000121418000041410001482049408c3ff58283000b630c052592f5002230465205288164229c11908469069b0d8aff1d75d803 := by decide +kernel
theorem a58 : Q 464 0x3b004af2a080076022f6aa800100800105b34b6696d06eba5b744fc0605025600040200542a00055040201089a0b71a26a28345d0580c1540215540015155c09a8d4834ea75657a340a00c06055040445288800c0830030800504226cd1c363a8bb0060014000520000056900d0b5e0d068743a8063005b000381011002a2000110400814d86c71c418aec0181d800017020800503080082000105b361b1071d95d803007600a00c300000403468c1a1061d0e8203 := by decide +kernel
theorem a59 : Q 472 0x4401b2a00036ca82c01b0030015029a29a5b345745741603020020000c00000180958240245030000a40029006181204000000180000180804004009014030000a400290061812040000060000040204020001004800800860801d8000007606148011005201a171c1a1061d0ea0181d80301b2a0818008bcaaa000402000422696cd45068ba8bb080c01d8180200140002a02df8341a1061d0e8203000a00a40002b480685b7068343a1d403 := by decide +kernel
theorem a60 : Q 480 0x2b0c50153020a80e0624924a2892892ca2c1290d6948a05145a5a928b014b6bb000008045185b40000a015cf030a00a02a06c00208228141030a08a0c2aaa0b075042a1504d0573d53417417413182681800365401a4200474030009029b1070d8e8aec018140180c0aa08030220908041c4004226c71c41c3517600c22c0c403b02002c000b572a0004020100814d14d71b8c5418aee20302800b0002a82005440060441002113638e1b1068bb0063005b030070202200455100c01c20801029b0d89388315d803 := by decide +kernel
theorem a61 : Q 488 0x8615d70200098869680000821008024118025023114b8434b400061801860290053480011a9414046108100001300000414125a0008046009408c5285069688408000098a0d2d0000100004023004a0462942834b4420400004c506968000082824b4001008c0128118a51adc8db85db43a41669264649248293e3d4a06908144a41244a4820a2414a956d05120922524a54944891080000098840000104200020118024118a5084 := by decide +kernel
theorem a62 : Q 496 0x8408000098000020a092d0004023004a0462942834b442040042012141a5a04000414125a2400440680909408c4141a5aa2821020000262834b4000040001008c0128118a50a0d2d1081001080485069681000105049689001101a0242504882834b5450420400004c506968000082824b4001008c0484a0462940840800840242834b40800082824b44800880d012128118a50a0d2d514000840180000198048a06000006682806035000c30862eb80002412451a1b40000198248a3436800120230804c84230d253e0914686d := by decide +kernel
theorem a63 : Q 504 0xd6b0bb07e14a7b6872385db4d916079a2389ad182e2bbfb6db6076d81db0381c0ed01c0d2ae566c15071c0cc88041c08388380a00a00028c0804094082a6185000309455ff40050002a8208224585417148a024830105cc945125148924928a289215442a252256180c00186044000030882009254002800504100ab0088088abee304401a91009455ef100c02082458623504049284a028004530c2b882b105020820e20e0710724924895112a2492ca28a2c6258ac5448ac4e5e7c3b5dfd8edb1d222e684ccc3d0998a63ea3c171 := by decide +kernel
theorem a64 : Q 512 0x1adc8db85db43a4166926464921ae4149f1e180c30c00ca8806100010406ca08a0830454002800456011011011180c2003082008203618228601410402a80043b14a06914840a2520824894900828905284ab692890094a912944890c6e03178039605214a34be3025000414a24be312ca00950946944b2f4c255b03b954a891b0c8b0b8030540446028db0ca82c6106028db68a82c4030015c0057046d62760fc2eda1c8e176c0bd91da147135a228b8af3e08a2c4e06c051840111841004101822a0c2044608a2c3ea28204540021d8 := by decide +kernel
theorem a65 : Q 520 0x218c7e000580482611a1b40e5800b00660984686d10c200e592068474c132108c34b1b826126110c2c7e0410804850696810001050696882012a4341d309408c4c5e14500000c300061800008a800094e029014046008840800840240100010504968800880d012128118a50a2821020021009004000414125a2400440680909408c528514d6e46dc2eda1d20b3493232490d720a4f8f08408000090a0d2d020002000080d012128118a50a28210200210090a0d2d02000202400440680909408c528514 := by decide +kernel
theorem a66 : Q 528 0x5281a452102894820922524020a2414a12ada4a2480414491294a912944890cce032f8039605214a34be3025000414a24be312ca00950946944b2f4c255b03b950954a34be352a276ccaf81c0ed81db03b60703b6076c0e069576caed82a0ed91071c6bc88041d8b278381c41db6657c0fb81d81db039249259649245a59458259458e35a4425b16474b15b6db60703b6076c0e0703b407034ab959b0541d81991008381071072b882b105020820e20e0710724924895112a2492ca28a2c52c562a24512b1289589b7327e1db23ec76d8e91173426661e84cc531e0b893bc6001080060072c00066013081801001001980a0180000d40015 := by decide +kernel
theorem a67 : Q 536 0x210200210090a0161ec08000828243d89001101a024250488061cb54506030c30032a201840004101b2822820c1140050008a0210200210090a0d2d0200020a092d1200220340484a091050696a8a0840800840242834b40800082824b44800880d012128244141a5aa2803378000186000006180000ec01cb54012b0074c5380a599c520122804066f00000618000043000094012a0030c01d30900997c2014080000c300061800040a800414e0009480a0230046008000186000c30000115000129c05202808c01 := by decide +kernel
theorem a68 : Q 544 0x21000c001d8000cc00200200330140300001a8030c1510c6770002c0241308d0da072c005803304c2343688610072c9034239609908461a41228d0da4c24c221859dc0821009086968100010104025486818612824410d2d510000186000000115000129c00235202808c0110810010804802000202400440680909408c4141a5aa29adc8db85db43a41669264649248293842001400090a0165a20020090465a24002280460442502310504ae2fba8a0840800840242805972e04000404b2d1200220340484a04620a061c5ef514 := by decide +kernel
theorem a69 : Q 552 0x6689c330482a8cc163344a19a0066140551982f619920670ab95d4675b240ce1d715780411982c6608248a08cc16092d0282ad804a9c204023319e0551982f0cf0cc660154660bd86680ce2b95d4675b406735c54e0104660b19820a808cc1621020000242834b40800082824b400101a0242504882834b545042040042012141a5a04000414125a2400440680909408c4141a5aa28210200210090a0d2d0200020a092d1200220340484a04620a0d2d5140001000301081001001001980a018003b000198048a06000035006182a00021000c001d8000cc00200200330140300001a8030c15 := by decide +kernel
theorem a70 : Q 560 0x69f01a5c568f004200cc28343588200250890a0d2062400440680909412c41408b8bfea2803438000c30128004a00830c000042a80056f0008c55e01228230040687000c30128000004a00850002410c82430000c301cb0061800008a800095bc002315380a023004125824d6c0254e01040200100006021000800801202806006600c00006a00c30540021000c001d80cfe09009140c001980300001a8030c150cfe04004200cc2100800942242121ec4100880d01212824410d3c6a2 := by decide +kernel
theorem a71 : Q 568 0x1080072c00066013081801001001980a0180000d401860a8863578001601200e5800b00660984686d10c200e59206844ac132108c3482611a1b4984984430b578104201200800082834b441009521a09584a04620a0d2d514000000186000022a00025380046a405011802035380200880210066028060210040200200480a0180006600c00035000d401861a86a70204408401985069e312044012844850487b120809111220d012128244141a78d45006a700420003000b001201228180000cc0180006a001a8030c350200000300000201980050000d3e001a80013001d8040a01 := by decide +kernel
theorem a72 : Q 576 0x840800840242834b40800082824b44800880d012128244141a5aa2800004021000c00e58000cc02450300200200330140300001a8030c1510884431abc000b00904c2343681cb001600cc1228d0da218401cb240d08958264211869048a343693093088616b70208402421a5a04000410820804a90d030c25048821a5aa2000000830c00186000022a00025380046a40501180200021000e58000cc02610300200200330140300001a8030c1510c6b70002c02401cb001600cc1308d0da218401cb240d0895826421186904c234369309308000000c30000115000129c00235202808c01 := by decide +kernel
theorem a73 : Q 584 0x4204200840242834b40800082824b44800880d01212811882834b54504204004201210d2d02000208412002540682509412208696a884204200058048434b40800082104800880d012128118821a5aa21081001080485069681008020a092d1200220340484a091050696a8a0840800840242834b40800082824b44100890d012128244141a5aa2800000c300021800008800480224004320144324210200210090a0d2d0200020a092d1001101a0242504882834b545042040042012141a5a04000414125a240044068090941220a0d2d514 := by decide +kernel
theorem a74 : Q 592 0x8409001080485069681000105069689001101a024250231050696a8a0840800840242834b408040105049689001101a024250231050696a8a0840804108048434b40800082104100890d01212824410d2d510000006180000430000004400001204490410c80510c100d7e00186000030c000072d500010d380046a402450460080d7e00186000000e580076a800094e008d48408c00000800c300061800040a800414e000948008c01db6d81c0edb5a0ed81db0381da0381c0d2acd95c1506680ec010703b5a0e20e041 := by decide +kernel
theorem a75 : Q 600 0x1b39f8186d68c304465440308000820341861b28a0820c1140058008a00420005803304818003b000198240007600800cc20300001a818602005c3630d7e21249109248d0da00ec0058033048d0da211081cb260d08958264211869048d0da4c248805844108687109248849244200ee78c2201600cc1234737021009834225609908461a412342c2e4c24c72fbef72786b6e3ee2ee1f092e0edfedeeddf237392dbe4c8d9f7de9afd384cadc3df8cade12cdecaec7ec1e4aeb922185b9c08210090869688008020840c30941a101b5d208c6c741045c6075100dbe000308000000c308243001b5c04900904860366cf006d689465440000020801b258400228b63a402c00450 := by decide +kernel
theorem a76 : Q 608 0x198cdc3f02a8cc163319df78cc66e9e002a8cc17b0cc9033855caea33ad920670eb8afc0208cc163304124504660b004203838006000ec000b0066001cb0002c0198048a00006a00c305461b5a30edbfc0182a00a30c36db2a0b182230146db65416301800a80150211088637b800160120984686d0396002c019810c200e592068474c132108c3482611a1b49849875bad46d7476efc2eda1c8e176c0bd91da1471445171c214408008402421a5a0400041092d1001101a02425048821a5aa21042035381080330a01dc747120809111220960100484b1cfc30c25048828346275141081042200090a0d2d1001004141a40c48030c25068408804620a045c61f514 := by decide +kernel
theorem a77 : Q 616 0x2102000026210000041080008046009408c52842292d088088aeee304401a910094576f100c0208245862311410124a1280a00114c3000800020006021020020020033000e58000cc02450300001a8030c15186d68c361a57370060a81b5a34b44186136d15058811180a36c32a0b180c005400a801a9c0108000c002c0048048a06000198030108035000d401861a80e4e00180000cc0028000767000d40009800ec02050080e3e06180e58003ab8c3000010aa00021ade00118afc02450460080038b8030c00e580ebe09009170c000eaee9e30c00c056f5058e30c15 := by decide +kernel
theorem a78 : Q 624 0x12dfdc14fde0a04174e045a5f9c1d482944965130d44948945a28a561a2384a6514c6b488475e986f8ef1eb22e75b5862914a4126130cc924924a28924912a2451292461d3a891876e9efd22e75822c0458afbe022c0181041025006010404b911d4b1012caa50a002548b14d29f5c140d20d2127cf4924127c749efd289173851249009149869238f0122912dedc1a5ebd16f4e0e4f3e0a07520d20a61b0de5d44b24924986c378f4f0ea22494916130d30d868be8277f10800500024280596880080242582310008a01181109408c488504ae3bb88408000098a0165cb810001012cb4001008c0484a046294281871dbc420400004c500b0f6000020a090f60011008c0128118a501872d := by decide +kernel
theorem a79 : Q 632 0x10ff0ee2a22bffa22cac58454615c544586f867460a8da2c45f7e230a3ba3113c77d77a744228c2f8088b0ae30146a440251607c60300820917ef50220908a48b0123780114f3e060322c3e0644028b106180c881802010110022a8801c0b820c0038534a84fd482012c1817ca92c534ea697e71b5381041401969401469a690211c0a20fc61280096350111a51281530c4aa014412cabfe0508a6188a08020028009530c0145837028140140088201085619ad402812808200515094050002a61882f82715181f1511605c584546580f94561cb0544592c46233a3113bf7cf797446d00e060367ff0022a8540d2aff81890864069400916140b4414004ab0 := by decide +kernel
theorem a80 : Q 640 0x108100108048500b22bc0800080965a240044023012128118a50a28110111629c6088035220128abde060104122c33da82024942501400229860220222c4f8088030220028030082011d6a46200925095050008a45808802808803022002803008201146d48c40124a1280a001148b000111e00440108e060060096350041f81001801896b50097b5000d412c232c438c119617c01a91008971609c603018964bd4528bfb9ae421108a3022c0a521c008d2f6e02311f10e0508a30ae05088c2d309e11900a20fc5827100c012c6a0228da1102845161fa5f9c690844222045814a3f8011a5ebc0445837028140180040210b2bb5402814012a0801454050102c002a458 := by decide +kernel
theorem a81 : Q 648 0x29a64be9524f90348a42521e92082493f7859249248b4922d2c4248de12519e10a69523fa9040258320f95258a69d4d2fce34a7020828032d28028d34d209722e0a90f05034e045a641c116905261a4b29530d4a924a2ca294251869151868ce9108f9d30e3de31d645de91a5520d20d39249249241249225247be12c9477a4894b249173a5a9a547f8281a41a4251ee924824f8e928ef4a24485124900914986923cf01229249224b8e70698df45c6b8394678281d483482986c38c7512c9249261b0de3d4517ea22494916130d30d868be828b7498621000a00048500b229c400401208cb4480045008c89f0884a04624428a04404455f7088035220128b15e2018041048b0cf6a080925094050008a618 := by decide +kernel
theorem a82 : Q 656 0x8400280012141a5a2002009281196890008a0118110941220a0d206a28210200210090a0d2d0200020a092d1200220340484a091050696a8a0840800840242834b40800082824b44800880d012128244141a5aa2821000a0004842080080241182401140221281188212b913ea2088088a110060440050060104023ad48840124a12a0a0011429528fa9525e0d22904b0645f2a092c964b25d34ea697f71b538106004580145d34e229a521c534d31ce291492e51c1a54938281072c01469523e0145024b0645d2b812c52b254a45ea70da9a5f9c294a0600600516ad229a51fc534d31be2904b93f05028ba41a7022d32b045a41524e9293758145433a95258a51232b51232b5a709432b48a86568ee9108fbd4ae3fe35d645ee91 := by decide +kernel
theorem a83 : Q 664 0x30c00186000022a0002538521f9e9548967008840800840240100010504b257c48008804602425023100c396a8a084080084024280592be04000404800880d012128244030e5aa28255c094f00420521400b9e30200020a093c624080d012128244030e223a8a5281a4205129049129208289052a47ee8289009173a52a48b3c42040042012141a5a04000414125a2400440680909408c528514108005000242834b4400401050696890008a0340884a04620a0d206a28210200210090a0d2d0200020a092d1200220340484a04620a0d2d514 := by decide +kernel
theorem a84 : Q 672 0x420400420121402cb9702000202587b1200220340484a0462018717bd450098f000030c000002589970001cb0022baa00958025629c290091690fef48a46008131e0000618000000012802540061801861208241fbd0430000030c00186000102a00105380025202948967a46008000186000c30000115000129c0521f9e9548c01000840007600e58000cc02450300200200330140261c0000d40258c1510c96f0002c0241308161b670335c0058033048a25fe197710c200957240d0895826421186901fde1b4984984430cb78104201210161ec080008210410095208c0c309412201fbe5aa2 := by decide +kernel
theorem a85 : Q 680 0x137e009b7011004200cc0500c000d2e00000c072c01980301cb0330350305461a89bf0273c568f0881080330a0d271c49a8e11004a112141a40c49751c444880909412c81a0a045c807514026fc09af00018069f0000060396001980301cb0330350305461a8136e009af0001d8033008180697000000e5803300010019a006a02a3002cd3b478111000a08060144cf8002201c18060140a9803354680500820b028a080422c57ff045044200140009020020090465a24002280460442502310504ae453a8a0440445b42200d48804a2dcb818041048b0e57c4504049284a0280045010800500024280596880080241187b12001140230221281188095c5f7514 := by decide +kernel
theorem a86 : Q 688 0x10c9f70002c0241308161b970281c0058033044ffc3688610068c90342125c132108c348245122f0c1393093088619f702084024202cb97020002025820804a9046048f09408c41090f903ea2000030c00258c00004540004a70148907a4052913de0110810010804802000202596890011008c0484a04620a061c8af51413ce8cef813ae00840198500ee5cb890011012c004a11204b2060909412c4140c3901ea28210200210090a0d2d0200020240044068090941220a0d2d5141081001080485069681000105049689001101a0242504882834b545042040042012141a5a04000414125a240044068090941220a0d2d514 := by decide +kernel
theorem a87 : Q 696 0x114689c0445a1f005088146044005006010402392210028c922c048b0022800396000011881cb00208b01860061840001045a0822c0411610000c3000002523000008a00011201091f4028850b854d2a85f520d22944025833df95258a69d4d32cfa9c0828022828022d34d34a469000020000ec0840800800800cc0500a0f0034f8000cc0180000d4004b108e15000108000ec01cb000198048a00ec010010019a0300001a8009620fc2a21020021009805972e0400040232d12002201180909408c4140c3906ea2800108000ec013ae00033000ec010010019a0283c0000d4004b105e15 := by decide +kernel
theorem a88 : Q 704 0x4327dc000b009040b0dcb814be002c01982295e5278861002df92023084a704c84230d2098449fc30ee4c24c221001600a98008500b1c6240291c2500b0880048232d0016801620a093790dea2800030c00148c000022800044804219d24285c21081001080480200020a092d1200220340484a04620a0d2d5141081001080485069681000105049689001101a024250231050696a8a0840800840242834b40800082824b44800880d012128244141a5aa2828fe19f7108137e04200cc2828de5178931f2de22244020090965138242504b0a682824be42fa8a08619f7000a00048420820090465a208022904650f849f09408c41092790aea2 := by decide +kernel
theorem a89 : Q 712 0x88000a67004a00440440c00c00c4b5a80283c0c00c012c6a012e61c6a001a8028fc0007600cd70002c0198048a04ff801d9c01080338060000350012c44b85409bf029dc000601d9c0000180cd7000cc0180cd70330350305461a8011029bc0146e00c00c00c4b25ea009ff0300300312c97a804b97f1a8006a0221108cb49e30465a2f006a44027fc5358180c4b25ea294665e5dc690844228c08b0294b7002348000026bc0006602800ec01000280050066028053381080300001a80096223c2a2110814ee04200cc2829be527891adc010048230da24002e3a025812bc2504b10504a3c887514000133e000330098401d810800760044010019a0299c0000d4004b10fe15 := by decide +kernel
theorem a90 : Q 720 0x52a994e4924904944920964a3bd22524b020eb21544d7506a1f51982a9308d7249663a19a5541ae000d40cc2b8090ca8f06034824824c20e9aea0d4fd4b8cc1261d7484d24c449866a61311849170711a6130d389861d6186a3e4929049881c924924925124914b24923112a24965253483483b31d0392542a95348a7020d281501a70150eb31c15924924904924124924a2580a5531649249049449209254fe92800440445b46088035220048b03100c020824491188a080515094050008a618 := by decide +kernel
theorem a91 : Q 728 0x6b0c52294824c501152892490aa295249225459129246284a4525130d494aa41a415924924924a2092492092494498692452896035862914a41262808a924924a28925122545924918a12a248a8986a4aafab7ca834d35d74d15fa9faa7d41156eaeba9ae9a6bae8abd4bcd7506abea9c6608cc1d2424d24c44988d30988c24c461b67a65331a692692ebae9229e4d47d34cca834d35d74d147a87a5520a0524924a2412494490485494a96 := by decide +kernel
theorem a92 : Q 736 0x11002380200140176aa80301d8008001109a0b36136174b6ec2030280880010080151000088202d800844d8e386c3517600c0a0503018964bd4484008ca40a6100234834d92df0d8ebaec01803b002200c00040008068344ab8418743b480c0440000008008201a0d129e0d0e876901884002800121402cb4400401212c3d880045008c0884a0462025717dd4504204000048500b2e5c0800080961ec00101a02425023100c38bdea29ac31020b9290498a022a89289242a91151250a48a8915834923142522928a56a4 := by decide +kernel
theorem a93 : Q 744 0xac7000006258d400097a81a81b500d068697068743ba80c0a055f8015458541615c32a0b0059792f6a15c002daa0534568f34d15d15d0580c1cad3882092c9629d48da9a69801060a6900d0d0e0d0e8741a8060044000025ea06a00040341a19fc1a1d0eea031081000012141808000a05048000828302425141105065140415412592c964b14d34ca65348308a41845348a40344c78343a1d0ea01818014018000025ea30068341a335c3a1dd40605180140176aa8088005c200201d80a801500b361b0d8e96dd803 := by decide +kernel
theorem a94 : Q 752 0x28088d8020503b030daea061b0041630a0100885c65b361361ad96dd84062b1c003b572a022c003b551795058570d42b8005b540a68a6cdfdf78ae8ae82c06000060060022c12f50350022a8546a01a0d136e0d0e877501803b02b1c00000097a81a8d40341a26bc1a1d0eea030055f80097a81a802cbc9635006d40344d38341a1d0eea0300502afc0006a012f5d40344cf8341a1d0eea0302803b006c15058036195058005db50a8015029a29a5b345745741603007600ac7000a0004bd46c35000d40341a1a7c1a1d0eea03 := by decide +kernel
theorem a95 : Q 760 0x157e000292c6a00d4001525eba80689e7068343a1dd40608a0506102afc005b25aba800145804160105800504233be69a89a8ba8bb080c0140157e06146a000097aea01a275c1a0d0e877501802803b005daea00160444200165205200a416cd86c363a5b7600c0ec002802e0750050281b0908005811088800a416cd86c363b2bb00600b80a0c200ec008e575006c0105804000844d2d9a89a8ba8bb080c01d8011000c000097a8d86a005400a8068343538343a1dd406056380001897b500045825ea06a00455ca8d40341a273c1a1d0eea03 := by decide +kernel
theorem a96 : Q 768 0x1404400080400a88000441016c004226c49c361a8bb0060e5412592c53a91b534d20c008a0c008b4d201a1afc1a1d0e83500c4200025108a010a0d08000082824368004a828300928220a0d0a8a08408004402490a0d00800082824b440044941a0242514244414194500a00040202200544000a088201400442e386c361b2bb00611002380200140176aa80301d8008001109a0b36136174b6ec2030050055f81851a800025eba8068a07068343a1dd40608a050610055f805b2592f50016c104004160014110cfb9a6c26c2ebaec203 := by decide +kernel
theorem a97 : Q 776 0x12f5035000ac7d4425800d0e4e0d0e8343ba80c2200c0e201180a001dab9500e00804100102ba29b0d6c53457610192f2a4b4592d52592eb9c9789636aaf2592e00450600454172ff00d0e3e0d0e8741a2fe0325e1812c962bbc404bdb12c975cf5be4bd54e4b5503cc1c3a0d0e2e0d0e8745dc07aaaaea0bd55adf0355467a8576a00d51046a80e06a897fd2333466e1e333466ebae8ccc6333416c605b180ad72592f514a23484538881194d67814834d8dcf1c70d75d80307025aa092e91b53a9042220a69acf569a41a690686df083068743a80608359f4ea70069a4520e070201c08381041a0d0dae1c61061d403 := by decide +kernel
theorem a98 : Q 784 0xec008e0080301dea00db2a082c02000442696cd84d85d2dbb080c0440a010080150a80302a820108b001089a0b7513513517610180080404400a880014110402800885c70d86c3657600c0542a00a1505b800469060825602a016e386c361b2bb0060aa08542a0804456054b6a8201a1c60d068743a8062100000021402cb18004105090960002282811012502280d145000022c00292c97a80350056380112592f503500d147e0d068743ba80c01801a925c0000097a81a802b5d5540540341a1cbc1a1d0eea03 := by decide +kernel
theorem a99 : Q 792 0xd4963bc4b25d73ec4bdb12c97b6ab7d555555509cc3c1a1d0eae0d0e83463c06aaa0b07587557505820abaeaa854b6aaa09a09a33bef05d05d04c609aad6faaaeaaaa83e61e6bae9e6bae98cd007600ac700000004bd46146a06a01a0d14ee0d0e877501814603018964bd45288d2100232902984008d20d3635bc363aebb0061118223018154100522002804682045800844d8e386c3517600c6146a00abf00004bd750297c1a0d068743ba80c15466aaa0aa04562aa8068a47068343a1d403 := by decide +kernel
theorem a100 : Q 800 0x1aaa0aa0aa0ab81d4160aaaea08ba8208208a082082098f82ab35566e0dd75d5598d56682a82c154160aad50416a82ac2aaaaaa5b56a6a8208208a0820b04104c5c1559aab3706ebaeaacc6ab340c001b5d404401a9800470908a401482d9b0d86c74b6ecba7108100108048506020800414125a200105060484a091050696a8a08408000090a0d2d0200028141208008a01a02425141105065140116000050000097aaa01a0d19ae0d0e877501803b00563800500025ea361a8006a01a0d0ece0d0e877501802bbc0c0004bd40d40008258341a1d7c1a1d0eea03 := by decide +kernel
theorem a101 : Q 808 0xa8381c0823020104104104c7c104d04da5d05d04d04c609a0aa8b076076c0d7faa0ab2b576576555041041008208262e08a68a6a2e8ae8a68cf80d506bfd5072aa8a452ae041541571041351a9d4ea350cba3416c0811000542834b44100028448504820805111220d004941105068a2805007600d82a0b006d8654160045eda85400a814d16bdcb668ae8ae82c060b6016c5af7088002a141a20c498de200050890a0d0d620820b8de22244012504a8283435a8a2a0e04106006020820cc08263f0134136974174134131826aa082a830e04106006020830104c7e026826d2e82e826826304d := by decide +kernel
theorem a102 : Q 816 0xec603b180176d75a9802b1f0dad4c002ed751a800660b6696cd2d9aeba5b76a60302aff01deb530023b5d401b6d75a98d4003305b34b6696cd75d2dbb5301844044044032b00c200b2f198d4023020b00aa0804226d4d2689a89a8bb080c6007600d82a0b006541600db6a15002a05345b072d9a2ba2ba0b018140145b0700000850686b1000050890a0d0d604105080d0049402a034514d6a6a82a835fea82ab54155aa0aa0b5555552daaa8ec104104504114166b041041cab35566e0dd75d558dbaacd541c0104604020820e04104c7c104d04da5d05d04d04c609bb0381d81c092d160e0760330703802082098f8229a29a8ba2ba29a34e03 := by decide +kernel
theorem a103 : Q 824 0x1802d81803810110022a880600e1040096c0a6c3624e20c57600c42040022012141a0100010504968800880d012128a08828328a04401b2a00a00db2a0b006c00c00540a68a696cd15d15d0580c0ec6028c06db5d6a602207600bb5d40158f80a0b635000cc16cd2d9a5b35d74b6ed4c061103b011daea00a07600bb6bad4c0157f80ec16c6a001982d9a5b34b66bae96dda980c0a00ec01b0541600d86541600176d42a00540a68a696cd15d15d0580c0a02200a0195806100597aa15000a0aa080416c0a01089a0b49a26a26a2ec203028c06036d7500238690800594814802905b361b0d8e96dd803 := by decide +kernel
theorem a104 : Q 832 0x28028028040200a15444000a0882044004226c49c361a8bb006300881802010110022a88061a083000814d86ce9c3457600c42043126211000485069689126201004141a40c496310461f4c444a80449408c81a0a045cb175141081008210090a0d2d020820082824b448201121a024444a8244141a5aa28050110060402154440050088202d800844d89386c3517600c0a00a00a01008551100028220811001089b1270d86a2ec018c0220600804044008aa20820c00205361b3a70d15d80310810c4988440012141a5a244988040105069031187d31112a011208c81a0a045cb0f514 := by decide +kernel
theorem a105 : Q 840 0x32b0415702ae0516a820838aa0d359e0e2ad34822838820838838814107105135c6e3450689a8bbe80c0a30180db554044002e100100a02a005402cd86c363a5b7600c0a30180db5d4008e1a4200d2902900520b66c361b1d2dbb00600006008020000166001000205361b0d8e8aec0188400042002141a0000082824b440044141812128244141a28a08408008402428340200020a092d1001101a00928220a0d14504204020840242834020820082824b448201125068091112a091050696a8a014044018100802855110014022080b6002113624e1b0d45d803 := by decide +kernel
theorem a106 : Q 848 0x76000012c0c000097a80360a80056b80a8001a0d0e3068743ba80c0c08c0c2000076ae540201008380040a68a6c2e314d15d84060500503b576540140140ed545e541600ad7546a151816c2a0534535c6e314d15d0580c02d820100220234830402844406560022171c361b0d95d803055008542a0aa011158154550403438c1a0d0e87500c0a040000085069688000105069030042424340220a045008b8a29ac3248a2a0930c501d2d5124928945a5a94494252462512510b2d464e9458cb5480e25820824b12194d3a9008215069a6b3d5040208069068718418343a1d403 := by decide +kernel
theorem a107 : R 856 5 0x3b180ec6005db5d6a600ac7c36b53000bb5d46a001982d9a5b34b66bae96dda980c0a30180db5d4008e1a4200165205200a416cd86c363a5b7600c00012f502bbc0088000163e06d40258341a0d0e8743ba80f5d76ba8ec97a8cf5c4bae7dae05bd712d17b5c35da843719997e2dba5b34b66bae96cd1c701aba8cf515beaaaa83a8cd0bc663319997aaeaa6aa6baeaaeaa6354d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (A (A (s a0) (A (s a1) (s a2))) (A (s a3) (A (s a4) (s a5)))) (A (A (s a6) (A (s a7) (s a8))) (A (A (s a9) (s a10)) (A (s a11) (s a12))))) (A (A (A (s a13) (A (s a14) (s a15))) (A (A (s a16) (s a17)) (A (s a18) (s a19)))) (A (A (s a20) (A (s a21) (s a22))) (A (A (s a23) (s a24)) (A (s a25) (s a26)))))) (A (A (A (A (s a27) (A (s a28) (s a29))) (A (s a30) (A (s a31) (s a32)))) (A (A (s a33) (A (s a34) (s a35))) (A (A (s a36) (s a37)) (A (s a38) (s a39))))) (A (A (A (s a40) (A (s a41) (s a42))) (A (A (s a43) (s a44)) (A (s a45) (s a46)))) (A (A (s a47) (A (s a48) (s a49))) (A (A (s a50) (s a51)) (A (s a52) (s a53))))))) (A (A (A (A (A (s a54) (A (s a55) (s a56))) (A (s a57) (A (s a58) (s a59)))) (A (A (s a60) (A (s a61) (s a62))) (A (A (s a63) (s a64)) (A (s a65) (s a66))))) (A (A (A (s a67) (A (s a68) (s a69))) (A (A (s a70) (s a71)) (A (s a72) (s a73)))) (A (A (s a74) (A (s a75) (s a76))) (A (A (s a77) (s a78)) (A (s a79) (s a80)))))) (A (A (A (A (s a81) (A (s a82) (s a83))) (A (s a84) (A (s a85) (s a86)))) (A (A (s a87) (A (s a88) (s a89))) (A (A (s a90) (s a91)) (A (s a92) (s a93))))) (A (A (A (s a94) (A (s a95) (s a96))) (A (A (s a97) (s a98)) (A (s a99) (s a100)))) (A (A (s a101) (A (s a102) (s a103))) (A (A (s a104) (s a105)) (A (s a106) (s a107))))))))
end Cp11u2d4
namespace Cp11u2d3
def R := chunk B p11u2d3 p11u2d4 861 10
abbrev Q i w := R i 8 w = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d3 i n := chunkSafe Cp11u2d4.safe ok
theorem a0 : Q 0 0x301bf7bb165eb71d8edb1d8b2f5b8e35e3916057c607a078e149f4a7802f8dcf23ee2cbb9e2cbc6ddb01bd6d94ad2c91592596d95caec8ab95c900fd65340d2c054856bd033817d6c6d5328d62a65181512a552a2504b12b2c4b02ba404f95811d6403f49628d48a4912c562b01bd3912c564ba4962ba512592e174a15e24352e51a15e2435900bd65e8ad4aa548561294566a9533e803d0400742b350ad4ba0721ee5b20785da49827ad985db338529e51c51aef4ba484b305254780a00a00028802085180000a19001085180111e440112288200d8490a004e2807d1cce68526d1a28d1cc4428f45fd8ec02f2546529cb6547488b2cb3ca8e468da2b4732ca2c9ed951e9633198a337de5992faa3c0bb9c26338e38e38e3096596716716716596401f890c9c49e4364fbef28b3890c868b3683ea4965925ea1525ea40d3ad71b07520d2fb045a41a5f60acb2400752a152497be9abdc486b2454a994b1f57bed0d7a91 := by decide +kernel
theorem a1 : Q 8 0xfa924925e822a05620e281a41a41a5f608a8158821b481fe922544966b144a6522545efa8948ac49e56291457be80c1f524bd44a492f41157a0e281a436086e90690697d822af4139a2503dd249452af503bd23890d7aa63ca97d51a4528a5f406bdf57b0a6bd5efa0e706fe20d7c7dc7dc7dc7d31e2fb39bece6fb39bece6fb319cc19e0c705fbec16efb057bec14febafd51fa43f547ebafdf487e827d2a7d492492a41a7104185c85d2896962944b149025d2c96290ad24924125125ea480612cd24087494a941992912b225248951249134e43356954374a2a8cd5257a85689c426a651a9888d6448a9227109a8922512a54ca250489240fe894483124a28924a245488a06965911c6698a82ab3115016545124944ca899509047a89452a8a55eaca2c0fa92596497a85497a9034e07520d2fb045a41a5f60ac85692950a92491c486a5ca34ce3cacb14523e94d4a994b15eaf7d03baf522abb9924e3ee38938dcf1b71c490de21bc437890c3613c43673043e24e223254789207fc487ee3cfa03f7d03be3ce243c48643 := by decide +kernel
theorem a2 : Q 16 0x19f0cba418f0c385fd1282ee92c52463a5154c2ce616f0b3d38a859ce174c2e170b31c2c56a1682bf890d06d055f121a9436a358a1583dc17ebd39a414f514a147db7a42b4b3f423e9452843c0681fe816ea215a158ad525225128949251124e44aa1b5436950550550436ae4aa39a0dac5425469053d138aca25112964b34815e89596c33252251289492489251448cc36330da2466ad2a8cd50d8cd943347341b58a2562a12a34828eb1489c794a1212744a514a9029d128944923325225128949248925144930a269c50cd5a5519aa1b19b28919b2bd40f744e21344a9888d42546924a284edbd138a2528a54b340ef44c3da2512484fc26f24812f84570930986331915b21b6436c8ac560bf254714649ee28c91593093dc093921176490838b73149951151171c5914915115117115915159847d12487890c964908bb3ef24365175b38f24391b3ca243c487c83ea497a894925e828a0503486c371b071a4154154360b28144a0da49289949958a67d51af595ea952f54596c0fa925eac57a925e828a0503486ed71b071a710690697d827340a2506d2087a4a2952083af7121af57abdf546bdc48697b8f297be827d45eaf7d := by decide +kernel
theorem a3 : Q 24 0xae388cc954154154155ab9566b0550495439e0e2a86bc1c555582abc4c6ae559ac1c5555824aa23f07154e60e2ad4c37ab0557898d5c1b09838aaab0433e0aa0e198ec11984fc114107028b041073820b0703b1221fc7dc71c71b9e36dce478e2488df1117e2ab113e263559af155dac32f893888c9db7e2484df1b9fb8aefd01fbe837f111e2cbc596cb19924887d1249283ee9128925144a19a24661b5695466a86c66ca19a4177489514276de942425e8e6bd10b883d62a12207531e54276deb15090ffa2528a5481aea2cb607d483ee81c71497a08a8140820838821b04105f60e40a48e683de928b242b48a514be80d2f562bd531e54be80d62bdf43cea2f57beaa1df243ae895439e8668140a04c6ae05505f6ae20e2a86c10de2435706c260e2ae23324905504e6a821b3998d5c0aa1b061673055070cd95466c822820e04e6082730590703b038a550281c5620a07107020ab6b041c7107d041c7d31822820e20c2c1c550e3e21bf0410595702a8ae9469059a567880e9a5f60e2a86c1671e555986f907155f7ef20b20e20e38821b744aa1af54a050281318381041241c410de2430710437890c1d8da0e2086c1541c710550436ae05506905507528834b208a0838144104e60b20e07606d692491cd6292b5839028104158821b04104e60e40af4e6928b244a4528a549f6b144a98f2b13b6f58a2490d3a88568562b := by decide +kernel
theorem a4 : Q 32 0x254fa9249454834e20830ba617aa85a58a4854e912962944b1484be924925120bd4909bd251235212a52a4856adad239a49247358ab5ab92a9505505558aa1b04e6ae4aa49225439fed12894734bd429f398a5d12a2425758af4e628f511cd13888d13eaed12481fd1cce7ac4a28a24925145223ab3ab289d558aeaab24b289d5951458a2542576a409a84f2a451a51129427f6a28a4143a4a295452a251289448cc948944a25249225444928a269c50cd5a5519aa1b259543633657a84beb624344a24e6a636a84a8d24912a12235142450e89485684cea2951381f524924bd58af41850281a41a4158821ba5f60b2814925ea13fa25448569148953dea3af57ab15eca277517a89c7944fa08f5efa0775efa0fa9244a252497a08abd07140d21bb5c6c1c690690697d822af4139a2512909bd2514abd42675ee24344af7d48a514abd5efa24f5ec29af57be83124a28a249448a91140d2cb2238cd2cca41a5988a809cd45128928a5514aa63ca8a1208f52c29a84f2a58a35094a13d4752a8a582475ea9545e83ea497a894925eac57a08a81a436086e90690697d838d2fb04544a12fa49212ba39a8a55ee2435eaf7d531b54bea8d7a97abdf449ea297d123af7d := by decide +kernel
theorem a5 : Q 40 0x32718fa329a317351b65187a32a230746222b098bff80e8db28ac5688ac56ca22b17b90f80f2a8e0bbcd96582b92b32c9455e25f05fca2500544a60512812844045052802a3b3028028158440858d56604a894c4b28b1d4afbd98154b05ce0512cbf3128151416682644aa58990a512a05b806249451249442a89034e9a99482a022d2cc514497aca499c426a284f2a582df5094ca514aa289f69448816b8028140b3c01d880248c600a05003230008056604476630aa3088152ce14c0a201580b35eb282c1941b15041b0b340af1ac4a25144925128855aeacc67590bd466cc535154823512494b10aa284a84f2a582c749451452c15fa12ba517a25000440a25100414a00088a53028158440a452b3025028644a02082960add4bef2a58a50a512af409400110289440105280022294c0a0561102914acc0940a1912808202544a6199546a582b708a97de432a58a5f54a255e814a62ca2a22a22fa2c298a88a8c0c54457d8acecc5945965157c59c1512994e47e94d16659cf3e893d1 := by decide +kernel
theorem a6 : Q 48 0x128028144a04a20082940140a006422042c6ab302225312ca2c712a25312a80552c1253d8940414a05448654b105289503bc0145128028c00201140440a0546c630bdf708814119b814116131814221660545d630a13088141197aa7304584c60503b03270011a80701d8228a0804502820e7128d5c544a62da88be8b0a62a237746c628dbd1146ce35f84c62ca7b9463e8cb05af0585972805e14d770cb0a6894fd06fa225946ae00a28951e0b844221052800220503b08810b1aacc08259461e04a80b3d4024a7b128a34f0889451a3a8867ea015612a9620a512a06b807d0502b0390208b0af4140d381d48348348cbc11693182b2183a492896692c564ce3ca4714d628a49948ac57abd4bdf4c6910466ea16a9cb52a9548cbd0b498d520bee9d938d83a9c98208afba5f60c2f42c574c2e906980cb0b069c69d4cc79a51ca3a71469a6994a34e34bee97dd34bedf663a51128004a20940a020a500064221102810b1aacc09653d812a0a05832a581108a8166a015052895033c0940151298144a04a1101052802a3b302800561102163559852bef660552c17389653d808209912a9620a512a0638 := by decide +kernel
theorem a7 : Q 56 0x402082000049408880500000661408893910122284a84f22582c7000504504b072e02962158504a0c4924a28928b293206980b3190410599940724a28928a5514aa28a2514aa29542411ea596a84f2b451af6513ba9545ec758a53165151298b6a22fa2c298a88a8f2284d115f62b3b31653dca2c74658b382b3ccaa3843e599610d129fa07747589329449449448a911d598b56756642f519b31153559a9046944a1238f52a8a582af522499514aa2954f794a126a137a9544007128028144a04100414a00a0500325bf98440858d56604b29a1112ca2af500aa5820804a82940aa524f6220a5884ce0664a41b48949225444930a2611986c94330dc2c66a86c9651233650cd12912731c3a8895093da5ea25444a889481fea2252cd129480310082080001250222014000019850322090f60911424080282282008952a5985012a59758946446a289249448a911d596798cad7590bd466cc454d456a63ca8a1237f492514aa2952514b006a127b52a07ba95442b := by decide +kernel
theorem a8 : Q 64 0x26629215145222a445034c20b11c8698a82a98e22a023b514492514aa29542474ea585350911a96005d425452a8a55eaca2caa51440b4924816a54caa3b4caacaa52a95072aca6556533e8edd130469924468965469249944a6532892532854ca1506d64cac250250889409440104032110032cfcc2200cc6a0464f61965462512a8194cc1032020990ca660e7c452009900c4928a249289151034b2c8ede334c54155988a0545124944ca4ca2533146a12a2952957ab25932c824a4924912a225444830a0690410410d82c83882ca2416524912a225444a8894895112a22545ea8b15112bd5228c75e3a79249e924aee5a4c31965939b21be59b4966425924472064c1cffa4384f30064c15bfa438eb27d75c51a8c664a44a49244a889511286633261633448cd9449390cd24912a12a344a89225427a8e8e6a22532895124493ca2491bfa9149ac4a28a24925122a44756632b567590bd466cc454d456a28b1514246fea5813509e54b058ea249950951a95452c1cba4a2966e3d424d52a13fa95442b := by decide +kernel
theorem a9 : Q 72 0x9409513d882508894002a08015a23ef088942200ac0258d40961ec4b28b1d4a49ec32a583e7104b29a25504aa581195015a944a99004a85604020820820012403219106000198d4090f6245182432a41ef88056056a6e445090056a12a08800a007d4b0697a9240c2bd517a0e2330d82810dd20a0550d82ca0d82caf5128369941b4ca8bd44af57a9948a657be847d32bd5efa00f5ea6614d224f299d494895112a2492254289261d59d5944eacab4abaaacd2ca6756532a2271e51289247aea409a249e548a34ca65138a2560d80d427944e3ca848efd24ca59a652cd128944a24177384c66638e37386bc79c4d6cb2cb38b38f2c84f1e5909b2ce24324363cf24278f248f1f167de59d9fbcb3b3c486c90f1e7121ea4a44a88949248925149334e5aeb4abaa9ab2ad2994ca27121a254c7950951a24549944a5142477e8944a9024492117422245298a48a88a8da2db88b0a62922a22a368a13c4564862a32a3692a3c4982a25344a6cfb39459e7121ce6dc4868c88154100840834c2ac8698a820aa63111054008ed020d30ab19a62a082a98c444150023b055c000411d7804504105804760820800100e := by decide +kernel
theorem a10 : Q 80 0x1af73d9ec81f2236cbb344946488c64b6886d9651965187c90387b1193294e490264cb252425e48940c894c0a2517660232a080c300001584550a80889412284c332a8d402a96000912a0a502a0022432208856066492b139124a24984a256a7219ab4aa33547ee33655257a860eb1594c79531ed122a4928a2251292254a1225225120b6061816c0005611542a0615da0502b011ca8ac2ac8088158245b4322b51aac8155158a00240ac56407542a2b02ea00560644115158198ffd0cf2c330da552a951fba8aa19e19e198cc36a8ac66336436a8cc962b258ad5c4679598f23398f6a86c55496a8cd58338a86c661b5466ac19b2216a86d55436a922500502894000908a080140a000090892c6a04b2ee3d402a960128244414a254040a0820950ac09409513d882508894008201944f6111284400096350a524f61952c1f38965dc7a82552c01052895002542b020104104100082019088830000cc6a04a19520f7c0a25509e548020a08800a0 := by decide +kernel
theorem a11 : Q 88 0x2d7722ee49e92488e5a4c24b2cb2736437cb2130db321cc924471464c1effb09e614c9853f486cfefdf7f7146a3048ae9113e1223a50a4a248c6a54c828bd59069059a41a41a59045699045699279499c52650ad3285699652650ad32856bd4994b3640691f766966829e8569942bd625128a28a24a245488ad7565911c67566330bd466cc454d566a28a28928a5514aa63ca8a1237f52c29a84f2a582c741b51427a8ea5803509354b057e853ea551009ea623904724b592488e1ec911c3b2f8cb243f64e6c86f56cfcc911b3f390924911c3d922387b3990de1242f80324d8427398a5e04c9119cc03e0fa97a9250a892f564c839020820b20b20820b20e4c839251128949944a1512995124caf522bd4c92bb5ecb5324f2b451af7d147af532bd67f7af73dc87b96c3da32a24c9204d1b6322b4436cb28ca539458f0471470f623265921ee04c9664a481fc908a2343d8c35ef0f600198d40d0d632368835ee0b611198ffc6bdf5a98446813191b4402b02b088cc7efab3ad4c22050327d70da82cb606a350582dea001984fc43dfccd46d87bf9903d195125188c35a36cd7b96d120f905ea68ca539463f0472070f623265921ee08c9964a484dc9 := by decide +kernel
theorem a12 : Q 96 0x12812a268444a2923c2225002282005689a1102b1490e110056012c6a14a2b344aa58a51591fc4aa582ef12896540568264012a158062494512892891522281a59644719a6520d2cc4540456a28a2499514aa2954c79514248eea59ca84f2a582df5314a29600d42766a54fb52a88565b81924a22a22da4db8930924362a22da1bb710db288b28a1324f70981326529ca2dfc4872c9608f121c09db890c5262aa82d55512a8542aa82d5541695055055541318272a890ae55505aaab295055055541318272a890ae055541058572a082c2b81041c005400a85722437ab2614486c8ce4a251289272249ca82d5237a5415415413193912ae50a8892576a411a24911a92069115d138aca22544922d00d0a85ae895912b2a482f564a24950944c44939124e5416ab29505505504164e44ab9444a65458a2512488d48134493ca90f694292ca22544902d0a8542a25644aca924919d22628522512a2249caaa9505505504364e44ab928892576a22549034bd648beb14b288951248b40342a167a25644aca92912a225249225644aacaaca541541541655c954ca8836a451a4ca2436b28944964b3496689592ca4 := by decide +kernel
theorem a13 : Q 104 0x619ca9ac2a32a294a2614292c822d2ce3c82c92c924d704564264b24f208ac921e6acea0c2f519b208a4b3a8ae4649a592598892cc4690dc25988b2032590d9b11a42df11259a4560bd77c924c61275df2064f30f05e3223659c59c7964264f2c84e324b2480e04c9e60fbc3709e66cc9e66cf10b3cd993ce203727b834faa1689de8c6a164b06178820c2df70bd6170b25c2c970b07106160e28190b85927c960e8583892e162b041a52a612c960974a44b85c2c06216b385c2c970b25c2e166325a9616a12e162b4a9f52492492a41a7104185eb0bd6174a25a512267a41b4b1485692499493290497a92f52480612cd2415f4a54a242b482ae94a944857ac4a322351449449448a911d596798cad59d642f519b31153515a84931d4b026a13ca9611fd48932a295452af528a5803509354a89cea5510af5894649bea289289289153565926bc656aceb217a8cd988ad54267931d444a960bbd48932a29529506d28a580344a95055d4a929651992912924912a225444930a198cc9858cd50d92cab892ca2466ca49225444a88951244a848e3d12a1223449ccd510a9d458a889402f520b1c97e4b79095f24253c2498e5a4c31965924fb21be59b49664259244736de4c1f386e13cc0190bc0648e1e0b9c92e438532412f05de03 := by decide +kernel
theorem a14 : Q 112 0x14a720b0a72d44526429c82ce4509a2286c567662c3dc3d932c90f71129a2539cc51c21f24b30868921a726457505abaa8aea350aea0b564295d417ac27beba8ccc6223aa835df3aba82d58ca57567556324ef85ea3331888eaa0d4adfa820b5751992fc2a3bd41058d464e0820ea000751a80c0ccd019f1a92d464a8f2151928bc52151488a911d4170ebbe42b52b3eb212af955c666388a9a953d4c446a28492dd4b046a122352c18fa91222ba8a5514abd4a29600d424d52a0cba95440575602ca8f2292292445079140d98e232d5095dc4644d505c3aef8cad4180aa082e22a2a3b5145149cac5450931a9604d427952c29fa49113d452a8a549442a885418f42a8809f24e54d6150105c54824c285259045a59f4460b24b24937c1159b4964911822b248f8c8301661608cd9045259d5672324c84966224b3112707096622c80c944366c4690c3c4496699582ca6f24327b0922396922386d8cc64a5e52764366366d2576c947e324c223922387b24470f64c25770a64aee14fd0bfc2992bbf408fac85174995132a28a245488eacc5ab3ac85ea336622a6ab3514509257a95452c187a8a2450f514aa2957a9452c01a849aa5417752a8807e942ca0e0a05254aa41a71041277ea63a512d2c5258a512253a592c52183a4924ca4124944900c23524924634a54a244ff := by decide +kernel
theorem a15 : Q 120 0xac20c90180c04106107030839584162305990166405907106106124c60e66d06127907425af8a830820aa082c1c0c2ae901549d11061888301860a08b050436f3030838184186406020820c20e06107480c20e20c20c2498c1d0da0c2488c1d0f7de2a0b2082a820b07030aba405527444186220c06182822c1410d7cc0c20e04105020e07205020ac410590518f038158e072041541c0e055555148301040208208208263066041641072a73041041041c4187107107038839504b4e0fa0820aaf121838820bc7907107038838127b82082483014582ab045547fe0aa092aca657480e946919b838838838838838e263071968389223071c5960e20aa08208208388381c41ca8258f07d04107107107038838127782082483014582ab045547ee0aa092aca657480e9469197838838838838838e2630719683893c838e2cb04b3fe965d2a8140a04b1e8131ac09cc1c0e4c104139827307027307030b7d8208248209cd50d822aa1b055055a4574bee94697d8273045609cc11582733998c11582730456737582925ea497a97ab15e838a85a04b0fe95fd028906995838a44115a494f50ad64d4ab26932734a1cc46bd56b48ab5af57abd5eaf7d31af57abdf787e0929244a89248951120c281a590595415415590594482ca88949944a59444a8995112495dd49ca249e548a344a4ca59a452cd12b2256 := by decide +kernel
theorem a16 : Q 128 0x665edbdd8b2f5b8ec597b6c762cbd6e3b1c8b27fe36e3de38527d29e29e391f7165e243c59773c5978aa0b05977d59ab2ac05956025cf5490416ab31aba1ec10586f95702e26a82c1623559d62ac82caac838aa1b04164aed5ccda082c9e55d0dbac5415412cfaa082d566357020b5702f7ce0ea0b055576baf754b7aebdc104105822822822821df07020b0702cbbf198cc2f792ab31c3d86f905979d911c65939965d90df24331b2130df2c84f9df3b2cf21b6437ab67e61bd5b3f30db21be59d986f96766730ebb2130df27375aa0b05977d58758a82a82a820b57020b57030ab0838aa0b04164aed5d0da082c911aba1b758a82a8258f54105aacc6ae0416ae05975c1d4160aaaed75eea96f5d7b820820b0450450450439e0e04160e0412e7820a041c0e0414082b15416415ee0702b1c0e4810412c7aa08263c0e07020aaa8cc0cc1041040208208208263041c082c820e05aee4927a492bb96930b2cb2c9cd90df2c84c36c84e40db2488e28c99f3f613cc29930a7e90d909fbeb36dbad4d6b538446a6aca8aa552b5352aacea3bd59679d59d599ab2aeaa961f55590d98f515aacea2b677ceab3ac571d595592757a8ae04d5649e7515c51aaceacab8eacab83603d456cecd5671e7515b240719ea33675598cd9d566a871d515aacaa2b05ebbe54cb8f199882f1d77c35e3c82cd6c88d9659c4afece3cc6cc6c84f1e5909f3d3f659c590d96fd909e3cb25b70db21be59d986f96767886fd975e3ce2eb := by decide +kernel
theorem a17 : Q 136 0x56251911a89291451448a9115596798cad4166320aa0b3115152da8a2c5450931a9604d427952c1a7a8a24ca8a5514ab151424c685803509350b068e842e8551019c16bb90a5f24c6125772d27986d6446cc671671e59b49e5909c98c24c700649b0bfe4b245f279853279853c441f2d279c40bea929128949244a44a889272acaaca5415410daa086c9c895728894ca8892576a409a249e548a348a1e894b288951242b40342a19fa249103ac895895196cf721ed1b6222a24c87b90268db191510db2cfcd187b87b14a728d3e731473909932c90f709660a487fc980aa0c52140820c2b02c83a02cc0632083082c938b045045045676735922b208c10416411411552d93492cc44946220aa0b31104588821f78882c832bd6251911a8a449449448a911d596798cad59562baaacc454d456a28b15142756a5813509e54b146a2499514aa2952514aa29507bd4aa21583124a2254512891522281a590588e32ac5415437115016545124944ca8995145092fba6672a13ca6628d44a295452af5651614a725151298b6a22fa2c298a88a8f2284d114362b3b31593db2a34658cc15129a2536796547087cb32c21a3e879d1 := by decide +kernel
theorem a18 : Q 144 0x1505ce5456a6b565940a050353581655cab2cf2ab20b2ab20e2ab20b24aed5ccda0b24f2ae66dd645415412d3aa0b21b31ab81655ccef9c1d59555576a2b559d4560820b20acc1141598223f0702c83b1af5b8d787785db02cd7b1acd723c13179d68a53c13ccbd682cd7aef17175c5b76c6b059af5b8adfb16cb60b1d8a2aaf2a0ba9977d5875a9d4d76a82a82a835357035357030ab0838aa46f06a64aed5d0da0d4c911aba1b75901541317aa0d4d56635703535754cc3e0ea567555576baf754b7aebdc1041458203045046ee088dc1c0d4c1c0c20c32032020820c20e06107480c20e20c20c2498c1d0da0c2488c1d08dbe2a0c841541058381855d2420aa4e88830c44180c305045828222f981841ca985c104104107107038839504c5e0fa082abc4c4e0e20e071070255f04104906028b055608aa907c154125594cae901d28d2367071071071071071c4c60e32d07124460e38b2d505ab08ccc1ea82a82ab54155ab8155ab818a91bc18558415592bb5743682ab2446ae86d05505505578989c155e2635702ab572acd60955c1555cad4c12d8cc82e0820a2c1018228235f0556ab113838155839566bc6bd68ecc0f85db02cd7853deb4529e1b7e65eb4166bd778b8c3e2dbb63582cd7adc54fd8b65b058ec5155799a9aed9a9977c170c2e60f5598e1ec37aba9981d964a2e1b0d919c37ab2180d9f986f56cfcf5640f659c586c361bd5b3f30dead9f99cd90d98d90186cd646ae7310fb2130deace606f := by decide +kernel
theorem a19 : Q 152 0x440440030d48800006110400182284a0014228008a4708c65064c310d64d86c76197d66ec0188040041040105069680c80190c80330a0d0262402080328016093a6200d84a0d1424cae0596a59caa0f614d4502202200a3002d220000b294c4010404088c10c024708c450450008a10d64d86c327c7566ec018440445b404401a9100c29ac0180410488884028425014000a98621ac9b3a70d8eacdd803088088c1100522010403008200508a4708c450402842510200228435936191e1b1d59bb006201115d88200200828110cb3c814014000661402b131e444488a13689618fc48022828251e84a282586374b394015c520ecf721ee5b0f68ca8e92409b2138c8ad1ccb28e09ca63f8238a3823813d2c8a390264b325254785298b28a894c5b51298be8b0544547914268da28ac564544f7298fd194c6f0570567995473947966551c44a7ebad1 := by decide +kernel
theorem a20 : Q 160 0x128028c110088000296ed1816c02a8202211011800051d68464205051c20a0110d44d86c763a8bb00611025006044000140942080002280091082814084351361b1d86a2ec0180110882d8028542a00a20004a800a5c6d11408814208290281094d64d65d64d65d95d64060b600004a010081280288b10a000096581a0029420a0502089a89ac9a8ba89a8bac80c220222ecbc04401a9100c2999c0184a104022888c2470500149084a02471b4208a10d64d95b86c75d7600c2200028c1100880002cb6882508202044045001402a914084351361b1d8ea2ec01ab0c51404106030cc924924a289249451451248a8914b225624d0d9a49a4bbeba4823c9740a0000004280010008280001241110251250126c2692692ec2e93d4725d := by decide +kernel
theorem a21 : Q 168 0x75f3ab8349d3c1474706906906939f828e6e92251cbd248e4e91c7d238ba470f489496291bfd1bdd1a6d0e86707ad9a69b7db7ba7dd3d0e86aaa0a05549249449258a09208d04d48346a34ba7520d50e9a4154a49249449249237fa490411b0b3520d1a8d1e9d4835435710502082810410710525ea49256b491291bdd24962945e9afb34d37d367faefa83f6860fa925eac52497a0af41c5034beed66ef071a41a41a5f60af4139fbe0f46e747348dbe924bd46d75efa6cf5ea452897be893d7abdf4d8ebdf4866bf35be26afc7dc7dc7dda7e3ee2fb39bece6fb39bef69e73f4e66a77d9a7db6fb34bbecd1fe9a1d47eecfdf79f7d03bb6fdf48667fe03faeb75d2aac503484956920912944922424900914b148cee0236166aada353a9d410f4eab88281041408208388292f52492b5a4a2467749258a8b14a2f4d7d9a69be99bfd77d41fb43 := by decide +kernel
theorem a22 : Q 176 0x20d2aaa0aa0820820aaa82777552052408cd12a8276f5a9d7d50a804d04d068669a09afc1741418343a4f1e082082082083883882a838304104154f3e09e5d5a55841a4eae0aa0d20e208a0e2082283e9b43a19a6fa6b7f5df507ed0e9a4f1e0a4a94924923a3a4922524787491dfd241046c2cd46aa1a357a7520d50d5c41a410410410410550706082082a8276f569541a4e7e0aa0d20e208208301f4d34d34df769febbea0fda1a049069c1828154157060a51248e5e924bd512497a97a9456b34d36d66efc99b6b76d683b5d0d53bbaa950554a82a8276f552b5af52f5256b492393a492b5a494469afb34d35f7b4f7dbafb41bee874a40d29249244a412471f492411b0b351a8dce8d4ea41aa1d2aac41481a52b5a492492895ad256b4924920930d0491b0b351d9d1a8d3e9d483543 := by decide +kernel
theorem a23 : Q 184 0x471efc01861840008004100114228004513dba8940800843593620e1b1d25d9b6f088088b6808803522018535803008201196848e0a0048a1095050008a10d64d9bb78838eacdd9b6f5710694582b1050208208298692c924924c358a8962962a2c42c710a636fa6accd59f4fd37d77d08ffaed2a82a909241249251224289248245240244046c2cd47af46a753a84fe9d028000001008000010400012000a125025a136136536176176513bc2ed29034834849248244a49209249048a58a48d859aab68d4db4ea137a769481a5249209249238fa49248546c2cd46a3d3a7520d50d50c1f524924bd58af4185620e281a41a41a5f60e34bec16562086fd21a4db491e9d1cd12a2c512914bdf57a89517beaf5158ac7d21af7d5efbb3 := by decide +kernel
theorem a24 : Q 192 0x52810503484bd49209248048a44a496291210a91292471f4a048808d859a8d47df4ea750a7d3a33c18289055055055055c1822a48fae924912a2492514509f1a252471f44a456d6b34e669ccd3e7a4ce6e9cc52e737462012000010410000020800024a00284804b7a682cd059bebbea0fd147faeaaee64932fb8e24e38b38921bc437886f10db21b39acf1271e49240fe43c487eb3eb3e9f1d9c487890c861100014618604400016529883088202044608a0024708c4500aa411408a10d44d86c763a8bb0078d7a0bb6d08b2665cd24c8c92611c8893ad36d34466baedae88c074aab1a41a424ab48244a512489092496291bfc048808d859ab76e9069d4ea0a3a74230f630461efc0184030c05006d750304761a4211011d84846001221a5b3620e1b1d25d9b6f := by decide +kernel
theorem a25 : Q 200 0x155582814082082082ab0725ea49244a55ac924912a245566b4c3495ad448aaccce8517137134d35f6ee2ee2167c5d447aa0e24a5510e1255a4ad69244a492242892012292393809134d859b0b40fc2cd85bb0b761663859b4aab1050348495692092891214492012296291c5c048a492451b0b35219d1a9d4ea0afa76940834829249249449248949449242a44a511b0b351a9d4ea153a43fa76955620a069092ad24122524a24900914b148e1e0244236166a42fa353a9d41574ea54a1dd2482a56d7e174a1be985c2c285a71a486748259a485f0a24820a24fb096691c1d0512f4049215d259a4a2484f423a0fd241ba4a56924905f4c28e74e2827b9a858ae174c2e170ba61681f85b2b18586d02ee342b15a4b4692cd12a6edf76e8e62b4b315f4d24767add6d12a56eb68915a59cab15ea03d00e8ffec9fdd62b126d5e9fbcfce082b104104109209129241249629620295246d26ad1a41a753a829e9d := by decide +kernel
theorem a26 : Q 208 0x5690a82aa23c2a9248870aeaa80a9d7c1a69a84735d7433eeaa918e0d2914e0d22945505560aa0a35d19e290556ad34930d20aac2a8820834814a34838d349d5c0a51011a69a907e8d4ea75065d3aaaa8c705029028140aa912e1545505569509205620a069515055615c0d202a8aaa80aa202341351a8d4ea75063d3aa836b04154109629240b4b108549209240215245a474f010a0526d2877859b49b4bb4bb4861e975545f828104104104107104549245ba492ad22bd4a9258a50a891c6d58a4b151238ecbd638fa69a6dacdf5df5df42ffebb4d28a740a0690920924824524913e8048a58a474701220236166a41ba353a9d41774ed2aa44b83482a82ab0554438a4155ab493482ab0ac041040a51069a4e7e0528a34d3520bd1a9d4ea31a34106d6082810424ab49225255842a482490085498691cdc0428149b4a1be166d26d2ed2ed216fa5d := by decide +kernel
theorem a27 : Q 216 0x828104038157149240a05020aac280aa010010400013413413553417417410db82e820920807020820aac1041041558072d55008008200009a0ba09aa9a0ba0ba086bc174104104104104104155806020aa0004004d05d04d54d05d05d04c609a332550550550550556aec6d055483838aa0ab5324460aa0aad5c4da0a23c1555541146688208209ddc114114107137134d35d77177131e26aaab5466a82a82a82a82aa3bc1c550555582a82887055555060ce0208209dbc1808a08389b89a69aebb8bb898f135547fe28f7252a95049049051deaaf5244a495ad249449256b49234d399a7335f6e9cdd3998ce66a0502b1041041041c41492473e28df492512497a9238a44a5ea589b52f4d34dc9bbe9bebbe98fd342200088c0610002080208082004c4101822b08a08a041086a26c363b1d25d9b6f := by decide +kernel
theorem a28 : Q 224 0x52aac4149521255a4824924a2448512402452012202355351a8d4ea7507bd3a11000146030800125a20082020802000c1158450444841086a26c363b1d45d80355548f92954a824824aa0a45c2b9557149240eaa02950710ae041055051fe15d4055500004d04d04d54d05d05d043be0baaa47c94aa5412610490524eae449292f52f5227d47ba895ad24a28a225256b514ab634d399a7335f6e9cdd39875ce6eaaaa47c12550ae041055041541c42b903a82a828ef0aea02aa800026826826aa682e82e821cf05d55548b82a82082a820aa0e2158082082a828ef0a80a8009a09a09aa9a0ba0ba098c134663307060a54661255a49249239c24924a244851249240b0a052a40294054d54d54d54d85baabaa871d575555aa33487aa950550550556ae5ea496296292af146fac924912956a548b495ad452aae068517137134d35f6ee2ee21bfc5d := by decide +kernel
theorem a29 : Q 232 0x35d754a3eaaeaaeaad4f5a9abaaa8bd55d72baabaaaabd55a9aad29faaa8d719ebcb5755553cfaaaaacd55baab34d35d755622755ba3349faa0aa0aa0aa0aa95707154156a6ab4a782a828cf05555504519a2082082797045045041c4dc4d34d75dc5dc4c789a8678a19a47d5a5519a51d525549f8cc769229d2255ad451424f7e97a944a28a1292f44a48f1ea2956c69a7334e66bae9cdd39887ce6eaaaac414815424ab49209244a49129121649201229629247870a048808d04d4e346a753a842e9d57104145b8281041041071072c1a492492ad649629249bac522962962a24713dba17626e26b8d27e9b8bb8883f177586488140930984149249251248949231244fa48a8923bfa449a1b34941926bae9220725d08a292f01118003080410001040410619651410045050200250d64d88386c749766dbc1042492402c9258a40240295000026826826aae82682e821f705d := by decide +kernel
theorem a30 : Q 240 0x767b90f68db0f68ca8e92409b2138c8ad1ccb28ca139458f0471470470272ca96f92409b2cc94951e06249451449289488a0696595dc66966520d2cc5016628d45128924a2654252cea284da998a35095094a58bd4a2d146a407d4924bd50af542bd4850720690697d82cd2fb059a5f60a141de90d26da89944a65242acbd517aa2c625efabdf4cdea2f7d33fa8bd26d5efa0b5dc924f61257709e61b632cb2fb6437cb24f2c84f991c8db2592613cc3dfb09e7990a7cfa67f84f3c9ae4769eed29dacbb4476f213b4264309f3684d2be235188c27ca8f92990f80f6aaa920aa92a12c524924912144924920e1201200004d04d04d54d05d05d0447e0baaaa91f05519e2a85702082a820aa0e215c4920ea0aa0a55c2ba80aaa00009a09a09aa9a0ba0ba088dc174106904100e0410415582082082ab00e041d550082002080002682e826aa682e82e8222f05d := by decide +kernel
theorem a31 : Q 248 0x7d050281061f57a0a141c81a41a41a533e0b34ed3c14283bd65a4db491299490ab24bd516312f7d5ea42ac7d65af7dda7a88526d58facb5efa0a69d42d52a954a67d434ed3d52283a905f74e4c10597dd2fb069141cfb21d30b6dd20d24832160d22c2f534d24d329c59a697dbee97dd348b4e2fb21d2fb7ded3e9948a4db4e2fb21d22b1582d772493d8495dc27986d8cb2cbed90df2cc8db2592613cc3dfb09e7990a7cfa6a784dbe90f99193cf3ac4a32bb5144a289289488eacb3cc656aceacc6617a8cd98a6a2b9be751f7ca8a1299751427952c163a912652514b12de836a284a8a588d3e9442b895f52024a4924912a144a42839034834828905954360a141c488d225321b490aa28912a12db44c4a129f690ab1244689510a4daa409a2495531e902d449874924b69e912ae5595594a82a82a82caa895732a34ca8992576a2249e546546932cb6d321b4912a2489892cd9469748959951a6591992912924912912a2249850cc664c2c66a86c9448cd9448cd924469129284a2544912734895094bfa84a3d3a44a65128524468925124a5df58945144924a25222a6acad7590bd466cc535661ed45236d129944a8949ca494509e5252252c46874a2d0f6a4 := by decide +kernel
theorem a32 : Q 256 0x4a04a051281022020a50050280192da8c22042c6ab302594f61112ca2af502cd4028944142604b294d040552a83d3fe220a446d700fa92497aa15e830af52f41c81a41a5f60b34bec16697d8291077a434942ea2651299490a941ebd517aa2c625efabdf4d9ea2149b57bea79d7be99bd45efa435efa0b5dc924f61257709e61b632cb2fb6437cb24f2c84f991c8a072592613cc4fffb09e7990a7cfa6cf9ea79f99193cf20fa92596497a855ea157a9034eb5c6c1d4834bec11697d822d2fb0565924fba952cd44b3497be90d7bea79d23b94ca9532a544a2bdf686915efa6c7488a53165151298b6a22fa2c298a88a8f303918b6a22bec567662ca7b14268ca9ef8b382fa534f3c8d99673cfa6c7455861d62a0aa0aa082d50416ae062a0b0615610534ea82c105e0f69eac208a4daae059ac18ab20b2ab20a67d539820bc1ed3d5641149b55c0b3583ab6c15466a820bd476082082c16082282c135f8208a0e059ac10582e271e190fb092bb84911c36c4efc30a75d39f83da7c24da0b35aee47236c94c7930911c3dfb091188e429aefd35bc26df596bb9192bb5deb2271d491329451291187b5aa9ab3ac85ea336629ab30f6948db4930e894a290f6a29137e8949b744a8a13ca9626bd252252c46af4a2d0f6a4 := by decide +kernel
theorem a33 : Q 264 0x6b722a3fc2dbb1d0e9546f85c7b45e9b1517a31192a87e0b88abb3793544f5be4d75de40621021028800c09204104002080c115040259543ea4102082049ac9a4a0c9359749749018440005182201100024b68825082020802280091d688a0154814084351361b1d8ea2ec018440000008828004a00410a008022820911140a058886b26c36259e3bebb28611000146088044000165b441284101022022800a08a041086a26c363b1d45d8036645dc93d8495dc24470db198cb6c36c86d92446ca8e4c9c271719d9f32325924462390a6bbf4ddf095dfb1b5dc8c95daef58944a28924a25222b553567590bd466cc535661ed29394928a13ca9545225fd129944a8a587b494894b11b9d28b43da9358932944a289289488eacc5ab3ab2cb6e330bd466cc53559ce9fa912fea28942528a582af5272a24ca4a29614d450ba81d446df4a24fbc4f7a90d := by decide +kernel
theorem a34 : Q 272 0x40d38828107104507022820a4929fd0aa55140925ea45648a4a295442a152c50a8942ca69a6ca6caecaecaefa03a52a41a4522949253fa41049648209248052a0a508548dee1233b846c2cd55b46a50ba753a80728a8da28a2e22c228b28b2a9de4b05451f5188c165a8e22aecd34dc59abb75d757603088028088088d4888802800912caa7719052808a27b08a442460028a11425411bdc43593656e1b140eebb0074aab1c90348a4248b4924104b048a58289240295052a502452812212080341a14de0d0e8743a806ae20d2a6705620838838107020a52fa4b245ac924b148ac5248552e2a4f516212c50a90a89a89aa57ada26a2ea2efa03108108144006049020800082030454100965527a80041040935934941926b2e92e9203088088b68142202235220185818806128c82091c2308a809028a84a0281150228435936291e1b1d75d803 := by decide +kernel
theorem a35 : Q 280 0x358946557ea289289289488cdafeacb2ab78cad59d5990bd466cc53559c71a9155ea28aa754fa8a12a9751489265252cd9a8a57513a514b0a68e0e944a8f8a87514868440000028222200128128414a0044608128045111848848c091c230ad621ac9b0d8ec6dbedd803005000a000001d8004206004140006200d0801546826a41a35263d3a9d403005004000100020010a001280a00123413520d1a930e9d4ea0180000000001050062000aa3413520d1ab69e9d483543108100146030208004100410104025954000c05535a22822082049ac9a49a4a0d9749749018c40140140181041c409400488420a50250250a50a50259429429715278588f4d64d66b6ca0d96dfaeb203088088088140a44440024a7b104a1052818401141048e3d889109188e3e21ac9b0d897f95b75d803 := by decide +kernel
theorem a36 : Q 288 0xb17052ab0f0b07495ad0492c9049248215245a092393834d859b0badc2cd85b6e16ec2cd8580c2bfc01409400af71aabbc094004cb031284251285285280284254255284727069acd0d9adb26b2dbdd3ee9d9a18440445d978142200d48804a2ab9c402512841048e3d88a080525094048e2a2f082284359362abe1b1b6ebb0063bd978b0f62e170b08b2656fcd24c8c92656bc88938466eacd119aacf49bae88c074a40d22914a490412582492414a82952c4258848e2e12387846c2cd4aa746a6da753a80611005011006a444401400489420a501144f612300249084a8247151784ac710d64d8a9f86c6dbaec018440140440148888028009128414a02212211048425412211c3c4359a1c54bc3636d0683943d618a492904984c49449249249244a48a89245224d0d9a49a4f93dd7491c793d67 := by decide +kernel
theorem a37 : Q 296 0x8800000b602c5c0d55fe00004a00cb0f4355778007606a000ae3afea6ea6ea6eb5bd4dd5b6ebba80c4a0232ac7c01a91110050016c6bdc659bacbf5593808a3b2f14a222308028a20c60a51c6d149d5c434d3656e1b1b6ebb006050050016c2201008a00a8ecbc2140a85800a00950528028a1015042a99d47e11d3c426b2abf64d64d65b6ebac80c228ac7c0140946a444401400489420a501144f612212300142296282471b423a3886b26cadc3636dd7600e954820520aa33587857bd34ea6914d20820a008b4838d201169a6939f8469a6aada3536d3a8d403088128088035200a002d8d7b85838d55de0222944444014418c14a22939f886d0e872b70d8dbdd3ee9e50c0a00a00a00141008a00a8ab9c2140a85800944a10528028a1095042a97d46e11cdc426b2ab764d64d65b6ebac80c2204a00146bdc0cc6baf702594f604a14a14b00145004a84282954fea770829423978a99acd6d93596db26baeb203 := by decide +kernel
theorem a38 : Q 304 0x38100d348041583c008220408209dbc526d269a6d3b4fa5da5074d0e9a18940000201140a04a1118220156d608a0500057f8201008a01008a013bb884d868669b0ed3e175068386860800834ea4104022abdd0041080208209dbc526d269a6d3b4fa5da5074d0e9a18140000008005088088040a000aef0402011402018013b78309b09a69b0ed3e175068386860544a60512805b000aa85409512988a5c53114100940a2a128004a820a042540166b2b4764d64d65d59bac80c2202200a30c05a4400016529883088202044608a0024708c4500aa08a045086b26c362d3e3aebb00611011000148828004a00410a008022820910822a0455ac4359361b132f1d75d943d625128a28a24a2520b0a6b56756595a3c67566330bd466cc5351614d49ab5148a24ca4858a29bd48ea284acfd233941b514254b11d9d28bd853514853 := by decide +kernel
theorem a39 : Q 312 0xb67d810753b52a82b7f07659bc0083b020e185801008209e5c526d269a6d29d7a5da5da4da40602d7d5caaa02a0a2f0c02b050a820bca82b7f5415b7ebaacbd5d95542aa9e7c134174134d3414e782e82e82030b57000008016ee11182201556de000b270402011402011402797061361a19a6c3b4f85d41a0e1a180280281d96f82e11016ceb5fd56ae0494f62012cab1f40550082502549052e3d8882911e3c1a6b26b26b29c765d75d640611005000145195111005000145b46414a00442229ac2282460028a3212a091c6d02a3c3886b26c71c3626fdd7600d502455501289201288401214249629289048efe8d04d48346a4dba753a806b604020ad4ec9556b042141d962f0020ec083861600402082777149b49a69b4a69e97697693690183b020ea76a41076587a0083b020e1a200804104ede2936934d3694cfd2ed2ed26d203 := by decide +kernel
theorem a40 : Q 320 0xa76a40d9525806907520e1a52482aa0ae085348068342e1c1a1d0e8356dbc220222da304401a9100c29ac4030082091c23114100a2a1280a0011421ac9b175f0d8eacdd803d618a452904984c3324924928a249244a89149246289187b4912b12686cd24d25d75d246fe4ae9c60301800ae54018001040446d0050a00255a0410032029a29a2a0d9d18ae8aeb3b6f1008208000105022190c80c8000cc28056208166222441000ca804b0a60251412a0a015a8a2e7d72f22e3e48b8784984f30db1951b2cacd90db24dac84e73096746488e409a8c370987b26d87b3d7c26d59fec959f93c8c00186044000030c0e040030d00005088380121181144345361b1d8e8aec01802800500003b03000810500003b008056ee0005b1876005413413413753414ef82e82e8203 := by decide +kernel
theorem a41 : Q 328 0x30c11006008028c051b61818460061b2a28030030001029a2ba29b09a2ba2bb080f525225244a4922544492292bb5aed49d755494492ca275149e513924ca489514c994a12a129225444a4495da2512892426210200002428050040020a080009281110251050624d0d9a49a4a4dd749ea392eea4a44a4924912a2249156bb5275d5525124b289d455924ca39a44ee545324a444a89225444a4512894492130001d8011030180180258d40180800c012d6a00c3500000d068342e7c1a1d0eebb6f08cabbf18232aedc0148806180c012c97a8028469c34842205106888a4008d221a69b172f0d8ebaecdb784476bbf000a30c11805184000c15020830151b76124220106888c0054434166c361b1d2dbb36de114576e00c05148800030082002286500142296502002284359362e3e1b1d75d9b6f := by decide +kernel
theorem a42 : Q 336 0x1062a22a0820aa082a820b00e492050295041614002a000a804d04d04d54d05d05d0475e0bb203010410410610745410415410410583a4055262208b1106180c44116220cc0e331269a692692efae923a725d088000015100000082004420082814002821ac9b178f0d9cef0da0e76bc6182200c01005180a36c30308c00c36545006000200040a68ae8a6c268ae8aec2030050050001985022040222428258bb7020092825014882831a686cd0d9a1b75d7436630dba210200002413061000020a0c000940220a0450502249a1b34949926bae926325d088088c00c15100820002080811028451b56114100432810011421ac9b1c70d8ebaecdb78c30800c01036b44106186d840611001860a8a00c00c00040a68a68a6c268ae8aec203 := by decide +kernel
theorem a43 : Q 344 0xd6e176db4391db6d3646684c28c171c2337934466f2e94dde4062aee45dc90514984f22da1391c151145143629368a1309b8e41452645184d1b613214c27ec17f6135eb9213279088000b294c0a00220000a0500541008814041101402a461011421ac9b0d8ec7657600c0a894c222500b6001550a812a253114b8a62282012814542500041050012a00b3595e7b26b26b2eacdd64062010082010041408c5180c86595e786400066140cc5189356209000ca02588911426d0cc3d881b4a09620a0d146a281101101102818400090f620942080820080022223114114810421ac9b0d8ec4986dd8031000208000928110032c88c32000a85032208000a40198a12bc711426d0cc51884a4a0957a141948a538c50104180c3114924928a2892494514522485510a9644ade9a1b34366faefaefa3b7f5d := by decide +kernel
theorem a44 : Q 352 0x35055041a6156904005500104104160114104000e54d54d54d55da5d55d54c6a9a02200ec0ec77c170881b5d40825960604a84a20104a04a900a08a40102d9ac9ac9acbacba5b759018440140005946044005000165b464100022888c648c08014642501402a10d44d89386c7517600c2200028c0610000596d100410106011400504520084351361b1d8ea2ec018440005180c2000496d100410104010000a1158450452001086a26c363b1d45d80303b01100b030540140ec0030015c42206a690ac3080a894d059b2bb29b2bb2ba0b01a05504440d30aa9000850154004104105804504100021535535535576975575531aa6820aa0834c2ad208055001041041601808200052a6aa6aa6aaed2eaaeaa6354d := by decide +kernel
theorem a45 : Q 360 0x6b0c5228a824c261992492494512492914525a9248a89187b4912b12686cd24d25d39ba48f5c941c2c07db6d8e05edb605ecbf7c6bd83876228b88b69b69a8341baedaedcc06211db01c0d86181c480002c4030d400befd08c4e0c0c31957ffb484e0c4c002412696cd250649aeba4ba480c2fdc01d8b63182fbc01a9069034a6b100c020829708c6504128aa512a0a002540d3593595f3b28365d59bac80f5c1c270714541562b839924924945125129124a5514b17be92256b59a1b3436830dba7374363cf0da0c16c02d80005428300000828200204a00928258bdf4141816682cd05a0c36e82dd0d80c166ed1694c5729855624a24945124a2894522f7c2514491294448a68a68a686fa62ba2ba1b018c06000c32b95000030882004a309846a0020c11c7b4220b6118ca0151205345345359745418aeb203 := by decide +kernel
theorem a46 : Q 368 0x29d58fea82ad298ceaa550a514aabaaac575ad34d34ac50290a51050a653480683430fc1a0d0e87500c1855d58eeaa5702aa5415502d02d60d2633a49295242a05a88161245a08544d4586e69a89a8ba8bb8301ab8e2c6f069633820820838105313d251249258a89258a58e2c5f0962821513513585fd344d45d45df406ac33562bc4c4f80aa951418a28894944924945145024c3410a69a1b61386cd0d9ab37436e86c06188e030fd161b82430bc00042820d8c437b5f01b0db09c06c00d8002a106c321b7580d8af71e0368e6036200d82406d00c86f94b309102b0db07d280361b60ba0da0d8861ec610c6078c06049030c21180daea0608e871ac6261088c17efa1c302d8170009049a5b34941926bae92e9203108ecf600c28c30289206100030d40821823180a8dbb484c2200befc302d8c002412696cd24d24d75d25d2406218581e00c30c09200104010400454114030c655ffa8a0822002049a1b34941926bae92e9203 := by decide +kernel
theorem a47 : Q 376 0x2b8834b2dc1408208301c08299ae924945924a251248ac5452e2bff09628442a26a26b8dc689a8ba8bb880c430b33c0846030446049020800082020904630c51b56514100c594ec5f5040484a00a024d0d9a4a0c935d74974901aa998fa94cafa41a4528aa0a2c1575060a41cad2a8208060a57ee2914d200341a193e0d0e8743a806aaacc70502810503960aa28154145a81254ac415940aa20aa40302a3b0a8540068341a0d0e8743a806ab2fc140c04105404504149265ba4b295248169150a89186c61246108a58a110a49a69a49a4bb2ba4ba480e9a595eb528160d2124904924920994e1048006834325c1a1d0e87500c327c064b801b12b0006c42820d8c1b6581806c06c00486550911837c80de01b1006c12190daf9d00ce10369941b183696610a3d0db23d12a00d86d90e836bda58fe0838fac6f04104107636820eac570415702a82ae041071a75348288388308388041c41008a89a89ac47e9a26a2ea2efa03 := by decide +kernel
theorem a48 : Q 384 0x440446088029100820180410028456114100a10ca040045086b26c677c363ab3766dbc22000005440000020801100105020012a086b26c673c363a737676bc40208200200928118230c86406400066140cc098939102cc450959f89026240032a12258036128244b30a00dc81a8a40988044446208008024a04432cf219019000198500ac4c79114259ce2284da2582c71200ca84812c1e84a28258cdf4b30a015a9012012202400024891832190480005421460c8889248622249b448a301904e2b3204240490a0568908918951ad85298b28a894c5b5117d160a88ad1e4509a228ac5645942728b1e5959bf057056799547394796658894fd3e3a2b65b6b4ab94c3b5694bd657b1bd659453303c0a92f52514cccf09481225088914d14d14d75d15d15d3980d555439540aa1245a490492492090528412001a0d0e3068743a1d403 := by decide +kernel
theorem a49 : Q 392 0xedb1e2c6c38a88b858459256bfcd24c8a8be46bbc91124934d34d34d68ff4dd7486e03088088088140c2000487b104a10404100400504522084359361b1adf1261b7600f5862924a4126130c1525124928a249244a89151246248958934366926929375d2485e4b59dabed5791a9f224e58da8f09309361d97c65949b4fd26ca8da6ec86d924d67e6d2f71c51c6d92c930911c75a4ed1fe9f4e24c949cad9f3e126b45da1ed0767f92cf724d180c00180aae540025030882000c22800c308b0414191205345345359498a8315d640636298006181c08000186070200186570006028200061181c40a68a68a6a2e8a8315df40636298088030381000002080188112000150014089029a29a29a8ba2a0c577d018c00001d81000030808040030808006028200070381846040a68a68a6a2e8a68aec203 := by decide +kernel
theorem a50 : Q 400 0x1decbf65edc71736fc5c2c22c99b5f3493236c9266c3a3112708cdd59a2335a9e9375d1180c60366df802e544088005030ada71150a800608c005288815c24844544345361b1270d15d803db6d95d85caed9545e572bb4572b4ab959a0255d95d91a695555706ae14d14d14d6a3a4c574536d6031861800301550a8186132458ca0940184b9b6e800a5082c22822029a29a29aca4c534575901e6d7e170ada7c8bc0bc2ca2e6cfcd256cbb5fe592a2f494faf29a69a6b4fd2669aeba43f01ed96cae572bb0aae4b245a5324924a2812c965124912b0a68a68a6b4dd262ba29a73018840840a20034240820030410184504025520114082049ac9a4a0c93594992e9203db2da9caec2abb0aae49365d2ca2ca24962b28a2997be1291244a25128914d14d14d693f4c574574e603 := by decide +kernel
theorem a51 : Q 408 0x18d7a0a2eda11641669264545f208e48888e0a48b69b69a69bcbb6bbc80c402010410401050220065971f86432190066140b38e3104104012504a238ddc5e2225401b1112a09604d050389e387d451c2ee0f91c0f224e58dbff09309e61b632ca4d951b7dd90db24dac84dbdee38a38db2592613cc0986fa71264a4e56e1ed467df84dade7fdb77dbae4acfc9e44000140008506000802160812012500a8282584d84d0da4e136174360384d1081000012140280200105040201148924a0c49a0b349349e982dd240649ba92912965924912a2249856bae0da4c9daeaa9289d5944eac93ab5912929112a22457d344a39a25244a65128525b9e8944a249740a281da3b2f0061a80881d8c05d80ef5a98144128c05db59ad4c4030030ec6a0660b6696cd2d9a5b35abe932dbb5301a3b2f3db71c5c2e1611511de6d38b877531723a1851cd8f461470784669a688cd6aba4dd744603 := by decide +kernel
theorem a52 : Q 416 0x6036b40195100005030882000c11400488414114110868a6c3624e1a2bb0074d3b2b80caecae258d4ab4a1483b520e185a41572560c88a6900d0683437fc3a1d06a01894044220b600a32a15005128128144a800a5f4a62550220512a082825504a802cd64d65c7ec9acbaebac80e5451b18b85c0b84516529e964b05c8dba188c9623e8a2334d34466e2dd81ba23018c06000c05542a060051122c2800184b9b6e800a5082822822029a29a29aca4c53457590192d6cb12c24b2491682492412c92c144924a0502401a0d0686fb8743a0d8580e940e5a91484bd492082490082942892502894091090401a0d06871b8743a1d403088088028142205a44000165298825110404088c1142501402a811502284359361b1c5f1d75d803 := by decide +kernel
theorem a53 : Q 424 0x352522525924912a224984911ad437a93aeaa9289d5944eac93ab5894906d4254250ad244a2542555ea649129944a14972ba2512892791000580000428110200021601004941280928258adf4141816682cd059a1b7416e86c060b344204000048500a000020a08040229008928118ad74941893416692692e82dd240649ba92912965924912a2249856bae276baaa4a2756513ab24ead644a4a444a88568947344a277ed42559ea649129944a149727a251289279000440000005030180149635000028180c00a4b5a80001b0d46000341a0d06870b8743ba80c232b91c0146180b488000296ec630c052592f5011088c11800a51c6b02c840b4e08c842348869a6c36383e3aebb0061145c8e04a30c8da05a44000940c22080088c114804881540b045408a10d64d86c703c75d7600c0a04a00c2e106000a8d8c403004081102000618535ec2484404400886a26c361b1d45d803 := by decide +kernel
theorem a54 : Q 432 0x2202228028c00b840001652988020808110100061913dac2282208210d64d86c363a5b7600c0a00028c30c0880002a253106110404088c11400584500ab08a015086a26c3638e3a8bb0078d7a0bb6d08b26b669264649348293ad36d34266b8d276ba230182d805b05da000150a0c20000a112142460004a00928258db74141816682cd059a1b7416e86c060b340ec0940146030d4094016529880458280412ca6b01000918644f6b08a08820816cd64d64d64d65d2dbac80c61840060a8c36b44106186db4561100a00d82a0b006006002a0534534534b668ae8ae82c0630c110060a8088c30db0cac230800db2a0b006006002a0534534534b668ae8ae82c06210200002428050200024a094001130049408c573a0a0c49a0b3493497416e920324d := by decide +kernel
theorem a55 : Q 440 0x515d4e03a7c0146041c0812b0060010080bef14a2c5200a3020a2c100e200141089a89ae67d1a26a2ea2ec203180d2ba5c0d2c0c0388830c062d81803810110022a880600e1040088e314d86cadc418aec01820a84104005504524e208348041040201c400650523693568d20d3a9d4634681da2e8f01d0e04ac00882a8204b29ac2960409025010404b28414004a81a6b3a364d6506cbab375901873f80e7745cde2073380200826422d9daf8659d186406400066132056cb8c32caf9c321959ee3c32836190cb2104c815b2eb01b0932056cbad04c815b2e5f4ca6461860340060a81b5a20830c32c228204400b0500080080080a68a68a6b268ae8aeb203186187768030540446186d86561182200db2a0b006006002a0534534534b668ae8ae82c070b62c2296d570925bb645d8a4930f64c3d8b0984c72388db8f6b848a5334d219aebaeba430190cd := by decide +kernel
theorem a56 : Q 448 0x4a00ec000003b000004030410025080025480401a0d0ee7083068743a806076060281d8030348184a04a02080940aa0240956804a800816cd64d6506c9acba5b75901877b80eef103b9c40200826466546190c8643200033099199518659dc7888911124da332130cb2190c86d06c3233203612644650448cca8d328903b76fbb5c01656ea70060410407438030181541017ef8d62945e148188a0100e200c41089a89ae7fd1a28345d45d22b80c076f800501d3e0005b4aa000ec00e870001d81852005f78004b4aa401480683439dc1a1061d0ea0181d8aed70281d8146185d811d8308140ec000600818008b95d2fb2aa8001008001089a89a5b35141a2ea2e913c061145d1e050ecf00600100802a36302a1701542050ec70016d2400a284102c002a089a8b9bcd35141a2ea2ec2031dbafc5445c2e16114762e15d6f876eaf151161461451471460669a6c0d06ebb037488e03 := by decide +kernel
theorem a57 : Q 456 0x19dffa6db605e934dbb904734b03924920a4e34de4d099bcba13779018d9dfe304401b2a00a32b08c001b6541600d801800a814d17cbe29a5b34574574160303b00762d8c0146032a0812802c253180582804b2d180954b0200519402a002089a89ac9a8a0d175175901aaa82d55512a88aaaa248054280aa0aaa820b0ae041040002a0134134141aa682e82e826304d5555555555416a82a8055055541058560208200015409a09a0a0d5341741741318268c00186070200006181c0803114610e358380008c0038420502820534534535174574576101803b004a00940007600000108186c29006220005200201a0d0ef7083068743a80604a00ec00000060000042041b0a400881280352a0029000201a0d0eef068343a1d403 := by decide +kernel
theorem a58 : Q 464 0x6034b461a0036240c30002080c3283012ad00400405345345419268ae8ae92030000060080400281940016d10077ac690080090080a68a8314d45d14d15d840607600ec5b1802e006c08204a00c020809608c012a960400a1040041135135935141a2ea2eb203180c30030d89020800082020830cb08a0804a2c0d4002002029a29a2a0c9345745749018c00c20186c48000010400ca002595d2ea001001014d14d150649a2ba2ba480c6030c2003624082000208092d106196114100954002002029a29a2a0c9345745749018c06184006c4810400041018650402595e0ea001001014d14d150649a2ba2ba480c6ceff1841861b6d95058c36b44106186db45611000360a82c01b0030015029a29a29a5b345745741603 := by decide +kernel
theorem a59 : Q 472 0x31005005186230208204a00a30946410128c2512a08280552082541135135949a28344d45d640620d861b6d89246030006ca803130803145bc5f6806001205345345419268ae8ae9203106106186d86249180c04186ca8031308031d00c00240a68a68a8324d15d15d2407b5b36db02f6d038bb9a578fe926960a4e34d41a0cd35d75d748ce0302500760005b000ec00000320800320254804000683438c20c1a1d0ea018c7178f812b006041040958004a320801904140a2c4412a089a89ae371a28344d45df40611600ec5b18004a88c08208128004a32080814080946416225104a8226a26b2e345068ba8bac80f3c5f22dd6fb1d8ec74af0fd2e45e9a5d8e92c97194d34d35c6e341a0dd748be03 := by decide +kernel
theorem a60 : Q 480 0x3677f8c30eed006ca8028cac230006d957978036006002a0534579b8a696cd15d15d23780d55416aaba82d5555797aa0aa002a82aaa082c2b810410000ae04d04d0506a9a0ba0ba098c1346180c001b2a061941048f2700248012b530080080a68a8314d0d9a2ba2ba1b018d9e4e00c30d8900000208019400632ba5d4402002029a29a2a0c9345745749018830c36db1306186000d950111861b6989846005c00c00240a68a68a69268ae8ae9203186c20c30db0ca82c60363d81861b65404401b2a00170030015029a29a29a5b345745741603d9dff36db02f43dcdb4934aea7d24d2c149c69bab37566baebaeeac0607607620c06036ba8184aa0830954c09100f520100102d9a1b4186cd0d9aeba1b743603 := by decide +kernel
theorem a61 : Q 488 0x3525225244a4922498497dfa2498497dbad59d49d7554944eac92faf44eac92fa7449292652509509ddba65244a84a84d6d329129664be7d129664be5d124bd1df1ef8791eff247bbc24c27986d7b7c8e32cb2b36436c936b2137b3b8e425926477d7e1b84cecfc37b3e7ff3fbc26d59fedebef5719929129225244a89224984911a1986c664c2c66a86c9655251233649e5124a4836895128a128e6912a12a34a135b5094f4f51244af495da2497a38240240180048850428c488c00d80002432a8428c4bac624064368084882bf98048ac86224489904281593fb44880925e7e89448940146030220000a5bb18c0605504044223083000a38d611908141470011044351361b1d8ea2ec018140940185c34000151b188060081022041801861447b0921101000221a89b0d86c7517600e5451b18b85c0b84516529e964b05c8e8623ecb05f45119a69a233716ec0dd1180d58628a02083018664924925144924895122a24918a24608d244ac49a1b34934975f6e9247725d := by decide +kernel
theorem a62 : Q 496 0x10088c43c410010041408cdaf8659883864064000661402b8e311670ff11122090065012c7580d84a09614d0500ae3f5d450402082080401050690f71032206400066141a04c49c82432891049c88090ca24401b09412c09a0a015c81ba8a08040208208020a0461ec06432190c8640198503314624e449c88032809604c06c44488036222544141a40bd453525225244a49224984909a249849877ad59d49d7554944ea293ca275649873a24949329284a84e8d329225425425269259921344a25128910df021ae00e58867884431c4282598cb3fd80b3002cc32166198584b31967fb0b35980486566a30486567a3400ad66036b3dc788036b3e988956c659a59c2fe16e2240788966484d2cd7ba15fb429f7bbd375bec27f5beed85785643c1315fef28ce78562b1588f04c57fbca31437ef3fbc7bf591ffbe9e51a3efbfb84bc23fdb7d403fa53843c1fe483bc939ef06f84984c19e1b60bf0578ceedd96566c86d92609eca8e08f03f9cf30967464c9037d186fa70995b902f49c09e03f097cf92bb80bc03ed803bffed29daff7b5776a8d46fef51fed46fe7b5fbefd7fda8dcaf03647f4d46bb29bf3df8e53 := by decide +kernel
theorem a63 : Q 504 0x8db811af0072c011a710c67c6a28cb365802b59ee3c2cc065670b1a8a32cdd60562b002cc1222cf76fa802b1581580489ac2eb630ae1635140ad67fb85a07c4d4526d02b59fef559c2f1119710463c0640100198d591993588196546196630e19199219d4526d1990980c8019598cc36351466426196400cea066406c6bab2196616351466547ab233646717f4330da19ad1774aa562dea2a1b1982c37ab198cf06ff6330d8ce16330d8cd9655c466c86f919ec3354661b5466a923381bddb8cd9ca8ac66a8cd90dd6d524670375b19b3a163385a07c66cab8c2ce61b7f3aa1b57157126d54361be442208406401002412c8ccda206440c85986496498b38ccda03200033659259199b432c8019240cc80d8263211669048a333692c92cea4a44a4894924493093b5f449309315f5ab3a93aeaa93ab24f2892524ca4a12a12a34ca48950950951a4894b32609e894b3262ae8944a2512229e208a388190040066356466546206595186432166191986c32206595186432166191986c33ab24f2196400cea066406c6bab2196616351466547ab2336627f1379225f24adc49e12613cc36c47e22f1951b2cacd90db339e612ce8c99026a30dee3e132b7146a340bc27959fee08f03f25f5e4f2201041041040105069031032190c88190066141a04c48090ca24402c01b1112a0d0121944a8259e7f41402b8fdf514 := by decide +kernel
theorem a64 : Q 512 0x119933882492f88208658c495c45099278d2d10810010804c24a834b40800082824b44800890d012128244141a5aa29a9291292252489849b56acea4ebaaa4a275649e513ab24c91d124a4994942542746994912a12a13e349129664c19d129664c8fd128944a24432379178821922710400b963121f10924882190bc83c410c8f7882005cb18903884924426126d03960003304c2343688610072c9034225609908461a41308d0da4c24c31ff8fbc91ef9258e3cf093233bb765959b21b649dafb2a388fc45e73cc259ddb93243df76e1be9c2656e1efc68278484d67fb82fc15c97df92231008041008020a0461ec3303200198503314624003280960820243289104b026036128244141a28d450477e475c411cf019100800cc6ac8cca8c32cf2190b30c8cc90ceac9368cc84c33000b30330d8d591990986590c80d86750d86466406c6bab2196616351466547ab23364471c06401032200331a8a33368643219642cc0cc3635140acbac32c81032cc6fc06750056406c6bab2332090cea4eb00ad951c2c6a2815b2fefd5919b2211042032008012096466546199ab0c8598649243248a4da332130190cb200cc1228cc84c32c8019240cc80d8263211669048a332a3259259 := by decide +kernel
theorem a65 : Q 520 0x9261e0481110041408c3d88191032000330a0667cc4820243b9d12209608249838242cd12a0964bfc0ac2504882834803a8a4bde5df2e796fc98b96394bc24c261b63df238ca8d96635ec86d9259897ce64b5c9967e8c99258fa364bf4e132b70f6a341bc261af0a783bbffc97bf922332bf1049c8816622244509e46968840900840242834b40800082834b44800880d01212811882834b5450402238b024010500b0a603200643200cc283429890093910065002c01b0941a00d8889504b0f68283d85351411995b882495788254e22244509e469688408048012141a5a0410401050696890402203412b1112a04620a0d2d514129f0252e00958875ee82146903b2c0e580008d38662ee10a3449dc6187cb0072c1219e5e8d008be5861801b13975b4ab6330d0428f618f09f482f110a4da3d947ca1d3ddd6221664fe208649dc410c937888911424f23436884084000b10ebdc90a11a1b4094001042890da2184012a034225094211850428d0daa1448cc925124a272249849449309223433c332633e33549562de4b2891982c95dad925a34912a29930d2509ada25426b6a64920bd444af495da251289279449223 := by decide +kernel
theorem a66 : Q 528 0x8044526208008020a01614c32ca4c32032000330a0163ac48baf1057b8f11122090065012c7580d84220a015ca13a8a12e92e9523e574875951fd248b46a4551dd22912c562ba37d3912c564ba4962b258ac962b258ae174a158ac868562b9dfa9728d519d642b15a88562b75a88562b72f849915bad4a9915b07d4a12a3d0ae8bf45752a42ba944022344f1040040105023288e196687e19019000198500ae50dc459c3fd122090065012ca1780d84a096509d2cc28a507e82e8cb40fa03cffd1b659fba32a33ef9f3a31115cf7e7af3cf46d94573c715a22b15b288acd9dff01e4ede551ca1309c15cebe4acb07e592aa1e74f39f9440223397104004012502336be196671e19019000198500ae38c459ce1c45099bf88258131200ca0258e80d84a0961a9661402b937710a225ef25ce001d80331a82c690b9ac403b8e7eedc471c42236e231e338bf8875149b468a3b8c41cb6776e191cb66b6234e166338b78675149b469b7cd9c02c1600e5ea061d8e58d75ad81d8ed08e35146843c05f57c78cc1725df30f96fc321b1ca7e126124d86d907c8e4d7f76f35786b734f9a3ccfe126d99bccbe64f31f9e3d1c25defa32647746c9fe9c2656e1efc683f84db0df857c1fe01e4be1c91189262e208205988891142791a5a214440042012141a5a04000414125a240044068090941220a0d2d514 := by decide +kernel
theorem a67 : Q 536 0x4022355710400401050232a9e196620e03200033022ce9de222441200ca0258eb01b09412c75a0a015ca1ba8a080446a8e208008020a0466d7c32cd4fc32032000330a015c71a2441200ca0258eb01b09412c75a00571faea282a6e054bc012b1527108a8f8850428cb3fd802b002cc3216619858428cb3758158ac02432b3dc782432b35f3a00562b01b15ee3c401b15ee3c44954e30ad219c442936815ace77e90be2015acff6966b1a8bd43e4a83c93a74ff84984f30ecbe9efb5f8cee3d96566c86d926d64274ef71ce7984b34e7264fdee3c37b8f84c54fc51ee3e9bf1673bfa6baf5c99c393c88044699e208008020a0d146196698e190190001985068a34488a13689000ca03401b09412c4141a28d450664a44a48949244a889261276be8661b19930b19aa4aa1b259448cd925c68925241b4a22545094734942552e89509557a84a490bea225519c99dba2499bfa25124f220111a5f88200200928118230cb34b70c80c8000cc281981311674af1142567e240032809600d84a09625985068a351481310088d29c410010041408ca4f8659dc7864064000661402c7589175e20af71e222441200ca0036128258eb41402b942f514 := by decide +kernel
theorem a68 : Q 544 0x402498388448057dc21141a5a210219cf7108800242834b449cf71008020a0d1c624afa6222440220118ea0a045c9f7a8a002bde00005236be056bc00012c38c0a93802a3e04400000650958004487a10a3ba01442bce108044621e20020080659ad3864064000661402b954f11674f711122090065012ca4f80d84a09614d0500ae511d450577c415d7103200800cc6ac81db3b5f1032cee3c32190b30c8cc3619d4526d02b65c6206598df86440b30c8cc362015b2130cb200675033203635d5902b661635140ad99efeac8cd910cae7882101900400904b205676be1959d4fc324921901900019802b8e30cb20324808b3c3f01b04c6422c9b4825902b667ae4b24b35c7adfc95b79273deb5f09309e61dafd69f6bf19acfb2cacd90db2cb8eb2ee39cf2c92ce8c993f7b8f0db09e13156f0d49a1be136ace8df43f9e79338f27910cac7882101900400904b23336865675870c9248649649b4064000660964666d0cb2006490332036098c8459a41228ccda4b24b22aff2aee055bc0ab38b55f100800cc6ac8cced7c32cc6fc32232006466356466426196771e19002cc0cc363564664261915ee3c32330d86406c6bab2056c84e1635140ad99e3eac8cd9 := by decide +kernel
theorem a69 : Q 552 0x940005008800a00c0605504028880100408b00110d44d9a38ec3517600c002cae008001b5f02bbe04200ab78000cc050071815d70190032006401980a0167f02a2e06600000a3500504b141f1a88cd93c4223360f0042020a0466d7c59de1adf8840b3781080330a0b33cb2f89537a8788891048039fd012c74311c2504b0a6828292f282ea282595ec9e2092c0e208219cf715ef1106c45208c2336be2baf0d6fc320559c000661403b8e312489c41049307151f1112a0461b4480073ba0258187e128258828291f281ea2824ae78821000a00048888151718465aa38449242219003200cc112cdaf8451011240451742224642289b4888895a34078892cd91ec7f22355f92544991768db55771cb03a319b1bd8bd10db336bf62791c5daed12639bc991da5392c37922afe1a9343bc8239690f44f9ffc9cb9223119b0f8822cec2e22244509e442040042012141a5a04000414125a2400440680909408c4141a5aa2824b078119b03881110041408cdaf8659adb86406400066140b38e312a5f5071112208200b3484b2bfe185e12825853414147f93f7514 := by decide +kernel
theorem a70 : Q 560 0x29408348292492494492489494490a8d859a8d4ea75125d5b1d3a3325225249248951124c28663326163354954364b28919b29249444a8895124a12895096b3a24e66a892b63a88956bf449337fb5bdabe4b53c92d3f09309e61b632cb36976436c93cb2139096499daf2798130dc2650face4f3d6787b43fc279b47fec959f80c220222c0c6005029100945b4408800541048eb40aa0805450440508011421ac9b297f0d8ecaec018440445b46088035220185358804a020824708c4504028a84a0280045086b26ca5bc363ab37600c220222da304401a9100c29ac4030082091c23114100a2a1280a0011421ac9b295f0d8eacdd8031008888c410010049408c898659e432032000330a015cdf3898f2228490c412c163890065012c4b780d84a096337d2cc280572d0ea4180000c05544006005180a82005150c20400502220150868a6c363b0d15d803 := by decide +kernel
theorem a71 : Q 568 0x35862914a4126130c1524924945124a244a89149246289187b49144a4493436692692ebae924c726ddfac4a337075144944925223ab2cdbfe32b567590bd46714d456a5bdeddea2254b356a13ca91265295452a0da4a5943509354a928856a4041d642a89aea0db3f51982a8cc1601c925c8f4334a8cc1614000d40d476a8199a33346668ccd19baeba3325f8ced6f2196d706034824824c20e9aea0db9edbe3304660b07484d24c44986234c26230922c461d97d32955cc49a69a49a4baeba492dc9b57eb0c36d7924a4126133249249249449245245249189230f6925893436692692ebae924af26d4f4d20d20ee47a0724a8a52a6914d38106940d2ab056469a6a353a9d46a253ab4fab08301808208208b1504105504104160c901a4980c90180c14190584d60c05573126aacd24d25d75d24c649b6cf5c8f041c924924824920964924894b1a6c2cd859b0b7616ec2cd85927e17697 := by decide +kernel
theorem a72 : Q 576 0x440c2c0c6030148804a2da304401904123ad19404814541101420045086b26ca67c363b2bb0060516d02814018004021402814012a08014202808160015044d46e2ec9a89a8ba8bac80c220222da304401a9100c29ac4030082091c23114100a2a1280a0011421ac9b298f0d8eacdd803185818140a00a0004021402812808200200280015084d66e1ec9ac9acbab375901880446e2e208008020a0466d7c32cdc3c0a00a000330a015c7188b3b4444882581312008a0258eb01b09412c75a00571faea29ac31020b92904984c305512512485510aa24a14915122b06924628919b2f49629124d0d9a49a4baeba4937c9b83eb0c52294824c26182a51249215442a49244a89144a4918a2462b9d24ab4892686cd24d25d75d249ae4dbfe954834820e4924924928824924825924894b249148949146c2cd46a753a9d44cf56f7 := by decide +kernel
theorem a73 : Q 584 0x180c8da06440388830c06440c01008088011544104180044718a6c3674e1a2bb0074e5b5208181d95258a55041a50a65050a51a6900d068a7f8343a1d06a018145818140a00a00441008500a04a02080145425014000a8426b353f64d64d65d59bac80f1af222edb4228b294f6da0a88b2535c262305558b69b69a69bcbb6bbc80c5c9c01d8b63088b8f803520d20694d62018041050412ca8280095034d64d669ceca0d97566eb203a55588281a424ab490494492012296292b1c048a48d859aa9be8d4ea75139d3a89ec5db68451477b6c0b1723a135c28e44515562da6da688cd75db5d1180c220222da0508803522018535880601041410124a1280a0011421ac9b21ff0d8eacdd803 := by decide +kernel
theorem a74 : Q 592 0x29cb6a410303b2a4b148385329541050a65a50a51069a6948d201a0d1527068741a1d403a72da9040c0eca92c520ea69541069429941429469a40341a2a3e0d0e8741a8060003b002200c06006009635006005004a001496b51a8002a01a0d068a8b8343a1dd4061196e8e0508cb72f006a44030a6b028174f0052592f512108845182e4e05388011a4434d36543e1b1d75d803088eee8e05088146185d8232014614d6200060a8102230151b7608c84120403b015002a21a0b361b0d8e96dd803088b0302814018004021402814012a0801454050102c002a089a8d51d9351351751759018eee7e28a2e170b08a88b85b9be960a88b11b1c461460b88a2334d34466aedd81ba23018451b978028140a352200280300820a00484526180b100228435936541e1b1d75d803 := by decide +kernel
theorem a75 : Q 600 0x57505abaa8aea22ba82d55544aa035091d4105aa335750416154410410354411aabfc0d514478199a33346717f199a3375d746663199a0820a04140e54a57bd2887069b17735d74d319baaba82d5d5557505aaaea0bd751a820b5466aea082c2b010410354411aabbc0d51443a199a33346716f199a3375d746663199a11005011006a44030a00c02080465a1221400514202a0a0011421ac9b376f0d8eacdd9b6f0880280880352201850012250820111446122140051421280b10822843593656e1b1d59bb00611030c1100522018535880601050081102845611410040050008a10d64d975f86c7566ec01e5b52aeae0d229181c092c12592c964b14ea5504182945c14afde9071148388a691480683454dc1a1d0e87500e9a6eaeb206914849040249249169261a5884b1090401a0d152f068743a1d403 := by decide +kernel
theorem a76 : Q 608 0xc4bd896aedea92c53897b2a9169525a6192c244960ec4b070dad9f810418014418162e88f00d0688db8343a1d0693dc064ba6ede0e0552584922d04920b249245a085482401a0d11af068743a0d8580c97897b12d5c4bd9525a2c964b2583b12c1c34e47e041050051050051587a21c0341a234e0d0e8741a4ef0182082083015160e910e0d3633e6bae9a6334220222da00a00c0880614018041008cb42460400a28425414000a84351366ede1b1d45d8030001d8025000440180800c00d4a800c012f51b0d4001500d06834465c1a1d0eea030001d8011006030030176710018004bd46c35000540343a0d118f068743ba80c5d9c014094018974ea04a201804c30a05288a002895094050008a069ac9acc61d93597566eb203 := by decide +kernel
theorem a77 : Q 616 0x35edf5f1eeef85d7bf45e05e977785c8bdde8bbc8bdc3e92c11cb0581dac534de4dabbeedf97766ef2031b5edc0bd380076a8540d7873581850a8ca808b000ed545e541615c350ae0016d5029a29a29b56fddb8ae8ae82c0605ebc017a70000312c6a001d8177f00000045825ea06a009550a8d40341a0d1567068743ba80c0a2da06bcfdddc0c2854654014502f2e00551615058570ca82c01af7258d42b8005b540a68a68b55f34d15d15d0580c2328088128d840881d8bb2f007606186a06182300c361211911052238cb66c361b2b65b7600f1af0eef1fb6d8178529edb32f45ded2ed0992c15562da6da69a6f2edaef20303002500003000000224bd40386a00005e1c6a20001a0d11c7068741a1dd4062f0e00ec5b46177fd777006258d40165298c251804c30a052e358ca0240a2a19050012a069ac9acc6fd93597566eb203 := by decide +kernel
theorem a78 : Q 624 0x1101116d182200d48801229ac6030082091c7b114100a2a1280a0011421ac9b2b1f0d8eacdd803088088b68c11006a44030a6b100c020824708c4504028a84a0280045086b26cac3c363ab37600f5ba6db68749a692646492482939766f2684cde5d09bbc80c0be780076060250300312c6a0044003b0200881801a95001800097a8d86a005400a8068341a23be0d0e8775018be7803b16c6309460312e9d40965dc38c259460130c2814b8f622820145504a20954004a81a6b26b31d764d65d59bac80c0be78007600440007606005148800c000097a8d86a005400a8068341a239e0d0e87750181d803b16c630946030d40d29ac402a2300b0500c11584504184aa094402a00205b35935935935974b6eb2031b5edc617af180a077b65eaa2c6541630c30bbf80281dabb2a022c00aa2c2a0b0ae1a857000b6a814d14d14dabfeedc5745741603 := by decide +kernel
theorem a79 : Q 632 0x303b020820020e041070045a412592c0208280328280228208068ad78341a1d0e8369018151298445ffc5bfb817ef000a4b1a852e2989540281494254004c30a050012a069acd67d93593597566eb20346fce2edb4228a3bb1ed63d8162e170ee1451688a2aac5b4db4d34d75db5dd7780c228df9c0170c30800940a250104001501d8806028bb2f516101280084359361b0d8e96dd80302e35814602ec05900a05005c06008011030800c00800044361361b0d8ecaec0181da37df0281d8128440c3503015612a80508a202c1403095412881140040b66b26b26b26b2e96dd64063bbeba28d8c5c2e05c22e974b05c8e65cb1762c9623ea22334d34466e2dd81ba23018145818140a00a0014100842e35815402812808200515094050002a109acc41d93593597566eb203 := by decide +kernel
theorem a80 : Q 640 0x28ef02e05088146028bb0141840a05c6b028440a30445d97ec30308140140c1500603b00100022136134166c26c2e96dd840608ba0605900a05005000a08040088148800a2c088121000a0895cf84d86c363b2bb0063bc0b8a88b85c0fe16114594a785c8c170b25747c262305b58a69bc9a69bcbaebbc80f0b8d605900a0500500600801103080080080004489c26c361b1d95d8030076000050361a8005fbc0258d40025004a4b5a8006a01a2b8e0d068343a1dd406051702e0502a3807000a0804022e358141840a0603c02d92c97a8028a08743800b15c0028221361adf9a6c26c2ebaec203028140a2e01c0140a08042140aa0025010400a254986026278005421359adbb26b26b2ebaeb20302cbb2f00500514032b100a051401401402010aa2200050441022002238d13673de1b0d45d803 := by decide +kernel
theorem a81 : Q 648 0x2b0c5a83015418082e0a925124a58a2965a9250a4a2452485510b1248975956686cd0d9a1b75d7436630d9a110111404401a9100140184a10402229ac2442800a2842501621045086b26cadc3636d66ec018440445b460880352201853588060320824708c4504028a84a0280045086b26c933c363ab37600c220222da304401a912018535880601040232d08814228dab08a0805084a0280045086b26cc13c363aebb0061101116d182200d4880614d62018041048e118ca080508a1280a0011421ac9b24bf0d8ebaec01d2aac72045212c920964960a2492414a9441228200d06892b8343a1d0ea01803b000025006005005011004a001496b50361a8005e1c0258d4003500d068aef8341a1d0eea0300003b000a00c060022c0258d40d86a0012801125ad4003500d068aeb8341a1d0eea03 := by decide +kernel
theorem a82 : Q 656 0x2925e0dd6408a41549629d48da9069a4145a008a0d201169a40341a252e0d0e8741a80611600ec5b18028030208204a00c020809608c2970400a28425414000a8226a26b3a344d45d45d640611011140140181100140184a104022288c2470400a2842501621015086a26cadc363a8bb0061101116d182200d4880614d62018049048e3588a080515094050008a10d64d927f86c7566ec018440465b46000d91c20185358800092020440a1148e1188a080243b0100108696cd982f86c74b6ec01844014608803522002803008209111400514248b01620045086b26c93bc363ab37600c2200a304401a91001401804104888a0028a1094050008a10d64d926f86c7566ec018445b40a11028140b20140a00032a0800047238400404760020004489a26c361b1d45d803 := by decide +kernel
theorem a83 : Q 664 0x516d028440bb016402814000600800602e10002c02800800111c709b0d86c74b6ec018440165c1f8c25182229100165d978c25004a82091c6d19418222ac4208a128084359364c1e38e1aebb007adc2e0ff0bb1d0e1765f85c8bd30a8e3a232574bc17115766f26b8d27c9aebbc80d5c41a6560ac41041c08381054ad259249258a58a49458a8b109629215135136bef5b44d45d45df406050059707e00a28065620140a02200c08042a88800a0110405b00111c689b39ef0d86a2ec01e5b52b06e08a703b2a092c9629076a41c36a7020830028b06900a34d201a0d129f068743a0d403c0ec092c9612c92c10a9240209149208548215200d15ef068343a1d06c2c07b6581c0e076141c9252b4a5cb2975a924965123ac6124b217049244ba14534534535d74574534a0e03 := by decide +kernel
theorem a84 : Q 672 0x55160d28b04114140e05160820a61a4b24916924c3491692588a9258a0b1489f489a89ab3d1a28345d45d28780c220222da30470035220185358c0601041238d632809028a84a0280045086b26c95fc363ab37600c220222da30470036100c29ac4030082030456114106084a0200210d64d86c363a5b7600c6000030141100c00a2a080030150c02002c25100a84345361b1d868aec018440445b460880352201853588060320824708c4504028a84a0280045086b26c95bc363ab37600c220222da30005146544030a6b100028c82020456114048142284a02c4222045086b26c71c363aebb006110051822061a9100140180410488ca002845094050008a10d64d92af86c75d7600e9556c90229096492412c92c1449249052a092812212401a0d12a7068743a1d403 := by decide +kernel
theorem a85 : Q 680 0x1146fce00028140c2002e180a82000a80ec4030145c1fa8a1102280084359361b0d8e96dd8030110000312c6a00006009635000c00c00c4b25ea00d4055500d068344bdc1a1d0eea03128c8894646da706e11902205180c062592f514a23484014232945814e20046910d34d92ef86c75d7600c4a11128c8894234ddbc2320440a301a58181462592f514a23484008ca40a71002348869a6c973c363aebb00788fc03a36cb887bdbe1fd1c3be1bf0cf85f46eaf72f96072daf2cb2e15e613e4acaf637cb2558fa29e534db07cb7cd35d75d74a2e03028028b80700600100842815400512a080144a922c04c67000a8426b360764d64d65d75d640611470ae04a30946a44025025004a820911940b108229611c0421ac9b25af1c70d75d803a69c27a80206940249059248621049611d209240d0689678418343a1d403 := by decide +kernel
theorem a86 : Q 688 0xb8af151c538a28b2b1611459713f2c94516572c160aeb782a2dc534d71a4cd34d35d74a5e03db2c0e0703b0a0e49295a97249259448eb18492c85d68492457a14534534535d74574534a4e0302a368140a00032a08088140a05500a0012a97200243b01001044d4712ec9a89a8ba8bac80d5862d4180aa0c041705492892962493abd251229242a8859634922bd6559a1b3436686dd75d0d98c3668445818140a00c00201085d6815402814012a0801454050102c002a089a8c43d9351351751759018440445b4608803522018535880601041238462282014542501400228435936587e1b1d59bb0061101116d182200d4880614d62018041048e1188a080515094050008a10d64d961786c7566ec0181da37e7088942205f3c044964bd42971ec4aa08119541288250254805e802540d359987b26b26b2ebaeb203 := by decide +kernel
theorem a87 : Q 696 0x3b0050001797009635030ec6a00140005000a4b575000d4034591c1a0d068743ba80c1175cfc0a0c20502a38070016c10080319e016c964bd40145043b3c0058ee0014110d8fe134d36136175d761018145c0f8140a016c01af7542a14b2bb9b895402894558c7084a250820816c040166b363765c6c9ac9aebac80f03b024b2584b24920124821520854803458bc1a0d0e8741b0b0181450281d8c05d80ed5058142200470540140a8da30151b76d476a82c0a0603b015002a016682cd059a5b3416e96dd0580d1bf38b85c53e1611451de2ff0b8b7c3b058b85c3b75fc28b2fd184545f8a69a69a69aebaeba537018445818140a00c06008180ab015402817002a080c10140400411351359351351751759018445818140a00028141008088156205500a001454100289501404cb702880542135971b26b26b2ebaeb203 := by decide +kernel
theorem a88 : Q 704 0x3b01100002f4e012c6a001d802801100600625aba81876350022001a806834595c1a0d0e87750181d8b81708814220639c044964bd42975d1c4aa0944b2e37c012a08046541dbe0263f802540d359b27b26b26b2ebaeb20308a38df005180a3522002803008209119400508a48b01620045086b26c913c363aebb00625088c323b0464088c29ac60301b6aa808844602a36ec3484220403b015002a21a0b361b0d8e96dd80303b1910281d8c11d80ed5058440ec646d028c28c30bb6a3b541605088005c150060280a801500b3416682cd2d9a0b74b6e82c063bc0ba368a3bb7236e1d82d194f72e971afa592e960eddaf25663cb054638a69a69a69aebaeba547018440a30145d80a0c205088146088bb2fd8606102802802ed5500603b00100022136134166c26c2e96dd840605171ae05185028141958464028440151d978c00201005220028c0e2348413022c00443513624e1b0d45d803 := by decide +kernel
theorem a89 : Q 712 0xdaf6e06c73da001daa1503643cd606142a32a06c8b80076aa2f2b8f704bba78d42b8005b540a68a68a6d9bf76e2ba2ba567018180187f00600004bd40386a0000643c6a212c0068344d5c1a1d06877501818646d0323877008040c8da06140388046185000ed5ca8045008046001029a2ba29b0d6c534576101e25ec4b25e1bd5c4bd9525a2c96a92c978ff2583b12c1c36b73e04106005106005159ba33c0341a269e0d0e8741a55f0181a92c778964bc33e25e25ec30c312c641c41897b6c4b25e3ff1de4bdb5b7f5555555597a35c1a1d0689a38343a1d2ab80d5d416aebae17d557505aaaeb8f7d55c7781a820b5466aea082c2a88208206a8823559381aa28cfa46668ccd19ccfc6668cdd75d1998c666845101116d180036100c29ac403008202044608ac22820084a0200210d64d86c363a5b7600c2288028c11006a44005100c020824445001421280a0011421ac9b262f0d8eacdd803 := by decide +kernel
theorem a90 : Q 720 0x30c110060a8088c30db0cac2308061b6541600d801800a814d14d14d2d9a2ba2ba0b018804230181040005180ca820223008bd0800608830817420004126a2692692ea2e92e9203108000c0e040005100c010208022f000602ed2030898000824d44d24d24d45d25d2406ac31450104180c3324924928a24925145144922a2452c895893436692692efae9257725d1b40c0c06c004550a81861a53581850864069400916140a508280095014d14d14d6776e2ba2bac80c0c301b0180201030111b40c28588430828025410428410c02029a2ba29acd6c534575901803b00623c00280322e0014964bd40d86a00190f00224b25ea001a80683459dc1a0d0e877501817cf000ec0088000ec0c00a2910003b00025ea30ec6a00da801500d068344d7c1a1d0eea03 := by decide +kernel
theorem a91 : Q 728 0x119725e30800c20186000daea0608ec34842202384845200a4434b66c361b1d2dbb36de111de4bc0028c30460146100030d40820c36d4c908802384845200a4434b66c361b1d2dbb36de25005180044000151b4608805504044220230000e02c840a08828044351361b1d8ea2ec01814094002e10000546d106180204088100030176124220220044351361b0d8ea2ec018440c304401a9100c29ac403014208081148e1188a083040050008a10d64d992786c7566ec018440445b46088029100c29ac4030082800a1158450402842510280045086b26cc8fc363ab37600c6180ec0182a02230c36c32b08c05030db2a0b006d801800a814d14d14d2d9a2ba2ba0b018c30800d82a06d68820c30db68ac220140c360a82c01b0030015029a29a29a5b345745741603 := by decide +kernel
theorem a92 : Q 736 0x31af0ef2bfb6d817a5b1edb32f45de165c6bd0992c15562da6da6e55f47cbb6bbc80d505c2239ac9140550603538a24a25145128924a249295249241d2acd0d9a1b3436ebae86cc61b3758ac20c5610728eac20aad584105aaf27eac3aab018a82a920aba020b5603a82c1555d4117504104114104104147f82ab35566aacdc1baebaab31aacd90c8729f8355c36aaf27f0c8bb261309b61309853267b3d47bc34d219b1b75d748663219a08394724104104140c00a41204105020a3bd026826826d2e82e826826304d54160bc9fabaaa0aa0aa0aa0c2a82a82c15703a82c1555d419a8208208a0820820a3bc1559aab35566e0dd75d5598d566eb5384471490a8ad2ac56a7144944a28a28a225444a8a12a2494a9449239d2acd0d9a1b3436ebae86cc61b36a79378643882f1871d77c32630984aee1309853262ef198a37e5ccd34d8dbaebb1b31c6cd := by decide +kernel
theorem a93 : Q 744 0x20e5fc1c01041408210210281041477a04d04d04da5d05d04d04c609bb6dc3e5b6595caecae5ea4b2cb24b14c358aca62b0157a92412491ce853453453566e8ae8a6961c07b2efbdd8ec597b1deb0f1d8b2f65bd57efb8fa8fb8e38a37f1299a69bbcf74a6e94cd2bf80c4a00a30184000151b46088ca82022301001b046420507000110d44d86c763a8bb00605025000b84000151b4418600810602000602ec2484404000886a26c361b1d45d8031b1ec6180d001b2a06d688308b08a08000b050019001001014d14d14d64d15d15d640625000c30a0aa08000c30c0cad5061005d9c603b14d60800103b028070058140a0844d44d34d45d45d45d840607600ec5b18c25180d4ea0694d6209460160a0028454b84622820c25504a201500102d9ac9ace59d935974b6eb203 := by decide +kernel
theorem a94 : Q 752 0x1584180c041041062a0c2082a820820b06480aa4c06480c060a0c82830155cc49aab34934975d74931926edb77b6d960703b0397a92cb2c9248b496412490492483a14d14d14d45d15d14d2d380d6d96db76aa2f2b876aec3b572576f4b28a63d81525ea5145304928a509244ac29a29a29aeba2ba29a7301ab81d902aaa12c9258a092492c144924824524a0488480341a1c60d0e8741a080d545aa0cad54a82a828b5702aa95a4916b22d249248b5924916a215176849255a15135135c69344d45d44dc407b6c0fbb028bd81c8bcc3ec0e5ff6db03ee076de3076c0e04968b0703b0198381c01041051fe08a68a68a6a2e8ae8a6967c07b7b917ac68bcc3ecc7ef587bbf77a23c293eef723efbefa8f7f4d37666ef3ddd9bbb334b2e03db661f6c0e07038145e07607024b458381980cc1c0e00820828ef04534534535174574534b1e03 := by decide +kernel
theorem a95 : Q 760 0xec779bf186c301dec36b5303b03b0051dd8c60361ad4c0177fc36b53030165e0bedaed41609d4003305b34b6696cd2d9aeba5b76a60316faf8779b7db6cbbe05e4df6d777db34e0bccbec5bcd7ed532d82c51454878a69a69a69aebaeba5c7018c06d68c36cd38036540d8d6309400b0500146506032d10400405345345ccfb268ae8aeb203d6a735a982f32f14569562a0b994492cb7a44a5095dac9248989252a8a58db7492ad6559a1b3436686dd75d0d96fc3668c30440180202236c30308c00c3654018018000814d15d14d84d15d15d840611006c010111861b61818460061b2a00c00c00040a68a68a6c268ae8aec2039018082082083083a2a0c04154107020b07480aa4c04588830182822c14180aae624d559a49a4baeba498c974104107020ac0e482a9020104105020aac1591a09a8d4ea751a8c69d := by decide +kernel
theorem a96 : Q 768 0x763bcf38142230a3017603bd6a60518766b100a00d86b530201dca6b180a8dbb6b3584402eff80ec16c6a001982d9a5b34b6696cd75d2dbb53018451bef8140ec0151180d80308180bb0141840a05180472ba8186d80a0160504000844d44d2d9a89a8ba8bb080c779df151298b85db87161118a88b9d7c2e73f0eea62e16eef91b1c36a30a28a383444669a688cd75d81ba230181da39c7005186186a04a00a88c02c14002286500c059782ea21d880540040b66b26b26b26b2e96dd64078d791176da114594a7b6d05c2c96131182aac5b4db4d34de5db5de4060544a602202200c20182080c14020014020400421ac9b0d86c74b6ec018c06036051601840028230308011180ed5ca804000e028140a0814d14d14d45d14d15d84063bcdfedb605e16c7b635e65e05ebbf6bc3ed532d82d1628aab16d36d34d35d76d775de03 := by decide +kernel
theorem a97 : Q 776 0x180030c08040c00c30c0a2f030800514603bc6b040008001c07605028205345345351745345761018180c02230455ca8025184bb38e86100088c25c900800a094411014d14d14d65d14d15d64060768803b16c630186186a0694d6201401960a0104b29ac602a36ac2282012a1288100102d9ac9ac9ac9acba5b759018c060060516018400281b023014008808eb1ab8004000e001029a29a29a8ba29a2bb080c0ec01d8b63184b86030d40d29ac402a2300b0500c11584504184ab094402a00205b35935935935974b6eb203c6bc3bcebedb605e14a7b6ccbd177b4bb4264b05558b69b69a69bcbb6bbc80c603002e551624006005180aae540028c05d78f830144004c1108845510d14d86c761a2bb0060763bcf38c0772e71c6030d40c3b358c05446036daeb530304761b5842230bc3ec0760b605d4003305b34b6696cd2d9aeba5b76a603 := by decide +kernel
theorem a98 : Q 784 0xec6186d86541630446186db6561180a00db2a0b006c00c00540a68a68a696cd15d15d0580c61b6195058c11006ca8028036ca82c01b0030015029a29a29a5b3457457416031d9ef6db02f0eca7b6d987c0bc9fed7cfbdbec5bd7be1d8a2a47f1a69a69a6baebae977c06363d8c301a0030540dad1061161141064400b050019001001014d14d14d64d15d15d6406363d8c30006182a06968820830cb08a0805002c14006c80080080a68a68a6b268ae8aeb2031a1ec6106d86906180030d95005006c24200db65f001800a88e314d86c363a2bb007b6d81c0ed81db63d83b6c0e051781c8bcc3e80e51f024b4583819a01983819a50082082917070a68a68a6a2e8ae8a6973c06a82d5d55055055055d8105aba1b758a82a8397f54155aa082d5793f5603a82c1555d419ac041041141808a0820a45c1cab35566aacdc1baebaab31aacd := by decide +kernel
theorem a99 : Q 792 0xc30940195100d8d630180a32b9501108ab869084461000ae0022a8868a6c761b1d15d803186088036c201b1ac4006182a04088c05d6ec24844020015002a21a29b0d86c7457600c6d9ef182200c15030db0cac230800db2a0b006c00c00540a68a68a696cd15d15d0580c6d031861b61a4186034036540c88036121006c00800544345361b0d8e8aec018d0f630836c34830c001b6ca8028186c24200daf7f000a801511c629b0d86c7457600f6db03b6c0edb038145e0722f30fa0394fc092d160e06680660e06694020820a49c1c29a29a29a8ba2ba29a5ef01aa0b575541541555db58550550731ea82ab54105aaf27eac0750582aaba8335808208228301141041493839566aacd559b8375d755663559a360880365401d8c30db0ca82c6106186db45416201b0030015029a29a29a5b345745741603 := by decide +kernel
theorem a100 : Q 800 0x1101116d182200d84030a6b100c02080142291c23114106084a0200210d64d9a5786c74b6ec018440445b46088028d4880614d620180a32080465a1148e1188a0240a2845094050222045086b26cd27c363aebb007adc2e91f0b6ec74385d1fe171ed17a616d471d1be88c95e0f05c455d9bc9ba2f49f26baef203088088b68c110051a9100c29ac403014641048e118ca0240a2a1280a044408a10d64d9a2786c75d7600f5b85d0fe16dd8e870ba17c2e3da2f4d8e83f4464b9ff82e22aecde4dd03a4f935d779018c06184006c48104000410186504025973fea4010014029a29a2a0c9345745749018440445b46088035220185358806010400a115845040284250140022843593667de1b1d59bb00611000146088c2000496d10041010401140048eb4450452001086a26c363b1d45d803 := by decide +kernel
theorem a101 : Q 808 0x16cb6572b876aec3b57258374b28a63d81525ea5328a63d84928a509244ac29a29a29aeba2ba29a7301ab96c0a042b81d810551a9072a0e1b02a834828032820aa0c00a215540341a1c60d0e8741a806ae20832b041041d8820832b04154154145ab81041a41541c55cad208388301171818041041c4115135135c69344d45d44dc407b69b4db13b69b6db2ba4d899a945e904ca8549870a68a68a8324d15d14d2406110001804001e801240001200041400210d44d86c763a89b3a5e343d8c343d8036240c30006ca8186d8626118045ec00c00240a68a68a69268ae8ae92031b1ec01861b6240c200060a8104186da4261100170030009029a29a29a49a2ba2ba480c220222da30006544030a6b10001040408a4708c45041821280a0011421ac9b34bf0d8eacdd803 := by decide +kernel
theorem a102 : Q 816 0xef02e28a2e170b08a88b85c1fe960b8588d8e230a305c45119a69a233576ec0dd1180c228e9bc0146186c20028030082002286500c3243b01001086b26c361b1d2dbb00636d338028000c20182080c10000152010010868a6c361b1d15d803028b03028140170005c0103015602a805025010406084a02002109ac9ac9ac9acba5b75901e35e474ce2edb4228b294f6da0b85d2c262305558b69b69a69bcbb6bbc80c4a00a3008e444000147768c065410111808a800508c840a0a200044351361b1d8ea2ec01ab0c5140410410610724924928a24925145144922a2452c895893436692692efae925f725d000000040200c06430800140c80080080080a68a68a6a2e8a68aeb3d5f := by decide +kernel
theorem a103 : Q 824 0x3018044608ab95004a309769bd0c2001114612ed3ba402002825104405345345359745345759018140146088044005000146410010400a321280a044402a10d44d89386c3517600c220000221510004a080028a816c4000a2e0fd201001086b29386c361b2bb0060500000022018208014008220200200210d65c70d8ec36576757c6184006c01036b44106186d840611001860a8030030001029a29a29b09a2ba2bb080c6182200c010111861b61818460061b2a00c00c00040a68a68a6c268ae8aec20308cba7718232e9bc01b080614d630180db5d40c11d86908446100ec0a401488696cd86c363a5b7600c223bd3b814220518617608c805185358800182a04088c0546dd8490880403b015002a21a0b361b0d8e96dd803 := by decide +kernel
theorem a104 : Q 832 0x351dea3b5ae5aed4e1dea338a291e4eb2954512c27a8a02525eea1f4fea60a241288b6686d061b34366bae86dd0d80e9a750f4a870008281a52c8049050289245a512410950950c824b08e9048240d068718418343a1d403571c74fe0832b041141c81c0e20820a95a42ac9245a4962b2584758a490ab195d2ea21512b102a58a44d44d71a4d141a26a2efa039a1ef6936db6d89db6da6db6cae88cdb6c4c336a517b4132a15261c29a29a2a0c9345745749018da0630c06c00c15030cb0ca0c32202c1400640040040534534535934574575901cd36db43b6924c2db2498582938466eacd119aebaeba2301800003004400603200002802a40200200210d14d86c761a2bb00606c11184006008006c36800d00100008868aec361b0d15d9ec7 := by decide +kernel
theorem a105 : Q 840 0x15556392042a1245a4904828924920a5412296212212401a0d0e3068743a1d4035618a480820c06199249249451249251229242c510b0d69225624d0d9a49a4baeba498c9718b8d7c294f63ad870bb2fc2ed97a2f02f0a8e3a1461c5e2e28b88abb375de6b8dc6bb35d7576034715e2a3b2f14516562c228b2ea7e5928a8db2b960b25787c1706288cd71b8c4669a6bae88c06ae20d389f050208381c41c082b53e924922d6492c568928b1514b8affc258a58a15135135c6e344d45d45dc406301b5a309400a8806d68c25002080146506016882180421a29b352f1270d15d803d6192451504984c33289249251649248c4a24a245258a44934366929324d75d24c64b8c220616d184a00a44440c2da30940082940445b4648e368c0228246212a0926e21ac9b351f1c70d75d803 := by decide +kernel
theorem a106 : Q 848 0x3b46fce110110357e110892c97a8104b2e37d612a825088965c2ba12880232a5a87017a25104a81a6b2e364d64d65d75d64061146fce00b86184004a0512802a08002a03b100c051765ea2c2025001086b26c361b1d2dbb0068ea9d1445d5ba22eabe568b845465c2bfb2c967af1f8bb467ba7f88fa89a6b8dc78b37166baee2c06050051754e0002814110012a080145410425620514ac402a10d65270d86c3657600c0a00a2ea9c0145044004a8200220508a08212b1028a562015086b2e386c361b2bb00611974ee3094014519508c030a6b180c0519519aa02211570d210881423022c05710888422a88682cd8e386c75d7600c0a2c0c6028000a281410080881522c6500a00a1112a080144a84a0266b814402a109acb8d935935975d75901e35e445db684516529ec7bda0b8592c25168c15562da6da69a6f2edaef203 := by decide +kernel
theorem a107 : Q 856 0x618618239545e541600c3f8c077b5bea8c050022301decf3ab80d400acc3b104540a68a68a6bae8a68ae82c0620c8da2047608c8110301823b6ba8011470ef0610801194814802911d2d9b0d86c74b6ec01edb6db661d545ec3bdacf572a4bc37abb2b34c7b028cd525cad5c3b56698f6066ae566942d9d555549fab8534534535d74574534c2e03d66b8776eb351d92f5afaa2339aa3aebb5d76d70ef6b3c67ac7d712f0cfb5c0b7ae25a2f6a35da85af8cd28f8b6e96cd2d9a5b35d74b6e983c07aea0ba9eba82ea793f5417aaa33d63eb0e575c2faba82d555eaacd6505c0d5d615466aebaf7566b2d4f25eaea33d56aeacd655555527eae559aab35566baebaeaacc6ab346d9ef1841861b6195058c36b44106186db4561100a00d82a0b006c00c00540a68a68a696cd15d15d0580f67bf4db6c0bd0a7b4dbb904734b03924920a4e34de4d099bcba13779018db3de30440182a02230c36c32b08c20036ca82c01b0030015029a29a29a5b345745741603 := by decide +kernel
theorem a108 : Q 864 0x220222da30006544030a6b100c05082020456114106084a0280045086b26ce77c363ab37600c220222da304401b080614d6201804101822b08a083042501001086b26c361b1d2dbb00630c36b40182a060064328044400b05001b14d201001014d14d14d64d15d15d640630d861b6195846036195840c88036cac200db65fb01800a814d14d14d2d9a2ba2bb53018c301b0c0c202230c36c30308c060365401b6030001029a29a29b09a2ba2bb080c608ec077ac0884608301b6bad4c0c11d86108c00bb503000660b6696cd2d9a5b35d74b6ed4c07b5bb5b0aef23b6d817b23ab7da1472228b8e5d9a69a69abb75d757603187768c11db51deb02220c0770a606daeb5300621f0c0b60602eaff55fb6b80a35ef8003305b34b6696cd2d9aeba5b76a603 := by decide +kernel
theorem a109 : Q 872 0x6db30fb6d81c0e07028bc0ec0e04968b572bb0198381c01041052ae08a68a68a6a2e8ae8a698bc0625005186184000151b46191195040446011800d8232102838000886a26c363b1d45d8031ad7000c30b682a8200030c3032b5418401907180ec53582000411d8140381058140a0a2c226a269a6a2ea2ea2ec203d877acfdb2af02f22f2af6c7fec5ba9e1d8ab7f55a53f5a6dae9a6baeda6989c06a82ea793f57586a6a82a82a82a830aa0aaf2f055c0eb8f7555575561d41041056ee0820820a55c1559aab35566baebaeaacc6ab35505aa33d63aa0aa0aad5055055797830aa0ab81c7782aaaa82330410415b782082ab04155aad29e0e26e2e9a6baee2ee263c4d08cb92f18232c0c0184030c05006d750304761a4211011d84845200a4434b66c361b1d2dbb36de2500518600880002a368c3220154101108808c000380b2102820b10500886a26c363b1d45d803 := by decide +kernel
theorem a110 : Q 880 0x6182206180202236c30308c00db65401b0001000205345745361345745761018c30940c32a201b1ac6030c28cae5404422ae1a42111823000ae184211544345363b0d8e8aec018b8529eda1c2d8f6d63d817b23b428ec4517116d36d35d75766daeaec0630db0cad4c61877681b2a061d81b656a600d801800a814d14d14d2d9a2ba2bb53018c00186040206006186051781840028a301de35820004000e03b028141029a29a29a8ba29a2bb080c0ec779e7180ec77adf180c35030ecd630151180db6bad4c0c11d86d61088c321fb01d82d8175000cc16cd2d9a5b34b66bae96dda980c77ae7db6c0bc2d8f6c6bccbc0bd77ed90fdaa65b05a2c515562da6da69a6baedaeebbc0720301041041061074541841055041c082c1d202a930116220c060a08b050602ab9893706692692ebae926325d := by decide +kernel
theorem a111 : R 888 1 0xdb3de30c3bb40182a061b6195846191036cad4c01b0030015029a29a29a5b34574576a603 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (A (A (s a0) (A (s a1) (s a2))) (A (A (s a3) (s a4)) (A (s a5) (s a6)))) (A (A (s a7) (A (s a8) (s a9))) (A (A (s a10) (s a11)) (A (s a12) (s a13))))) (A (A (A (s a14) (A (s a15) (s a16))) (A (A (s a17) (s a18)) (A (s a19) (s a20)))) (A (A (s a21) (A (s a22) (s a23))) (A (A (s a24) (s a25)) (A (s a26) (s a27)))))) (A (A (A (A (s a28) (A (s a29) (s a30))) (A (A (s a31) (s a32)) (A (s a33) (s a34)))) (A (A (s a35) (A (s a36) (s a37))) (A (A (s a38) (s a39)) (A (s a40) (s a41))))) (A (A (A (s a42) (A (s a43) (s a44))) (A (A (s a45) (s a46)) (A (s a47) (s a48)))) (A (A (s a49) (A (s a50) (s a51))) (A (A (s a52) (s a53)) (A (s a54) (s a55))))))) (A (A (A (A (A (s a56) (A (s a57) (s a58))) (A (A (s a59) (s a60)) (A (s a61) (s a62)))) (A (A (s a63) (A (s a64) (s a65))) (A (A (s a66) (s a67)) (A (s a68) (s a69))))) (A (A (A (s a70) (A (s a71) (s a72))) (A (A (s a73) (s a74)) (A (s a75) (s a76)))) (A (A (s a77) (A (s a78) (s a79))) (A (A (s a80) (s a81)) (A (s a82) (s a83)))))) (A (A (A (A (s a84) (A (s a85) (s a86))) (A (A (s a87) (s a88)) (A (s a89) (s a90)))) (A (A (s a91) (A (s a92) (s a93))) (A (A (s a94) (s a95)) (A (s a96) (s a97))))) (A (A (A (s a98) (A (s a99) (s a100))) (A (A (s a101) (s a102)) (A (s a103) (s a104)))) (A (A (s a105) (A (s a106) (s a107))) (A (A (s a108) (s a109)) (A (s a110) (s a111))))))))
end Cp11u2d3
namespace Cp11u2d2
def R := chunk B p11u2d2 p11u2d3 889 10
abbrev Q i w := R i 8 w = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d2 i n := chunkSafe Cp11u2d3.safe ok
theorem a0 : Q 0 0x10e2e33208e73264e138b85325370a721823e677047272de125370a64a6e199b2d36798c879c379b0d80d999929b643bf934dbce770464a6e36692c929b8df27c94dcbda6c28f9308bcbd929bc9801f071b24364924e4c939c6c9e4e71b2576732192232706493cb7c1daf9ae4aece71bc1ccce643c1b4c90d875ce7c5f3980c37c9ce361b0e79cc861b69dac36738dbccc64a6c94dc6f9ff9303f929b39c6f277b3990f26f325369b01c38b8cc89b823932709c5c29929b85390c11c69c9cb78494dc29929b8666cb4d90e3c64379b0d80d999929b6437e4bcd902b929b8d98c96494dcbda6c064a6e37cffc981de5ec94de4c09e1b70d794c34e53bd9a5391deca619f29e2cc653bdccef7c9f99f31ef7330cbccd366329863cd0c385fef61770b7859c2bf334d9a15700ba6cc66a6c29e9b31dec28e107037def179e273c7278fb8faf3c487ebcf111faf3c6e673df3fbbe7f71f77bf8dcfddefe2d3f5e78f0ddf613ff4e6fb09be243f48673097faf339849fd79e4f2611fc9845fd79e4c21f933726107f5e653edfaf3e7b7ebcfd79bcf7ee0ff07b90c1df73073dcde7737998ee72379dcf9ae0df06b833f7bfc37def98f86fc2779f0dc18e0bfdef82df7be03057f13de60a704fbcc12e08f79efdc10e0303f81dc0def39dbcf7eef3dfbefdf179e273c7278faf3c447ee3ebcf121faf3c59673df3fbbe7f77bf8aefdc7ddefe2cbf5e78b2df6067f7939f3e9cdf603c487ebcce605fc9a6f26057f5e793c9f23f2603c9def2604ff5e6f3023faf3f5e7cf6fd7990e76cb01f90c06ecbe47b2de66b2e46f365bcc87c3e1f23f87bbdfbb2f84fbb65ef7d97c8f017ef7cde1809f7bfc300f90f91e6f0c02ef3007f0ef600779efdcd79efdde7db := by decide +kernel
theorem a1 : Q 8 0x3121921b24364fa4e2432447890c911e24324461b55fa4fb8e243c5a78ef7c911e243c5961b0d9ce37bdfc4878b4f12186da7eef7c37890c3633739f23c360339dec3616ff77bfef3890fddefe2432180fde79ede24321cefde791978c9c63e486c62e488c3630f273649cc93998c9019ccd26279b69e6da61bcde6f37be7cdef9cc64f15ce66e6f8ae734de6f9398c1e362ff0df15f9e139ccd21cec37c57e404e73cd8bdce71bdef9cc061be279ccd0d89dce79be2f98f3603e2f9b9b0b39cc16e73e19ccd39f0d564324364324364bec9c486488f1219223c486488c36abc193da755e3c372447890d56d3c486ab6986c3789cc36d3b784f890f9ed86da6fb0d9cc41e1b01e2430d8bbc862e7399a1b0afbec26e1be7121bec5bf890df601f0db4da62d7a9eae32d382365a71987381bd5c3d86da70f6cb4e2ed9a982e6f9ea6ab69c3d86da753e6fb29b6438e1b21b3c86da64301b2c86c361b69b3f3e784e1b6990e767364366364061b0e7b21bf39829d90986da67302f8b3c58e7bf99a7b91fcc57e7b15b9ec55e7bd59efe7c27e6ff31fe7cdf153f37c53fcdf699ec52e68a3c2fed3dfb8a1c04ed3019a1313fb4c4eed301fcf84e25711787fc3be12704f84f179e273c49c7dc7d79e223f5e78f3ebcf1659cf064e0fdc7d21e2d3f77bf8b2fddefe2cb278be26ff77be73f48673133bcc4befb01e243f5e67312be4e36f3b5f23c94ddaef64a6fd79bcc12e4a6fd79faf379803fd79bcf7ee4a6f9edfa5321cec94da6c49e24711fc66338b8236664e06cc70061b3644d9cde6c462379dc5de6e6f9f37be731ce2b86cdcdf15d969b3cb2c86f361b01b3c4f0d9ac88bc3622710f885d9e2b88f93e1b34873b678ae05700be4e36f30df23d90186ef6c853f2608f67861b3727c3c1c6c90d924939324e71b27939c6c9119ce364aec9c1924f2df076be6b92bb39c6c9699ce378399921b39f17ce620f0df2732186c40e738d86c3ff6b0d929b8df27ce69b799a4a6f2611f2536737986c3ee738de4ef64a6d361ef := by decide +kernel
theorem a2 : Q 16 0x87171922fc9ca6f2709c5c29929b85390c91371a7cb78494dc29929b8667199cb24570de6c360366664a6d915b92c929b97b25372f64bcd9227929b8d98e5ec47cff2536439dcbda6c88f93073cbd929bc9f23f179e273c7278e22379faf3c597ebcf1659cc83fe8fbfdc7d1efe2d3f4c78b2fd79e2cb7d8e1fd39fa4339b4df603c487ebcce62aff727ebcf269bc998f2603c99b930cffaf3f5e7ebcfd79faf37998fd79f3dbf5e6439dfaf37990fc16437e485ecf20b213b3536616483e1b5598d909aada60b89c29b05aef7cef305b4d56d38d905c17c311c8d56d321cec17c35df31ea62311c20bdf38f5c16ab69f0dcc60be1aada60be1b4f98f0e6fd6abcdaada753e6faada753e6fe0f3783f5c333c1cce199ef9c1bf0ccd56d3df3f0e15db20b6633136c88fd8495db36929b86d9cc30f29bf479f0929b8d98e1b494dc36a6f98f3373905903d36407f7378301c36929b058a9c9cd929b97b25372f6490ed7cd725371bdfbc8188f9fe494c873b90311f95fd06bcbd929bf791f08ffd9e4163f76633191f7c2498d90992d386271a70aef7cfbdf85764b4f86e638786239192d321cee1e1b4f98f0170f29bdf382d56d387864b4c17c3909cd92d39bff25a739bf8384fae4cc999c99ef9c19f2664b4f7cfc3c47cf8ef9f1e5be3ee3e8f7f111fa63c487eef7f165daf7ce3d7f479fbe7c5a7bdff77bf8b2fddefe2cbe5b8dbfddf3fa43df3b4fb4e03c786feef7f7ce29ff77cfe90f7ce9be5bf23f96e03e5bdef96e197f77bfeeefddeffbbbf77bfbdf31fbbbe7b7eef7c873bf777bdfdfbc3cc6649398237dc27981327990366192730b4f96f0929b9032798666ca6d361b3986f964261be590992c929b97b25372f6490ce63c72792180e04c47cff27921cee04d363bf7d831e4cc9e5f7c8f1db8ebe323a71cf8e5e08d91c7c662ec70f036638030d9b2279bf58dfc6ef176ce6fd79b836fcdf17cc70061b3737cc71b38d7f7bfd076790d8d5c69e3476407cf09c36690e76c8cfc38e17f65369b0de6c5ee1b01b3c4f0d9ac89ff8be26f64366364061e70186cd0eb9ac85dc27e0bf64061b340ce02f := by decide +kernel
theorem a3 : Q 24 0x4594fd195194a68db294dd1f5188ca7359f252f91a36acca4e8bece6ca329ee551cb2947e2ce4be945c872395470a1f294fde7996141e5f6534d34d34d75d75d75d08780c4a00a894c6128005128450400a8ecc6005000ac224b1a812ca4ff12e09a971218ca0c11444a254056009652738953200950ac56c9b9b35927bb26b2eb24d7e53bac80f40f609e170a13d6a2f4db0b85b704c5799c2cb304e12131427293bd9d2582315fee08c5b4e62f26cccde4d75de4d99bbc80c5298b28a894c544262dbe8b0544545d62a368a13158ac8a8ca4e744272937e0ae0acca538894d9e6575ce51b7d75a38b353669a6a6dd4dbb7b753603b6776b4ed4dda53b487690e776c8c46d34db4ca76dced21ceede13f24d721effc87c90e76d3267bcef69b4d90e769b263bcfb7dbe4a7bf79d90e773b0588c4753d582e105e20bc779e0b35e3bcf059ae11182c84f0aec163f7c47ce0bde7e3bcfb998c166b11c8f1de790e760b35ef3f98f088ea64bf85360bf5e23df55f0df1de7dccc60b3588e478ef3c873b059af79e4b78476f88c9d560305f3df1de7d4c59f8891f06638407833610dbe20ff86dc779f8b2f5648711e2c46f31190e76239190e76239188c95ebb253927c92f733188e46439def3c91fc8ebc8631f2180f9f1790e77ab163bcc47f1b31e2c071b37161af7983df9e6790e76f301fd4f57ab243c82311b245f87381bd5c3d86da70f6cd4d911d4da60b9be7a9aada70f61b69d4f9becb238f0d86c61e1b6990c06cfcc36d367e6d315fb3cb29b23f91dc36430d91bc36d32180d9f9f3c270db4c873b67e6d32339cd90d98d90186cd6434e73077b2130db4ce6037 := by decide +kernel
theorem a4 : Q 32 0x19929128944a49249124a2330d8cc368919ab4aa33549543633651cd06d62895ea8488d2307ac5239a889c6d44a48adea2951249ccddf39a73419ccd75d39ba730579cdd1d981e43dcb617fd1c8e923213642739672399659ceb6547887147177027a52fbee6409cccc94924d377fe6effd07bff35d777fee84bf89e8bb9924e3ee38e38e38e2486c561bc4378e3886c562b2f7e2490c56488f1b49f7d75a3ef2434712190d1c7921c8de66decd34dbdbaf375e609779ba0fa925ea2524925e828a0690d86e360e3482a82a82a86c16512836924932a2657a992795eb297a9152adee4cddf39bbe73726ee4ddc9bb93047e4dd07d4924924bd58af411503483483482b104374bec115249215af5179d12a2f52f7d44a9e941d7beac57be977d138da89f4a1f933796e69a6e4ddc9bb9308fe4ddc9ba0fa9244a252497ab15e822a0690ddae360e34834834bec1c697d822a25129175d245cf473514abdc486895ea5efaa2957bee4cde5b9a69b932e3e4ddc9bb9308be4dd2df96df12d7e3ee3ee3ee3e969f17d9cdf659fc5f6737d9cdf659739963ce6237d961cafefb2bbbecadfe959fde7d75fbef3e9a69a69a6957caaeeba8341d0e860fa925eac57a92497a0a281a4376b8d838d38834834834bec139a2506d22a7a491cd452af7121af57abdf4a8ebdc48697abd5ee36a451c99bcb734d3726ee4ddc9bb93043e4dd := by decide +kernel
theorem a5 : Q 40 0x137fa25537baa5028140a04dde0e0490710437890c1c4139838821bc4860ec6d055071c415410410dab81a41555559045a51043608209cc1141441d8d377ceeef9cddf39bda7777ceeef9c19fbe775566e72436ab7daaf127127136faaed0d86cdaf89b3c37886c87886ce6677c436730de3686cf7886df6fb2cbe36bedd78e269bbdf34d35d777beeef7cc7bdf341b5a49247358a492b583902082b1043608208209cc1cbd39a4912a2c856927da8a558a257a89279531b5624d8e8515f66f2dcd7d9bcb775f66bedd7d831df6e9afcd6e91abcd4e69f44a34ba4b1492468fa51859ccd0e67fa7150b39c2e985c2e174c2ccef0b15a337e24341b466742b24468cbf890d4a1b51af4e69191d215a8a530797dd0afd2f7a48b0e5d72bfa8a52a7947d0ac5669a69a6573279a6baebae84fc17eebaa929128944a492892249ca86d50da5415415412410dab91cd06d7aa122348c8e89c528895112922bba152cd624e66ef9cd39a0ce66bae9cdd3982dce6eab6b48e69249247358ab5ab0a5415415415562a86c139aaca49224544a87309a15a48b9ebd463f3998dd12a20582d62bd1598bd138da89f576fb37b4e6becd75d7dbafb09bbecd7dbb5311c92422b84984c2cb31915b21b6436c8ae08c982324564c24270911b249cc866f0dcd21989cd37b9fdcf21a0c868316d92190514984da2db05145145c4526d142720a4930262db0984db0c3f6985f18433576690cd75d5dba430190cd := by decide +kernel
theorem a6 : Q 48 0x817407f28075da6d767ff5dc6f85fcc6e76bb91a6fd69bf59fdfd7cd7e17aee373bf5f09cfdfcc74d9f9db67df3eb9f3f98dcecf8e7bfe6b9ede373b9da6d361ef6d971caae9b8dcecf5fbf73d39e7e366f0bd5c711992a82a82a82a82ab572acd6092a9c7c1c5537b838aaab071571055789b9d5cab35824aa79707154e60e2ad4c37ab071571055789b7d5c1b09826bf055555a98228cc760a2c10412df822828b076c4dc4dc4d34d75dc5dc41ff8ba49dbf1f71c71c71c6e78db73919278fc4f0f8aaceff8e389ddd566bb59adf126d6488f1b49303e373f7df4b6f8dbe94ff1b6d799a69a69aebaf375e60f779ba332493b7a249251d1d225244928a19a24661b5695466a92a86c66ca46974894735145092ffa39af4ece75f58a849d5d1cd42446a636a849d3d12922d7a8a55b1ccddf39a7334e66bae9cdd3983bce6e83ea474740e38a492f4115020820e2086c10410417d8392473473f49215a8b2f525ea8a5f4a6eb15eaf57a4f2a636a97d39ba145c99bcb734d3726ee4cdc9bb93073e4dd55dcf1271f71c71c7124e2f89bbf155e38e26df5584ed668fc49b5938da49ef1f7df4b4f8dbe94f1c5e669a69a6baebcdd7998de66aa72f24e4e8954e3e8668140a05027175702fb57107154360faae2086f121ab836131992482a827354139aa086ce66d757030b3982aaa336411466c821b04104e608a09cc1d8d377ce6ef9cddf39bda7777ceeef9c1bfbe7741c52a8140e2b1050281c41cadac1071c41f4107d041c7d367822830b07154e1f89c1c1041045608aaea4574d34bec116959e252707154360e2abec9e41171b555986f904517d37d34d3796eefa6faefa0d7f5d := by decide +kernel
theorem a7 : Q 56 0x8ef005028473810401248df00502801959a8c600100acc08b346b88284c22054b38530288200b359a33d7aca0967911e220a328aee0d37366e6d079b37367d7cdbaebb9b01eb128945124944a2156bab2ceae33ac85ea336629a8aa2894494b141446a24a12a296231d173d28bd0d9bc5f3436686cf9e1b75d7436030d9a0fa925eac92f50abd0455ea40d2fbb5a2fc1d4834bec11697d822d2fb0564734916ea54b3512cd248fbca654a9952a2515efa56748af7d2a3a47266f2dcd34dc9a0df26ee4ddc9bb93018a53165151298b6a22fa2c298a88a8ece068af16d4457d8acecc594f6284d19514f167056659cf3e959d1c59a9b34d353682f4dbaeba9b01e65edbdd8b2f5b8b2f5b8ed9f7b121e09e243c13c71cd13e897c427911f888f28c5271e7d42fe3cfa86ff7dc4878db890f1b4a6694cd34d75d29ba5375e60335c8ed3dda53b597688ede427b30990c27cda13443a1fc468771184f928bf25321db3b37a0e69a6baebaecec0625000440a250889420a500044529814324a8c221662914acc0940a250c812a0809654378651e54b10ce1152fa85f0ca914b17a1937366b26b2eb27b765dc9bac80e1c5c664c5ce64c9c2717094dc29c8626f942bc5dc9cb78494dc25370ccd37cc76509ecf31942386f361b6494db283fc9a6d06e82f89b25924462397b4d851f2655f84a6f268274da07c94da6cd := by decide +kernel
theorem a8 : Q 64 0xf9da7b91da53b6e7688ed3da8ed4cfc6d47abb607caf8d9ec4623c5a8d77038ddb3b34d37b7e6baef6fdd9d80c14e7a85aa72d4aa5529c742d29bf5482fba764e360ea7260822bee97d830bc0ea61693fa41a6032c2c1a5f7890e9d4bef121d28ee69a6994a34e28d2fba697dbecb2f4a269bcb734d3796e7f7e5bbbcb77796e6f2dc062a6dc5598a88a88a9af1614d38a88bb34795e2da8f2bc57d8bb3598a8acd26ecacd959bef668b2b367945f659744d353669a6a6f85e9b7506834dd0c4a04a04104a0501052800322fcc221102810b1aacc094909812ca13410254b8f620444b2a31d40b350228291163c326e6cd64d6509ec9acbaebac80c767b90f68c3da36e4723246672c84f2399651d284fe724813c139426997493c11c51c11ce74b25276acd699ad335a66baebaeb4c062500544a605128128444a11414a00a8ecc0a00a0565b4cf8442cc230b1aacc09654cb894509a95f7b302a96263c0a2597e62512a282cd052a27d10e254c8954b1161c326e6cd6530ec9ac9f9d975d75901a5fd2ee8ca96f4654b3a32a36a57d18957456694f4655984d669474527eb36526e8ca92f463a49e548fa45e5890f483cb284c272c59a33e4a8b7453a25d0ff2975caff29a69a6a3feb669a8476dbae879c060c4928a2492885512069ccc6e6a6520a808b4b3145128bd65252e2135142446919ca6528a588f75094fb4a244366f17cd0d9a1b3ef86dde5bba1b343603 := by decide +kernel
theorem a9 : Q 72 0x14bea57465527a36caa474654547e8c44561346d94561315a22b15b28ca539546e2b21caa38a2f9427284e582b513c3dcaccb25e37979e534d34d50fa85cd35d75d7440fc4fca0fdb4ba529eb7dd36c2bc2bb75a2bcce96594279473496529e51fbce92c287cb6fa5df94d36666cccdbdbb337666e87dc0605144a00a30008045011028151b18c2da1102829cf02822c29b7028442cc0a8d8c616d0881414e3aa730458534e0503b03b012fe08d4022e358141008a2825bf109b09b09a69b0a05e175d76101ca9e7151298b6a22fa2c298a8a81d1b1c0e462da88a9ff4fbc29ef1653d8a234654bbc477c17d29b2e46894e19614ca7e96dd1c59a69a69b8b407e2dd75dc580c4b2a79c014510b7f31022105280022050c96fe6110216355981253d8804b2a59d0473a80494f625142611128a9df51275d402a971ec441488b5e1937366b26b26b280765d75d64060fa0a0560720411615e8281a75aee60ea41a41a538e08b4a6bc1596492be92896692f7165acbdc59691dca49948a2515ea5efa5a748e4cd34d34dc99fff26ee4ddc99b93018a5316515116d445f4544546062a22a6fc58534e2ca2a32a55e237e0be94d18659ca3e969d1c59a69a69b8be17e2dd41a0f17432da2488d1b6581a22a36b4640d117e68da2acc52da51d959b28dae068bf4579223965c9cb395e4c2608c476b2cf8bc9a69bca15fcce6f2ebaef203 := by decide +kernel
theorem a10 : Q 80 0x440000151410a3000001102d210a30000240a821428fc0088889450428f57a22149b47b0a70d869a6c763b0dc998e3a2aee4905145264145145143629368a1390514984f31462c2673ec26d8eb8d9a9b37d66a6dd4dbb1b31a6cdca8796e53fc476da43053deb4529e09e21eb59e75a2e16ddb33cec8ecca3911450de34d69bad335a66ccdd99bad30188044576208008020a0440acf2050050001985022223c888910480228282501b0a58828250d9b9b3436a770d9a1b7736e86cc61b740a00a20140002085180a050000010851822222444293c8d14602205450428158aa27014650428d09b09b0a0f366c2ec2ef17cc70ba332522524924895112a2198cc9858cd525123315124b2924a12895093da4a1289509537a48948a2544493ca2495179ccddf39a7334e6ebae9cc41e7334e6e8a23924828a4c27996c145145143629368a1390514982c267b09b457590cd4d9a433536ea6dd2180c8668804104000082811028140140006614088820444448820005448509e405220a094366e6cd0da99c36686ddcdba1b3186dd := by decide +kernel
theorem a11 : Q 88 0x940951577882502508808a08015a2eb08802b02b15ab9c22012c6a04b2bac4aca8d4a2b3d86540c8965758944b2a02b01412a65902541937366b2adf64d65d65de53bac80c402010400041408801967561900054281910400042c4488a12230cc29882a4a0962b5d0506059a0b3416682dd0dba0b743603059a25025100028802080642200159b4220020101965d623213128657a191012020858998aaf11480264326e6cd6559ec9acbacbafb759e2783124a289249289140d2cb2ac78cd3150558ab3115144924995132999ca84a52a8a54b2f560d9bbe73436686dd0dbb9374362270dbaabf55bc924f492612bb96c65964e6c86d90df2cdb212c93155e488e40fd21c26219c9e621bfd813f4871d669a69a69aebaeba21f10bbae8145100000201146100a11028440a0e0c0a08a4da30aa7f100a11028440a0e0c0a08a4da30a130001980450a5f001145040228d09b09b09a69b0bb0bb8331c2ec54f8b0544524525762db05445445c18a4da2aa9e42452612238a574642994fd84db141f1b34d34d3636ebaec6cc71b7448a9f024088010502200805000198502204005448504b148e209152e0902a254509e44b151e029105060d9bc5f3436686cd0dbaeba1b3186dd := by decide +kernel
theorem a12 : Q 96 0x19145242a2911881a610588e434c541562ab0788a8a24924a29512a284aed330a6a1294aa29525eac1b34d3436686dd0dbb937436630d9a1165462046559388119563e34b44a11584088000a3018446000596d10041010601001411480212270d44d86c763a8bb0063b94981c3d8ed62f0597405ca2a8d9518ace15e659659563922315b3996491588c46c8a1bc69bbff377feeeffcdf63bbbff7446e03e7bd8cf723b4a76dcec623b4f6a3b55cf1b51eaed81a8e36a31188fa3ea35d94e376cecd34dedf9aebbdbf767603d6cb75b11db690c44f7ad679d6a385db33b23b328e445171cbb3576eb4cd699abb7666eaec060ac3d6aa9854a52a954aac1d23482cd2cb223059a59055059059469641655d550550559ab2a86e9655671e6965929d2cb34d2b3a51a655555436ae34ddf39bbe7377ceef17dddf3bbbe731ef9cd1d9ee4461ed1b723a49199cb213c8e659474aeb91472609caeb8238a38239ce51b325276acd699ad335a66deddbdbad301e81cd0309abfe5b2c0f0bb49b04ed91eb59c2ed99d177827a59a12c88d98286f726effcde55efbff379777feef203 := by decide +kernel
theorem a13 : Q 104 0x2288940146030040940ec0a3bb18c8da25611d80ec158784432056051dd8c646d02b08ecab20ac1c220763018000aafc0a082f000844d44d44d2d9a8ba8ba8ba24701cab3746529a36ca8e462328ec776358bc8d1b6568e1dacfd194f72c0f4b077258ab794a7eaed7725f71a69a69a6baebaebae88fc06259566e022289477cf708859841000321903b1df3dc22061a8104b2c0c09501d880494f625654630965597a899104aa08a401064d2d9ac9ac9acbacba5b7590184456eb10232bac6968944584504088088a11180c20004b2d8c60104022300800a015480210d86a26c363b1d45d80312803b011c53025432000449818140ec958b8440c29025128944a020028111289560ca82552008326ca6b26b2eb26b2ecaeb20314a62cbcf7470a53c894e0a88ed1b1c0e462db85c3b84594f72c0f4b07705c5344a79972a8e2ed1e7d9623eec59a69a69b8b3716ebaee2c061165462094402ca531a5a91df311408844000594a630465c20000b2da3008201118045001402a47008471c351361b1d8ea2ec01ed965b65b23965b6d73da9cae576655cb2c924a21584bd597b8af54a124bd585345345345765745745372603 := by decide +kernel
theorem a14 : Q 112 0x1bcf9df2d311a6c46f31190f921cec472311b4d36d3defb4ee62321ceda7c27e584e4360f90e773be5a62d79dbcd59f1b4d90e769b60bbccc4fc90e76f3dfb90e773bcc0fd0ec762cbd6b2e478eda105e3b111e35e38c2bef5e3e2cbd888f2e5d96b77149f576bb461c6e708b6c3694cd299a69aeba5374a6ebcc07b6607adb2852cb6452596db5cae5332ae4bd5ebaebd6594532e1c0a932bd603affd62b298f2a65fb81512a4091284448a68a68a68a6bae8ae8ae9cc07aafbd25f3c2bdf512f5d2656292669452d5965d74e5ab3ab34b24bd54d45633a533890d32836994cb2994ca8856cad9c24cb20369942b42294d378be6f17d79fc5f378beef29dde2fbbc5f01a2d78f177ebb79eaebe7b8fb8dbec6574ecb2ceac56cfac86d9f5d6c88c36cfaeb65d7ef2cbad167d2f7b28b25334dbd9ab9fe9decdbdbb7b744de031dae5e45c7c36c5c3c26bd0e84985909b2139cb213cce659673ac56a37ca321f39e28c95bfc09e758ad6cf946438a3256af39c2b656649269bbff377fe83dff9aebbbff744ce0335addc46b6f35bacd6cb35dccd7c84d96132184f909bad6ce43e73a8d6be13e5d7cecc864334ded9a8341baef6dd12f80c0a00a00000a21410a200000050c8210a30088800a09156ae89c20a9214322ad3d0ac2149b43289510a4da191568f09b09b09bbe776176175f60384d := by decide +kernel
theorem a15 : Q 120 0x1abed574656a7a32b51d1b6569fa3c0f69ba3119566b375b4bda4e8dab368fa3f368bacd94653dcaa3794272a4be2ce4ad0f68390d9ff294e28be529b2b4f955af14df2a31cc7f29a69a69a6b3dd9deebaeba2ef0196c47208e482924c2447381f19159cec8ac86d92446cfce4149813098acdf84c39c24462b17c866f0dcd219acd749bae90c06433599ecc73d9ed97fc0f65bf03d95fc0f119ecf7f3653b27fe6c97f9eafe61349788d91e233db21d8fec77637a31cc6e1334d34d34d633a4dd745ce03028028000a200821460000286400421460040481422450288024850b3158be89110ac2149b61361361378beec28385d7d80e137315f6627ef77ac47d6fbbddb0af0aedc1315e670ac562b09e518af9c293ebaf14d9c8facaefdb7d317fa69b3336666baeccd0733745be0314a62ca2a22a21316df4582a22a22a368a13158ac8a8ca1344272b0fe0ae0accb1129ce6551ce51e7d47166a6cd34d4dba9b76f6ea6f89e2502544f620942225000a820036884c22056110056012c6a04b2b0fc4b026a524260952c61b882594262542b1284654056a5899004a8561937366b2c2f6584ec9acbbca7759e278804104104002480643230c2000663502451890260904a9046201588a6098800ad425425001401b3736686d061b60f86cdcdba1b7437c4f := by decide +kernel
theorem a16 : Q 128 0x5005000245410a300000050c8210a300001412891400288921434dc5657a0851eab5888526d1e8a1384d84d84d75d85d84d7d80e134511c90c828a4c828a28a286c526d142720a4930584c2798db709b6bce709b45fd90cdf59a4335d77d6e90c0643340a00a00028800201146028105088043601161298c0081915b4e02a28a00cf50450b315a3e050c824ab01149b4665b3e0804502b84d84d84de2fbb09b0bb8301c26814014000014120804518014220322820114615d6000051150d8a0014485c2c114345c564b8201140ac1398808a4da05702709b09b09aebb0bb09bda701c26e6cbcb7363e33b6d017193de09e75eb710f04d9e75acf3b6cebccf3b0af6659cc8a286f1a6b4cd699ad33666eccdd6980c402322310400401050221965b0e19019000198500ac41446222541200ca96044251412c497a0a01586cde2f9a1b6bf86cd0dbaeba1b0186cd0480488090000822460c864000054224602888910064122a848092142cc9647a0891816682cd05a0c166f17dd05ba730182cd10080410410041408801965aee19028640198502cc410410042c1056b78889500a2225450911a0a05986cde2f9a1b3436d670dbaeba1b0186cd := by decide +kernel
theorem a17 : Q 136 0xa92912a2252492489595655652a0aa0aa0920b2ae4ca8a12134994486d28895124966854b34b2256399bbe734e683399bc5f74e6e9cc60e734182d7722ee49e924c24472d25965939b21b6437cb21390e6493046488e28fd84c2993cc29fac84fd21b3fb8d9a69a69b1b75d76362ff8da0c393c01da3e310391c221c7e2502549002b15b8dc602b02b02b02b009635005714625ca342bca3193220f456eb12a8251e8ad06d90c815a6400b340d37366e6dc5f9b41e6cdcdbbca777360345b89e570fb85dc1ee079656dff94572b7de568b6f7ca2b6f38ac562b098ac562b15b22b15ad9d47ce7158add64315b22b15badd62b6456cbac568acd19e647159a69a6b77f468341baebae8bdc06218416e08c0002a151461016c0a210282daaab10aa29368c5b6c78819028640a036aaac32a8a4da332dd7000d4178019eaa8a1abe5b667aa15146059a0b3416682cd75d05baab0182cd823d5b71e1908b0930922386d85b16114b6ab849b4b6dcf9052608c462c2612238d5711b31ed709b4562b90cd34d219aebaeba430190cd2d88c46dc793170584984c3688e322b22b21b649664e4524987b11930f623918b0984c6a788d97e73848ac4f219bc3734866baebae90c0643344020b8b0240105060000286400428300208021600928258d3f0288895142791a36fd0507b09b09b09a1b76136174360384d := by decide +kernel
theorem a18 : Q 144 0x1b28c41a3a9c6968d1d3e22c22244180c30c06db12061800104061941809656fbad00400405718a68a68a8324d15d15d2407b65b65b2db65b6d96070381db03922d65eac94ad6c56c486a0492c87612489585345345418a6a2e8ae8a69cc06a924a24985124a25124cca82d505a54154154124172f93942a22544492235208d26f7a2714912a249237d0a85692256399a69a73419ccd75d39ba73319ccd1328c4123a5c696891d1e201588b08301861001b1330820002080c3282012a900400405898a68a68a8324d15d15d24079d0e7b73fcb739de33b6d0170575eb59e75acedb3af33cec2b09eccb3991450de34d69f31da66b4cd99bb3375a603180c30c00186050206d68c301b022b00b202205185b46ca305902802b180af39bd5cc8008001c1902880814d14d150629a8ba29a2bb9b01aae674a82d4d4368140a0502e5f515655659e755590595415595760595590436ab20b38f2ae64260eacaace2aeaa93ab2082082b30450456082086c1c69bbe7377ce83df39bc5f777ceeef9cc7be737395f6c8e4427ad45e876c8e46dc1315e67222b75bad109e51baf9ce2b75e1496456a3451679ca317927939a269a9b36666a6dd4dbb33753603 := by decide +kernel
theorem a19 : Q 152 0x1b0d9e2e30d1dde00d95036358d9cee20c30db0cab99c61b1ac6ca3106186db655cbe30c32a0b18045ed80c00540a68a68a68a832d9a2ba2ba32701c78fbcbde1fad8ef7783bb9f6db13b1af3cfe6db679bece57d0325770479c9ee27c6b359330ec5477938d34d35068334d75d75d18f80c4cf2f034b441060a4406186180030540c32244123c9c4186594448804ad4c02002029a29a2a0c5343668ae8ae86c079e3ef17787e9adc53db1ec9d8d782736db02f43dc51e09e81e65c519223813ce476ffe84cc3b145271a69a69a69a6baebae8c5c06247838102234182880643220c20c061a8184aa083071fa981220c3d59bbfd650122200201b34b6686d061b34366bae86dd0d80f3bddddeee7935b9d6fb6266d36db06f6d03257733b7ddaeecf763e21c2661d8a8e7271a69a6a0d0669aebaeba30f018d9d7e20d14634b46116c13111220c06968c34036240c30002080c3283012a870080080a68a68a68a8324d15d15d2406301b14c61b3adc0d9240618000618100808814614263651a80500563015e757acc80800b2640a22029a29a2a0c5351745345773603 := by decide +kernel
theorem a20 : Q 160 0x250323187184a11088144a11410191758c25028140a2502b258d429456eb19412a805620953225104aa015882541937366b2fc764d65d64de53bac80c5298a8da2a228a2dbe8b05442628a28a28ac5645f4272c967b119cfb0509fa8e2cd4d9beb49a6cd4d9b7b7537f47162fe2cb69288a284c595a3050d84c5145145098ac56451584e592b32c4606dd71139a269a9b37d7a34dba9b36f6ea6c071778b7c662cf15f8abc8a7b31478cc89fc4de06e06cd9c3f897f0ff3712788fc45e443d9cdc41f37394f9be2fc0d9b9b71c3fdc7ca787bc3be1cecc37c370d76619ecfafd61bcdb77c36cb2ec31dde2fae7d90db28ff64d85f9a65764366f29e16f0af85386e13e1b3612f08f843c1fe0ef06f833c17eb7057827c11e07f0373605f23813f0fe03f017e4bc03e00efff7fbbfbdfcefdf35faee37e7b8df8e93d1befdecee2fd1b5fd85efb77746bcfe9ab7d4ee987adbebcd49993c9eefa7edbe7df2ef8f7c3bdfdeeef6f9dcd5e9b1c488f5a4e9b1d8e24478d78e931acd62cc5970911c7af933182db2d219a5334866bae94dd219a4301eb128c88d4512512512296b9965ccb567584bd54d456338a62435112a29106d90933ebad284f2a50a242294366f17cd0dbd9c36686dde53ba1b34360345bd7d195195eae8db2a26b95a31194562b75f47de9e8da2b44562b65194f72a8de509cb056eb928add643e73caa38f4797915bac872c951eefb94d36f669a6deddbdbb7b7466e03 := by decide +kernel
theorem a21 : Q 168 0x44221101116d102200d4880232cb5c646d128444a11a4561101b142630180258d516694704c68c8440a2c02b02964008d221b398f9b363f9e1b1de53bb0064b967a5a57c67594b1d258a95fa454add22912f0ad974e44b1592e9258ac962b258ac962b85d2a51584d481d06d7a2b510ac56eb510ac56b670933ebad4a99f5d6a50923e8cdea5465f529a6f29cde53c3bf94e6f29dde53bbca7746ce03957ca9d19653f297947a27b9650e8ca8c9fe4ee8c445613937c99d109ca2bfd8ad1158ad94647fe509ca1309c15c97e4acbae592a45e4af29a69a6c3de1ce69aebaeba35f019ae49e233df03dd66b659ac4703e547684c866be426eb92390d47ce71184c86ebe76643219a6f6cd34d75dedbbd0701894095191f8444a2c8dc412803208015a322f088158b227180c012c6a1412a945613501225950158099004a8326e6cd6643ecc37d93597794eeb203d6251990ba8a24a2492891d596641f195ab3ac85ea338336622a481e3fea2966ad4893294aa29506d252c487a8a5892f49197d4a1b378be686e1ae1b3436ebae86c6ae1b8fbc7be3cf2477e491d784984c73e5b196598e3b21b6437cb36c84b24c61b92238c3f0dc26263d20e4f3132ec6f493999e46fc870a669a69a69aebaeba34f1a3c6de35e250254634e11128b6882500228200568c67c22036284c2200ac0258d42945719712a94361304a966ac4b2a02b413200950ac326e6cd6631ecc33d93597794eeb203 := by decide +kernel
theorem a22 : Q 176 0x12802a253104a04a1100541002a2eb08815ca056096350a5dc8654100b2a02b004a25500ac412a64012a0c9b9b35980fb26b26b2ef29dd6406274f2ce7c22272e00ec5b1881663018963500562b9c78c8da051584c224b15815eb0220562bfd8c0572804b158d5904b15e518dab219028bab20561902bd59002ce160d37366e6cdcdc05f366e6dde53bb9b01e9c3c0e6ffb4ddf4dbe6cf85d35f45e05e1584e68f357c284c27857826ce1584dd785c2b75e679c2bfde6456ceac5628a13398a69b3336666c41f92f337666efac06269e0644a63059800502b0892c6a0615da0502b028158ac962b1ab20962bc6d02eac8140a28940ac57347d40ac0d59002cf580562096160d37366e6e01f9b3736ee6cde53bb9b01844221101116d102200d48806942632368465758469158464088c284c6030158ac963514a38263464220516015814b20046910d8ee6cd900786c7794eec0192e67e897a57c67589733744b48b25a25ccbd2332744bc2b6592f12c962b15bac962b2592c562b8592c962bc4864bc4b15e24325cb9470b8e392f12c562b2592c564b84b945731f04b258ac964b84b9442d27f0b25c2ccee4b94d3794e6f29dfffca73794eef29dde539a36f01898b8444c3c01d8b63102cc01896b5030acd6323689461584c0ac5730708eb02230acd630180258ac57ab20962bc6b1b564320517502b0356400b385834dcdbb9b3736ff7cd9b9b7794eee6c07acbfd6a0b8446a6acad5497ba19a19cbbd23ab2cf3ab3aeacb3ceaceb0bd59d516616ce3ceac8cc37ab233671e7595909eacb233d5919ea339acaccb9c661bd467aacd949b8ce6b2b32df85eb0b33bea2b34de2f9bc5f7f7f17cde2fbaebbc5f31f17cd := by decide +kernel
theorem a23 : Q 184 0xd64519a3fc8548a42a4466a0b8779f215a82f59327d4670672ef88a9888d444a8a131cf52c11a9126f7a4a2957a9296255d452ca3ba48d1ea50d9a69a1b82386cd0dbaeba1b3186cd088ae8de1108cb467191b4232d17c2225191b5515c221101116d182200d4888c048b03100c020824740c6504028a84a0280045091386b26c81fc363aebb006289e0503b4606251447088598005258d40158a13088158add605605258ac0af5640a4b15e09815eac80d8940ac5734702b1292c56057ab2250886f502b0356400b385834dcd9b9b893e6cdcd9b9b7794eee6c078d78d78d7ad1dcbb6c0b245758ac27fbd6e09e65e35b3c86c262f22b75ce3e6afadc13c43c6b6790d84f0af0ad90db22b145398b69b69b69a69b3376d77d6031687f437a178b427a0fd05c54681e2a22d01e7fe2c228ae4decb9338b2276641e284d115cfdc5628ac56c8a884c26c8adbceca2cae9d16514a79a1d134d88fc45cd34d35d75d746fe0335cfbcd73e79efbacd6cb35ef3e06eb9ebcf3ed09b2cd7c84dd73c765b8ddb0e1375baf9d999ff6669a69a69aebaeba3770184519df844220222da204401a9105288ae76e119022056284c0c012c6a294704c68c8440a2c02b02964008d221b398f9b36443e1b1de53bb007adb675f2dd6c476da4335a4391eb59e75a8e176ccec8ecca391145c72ecd5df31da66b4cd5dbb33757603 := by decide +kernel
theorem a24 : Q 192 0x12cb58702546afe1108e028150400ed19f38444a1662502b0096350a5c7b12a8204655038fc4128944b2d3dd442b104abd004a8326e6cd660fec9ac9acbaebac80eaef56fab3d57d196aae8db2ecd1b697e8c456740f4655984d668ccdd66ca32c7943cb0391df96509cb54f9547a9fc957aebaf964a96734bca69a69b14783b9a6baebae8e3c061115d4dc221196a5e32368165098450ac22a044220222da304701a91009459ef8c060104123b81e3281102a284a0280045086c3593641be1b1d59bb006250323527028945d9808ca820322eb18014002b0892c6a14a2b75815402845112a21312a02b013200953225104a8326e6cd660cec9acbac9bca7759018445751f088465a8b8c8da1196a1e11550708a811088088b4ff18220232d220185358c06028c82091c6b19408814542501621110228471c35936417e1b1d75d803d6e46da7bd3bf0b694f634e7d35badc8db4dfc2dbb1d0e1680f85d35f45e9b193fe88c95bef05c455db8d7669a6c4feb6bb35d75760325d35e95a99f4c7a72a5fd2a9c694796a925e9ffb2e9c8968b25d24b2592e65e4b15cbde952bfc596b295be2cb52e51a8ebacbd95a52b510ae574b7097a932a595d2bc24afa48d1ea534d34d89bc15cd35d75d74d3470e03088ae94e1108cb49f191b4232d25c22119691e115022110119690e304401a9479700c29ac4030092091c6b114220151491602c4008a12270d599b209f0d8eacdd803 := by decide +kernel
theorem a25 : Q 200 0x11440eec7f61f1855de5ab380312c6a06a279ac646d128d3979bb89a78449733f130fd65fe111a88e6b191b44a30aed3e05632369725ccbc962bd65de1125cabf1ac6d63de0760517508b035458012fe6bf069a69a69b17784b9a6baebae8edc072d89ec6f61746d96adf587aafa32a36d35d188da3cd74179f7a36cb687b3fd9dd1b37d99ecbf6574659f2a765c93e581c8f3ca2394a717f8e4f713c957debc7964a97735bca69a69b16f8479a6baebae8ebc061196c9e32368465b238444a1142b08a81108a21116c6304401a9100c29ac4030082091c23114100a2a1280a0011421b0d64d908786c7566ec01896c7f637028445b44a8d55c0a11088b4df54cf12a640a0762d0fc22288e2d05c2204dbc0258d42974a7c4aa0944b2d8bc4a2512cb4f752b712a82508ca8387c04bbf004a83269a6b316764d64d65d75d64063bb13d87ec2e8d8e5abfa36ea93a36d3ff531d1a43ca3fa368ecd760f9f7a368a3bc8e1d82d194f72d4bf14e5b03d45e9df9972a8e473e509e960edc2f255f3cb053578a69a69a69a69aebaeba3a701a303a1bd0bc5b6bff5f7151166ce88b2b1611657297e33ca3c591bb321716d46aae2a22d7bebce8b64546db5945c1eca30aedd14514b79a9d134d8afc55cd34d35d75d7473e03aefd75ec653b194ede33d8c476d5feb9f527ae3d6feb6f5afad3db187acf88fc6e07119ed7beaef5d94cd3e5334d34d34d75d75d1cb80c222bacb845222bac78454088440445b42200d48804a2d09c4030082091c7b114100a4a1280a00114244e1ac9b229f0d8eacdd803 := by decide +kernel
theorem a26 : Q 208 0x767b90f68c3da36e4749232139cb213c8e659474b24813c1396dbf047147047027999293b566b4cd699ad335d777feeb4c06294c594544544a62dbe8b05445445b51b45098ac564f62a32a21396daf05705679962253679954739479f51c59a9b34d3536ea6ddbdba9b018d86000c30201030c0518616d1b5afc1458c0c230c30146185b46c130517b0308c051410002000701d8140a0814d14d14d14d45d14d15d840782785c2c0f5a8bd36c2e16dd6cf45e874a538bfcd098744608f5ade08c929dac5e4d34de4d75de4d75de407a07b61722f4db0b85b704c5799c2ca139a12ce88ce728e724f27317935366f26a6dde4d99bbc80c145828140a458381c0b40a04105620e04105160e0415ecad25160924cac12c56531e56df302a25256b42a26a26a26caea26a2ea26bec07ad8f2dd6bf8cedb405c64f78279d7827887826cf3ad679dadd9d799e761584f6659cc8a286f1a6b4cd699ad33666eccdd6980c776b792196af96e874264659e5909e6732cb30f7147856ebdcc26675b2a326d4f39dcb28acc9c69b7b377fe6deddbdbb7b7478e03 := by decide +kernel
theorem a27 : Q 216 0x16e9e2ace544546d16d95a2e114562a2284d1b45098afa3e2b38b15115cc1d1b45774775dcfd915b22b22b51a3ca2cf22be51b5129bed134d4d9a69a9b7536ededd4d80ea7ab05c20bc417882f1de782ed11c353b9bc2bb05e2ab21e20b35db8ef3c166be6470cbff1733aac178db53b7fe2b0fc1c29b7c6d86ddf8c389b9e1b6e66dccd34d75d75db998ee6683882a820820938820838839506e3e0fa0820e20e20b38f20e14197b82083882c820822ab81541c55669a535e08b4cac1041c41c41c41641c7136f838b36fa6fa69a6baefaefa6fa63f4d05ef3c175305c20bc417882e105dc5e15d82f105ef3f105db0cbbf172faac178db5351e2b07c1c29a7c6d85d78c389b7f121dccdb99a69aebaebb7331dccd05dcbc477278cc665c7c955c55dc5e338b64e6cf21b66d659e436c86d90ddac86d90db3b30db27364e66d764d3786e6f0dcde6bbaebbc3731f0dcd66491773d84984aee4663370f5ddc1fd6436c92536496499caf2640d764b31b2640c464c8188e47ecf4d9f23669a6f5ddd8d9aebb1b31c6cd1ddbfe4b6f796b28e47491909b213679672399659ceb6427886c84e72c84f4b2e7ccc09b2cb3250d86cd35a66b4cd699aebbbff75a7c4f16dde2ca2a36e716d445958b05445479e57c8c509a36c0c5158ac8b29ec509a32cb7e0ae0a2b21a2539ca2536659ca2fb44d353669a6a6dd4dbb7b753603 := by decide +kernel
theorem a28 : Q 224 0xccbdb22f63b1db5e1f1ddec732f1c8b997e3b1e71ec555e3b1e73ad14e3e38e26dfc6d299a5334d35d74a6e94cd1ef80c1c41541041041071061070aa8377f07d04105e20820e20e0664e0820920c0410450702a824ab29a537e08b48ac1041c41c41c4180e389b7c1c65be9be9a69aebbebbe9be98fd375e5f7778fdb0af22f22ef0faeff857d1fc2bceb39e158add62bc2be70a1b15e15e45f673159ccdae2b34d999b3336f6eccdd999a3d701a2f115e3eeef1f71f7778fb88ac57e8aeeefbbbb7fa2bf5762b471158afd15f2bf772e4fd15f19e37e8ae071b91a36bf7df4d9fef2bcd34df63bbcaf3795eef2bcd1e780f1ee43dcb61ef6da49827826cf3b6d99d827947887147047027a598fee649999293b566b4cd699ad335d777feeb4c062dd9e4a8a375f96a22e90545947951c8c509a36f2bc5ccb22b27b6547a58cc1710d951ce51e457cb3110de34d4d9bbff3536ea6ddbdba9b01e35e118efe7b6d8d60bd8d66b91e0982f9d757d6eb732f1ac16bbd682f6d997817bcfda62fb16cb787628aabd69b69b69a69aebb6bbbcf01e35eb4767bdb6c0bc0b3de73b8b74fd682d77ad05edb32f02f79fb4c3f62d96f0ec51557ad36d76d34d35d76d7779e03 := by decide +kernel
theorem a29 : Q 232 0x1b04c6968d82620c22c22644186180d80c010111961941801b2080080080080a68a68ae8a6b268ae8aeb2031b04c6968d826204445844c8836358c30006d80202232c3283003641003200200202b8c534574535934574575901edb6db6076d81db6c0e3b03b165edad06f8fb6c0ec41c0ed81c0d20e076c150703b0a0104104dde0e14d15d14d14d45d15d14d1f780c184185584180c0410419a406107106104906106126f7e0e86d8a832105504104160e901549808b11060305045828301377cc49a4baab34934975d749319268ecf72230f68db91d248c84e72c84f04d1ccb28e95d7249827284e7314739813ccc949dab35a66b4cd699b7b76f6eb4c060bbe7c924be3924c26f7f2d8cb3cb2736436cda1be5909c84b24c2798130dc266cc9e63ace70e64381334de1b9bc37379aeebaef0dcc7c37775ebf22f63b165eb5978edaf6f8eef638d643e73e2cbc6b21c8f1c8b99fe3b111e3d8aabc76223d7674539f8e389b9f1b4a6694cd34d75d29ba53347ce03db5ebd6d9545a572bb22aadb6db675aa8bd99cae549733757656698f60519aa2b25beef4f79f571cce51ab31e74c7b028cc36ae5669442d55550dab8534534534535d745745377ce03 := by decide +kernel
theorem a30 : Q 240 0x6036c278c30c00c25542a06d68c36818c11ca8ac2ac802815ab88cab205028158c2daab2301423a8015c056190b3540a68a68a68a6e6dd14d15d0580c77847947783fc1be0be5b47782794d7a5c3ba9ca2b09cf5f03e2b098add78171584f0af5ddc56cdc3c579d62b51be218ad46ceac5613ceb15cd1f32c56e6f65b4e2bd9b22b656670f159a69a69a69a6baebae903c07addb01f85c2db8d78e87681e16db71dde657628a2bc7322b22b451679ceb16d47678a25334a669a6a6dd299a5375360335e01cd77ffbfb9add66b659af79e6b75cf3c27684d9776f09f370709bae68ecbbf7df9c27cbaf9d99c1dd669a69a69aebaeba407018dad1861001b0040446d86061186d7df182230c36c30308c00db054018018000814d15d14d14d84d15d15d8407afafad47e7b635ed0ed7d735c8f04d13deb714f04f32f5b0deff5a2ed6ed817b23b428e44514dff8d34d34d34d35d75d747fe031861b0440182a00ec6d865416301461b6c32a0b180a30c36db2a0b180c00c00540a68ae8a68a696cd15d15d0580f5f5f5a89ef6db43913deb732f5b0df3f5a2ed6ed817b23b428e44514def8d35d74d34d35d75d747ee03 := by decide +kernel
theorem a31 : Q 248 0x36d88fdb6db03b4c0e0517b038ec0ec597b60983eedb607028bc0e45de1f606e3f8125a2c1c0ed80cc1c0ec3b0082082717070a68a68a68a6a2e8ae8a6907c06a82c178875615416aeaa82a82aab3030ab0838aa0b04956104164aed5d0dbac80aa0ddfd50556a820b55dc5d5c0ea0b055575045d5904104114114114104138b839566aacd559aab3706ebaeaacc6ab3761ff6c2e15d7ad45e876e57e145098b6e098afa3f99c58a28ac26131427a71eeb9abb38515b22b451679ca31794797da269a9b34d3536ea6cdbdba9b0182d772493d24984aee5acb2cb2736436cda1be5909c81b6498132447147ec2614c9e614fd67d21b2138d9bc373786e6c6dd75d8d905e366ec3be170b6eb6dc743b40f0a2db68b6e35db23c777a15d8a2cd3c5b7611edc03e38516195a28c223d6316d44a78a25334a669a6bae94cd29babb018db0ee06c05030b86708aa150301b40c608e5516156400b3180ef609d5180a00a1116d185b40ef61bd5676028175002b00ec4115029a29a29a29b9b745345741603d6ed867c2ec743b40f0badc777995de14562dbb0bf6e15f1c28ac8ad1459e7722da8f38a25334a669a6a6dd299a53753603db40f0b8581e45e985158bb02f03670a88a894dd62e75db81f8bbd0a68b22b92cd09b5cbc9a69bc9be677793766ef203 := by decide +kernel
theorem a32 : Q 256 0xd8f636c5b8c20c30db0ca82c6186d86541630db1de30646186db6541630c281b0541600d801800a814d14d14d14d2d9a2ba2ba0b01ec5fe31f15f8f63bf9e81e75ec4bec47ef182f10f8f7b17e6b91e098ecf7b14f9d7adccbca305aef5a3b3dedb5e5f02ee5fb4e9e70fb16f7af87628a72fc69a69a69a69aebaeba43701e75e3de75e3dce71ef62df4db6c0bd0a653d36ee411cd2c0e49248293b934d37934266f2e84dde4078c7c579efe78e775e37f1afe3c679ed47cff3dbac26ebbc784f9b9384c2739f9bfbad47abf9f2a3e766727099a69a69a6baebae90bc0636c638c36088030540c36c32a0b1841d8c36c32a0b183230c36db2a0b180d801800a814d14d14d14d2d9a2ba2ba0b01ec5fe2df15fad1d9ef6db02f6c3feb732f39dc16bbd68ef9db6bc3e05dc5f69cbcddf62def5f0ec514e3f8d34d34d34d35d75d7484e031b629c6968d82620c22c226441b40c6180d80c15030cb0ca0c32202c14006400400405345345345359345745759018db13e34b46ca3103222c226441b625c6180036c15030cb0ca0c30a02c14006d35f400400405718a68a68a6b268ae8aeb203 := by decide +kernel
theorem a33 : Q 264 0xa53165151298b6a21317d160a88a8f303918b6a228ac564594f6288d1968ef05705f486894e08d129c32c29a3ea38b34d34d3716e3c5baebb8b019ae4769eed29dacbb4476f213b4264309f3684e8de235188c27ca8f92990ed9d9bdb34d35d77b6ecec063b3dc87b46d87b46dc8e4649cb2139cb213c8e6594704e5a2fc11c747c11c09e09ca53c9be4be08e28e08e04f4b25276acd699ad335a66baebaeb4c066b91da7bb4a76b2ed11dbc84ed0990c27cda13c93e47c479171184f9593f25321db3b37a0e69a6baebaecec06294c5945445b51298b6fa2c151151151b45098ac564546544272e43e0ae0acf32c44a6cf32a8e728f3ea38b353669a6a6dd4dbb7b753603ccbdb7bb1d6e2cbd6e3b6c763b121e09e38e7457c76223ca3149c79d8f3b20e8fb8e36e243c6d299a5334d35d74a6e94dd7980e7cd187b16d3de17230583b3d9ee1ec5359ee47a062e05c22e964935a2e3fe08e08e5b047a58893846688cdd59a2335d7606e88c07b1ffb63df5b2a22eb517a1382613c0fe098a2b098b6baf0af328ca7b9546e2b21e09ce6509cb6cb0572564872c14267314d36666ccdd34d99bb3377d603 := by decide +kernel
theorem a34 : Q 272 0xdb2db2d96d32db6cb0381c0ed81c916b2c565eac94ad6296c486124b21d849225614d14d14d14d45d15d14d3980f655e4ca7eb67cf6db13b04f04e6db667609e51e21c519223813c2ba5be21c266158ab3271a6b4cd699ad335d777feeb4c07b6596d96d91cb2db6b9ed4e572bb0ed5cb2c94ad2510ec258acbd596297b8f2124bd58534534534576574574537260314a62ca8a25316d44a62e460a88ed1e6072316d445c3b64594f72a8f4b4af83b82e21caa39ca3cfbccb11f762cd4d9a69a9b7536ebaea6c066b91da7bb4a76b2ed11dbca8ed0990cd7cdaeba5388d462309f2a3e4a643b6766f6cd34d75dedbb3b018ecf72236c3da36e474923339642791ccb28e9692f228e08e609cb9478238a3823813ccc949dab35a66b4cd699aebbbff75a60314a62ca2a22da894c5b7d160a88a88a8da284c562b22a32d23d109cb93f82b82b32a8e728b3ccaa39ca253f51c59a9b34d3536ea6ddbdba9b01e65eda1d8eda1d8ec763817cbc76385271d8e461c45c6129c4ca66f03cd75d29ba5335e7f57 := by decide +kernel
theorem a35 : Q 280 0xef32f2546529cb723b2bf222cb2cf2a391a36e47321b4593db2a3d2c6633294d951ccc7b3cfa43664bee34dbd9bbff36f6ededdbdba44f019ae4769eed29dacbb4476f2a3b4264335f36baea3e235188c26cb51f25321db3b37b669a6baef6dd9d80c767b911b61ed1b7661d1c8c9199cb213c8e659474a53a87c8e9f8239827294ea2f4ef9cc51c09c09e964a4ed59ad335a66b4cd75d75d6980f32f6deec75b8b2f5b8edb1d8ec4878278e39d41e9cf888f63ce518a4e3be78f38a68fb890f1c4878da5334a669a6bae94dd29baf301eb76cc3ec74db0b85d8e670b28ba682b32c459d11c4529b8ca669a6a6dd299a537537e3fd97fdeed6b2f1db63b1c6bc5978d78e45d35f1d888f655c5271d8b2f14d1f71c71b9e3694cd299a69aeba5374a66bcc07b6cbfedb245ec8e5965b6572b95d9957254bf4b28a6f9815245af72ef96f58a9b2cea63ca9b29e0544a4b29424912b0a68a68a68a6bae8ae8a69cc060fa0a45820ef41dea05020820e20e04105160e0414922d6494582493291c530962b6cafa671e56c5302a2525ea151351351365751351751372603 := by decide +kernel
theorem a36 : Q 288 0x63d9ef42f3683f6d24d36db33b6924c2db249858293846688cd699a2335d75d7446031b0c06c08040c30146185b46d9d7051630308c30c05185098c2da36cef828bd81840a00c07608001000380ec0a05040a68a68a68a6a2e8a68aec203d9ffc2db6fba0bb0a2e81c5b75f5d17a114594581ece7cd0586588c2cbd9978bb44a7ea38b34d34d3716ee2cd75dc580c6d9ff186c11c91632640a00c300304550a8025184bb36e8610014222e7dc6142625d9c7516100a800b094411014d14d14d14d65d14d15d6407b6c2e170cf917a1c28bb31766bf66ce75b8b8b14559e7bf3ce2eabfd49f37ece14585668a30e1513a3a269a69a69aeba69aeba45f01ecefcb7675e23b6d21889ef5b8a7827887ad679d68bb5bb6676476651c88a286f1a6b4cd699ad33666eccdd6980c6036a938c36d9808e4101b3ac60300304550a8028950ac6500a05030b6a180400584a2095014d14d14d14d65d14d15d64063bce7a32e71eb9f9bf46d9736f9af47236e46222b09e69f33e8db28ac2791c2b651c539546f8872a8e6ae509eb6582b757c959964a73f94d34d34d34d35d75d748ae03 := by decide +kernel
theorem a37 : Q 296 0x294ca7aaf151d538a2db6fa2c151d4f8a88a8da284df62b22a32d53fd964b3d76bce519cfba2f9ca253f51c59a9b35c6934d9a9b35d7536032dea5d19738f5c7cdfa36ca88b9f7cf3a36e5dd18896c27a8fd43a368ab316d44277a759b28ca7b9546fa7f21caa39a7794272db2d3de2cdd9f25603affe5597c54b8a9df3b38a69a69ae3719a6baebae91fc07cf7d37db607adfda53b72df6aeede07e99c27684ef3e13e6d29d3df4bfa57d27e91f977fbb1f9299d7ed34d34d71a4cd35d748ee03d64d1fa522324592912d59d595aa9aed4e67519c5148f27594aa289551d45012965ee8df45ea6e40aa24128836696cd0da0c36686cd75d0dba1b01ed13c994f96cdb6cb3c26609e09cdb651e0de87b8a3cebca3257702785753fdcc2666454eb92757c69bbff377fe83dff9aebbbff748de03c6bd6e35eb4767bdb6c0bc29ef04f5b8279978d6cf3ad179d8a7d6e09e21e35b3ceb70af6643785628a73d69b69b69a69b3376d77d60335c8ed3de85ed29dacbb44769ef43f684d966be6d75d4dc46ebf1184f975f253b9db3b34d34d35d75d767603c53db41f8516d14a7adf74176170b6e098af33859426284f54be682b32c459e728e728f3ea38b353669a6a6dd4d9b7b753603 := by decide +kernel
theorem a38 : Q 304 0x3b3d9ee446d87b46dc8e92466d9cb213c8e659474b6479147047304e5d9fce628e04e04f3325276acd699ad335a66baeeffdd6980f14f6c28b68a53d6fba0bb0a2da2db8262bcc8a2ca284f6cde682b32c459e728e728f3ea38b353669a6a6dd4d9b7b75360308a27b18763047603bd6a611100ec0b0f630ef58e3047603bd6a6111061decbc0b391877ad71823b6a3bd6a61102aef8605b03014b7cf7db5c0505bc001982d9a5b34b6696cd2d9aeba5b76a60346d3decffa27bd97f44f735689ee0ef64f0f63bc5fe470eea68e96adf23bde08e681ca53d4be9be08e689e08e08f4b25276acd34dd59bab35d75d7756039f344f73e68da7bd87744f7af5e89ee6ad13dc1dec7fe70778c7f9eb3f619d1c3ba9a3a5ab3c8eef8239a529c926964a4ed59a69bab37566baebaeeac07f3d8bec3fe7b07c57ebff5efaefd73eb7cf613ac3d57f56f07773eadb8ff309eaff55fabd1feafe6c0f59baa7d3ce76f099a69a69a6baebae921c07b5ae7bd67cb76b1ed8cedb405c64f78279d7adc43c13679d6b27bdb675e679d85613d99673228a1bc69ad335a66b4cd99bb3375a60312cbabf02546afe11088a1159e7bc0a8200768eadc2200142cc2205258d4082596c5eb0954128444b2d53d076f880232daa2d1b88255e894412a0c9b9b35971b26b26b2ebaeb203 := by decide +kernel
theorem a39 : Q 312 0xd9dfd6eddfe470a13db43b04c2723c1344f7adc43d6b3ceb45c2db6ed99d91b4becca20b44514e78d3666ecccd34d99bb3377d6039f3470b91828ecf67bd031702e1174b249ad16dddbeebe08e08e5b047a58893846688cdd59a2335d7606e88c07b17fba7c57eb477b27d8bec3f6db54f6dcfeb732f3cfea6bbd68ecf67bdb6dff54f6bfb5a1ecffb16f7af8762a81cf1f8d34d34d34d35d75d7495e03daffc2ec743b40f0b6db8eef42bb145b3b8b6edcbdbb8fc70a2c32b4518447ac62da894f144a6694cd34d75d299a53757603d7d7d6a3af7c2e81f6d0e44f7adccbd6c3b87d68b85b6dd817b2366fda1441688a29e1f1a6bae9a69a6baebae929c07b5df917b1d8edb6ff8eef635b2f6cf8e45d99f1d888f1ec555e3b111edbba29ffc71c4eef8da5334a669a6bae94dd299a49f01e35eb477ae7db635e55e059ef3cfd17b6fd6aad77ad05edb1ad97b6755ed5f6b2fec5ba9e1d8a9f7559dff5a6daeda69a6baedae925c0753d6f82e105e20bc4170d4f6bf0aec178aaf6ae0b35db0d95f179baac178db53da7e2b3fc1c29efc6d8768f8c389ddf165dccdb99a69aebaebb7331dccd := by decide +kernel
theorem a40 : R 320 3 0x1b631c61b0c3bd8f8030540d8d636c778c36c32a0b1841d9ec6186d8656a63083b3d8c36db2b53180d801800a814d14d14d14d2d9a2ba2bb5301ed6be39f59faddbc7c3bd97fcf6db54f6d0f84e478279d7adc43ca36577ad159ecf7b6d7b7ccdcdf615da7f664578562accf2f8d34d34d34d35d75d7497e031861b0440c30540d8d636bef81d8db0ca82c6028c30b68db0ca82c6028c30b6edb2a0b180d800a8015029a2ba29a29a5b345745741603 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4)))) (A (A (s a5) (s a6)) (A (s a7) (A (s a8) (s a9))))) (A (A (A (s a10) (s a11)) (A (s a12) (A (s a13) (s a14)))) (A (A (s a15) (s a16)) (A (s a17) (A (s a18) (s a19)))))) (A (A (A (A (s a20) (s a21)) (A (s a22) (A (s a23) (s a24)))) (A (A (s a25) (s a26)) (A (s a27) (A (s a28) (s a29))))) (A (A (A (s a30) (s a31)) (A (s a32) (A (s a33) (s a34)))) (A (A (s a35) (A (s a36) (s a37))) (A (s a38) (A (s a39) (s a40)))))))
end Cp11u2d2
namespace Cp11u2d1
def R := chunk B p11u2d1 p11u2d2 323 9
abbrev Q i w := R i 8 w = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d1 i n := chunkSafe Cp11u2d2.safe ok
theorem a0 : Q 0 0xb47c7f0984f1fc2723f988e66232188f909b4e9dc472399d97db49f50ed36988e667ae13a7721d2384e9dc2679ed33c769d3bd3b90cbbf99990c53edb573705cdb573bf34d75d75db57a9f659dbf275ecb4db2de6cb79d23b2e46f3e787c34df0f76cb79ced974ef45ecb4d9d39cfeee91f86f39df0ce5e91ce3ce1c875bf5df48f7b4dbcc4bd3653eda6fb669b75e69a6baedd7bb75ee82b80cdfcddd466de6ce6be6aea391d6f9a79a3a8ccfccdea9ea9ea9ebbccbcc9ea9cc7eb7ea9f8754e62f54f54e61f54e60f5be5ffc3aa72f72ef2e72dfaa7aefadfaefa47bd8e7893f0cd34d34d35d75d75d7413c065ae59fc963aed36bb2bf5dc6f94d95baee469b99a6e677b99d93aed37db99957a6ca9ef653e52fca6ca3ca1c9fef77b4dda7da788fa6d37dbbd93b9a69a69a6baebae82398dd749bc99ca64be53affb4f29c8ef65325729e2c93ca77b99deebbc91c8fca723bdccc8de669b22f2991390fcce9def642e41e40e3fe3ef331ef1e71df1d7bdd77a6c73d3769f69e22e21f7b34d34d34d1c71bf75d75d03f018db8d790c69ee633f7379dcde643798cbdce4764e31e30e2ff45f50f45f73a2f177a87a7716f167a2f15f157218a7d178a389f89bbcc4bc49c47c45c43de7db1070ff79d23d239a69a69a6baebae80f80bbaedb63f684edbdda53b1fb646f3b79b42733bdccca7dbb647bbb5376ccc3de661df6d3bf3c3e6dbd87384ebbd37c34ddede748f48f7de6dd79a69aebb75e1bf75eedf780c35c33e7618f3b0bf9d85bceec3cc73b01d879b3b89e5785785384f84be0be2798e7603b0f3705ec5c23c21c1fc1dc1bc076af53f61e683382f82b82782398c0fc0606e681781380f80bdf780ec3cd00f007 := by decide +kernel
theorem a1 : Q 8 0x1adc3c272335b8384ecbcd73335b2cd743e13b1d77f0d27e66dffc331f69dab9ae4763e1b2f86cba77a4769dab9ae66b1ecbaa769b4d9754f3399d43da69b82eee0b9a69aebba0eee0b80e87dbdf969d0fa6e87dbbe87ee7cdcdb9f99188da6dbe9b6d769d17b4ed5da72391a6d61e8bd23ea1da773edb4db3e8bcc5ec9d3645f73eda6db1e8bd3745e2ee9bed9a6e279a69aebaebb89e63c4f36d91db2335c8ed3dda53b597688ed3db5fdb2329b5bdb2365d23db233df0ede1b2cd6d391c8e06afe23aa71188d9754ebb29dced9d9b3bb17c1734d35d7741dd9d80dabda9c261381dee073369f81c8da5e07c84c2733bdcce67db99b47d6fccd370353f53752fe787c84d375be9bbdf33be1b43f251e13b4f16f999a69a69a6bae9a6bae84780d9fd9dd9bd99d97d95d93d91e46c7ec6ec5ec4ec3ec2ec1ec0ebfebeebdebcebbebaeb9eb8eb7eb6eb5eb4eb3eb2eb1eb0eafeaeeadf48eaceabe60eaaea9ea8f4eea7ea6ea5ea1e8de8ce82e79e74e73e5fe54e42e41e2ce1ee69a69aa4ea3e69aebaeba10e0365a8b88da623adf11eec4643b5711c8c862369b4f76d3ddb2c8748ecba77a2f11f2a1fc3bd7a4721b4f7748fc321ceeb7d41ef640f45fc90c51f9ed9a6dd79a69aebb75eedd79a0fe034ff4f751a77a73a8e469be9ae99e98e97e96ea34af4a7aa7a77aa749faa7aa7497aa7e1d53a47d53f0d21ea9cc1d1fd1dea9e9df868de8cfc3bd7a4740f3c7e1d5394f8ff8aff0cd34d35068334d75d75d07701a2fa2b88da689e2344711a1f88c862321a1b88e46d369a17b4d09da750e2321f6da683fca0b90d03da74ef4ee70e5ee52e3ee4328f4073ff3f73ef157e48628e7ce7be69a69a69aebaeba0de0334d := by decide +kernel
theorem a2 : Q 16 0xd723a7789fb6467b897b6465388fb646239ddb2335c8ed3dda53b5972388711da7b51daa3659ae87ed81b0388d462311b2d46bb29dced9dc4e7669a69a6baebaecec0743f3b11eac478b11bcc462391cec46feebb767737a1fb988ee6dce2391f2bfe434af21f243437e71fde667f1bc5927c6cadf170fef3e5e632fcd8fd879a69a69aebaebb61e63b0f342723a77877b6467b91c37c33db2329c2fdb2321c2bdb2335c8ed3dda53b597688e473be427684c8613e6d09afb88d29c4613e4cdf92990ed9dc4e766dab9a69aebaebb3b01d8e13cf7f33d9eebbcf723bd9eeadcf623e6a9ebbebbe06f8f33e1d8c467b09adfb4ea9da73309f6e6708e23a47b1deb88fb733a77e1d53a6ef764e1334dcaf34d372bcd75dd77772bc0707f06f05f04e1391c0fc0b84ecbe03e6700effea37f709ccdfbf86b8fc3a47e1a4fb4df9f8723aa7aefaef99f0f86e5fc369b6ff0e66b6eb5ed3aa769d97f0ea9e673318f999a69a69a69a6baebae85780ed7dfb5f5edbdda537cfb647bbb5776c0df1e6733edf6f76e4ecb4db6bdb7b5a729f6defdeddebde9f7692e85f6a6eb7d377b4dceeadebbca7db81da78c3decd34d34d35d74d35d7429c06f3ef2e1391bc7bc384ecbddfe66eeeedea376709d53baff0d71f8748fc331f69babf0e4733e1ccfb7dbe1f0da7c399acfb4ea9da749fc3aa799ccc5fe6669aeba69a69aebaeba13e0365ba790dd1d975becbddb2f76e7ecb91b9b90f87c372fddb93f0d974ef48f45ecbadf597ddf0f7748fc371f427a87ddf0f773be1b8bdec8de8bf7745e2efbbed9a6dd79a69aebb75eedd79a12e03 := by decide +kernel
theorem a3 : Q 24 0xd72391cd7ccf9ae4dcd6cb35d0f9aec709f03f02f6befbc7bc3b2dd3cd6e0f43edee6b91d8ebbe85e83ed7cfa079ff65b9f9aef5e87db9cd7236af67f65a7fa2fda3b2cdfcb5c9bc6ded34d34d34d34d75d75d0d701cd3ccbc8e4be471af239dc8e7de7be79e77e75e73e71e46d4eceea2e9ee8af8fe76e6ee59e4ce35f63e69a69a69aebaeba19e033dcdfdb2329cdbdb2321d23db23e6776c8cd723919eed29dacbb44769ec27684c8613e6d09b3788d462309f2a3e4a643b6766cecded9a69aebbdb7676039af9a799f9973d9ee4727f24f23e7b8cf3deacf7f3b2ff9d77d97cc7bebd97ba3d97b4cf61363f63769a6fa6bb4d13fe61369f98797f97796f69dabcb3cafb4d0dfe74ee75e6de58e4be34e1334d34d34d34d75d75d0c7019ae472af29f6c8ca728f6c8d9748f6c8c473bb6466b91da7b91c9f94ed65da23b4f701f6bbfb2cd743f6c0d8bc4699e2311b2cd9d7653b9db3b367669a69a6baebaecec0726f25e5392791f2994e471bf18e53c594ef733bdccef6f9f33917adf99a6ca77b627bdb4fc87c83d6fa63a23ccd375be9bbda6e91eb7e3fd3656f7bb4f19fbd9a69a69a6bae9a6bae85f80cd723a778f7b6467b8efb646cb8e7b646239ddb2335c8ed3dda5391c6fb2ed11da7b807b5ddd966ba1fb606c3ec2e234bf1188d9669ebb29dced9db8e7669a69a6baebaecec06cb8d765c67b2e31d96cb91c43bcd9756efffbb76fddb2f76e7ecba776ef65b4bb07eed2df776af17f16e87e43799a3bce91e2be29cafc95de6f3798cbbcfb669a69a69aebaeba69a16e03 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (s a0) (s a1)) (A (s a2) (s a3)))
end Cp11u2d1
namespace Cp11u2d0
def R := chunk B p11u2d0 p11u2d1 32 8
abbrev Q i w := R i 8 w = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d0 i n := chunkSafe Cp11u2d1.safe ok
theorem a0 : R 0 1 0x3fc7b8ef1ce37c6b8cf18e2fc5b8af14e27c4b88f10e1fc3b86f0ce17c2b84f08e0fc1b82f04e07c0b80f34d34d34d75d75d00e03 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp11u2d0
theorem close11u2 : ¬Possible full target (MorningSuffix.rootState 11 2) := Cp11u2d0.safe 0 _ (by decide +kernel)
end ExactFront

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness14 : Circuit := ⟨[⟨.not, [0]⟩, ⟨.and, [5, 4]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [10, 9]⟩, ⟨.and, [3, 5]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [8, 3]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [13, 0]⟩, ⟨.not, [15]⟩, ⟨.or, [17, 16]⟩, ⟨.and, [14, 18]⟩], 19⟩
theorem upper14 : HasCircuitSize 6 (fun x : Fin 6 → Bool => (9837269189620217653 : ℕ).testBit (tableIndex x)) 14 :=
  ⟨witness14, by simp [witness14, FanInTwo], by decide, by decide +kernel⟩
theorem lower14 (s : ℕ) (ok : HasCircuitSize 6 (fun x : Fin 6 → Bool => (9837269189620217653 : ℕ).testBit (tableIndex x)) s) : 14 ≤ s := by
  obtain ⟨b,u,total,bm,um,run⟩ := Core.MorningSuffix.counts ok
  by_contra! short
  by_cases h9 : b ≤ 9
  · apply ExactFront.close9u4
    exact ⟨b,u,by change b ≤ 9; omega,by change u ≤ 4; omega,run⟩
  ·
    by_cases h10 : b ≤ 10
    · apply ExactFront.close10u3
      exact ⟨b,u,by change b ≤ 10; omega,by change u ≤ 3; omega,run⟩
    ·
      apply ExactFront.close11u2
      exact ⟨b,u,by change b ≤ 11; omega,by change u ≤ 2; omega,run⟩

end PEqualNP.Outside.V_meta_127662__k14

theorem PEqualNP.Outside.V_meta_127662__k14 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9837269189620217653 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9837269189620217653 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127662__k14.upper14, PEqualNP.Outside.V_meta_127662__k14.lower14⟩

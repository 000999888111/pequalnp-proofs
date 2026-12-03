import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127195__k13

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
def target : Nat := 15564677883427282207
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
theorem ble_le {a b : Nat} (h : Nat.ble a b = true) : a ≤ b := by
  induction a generalizing b with
  | zero => exact Nat.zero_le b
  | succ a ih =>
    cases b with
    | zero => exact Bool.noConfusion h
    | succ b => exact Nat.succ_le_succ (ih h)
theorem le_ble {a b : Nat} (h : a ≤ b) : Nat.ble a b = true := by
  induction a generalizing b with
  | zero => cases b <;> rfl
  | succ a ih =>
    cases b with
    | zero => omega
    | succ b => exact ih (Nat.le_of_succ_le_succ h)
theorem blt_lt {a b : Nat} (h : Nat.blt a b = true) : a < b := ble_le h
theorem lt_blt {a b : Nat} (h : a < b) : Nat.blt a b = true := le_ble h
theorem land_eq (a b : Nat) : Nat.land a b = a &&& b := rfl
theorem lor_eq (a b : Nat) : Nat.lor a b = a ||| b := rfl
theorem xor_eq (a b : Nat) : Nat.xor a b = a ^^^ b := rfl
theorem shr_eq (a b : Nat) : Nat.shiftRight a b = a >>> b := rfl
theorem beq_eq_op (a b : Nat) : Nat.beq a b = (a == b) := rfl
theorem nbeq_eq {a b : Nat} (h : Nat.beq a b = true) : a = b :=
  beq_iff_eq.mp (by rw [← beq_eq_op]; exact h)
theorem eq_nbeq {a b : Nat} (h : a = b) : Nat.beq a b = true := by
  rw [beq_eq_op]; exact beq_iff_eq.mpr h
def insertWord (w : Nat) : List Nat → List Nat
  | [] => [w]
  | h :: t => if Nat.ble w h then w :: h :: t else h :: insertWord w t
private theorem memInsertWord {w x : Nat} (l : List Nat) :
    x ∈ insertWord w l ↔ x = w ∨ x ∈ l := by
  induction l with
  | nil => simp [insertWord]
  | cons h t ih =>
    cases hb : Nat.ble w h
    · rw [insertWord, hb, if_neg (by decide)]
      simp [ih, or_comm, or_left_comm]
    · rw [insertWord, hb, if_pos rfl]
      simp
def strictSorted : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => Nat.blt a b && strictSorted (b :: rest)
private theorem strictSorted_lt_mem {a : Nat} {l : List Nat}
    (hs : strictSorted (a :: l) = true) : ∀ x ∈ l, a < x := by
  induction l generalizing a with
  | nil => intro x hx; simp at hx
  | cons b rest ih =>
    obtain ⟨hab, hrest⟩ := Bool.and_eq_true_iff.mp hs
    have lt_ab : a < b := blt_lt hab
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact lt_ab
    · have := ih hrest x hx'; omega
theorem strictSorted_nodup {l : List Nat} (hs : strictSorted l = true) : l.Nodup := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    cases rest with
    | nil => simp
    | cons b t =>
      have hgt := strictSorted_lt_mem hs
      obtain ⟨_, hrest⟩ := Bool.and_eq_true_iff.mp hs
      exact List.nodup_cons.mpr ⟨fun ha => by have := hgt a ha; omega, ih hrest⟩
theorem nodup_insertWord {w : Nat} {l : List Nat} (nd : l.Nodup) (fresh : w ∉ l) :
    (insertWord w l).Nodup := by
  induction l with
  | nil => simp [insertWord]
  | cons h t ih =>
    have hnd := List.nodup_cons.mp nd
    have hwh : w ≠ h := fun e => fresh (e ▸ List.mem_cons_self)
    have hwt : w ∉ t := fun m => fresh (List.mem_cons_of_mem _ m)
    cases hb : Nat.ble w h
    · rw [insertWord, hb, if_neg (by decide)]
      refine List.nodup_cons.mpr ⟨?_, ih hnd.2 hwt⟩
      intro hm
      rcases (memInsertWord t).mp hm with rfl | ht
      · exact hwh rfl
      · exact hnd.1 ht
    · rw [insertWord, hb, if_pos rfl]
      exact List.nodup_cons.mpr ⟨fresh, nd⟩
def child (l : List Nat) (w a b : Nat) (ka kb : Bool) : List Nat :=
  insertWord w (l.filter (fun v => ((v != a) || ka) && ((v != b) || kb)))
theorem memChild {l w a b ka kb x} :
    x ∈ child l w a b ka kb ↔
      x = w ∨ (x ∈ l ∧ (x ≠ a ∨ ka = true) ∧ (x ≠ b ∨ kb = true)) := by
  simp [child,memInsertWord,Bool.and_eq_true, Bool.or_eq_true,and_assoc]
theorem nodup_child {l : List Nat} {z a b : Nat} {ka kb : Bool}
    (nd : l.Nodup) (fresh : z ∉ l) : (child l z a b ka kb).Nodup :=
  nodup_insertWord (nd.filter _) (fun h => fresh (List.mem_filter.mp h).1)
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
  let yes := Nat.land scope w
  !(Nat.beq yes 0) && !(Nat.beq yes scope)
private theorem bit_if_ne_zero {w : Nat} (nz : w ≠ 0) : ∃ r, w.testBit r = true := by
  by_contra! no
  apply nz
  exact Nat.eq_of_testBit_eq (fun i => by simpa using no i)
theorem varies_pair {scope w : Nat} (ok : varies scope w = true) :
    ∃ r q, scope.testBit r = true ∧ scope.testBit q = true ∧ w.testBit r ≠ w.testBit q := by
  change ((scope &&& w) != 0 && (scope &&& w) != scope) = true at ok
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
  let shared := Nat.land a.2 b.2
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
def rowGrid : Nat := 0x40000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001
def diagonalGrid : Nat := 0x8000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001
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
def sparseTarget : Nat := 0x360036047743f747c000000000000000000000000000000000d800d811dd0fdd1f360036047743f747cd800d811dd0fdd1f360036047743f747cd800d811dd0fdd1f360036047743f747cd800d811dd0fdd1f360036047743f747cd800d811dd0fdd1f360036047743f747cd800d811dd0fdd1f000000000000000000000000000000000360036047743f747c000000000000000000000000000000000d800d811dd0fdd1f360036047743f747cd800d811dd0fdd1f360036047743f747cd800d811dd0fdd1f360036047743f747c0000000000000000360036047743f747cd800d811dd0fdd1f360036047743f747c0000000000000000000000000000000000000000000000000360036047743f747c0000000000000000000000000000000000000000000000000360036047743f747c0000000000000000360036047743f747cd800d811dd0fdd1f360036047743f747cd800d811dd0fdd1f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000360036047743f747c0000000000000000000000000000000000000000000000000360036047743f747c0000000000000000360036047743f747cd800d811dd0fdd1f360036047743f747c0000000000000000000000000000000000000000000000000000000000000000000000000000000000
theorem sparseTarget_eq : sparseTarget = (rows target &&& cols (full ^^^ target)) := by decide +kernel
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
def pairTargets : Nat := 0x9ffc9fb88bc08b8027ff27ee22f022e0360036047743f747c27ff27ee22f022e009ffc9fb88bc08b80d800d811dd0fdd1f360036047743f747cd800d811dd0fdd1f360036047743f747cd800d811dd0fdd1f360036047743f747cd800d811dd0fdd1f360036047743f747cd800d811dd0fdd1f360036047743f747cd800d811dd0fdd1f09ffc9fb88bc08b8027ff27ee22f022e0360036047743f747c27ff27ee22f022e009ffc9fb88bc08b80d800d811dd0fdd1f360036047743f747cd800d811dd0fdd1f360036047743f747cd800d811dd0fdd1f360036047743f747c27ff27ee22f022e0360036047743f747cd800d811dd0fdd1f360036047743f747c27ff27ee22f022e009ffc9fb88bc08b8027ff27ee22f022e0360036047743f747c27ff27ee22f022e009ffc9fb88bc08b8027ff27ee22f022e0360036047743f747c27ff27ee22f022e0360036047743f747cd800d811dd0fdd1f360036047743f747cd800d811dd0fdd1f09ffc9fb88bc08b8027ff27ee22f022e009ffc9fb88bc08b8027ff27ee22f022e009ffc9fb88bc08b8027ff27ee22f022e0360036047743f747c27ff27ee22f022e009ffc9fb88bc08b8027ff27ee22f022e0360036047743f747c27ff27ee22f022e0360036047743f747cd800d811dd0fdd1f360036047743f747c27ff27ee22f022e009ffc9fb88bc08b8027ff27ee22f022e009ffc9fb88bc08b8027ff27ee22f022e0
theorem pairTargets_eq : pairTargets = (rows full &&& (rows target ^^^ cols target)) := by decide +kernel
def difTable (ws : List Nat) := ws.map (fun w => (w,rows w ^^^ cols w))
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
  if pos then Nat.land m target else Nat.xor m (Nat.land m target)
private theorem polarityBit {m i : Nat} {pos : Bool} (high : (polarityPart m pos).testBit i = true) :
    m.testBit i = true ∧ target.testBit i = pos := by
  change (if pos then m &&& target else m ^^^ (m &&& target)).testBit i = true at high
  cases pos <;> cases a : m.testBit i <;> cases b : target.testBit i <;>
    simp_all [Nat.testBit_and, Nat.testBit_xor]
def bothSigns (w m : Nat) :=
  varies (polarityPart m true) w || varies (polarityPart m false) w
def mask2112 : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def mask1056 : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def mask528  : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def mask264  : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def mask132  : Nat := 0xfffffffffffffffffffffffffffffffff
def collapseStep (m sh x : Nat) : Nat :=
  Nat.lor (Nat.land x m) (Nat.shiftRight x sh)
theorem collapseStep_witness {m sh x j : Nat}
    (hit : (collapseStep m sh x).testBit j = true) :
    x.testBit j = true ∨ x.testBit (sh + j) = true := by
  unfold collapseStep at hit
  rw [lor_eq, land_eq, shr_eq, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight, Bool.or_eq_true_iff] at hit
  rcases hit with h | h
  · exact Or.inl (Bool.and_eq_true_iff.mp h).1
  · exact Or.inr (by simpa [Nat.add_comm] using h)
def collapse66 (x : Nat) : Nat :=
  let a := collapseStep mask2112 2112 x
  let b := collapseStep mask1056 1056 a
  let c := collapseStep mask528 528 b
  let d := collapseStep mask264 264 c
  let e := collapseStep mask132 132 d
  Nat.land (Nat.lor e (Nat.shiftRight e 66)) full
theorem collapse66_witness {x r : Nat} (hit : (collapse66 x).testBit r = true) :
    r < 64 ∧ ∃ q < 64, x.testBit (66 * q + r) = true := by
  unfold collapse66 at hit
  dsimp only at hit
  rw [land_eq, lor_eq, shr_eq, Nat.testBit_and, Bool.and_eq_true_iff] at hit
  have hr : r < 64 := by
    have hf := hit.2
    rw [show full = 2^64 - 1 by decide, Nat.testBit_two_pow_sub_one] at hf
    simpa using hf
  refine ⟨hr, ?_⟩
  have step (k m y : Nat) (h : ∃ q < k, (collapseStep m (66 * k) y).testBit (66 * q + r) = true) :
      ∃ q < 2 * k, y.testBit (66 * q + r) = true := by
    obtain ⟨q, hq, hy⟩ := h
    rcases collapseStep_witness hy with h0 | h1
    · exact ⟨q, by omega, h0⟩
    · refine ⟨q + k, by omega, ?_⟩
      have eq : 66 * k + (66 * q + r) = 66 * (q + k) + r := by omega
      exact eq ▸ h1
  have h0 : ∃ q < 2, (collapseStep mask132 132 (collapseStep mask264 264 (collapseStep mask528 528 (collapseStep mask1056 1056 (collapseStep mask2112 2112 x))))).testBit (66 * q + r) = true := by
    have h1 := hit.1
    rw [Nat.testBit_or, Nat.testBit_shiftRight, Bool.or_eq_true_iff] at h1
    rcases h1 with h1 | h1
    · exact ⟨0, by decide, by simpa using h1⟩
    · exact ⟨1, by decide, by simpa [Nat.add_comm] using h1⟩
  exact step 32 mask2112 _ (step 16 mask1056 _ (step 8 mask528 _ (step 4 mask264 _ (step 2 mask132 _ h0))))
def sensMask (ex : Nat) : Nat :=
  collapse66 (Nat.xor pairTargets (Nat.land pairTargets ex))
theorem sensMask_sound {ws : List Nat} {w ex r : Nat}
    (cover : ∀ v ∈ ws, v ≠ w → ∀ j, (rows v ^^^ cols v).testBit j = true → ex.testBit j = true)
    (hit : (sensMask ex).testBit r = true) : Sense full target ws.toFinset w r := by
  unfold sensMask at hit
  obtain ⟨hr, q, hq, yes⟩ := collapse66_witness hit
  have dom (i : Nat) : full.testBit i = true ↔ i < 64 := by
    rw [show full = 2^64 - 1 by decide, Nat.testBit_two_pow_sub_one]; simp
  have hr' : full.testBit r = true := (dom r).mpr hr
  have atBit (v : Nat) : (rows v).testBit (66*q+r) = v.testBit r ∧ (cols v).testBit (66*q+r) = v.testBit q := by
    have bound (n : Nat) : clip n < 2^64 := Nat.and_lt_two_pow _ (by decide)
    constructor
    · rw [rows_eq, tileBit 66 _ (by intro; exact lt_trans (bound _) (by decide)) 64 q r (by omega)]
      simp [hq, clip, Nat.testBit_and, hr']
    · rw [cols_eq, tileBit 66 _ (by intro; split <;> decide) 64 q r (by omega)]
      cases e : v.testBit q <;> simp [hq, clip, Nat.testBit_and, e, (dom q).mpr hq, hr']
  rw [xor_eq, land_eq] at yes
  have good : pairTargets.testBit (66*q+r) = true ∧ ex.testBit (66*q+r) = false := by
    rw [Nat.testBit_xor, Nat.testBit_and] at yes
    cases a : pairTargets.testBit (66*q+r) <;> cases b : ex.testBit (66*q+r) <;> simp_all
  have yesPair := good.1
  simp only [pairTargets_eq, Nat.testBit_and, Nat.testBit_xor, (atBit full).1, (atBit target).1, (atBit target).2, hr', Bool.true_and] at yesPair
  refine ⟨hr', q, (dom q).mpr hq, ?_, ?_⟩
  · intro eq; simp [eq] at yesPair
  · intro v hv ne
    by_contra diff
    have d : (rows v ^^^ cols v).testBit (66*q+r) = true := by
      rw [Nat.testBit_xor, (atBit v).1, (atBit v).2]
      cases a : v.testBit r <;> cases b : v.testBit q <;> simp_all
    have falseBit := cover v (List.mem_toFinset.mp hv) ne (66*q+r) d
    rw [good.2] at falseBit
    contradiction
def combineOr : List (Nat × Nat) → Nat
  | [] => 0
  | [p] => p.2
  | p :: q :: qs => Nat.lor p.2 (combineOr (q :: qs))
theorem combineOr_mem {ps : List (Nat × Nat)} {x : Nat × Nat} {j : Nat}
    (hx : x ∈ ps) (hj : x.2.testBit j = true) : (combineOr ps).testBit j = true := by
  induction ps with
  | nil => simp at hx
  | cons a rest ih =>
    cases rest with
    | nil =>
      have eq := List.mem_singleton.mp hx
      exact eq ▸ hj
    | cons b bs =>
      rcases List.mem_cons.mp hx with rfl | hx'
      · rw [combineOr, lor_eq, Nat.testBit_or, hj, Bool.true_or]
      · rw [combineOr, lor_eq, Nat.testBit_or, ih hx', Bool.or_true]
def splitMask : List (Nat × Nat) → Nat → Nat → Nat → List (Nat × Nat) → Nat →
    Nat × Nat × List (Nat × Nat) × Nat
  | [], _, wlen, vlen, picked, restOr => (wlen, vlen, picked, restOr)
  | p :: ps, m, wlen, vlen, picked, restOr =>
    if Nat.beq (Nat.land m 1) 1 then
      splitMask ps (Nat.shiftRight m 1) (wlen + 1) (vlen + 1) (p :: picked) restOr
    else
      splitMask ps (Nat.shiftRight m 1) (wlen + 1) vlen picked (Nat.lor restOr p.2)
private theorem splitMask_spec (ds : List (Nat × Nat)) :
    ∀ (m w0 v0 : Nat) (p0 : List (Nat × Nat)) (r0 : Nat),
    v0 = p0.length →
    (p0.map Prod.fst).Nodup →
    (ds.map Prod.fst).Nodup →
    (∀ a ∈ p0.map Prod.fst, ∀ b ∈ ds.map Prod.fst, a ≠ b) →
    let res := splitMask ds m w0 v0 p0 r0
    res.1 = w0 + ds.length ∧
    res.2.1 = res.2.2.1.length ∧
    (res.2.2.1.map Prod.fst).Nodup ∧
    (∀ x ∈ res.2.2.1, x ∈ p0 ∨ x ∈ ds) ∧
    (∀ x ∈ p0, x ∈ res.2.2.1) ∧
    (∀ j, r0.testBit j = true → res.2.2.2.testBit j = true) ∧
    (∀ x ∈ ds, x ∈ res.2.2.1 ∨ ∀ j, x.2.testBit j = true → res.2.2.2.testBit j = true) := by
  induction ds with
  | nil =>
    intro m w0 v0 p0 r0 hv hp0 _ _
    simp only [splitMask, List.length_nil, Nat.add_zero]
    exact ⟨trivial, hv, hp0, fun x hx => Or.inl hx, fun x hx => hx, fun _ h => h, fun x hx => by simp at hx⟩
  | cons p ps ih =>
    intro m w0 v0 p0 r0 hv hp0 hds hdisj
    have hds' := List.nodup_cons.mp hds
    have hdisj_drop : ∀ a ∈ p0.map Prod.fst, ∀ b ∈ ps.map Prod.fst, a ≠ b :=
      fun a ha b hb => hdisj a ha b (List.mem_cons_of_mem _ hb)
    dsimp only [splitMask]
    cases hb : Nat.beq (Nat.land m 1) 1
    · rw [if_neg (by decide)]
      obtain ⟨hw, hv', hnd', hsub, hmem0, hr0, hds_cov⟩ :=
        ih (Nat.shiftRight m 1) (w0 + 1) v0 p0 (Nat.lor r0 p.2) hv hp0 hds'.2 hdisj_drop
      refine ⟨by rw [hw]; simp [List.length_cons]; omega, hv', hnd', ?_, hmem0, ?_, ?_⟩
      · intro x hx
        rcases hsub x hx with h | h
        · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem _ h)
      · intro j hj
        apply hr0 j
        rw [lor_eq, Nat.testBit_or, hj, Bool.true_or]
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · right; intro j hj; apply hr0 j; rw [lor_eq, Nat.testBit_or, hj, Bool.or_true]
        · exact hds_cov x hx'
    · rw [if_pos rfl]
      have hp_new : ((p :: p0).map Prod.fst).Nodup :=
        List.nodup_cons.mpr ⟨fun hm => hdisj p.1 hm p.1 List.mem_cons_self rfl, hp0⟩
      have hdisj_move : ∀ a ∈ (p :: p0).map Prod.fst, ∀ b ∈ ps.map Prod.fst, a ≠ b := by
        intro a ha b hb
        rcases List.mem_cons.mp ha with rfl | ha'
        · exact fun eq => hds'.1 (eq ▸ hb)
        · exact hdisj_drop a ha' b hb
      obtain ⟨hw, hv', hnd', hsub, hmem0, hr0, hds_cov⟩ :=
        ih (Nat.shiftRight m 1) (w0 + 1) (v0 + 1) (p :: p0) r0 (by simp [hv]) hp_new hds'.2 hdisj_move
      refine ⟨by rw [hw]; simp [List.length_cons]; omega, hv', hnd', ?_, ?_, hr0, ?_⟩
      · intro x hx
        rcases hsub x hx with h | h
        · rcases List.mem_cons.mp h with rfl | h'
          · exact Or.inr List.mem_cons_self
          · exact Or.inl h'
        · exact Or.inr (List.mem_cons_of_mem _ h)
      · intro x hx
        exact hmem0 x (List.mem_cons_of_mem _ hx)
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact Or.inl (hmem0 x List.mem_cons_self)
        · exact hds_cov x hx'
def sensorsFrom (acc : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | [(w, _)] => [(w, sensMask acc)]
  | (w, d) :: b :: bs => (w, sensMask (Nat.lor acc (combineOr (b :: bs)))) :: sensorsFrom (Nat.lor acc d) (b :: bs)
private theorem sensorsFrom_spec {ds : List (Nat × Nat)} (hval : ∀ p ∈ ds, p.2 = rows p.1 ^^^ cols p.1)
    (ps : List (Nat × Nat)) :
    ∀ (acc : Nat),
    (ps.map Prod.fst).Nodup →
    (∀ q ∈ ds, q ∈ ps ∨ ∀ j, q.2.testBit j = true → acc.testBit j = true) →
    (sensorsFrom acc ps).map Prod.fst = ps.map Prod.fst ∧
    ∀ p ∈ sensorsFrom acc ps, ∀ r, p.2.testBit r = true →
      Sense full target (ds.map Prod.fst).toFinset p.1 r := by
  induction ps with
  | nil => intro acc _ _; exact ⟨rfl, fun _ h => by simp [sensorsFrom] at h⟩
  | cons a rest ih =>
    rcases a with ⟨w, d⟩
    cases rest with
    | nil =>
      intro acc _ hcov
      refine ⟨rfl, ?_⟩
      intro p hp r hr
      have eq := List.mem_singleton.mp hp
      subst p
      apply sensMask_sound _ hr
      intro v hv ne j hj
      obtain ⟨q, hqds, rfl⟩ := List.mem_map.mp hv
      have hq2 := hval q hqds
      rcases hcov q hqds with hqp | hacc
      · have hqw : q = (w, d) := List.mem_singleton.mp hqp
        have hq1 : q.1 = w := congrArg Prod.fst hqw
        exact (ne hq1).elim
      · exact hacc j (hq2.symm ▸ hj)
    | cons b bs =>
      intro acc hnd hcov
      have hnd' := List.nodup_cons.mp hnd
      have hcov_tail : ∀ q ∈ ds, q ∈ b :: bs ∨ ∀ j, q.2.testBit j = true → (Nat.lor acc d).testBit j = true := by
        intro q hqds
        rcases hcov q hqds with hqp | hacc
        · rcases List.mem_cons.mp hqp with rfl | htail
          · right; intro j hj; rw [lor_eq, Nat.testBit_or, hj, Bool.or_true]
          · exact Or.inl htail
        · right; intro j hj; rw [lor_eq, Nat.testBit_or, hacc j hj, Bool.true_or]
      obtain ⟨hmap, hsens⟩ := ih (Nat.lor acc d) hnd'.2 hcov_tail
      refine ⟨by rw [sensorsFrom, List.map_cons, List.map_cons, hmap], ?_⟩
      intro p hp r hr
      rcases List.mem_cons.mp hp with rfl | hp'
      · apply sensMask_sound _ hr
        intro v hv ne j hj
        obtain ⟨q, hqds, rfl⟩ := List.mem_map.mp hv
        have hq2 := hval q hqds
        rcases hcov q hqds with hqp | hacc
        · rcases List.mem_cons.mp hqp with hqw | htail
          · have hq1 : q.1 = w := congrArg Prod.fst hqw
            exact (ne hq1).elim
          · rw [lor_eq, Nat.testBit_or, combineOr_mem htail (hq2.symm ▸ hj), Bool.or_true]
        · rw [lor_eq, Nat.testBit_or, hacc j (hq2.symm ▸ hj), Bool.true_or]
      · exact hsens p hp' r hr
def allPairs : List (Nat × Nat) → Bool
  | [] => true
  | a :: rest => rest.all (fun b => sensorEdge a b) && allPairs rest
private theorem allPairs_mem {ss : List (Nat × Nat)} (ok : allPairs ss = true)
    {a b : Nat × Nat} (ha : a ∈ ss) (hb : b ∈ ss) (ne : a.1 ≠ b.1) :
    sensorEdge a b = true ∨ sensorEdge b a = true := by
  induction ss with
  | nil => simp at ha
  | cons x xs ih =>
    obtain ⟨hhead, htail⟩ := Bool.and_eq_true_iff.mp ok
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · exact (ne rfl).elim
    · exact Or.inl (List.all_eq_true.mp hhead b hb')
    · exact Or.inr (List.all_eq_true.mp hhead a ha')
    · exact ih htail ha' hb'
private theorem sensorEdge_clash {ws : Finset Nat} {a b : Nat × Nat} (ne : a.1 ≠ b.1)
    (sa : ∀ r, a.2.testBit r = true → Sense full target ws a.1 r)
    (sb : ∀ r, b.2.testBit r = true → Sense full target ws b.1 r)
    (pass : sensorEdge a b = true) : Clash full target ws a.1 b.1 := by
  let shared := a.2 &&& b.2
  have both (r : Nat) (h : shared.testBit r = true) : Sense full target ws a.1 r ∧ Sense full target ws b.1 r := by
    obtain ⟨x, y⟩ := Bool.and_eq_true_iff.mp (by simpa only [shared, Nat.testBit_and] using h)
    exact ⟨sa r x, sb r y⟩
  change varies shared a.1 || varies shared b.1 = true at pass
  rcases Bool.or_eq_true_iff.mp pass with l | h
  · obtain ⟨r, q, hr, hq, diff⟩ := varies_pair l
    exact ⟨ne, r, q, (both r hr).1, (both r hr).2, (both q hq).1, (both q hq).2, Or.inl diff⟩
  · obtain ⟨r, q, hr, hq, diff⟩ := varies_pair h
    exact ⟨ne, r, q, (both r hr).1, (both r hr).2, (both q hq).1, (both q hq).2, Or.inr diff⟩
private theorem bothSigns_binate {ws : Finset Nat} {w m : Nat}
    (sm : ∀ r, m.testBit r = true → Sense full target ws w r)
    (hit : bothSigns w m = true) :
    ∃ r q, Sense full target ws w r ∧ Sense full target ws w q ∧
      target.testBit r = target.testBit q ∧ w.testBit r ≠ w.testBit q := by
  have take (p : Bool) (pass : varies (polarityPart m p) w = true) :
      ∃ r q, Sense full target ws w r ∧ Sense full target ws w q ∧
        target.testBit r = target.testBit q ∧ w.testBit r ≠ w.testBit q := by
    obtain ⟨r, q, hr, hq, diff⟩ := varies_pair pass
    have a := polarityBit hr
    have b := polarityBit hq
    exact ⟨r, q, sm r a.1, sm q b.1, a.2.trans b.2.symm, diff⟩
  exact (Bool.or_eq_true_iff.mp hit).elim (take true) (take false)
def matrixCliqueFast (ds : List (Nat × Nat)) (mask budget : Nat) : Bool :=
  let r := splitMask ds mask 0 0 [] 0
  Nat.blt (budget + 2) (r.1 + r.2.1) &&
    match r.2.2.1 with
    | [] => true
    | [_] => true
    | [(w1, d1), (w2, d2)] =>
      sensorEdge (w1, sensMask (Nat.lor r.2.2.2 d2)) (w2, sensMask (Nat.lor r.2.2.2 d1))
    | picked => allPairs (sensorsFrom r.2.2.2 picked)
theorem matrixCliqueFast_sound {ds : List (Nat × Nat)} {mask budget inv : Nat}
    (hnd : (ds.map Prod.fst).Nodup)
    (hval : ∀ p ∈ ds, p.2 = rows p.1 ^^^ cols p.1)
    (pass : matrixCliqueFast ds mask budget = true) :
    ¬Possible full target ⟨ds.map Prod.fst, budget, inv⟩ := by
  unfold matrixCliqueFast at pass
  dsimp only at pass
  have hsp := splitMask_spec ds mask 0 0 [] 0 rfl (by simp) hnd (fun _ h => by simp at h)
  generalize splitMask ds mask 0 0 [] 0 = r at pass hsp
  rcases r with ⟨wlen, vlen, picked, restOr⟩
  dsimp only at pass hsp
  obtain ⟨hw, hv, hndp, hsub, _, _, hcov⟩ := hsp
  obtain ⟨hhigh, hpairs_raw⟩ := Bool.and_eq_true_iff.mp pass
  have high : budget + 2 < ds.length + picked.length := by have := blt_lt hhigh; omega
  have hpairs : allPairs (sensorsFrom restOr picked) = true := by
    cases picked with
    | nil => rfl
    | cons a t =>
      cases t with
      | nil => rcases a with ⟨w1, d1⟩; rfl
      | cons b t2 =>
        cases t2 with
        | nil =>
          rcases a with ⟨w1, d1⟩; rcases b with ⟨w2, d2⟩
          dsimp only at hpairs_raw
          simp [sensorsFrom, combineOr, allPairs]
          rw [lor_eq, lor_eq] at hpairs_raw
          exact hpairs_raw
        | cons c t3 =>
          dsimp only at hpairs_raw
          exact hpairs_raw
  obtain ⟨hmap, hsens⟩ := sensorsFrom_spec hval picked restOr hndp hcov
  rintro ⟨b, u, hb, _, run⟩
  obtain ⟨m, ⟨col, small, proper⟩, fit⟩ := run.binRun.color
  let vs := picked.map Prod.fst
  have hvin : ∀ x ∈ vs, x ∈ ds.map Prod.fst := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    rcases hsub p hp with h0 | hds
    · simp at h0
    · exact List.mem_map.mpr ⟨p, hds, rfl⟩
  let color (i : vs.toFinset) : Fin m :=
    ⟨col i.val, small i.val (List.mem_toFinset.mpr (hvin _ (List.mem_toFinset.mp i.property)))⟩
  have injection : Function.Injective color := by
    intro i j equal
    apply Subtype.ext
    by_contra ne
    have heq : col i.val = col j.val := congrArg Fin.val equal
    have hi : i.val ∈ (sensorsFrom restOr picked).map Prod.fst := hmap.symm ▸ List.mem_toFinset.mp i.property
    have hj : j.val ∈ (sensorsFrom restOr picked).map Prod.fst := hmap.symm ▸ List.mem_toFinset.mp j.property
    obtain ⟨pi, hpi, hpi_eq⟩ := List.mem_map.mp hi
    obtain ⟨pj, hpj, hpj_eq⟩ := List.mem_map.mp hj
    have hmi := List.mem_toFinset.mpr (hvin _ (List.mem_toFinset.mp i.property))
    have hmj := List.mem_toFinset.mpr (hvin _ (List.mem_toFinset.mp j.property))
    rw [← hpi_eq] at ne heq hmi
    rw [← hpj_eq] at ne heq hmj
    rcases allPairs_mem hpairs hpi hpj ne with hedge | hedge
    · exact proper _ hmi _ hmj (sensorEdge_clash ne (hsens pi hpi) (hsens pj hpj) hedge) heq
    · exact proper _ hmj _ hmi (sensorEdge_clash (Ne.symm ne) (hsens pj hpj) (hsens pi hpi) hedge) heq.symm
  have count := Fintype.card_le_of_injective _ injection
  simp only [vs, Fintype.card_coe, Fintype.card_fin, List.toFinset_card_of_nodup hndp, List.length_map] at count
  dsimp only at hb fit
  rw [List.toFinset_card_of_nodup hnd, List.length_map] at fit
  omega
def binateCliqueFast (ds : List (Nat × Nat)) (mask budget : Nat) : Bool :=
  let r := splitMask ds mask 0 0 [] 0
  Nat.blt 0 r.2.1 && Nat.blt (budget + 1) (r.1 + r.2.1) &&
    match r.2.2.1 with
    | [] => false
    | [(w1, _)] => bothSigns w1 (sensMask r.2.2.2)
    | [(w1, d1), (w2, d2)] =>
      let s1 := sensMask (Nat.lor r.2.2.2 d2)
      let s2 := sensMask (Nat.lor r.2.2.2 d1)
      bothSigns w1 s1 && bothSigns w2 s2 && sensorEdge (w1, s1) (w2, s2)
    | picked =>
      let sensors := sensorsFrom r.2.2.2 picked
      sensors.all (fun a => bothSigns a.1 a.2) && allPairs sensors
theorem binateCliqueFast_sound {ds : List (Nat × Nat)} {mask budget inv : Nat}
    (hnd : (ds.map Prod.fst).Nodup)
    (hval : ∀ p ∈ ds, p.2 = rows p.1 ^^^ cols p.1)
    (pass : binateCliqueFast ds mask budget = true) :
    ¬Possible full target ⟨ds.map Prod.fst, budget, inv⟩ := by
  unfold binateCliqueFast at pass
  dsimp only at pass
  have hsp := splitMask_spec ds mask 0 0 [] 0 rfl (by simp) hnd (fun _ h => by simp at h)
  generalize splitMask ds mask 0 0 [] 0 = r at pass hsp
  rcases r with ⟨wlen, vlen, picked, restOr⟩
  dsimp only at pass hsp
  obtain ⟨hw, hv, hndp, hsub, _, _, hcov⟩ := hsp
  obtain ⟨hsz, hbody⟩ := Bool.and_eq_true_iff.mp pass
  obtain ⟨hpos, hhigh⟩ := Bool.and_eq_true_iff.mp hsz
  have hne : picked ≠ [] := by intro hem; have := blt_lt hpos; simp [hem] at hv; omega
  have high : budget + 1 < ds.length + picked.length := by have := blt_lt hhigh; omega
  have hboth_pairs :
      (sensorsFrom restOr picked).all (fun a => bothSigns a.1 a.2) = true ∧
      allPairs (sensorsFrom restOr picked) = true := by
    cases picked with
    | nil => exact (hne rfl).elim
    | cons a t =>
      cases t with
      | nil =>
        rcases a with ⟨w1, d1⟩
        dsimp only at hbody
        simp [sensorsFrom, allPairs, hbody]
      | cons b t2 =>
        cases t2 with
        | nil =>
          rcases a with ⟨w1, d1⟩; rcases b with ⟨w2, d2⟩
          dsimp only at hbody
          obtain ⟨hb12, hedge⟩ := Bool.and_eq_true_iff.mp hbody
          obtain ⟨hb1, hb2⟩ := Bool.and_eq_true_iff.mp hb12
          simp [sensorsFrom, combineOr, allPairs]
          rw [lor_eq] at hb1 hb2
          rw [lor_eq, lor_eq] at hedge
          exact ⟨⟨hb1, hb2⟩, hedge⟩
        | cons c t3 =>
          dsimp only at hbody
          exact Bool.and_eq_true_iff.mp hbody
  obtain ⟨hmap, hsens⟩ := sensorsFrom_spec hval picked restOr hndp hcov
  rintro ⟨b, u, hb, _, run⟩
  obtain ⟨m, col, small, proper, marked, fit⟩ := run.binRun.markedColor
  let vs := picked.map Prod.fst
  have hvin : ∀ x ∈ vs, x ∈ ds.map Prod.fst := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    rcases hsub p hp with h0 | hds
    · simp at h0
    · exact List.mem_map.mpr ⟨p, hds, rfl⟩
  have used (x : Nat) (hx : x ∈ vs) : 0 < col x := by
    have hx' : x ∈ (sensorsFrom restOr picked).map Prod.fst := hmap.symm ▸ hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx'
    exact marked _ (List.mem_toFinset.mpr (hvin _ hx))
      (bothSigns_binate (hsens p hp) (List.all_eq_true.mp hboth_pairs.1 p hp))
  let color (i : vs.toFinset) : Fin (m - 1) :=
    ⟨col i.val - 1, by
      have hi := List.mem_toFinset.mp i.property
      have pu := used _ hi
      have ps := small _ (List.mem_toFinset.mpr (hvin _ hi))
      omega⟩
  have injection : Function.Injective color := by
    intro i j equal
    apply Subtype.ext
    by_contra ne
    have hi := List.mem_toFinset.mp i.property
    have hj := List.mem_toFinset.mp j.property
    have pu := used _ hi
    have pv := used _ hj
    have hsub_eq : col i.val - 1 = col j.val - 1 := congrArg Fin.val equal
    have heq : col i.val = col j.val := by omega
    have hi' : i.val ∈ (sensorsFrom restOr picked).map Prod.fst := hmap.symm ▸ hi
    have hj' : j.val ∈ (sensorsFrom restOr picked).map Prod.fst := hmap.symm ▸ hj
    obtain ⟨pi, hpi, hpi_eq⟩ := List.mem_map.mp hi'
    obtain ⟨pj, hpj, hpj_eq⟩ := List.mem_map.mp hj'
    have hmi := List.mem_toFinset.mpr (hvin _ hi)
    have hmj := List.mem_toFinset.mpr (hvin _ hj)
    rw [← hpi_eq] at ne heq hmi
    rw [← hpj_eq] at ne heq hmj
    rcases allPairs_mem hboth_pairs.2 hpi hpj ne with hedge | hedge
    · exact proper _ hmi _ hmj (sensorEdge_clash ne (hsens pi hpi) (hsens pj hpj) hedge) heq
    · exact proper _ hmj _ hmi (sensorEdge_clash (Ne.symm ne) (hsens pj hpj) (hsens pi hpi) hedge) heq.symm
  have count := Fintype.card_le_of_injective _ injection
  simp only [vs, Fintype.card_coe, Fintype.card_fin, List.toFinset_card_of_nodup hndp, List.length_map] at count
  dsimp only at hb fit
  rw [List.toFinset_card_of_nodup hnd, List.length_map] at fit
  obtain ⟨p0, hp0⟩ := List.exists_mem_of_ne_nil picked hne
  have hm_pos := small p0.1 (List.mem_toFinset.mpr (hvin p0.1 (List.mem_map.mpr ⟨p0, hp0, rfl⟩)))
  omega
theorem difTable_map_fst (ws : List Nat) : (difTable ws).map Prod.fst = ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp only [difTable, List.map_cons]; exact congrArg (List.cons w) ih
theorem difTable_val (ws : List Nat) : ∀ p ∈ difTable ws, p.2 = rows p.1 ^^^ cols p.1 := by
  intro p hp
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp hp
  rfl
end MorningSuffix.Matrix
namespace MorningSuffix
open SixInputPrefix PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem rootLimits {b u : Nat} (run : TwoRun full target b u roots.toFinset) : 8 ≤ b ∧ 2 ≤ u := by
  constructor
  · by_contra! small
    have cert : Matrix.binateCliqueFast (Matrix.difTable roots) 13 7 = true := by decide +kernel
    have hnd : ((Matrix.difTable roots).map Prod.fst).Nodup := by
      rw [Matrix.difTable_map_fst]; decide
    have hno := Matrix.binateCliqueFast_sound (inv := u) hnd (Matrix.difTable_val roots) cert
    rw [Matrix.difTable_map_fst] at hno
    exact hno ⟨b, u, by dsimp only; omega, by rfl, run⟩
  · have bound := checked_chain_bound (r := 0) (xs := [20, 28, 29]) run (by decide +kernel)
    have two : successiveDrops target 0 [20, 28, 29] = 2 := by decide +kernel
    rw [two] at bound
    by_contra! small
    have cases : u = 0 ∨ u = 1 := by omega
    rcases cases with zero|one <;> simp_all
theorem counts {s : Nat} (ok : HasCircuitSize 6 (fun x : Fin 6 → Bool => target.testBit (tableIndex x)) s) :
    ∃ b u, b + u ≤ s ∧ 8 ≤ b ∧ 2 ≤ u ∧ TwoRun full target b u roots.toFinset := by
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
def flagsMask (base zmask amask bmask : Nat) (ka kb : Bool) :=
  base ||| zmask ||| reserve ka amask ||| reserve kb bmask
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
private theorem clip_testBit_ge {w p : Nat} (hp : 64 ≤ p) : (Matrix.clip w).testBit p = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le (Nat.and_lt_two_pow w (by decide)) (Nat.pow_le_pow_right (by decide) hp))
private theorem full_testBit_lt {r : Nat} (hr : r < 64) : full.testBit r = true := by
  rw [show full = 2^64 - 1 by decide, Nat.testBit_two_pow_sub_one]; simp [hr]
private theorem full_testBit_ge {r : Nat} (hr : 64 ≤ r) : full.testBit r = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le (show full < 2^64 by decide) (Nat.pow_le_pow_right (by decide) hr))
private theorem rows_bit_gen (w q p : Nat) (hp : p < 66) :
    (Matrix.rows w).testBit (66 * q + p) = (decide (q < 64) && (Matrix.clip w).testBit p) := by
  rw [Matrix.rows_eq, Matrix.tileBit 66 (fun _ => Matrix.clip w)
    (by intro; exact lt_trans (Nat.and_lt_two_pow _ (show full < 2^64 by decide)) (by decide)) 64 q p hp]
private theorem cols_bit_gen (w q p : Nat) (hp : p < 66) :
    (Matrix.cols w).testBit (66 * q + p) =
      (decide (q < 64) && (if (Matrix.clip w).testBit q then full else 0).testBit p) := by
  rw [Matrix.cols_eq, Matrix.tileBit 66 (fun t => if (Matrix.clip w).testBit t then full else 0)
    (by intro; split <;> decide) 64 q p hp]
theorem rows_gateOut (op : Bool) (a b : Nat) :
    Matrix.rows (gateOut full op a b) =
      if op then Nat.land (Matrix.rows a) (Matrix.rows b) else Nat.lor (Matrix.rows a) (Matrix.rows b) := by
  apply Nat.eq_of_testBit_eq
  intro j
  let q := j / 66
  let p := j % 66
  have hp : p < 66 := Nat.mod_lt _ (by decide)
  have pos : 66 * q + p = j := by dsimp [q, p]; omega
  rw [← pos]
  cases op
  · simp only [Bool.false_eq_true, ite_false, lor_eq, Nat.testBit_or, rows_bit_gen _ _ _ hp]
    by_cases hq : q < 64
    · by_cases hp64 : p < 64
      · simp [hq, Matrix.clip, gateOut, Nat.testBit_and, Nat.testBit_or, full_testBit_lt hp64]
      · simp [hq, clip_testBit_ge (show 64 ≤ p by omega)]
    · simp [hq]
  · simp only [ite_true, land_eq, Nat.testBit_and, rows_bit_gen _ _ _ hp]
    by_cases hq : q < 64
    · by_cases hp64 : p < 64
      · simp [hq, Matrix.clip, gateOut, Nat.testBit_and, full_testBit_lt hp64]
      · simp [hq, clip_testBit_ge (show 64 ≤ p by omega)]
    · simp [hq]
theorem cols_gateOut (op : Bool) (a b : Nat) :
    Matrix.cols (gateOut full op a b) =
      if op then Nat.land (Matrix.cols a) (Matrix.cols b) else Nat.lor (Matrix.cols a) (Matrix.cols b) := by
  apply Nat.eq_of_testBit_eq
  intro j
  let q := j / 66
  let p := j % 66
  have hp : p < 66 := Nat.mod_lt _ (by decide)
  have pos : 66 * q + p = j := by dsimp [q, p]; omega
  rw [← pos]
  cases op
  · simp only [Bool.false_eq_true, ite_false, lor_eq, Nat.testBit_or, cols_bit_gen _ _ _ hp]
    by_cases hq : q < 64
    · have hd : decide (q < 64) = true := decide_eq_true_eq.mpr hq
      by_cases hp64 : p < 64
      · simp only [hd, Bool.true_and, Matrix.clip, gateOut, Bool.false_eq_true, ite_false, Nat.testBit_and, Nat.testBit_or, full_testBit_lt hq]
        cases a.testBit q <;> cases b.testBit q <;> simp [full_testBit_lt hp64]
      · have hge : 64 ≤ p := by omega
        simp only [hd, Bool.true_and]
        split <;> split <;> split <;> simp [full_testBit_ge hge]
    · simp [hq]
  · simp only [ite_true, land_eq, Nat.testBit_and, cols_bit_gen _ _ _ hp]
    by_cases hq : q < 64
    · have hd : decide (q < 64) = true := decide_eq_true_eq.mpr hq
      by_cases hp64 : p < 64
      · simp only [hd, Bool.true_and, Matrix.clip, gateOut, ite_true, Nat.testBit_and, full_testBit_lt hq]
        cases a.testBit q <;> cases b.testBit q <;> simp [full_testBit_lt hp64]
      · have hge : 64 ≤ p := by omega
        simp only [hd, Bool.true_and]
        split <;> split <;> split <;> simp [full_testBit_ge hge]
    · simp [hq]
theorem mask_false_inverter (a : Nat) : mask false (inverter full a) = mask false a := by
  apply Nat.eq_of_testBit_eq
  intro j
  let q := j / 66
  let p := j % 66
  have hp : p < 66 := Nat.mod_lt _ (by decide)
  have pos : 66 * q + p = j := by dsimp [q, p]; omega
  rw [← pos]
  simp only [mask, failureMask, Bool.false_eq_true, ite_false, Nat.testBit_xor, rows_bit_gen _ _ _ hp, cols_bit_gen _ _ _ hp]
  by_cases hq : q < 64
  · have hd : decide (q < 64) = true := decide_eq_true_eq.mpr hq
    by_cases hp64 : p < 64
    · simp only [hd, Bool.true_and, Matrix.clip, inverter, Nat.testBit_and, Nat.testBit_xor, full_testBit_lt hp64, full_testBit_lt hq]
      cases a.testBit p <;> cases a.testBit q <;> simp [full_testBit_lt hp64]
    · have hge : 64 ≤ p := by omega
      simp only [hd, Bool.true_and, clip_testBit_ge hge]
      split <;> split <;> simp [full_testBit_ge hge]
  · simp [hq]
theorem mask_true_inverter (a : Nat) :
    mask true (inverter full a) = Nat.xor (Matrix.cols a) (Nat.land (Matrix.rows a) (Matrix.cols a)) := by
  apply Nat.eq_of_testBit_eq
  intro j
  let q := j / 66
  let p := j % 66
  have hp : p < 66 := Nat.mod_lt _ (by decide)
  have pos : 66 * q + p = j := by dsimp [q, p]; omega
  rw [← pos]
  simp only [mask, failureMask, ite_true, xor_eq, land_eq, Nat.testBit_xor, Nat.testBit_and, rows_bit_gen _ _ _ hp, cols_bit_gen _ _ _ hp]
  by_cases hq : q < 64
  · have hd : decide (q < 64) = true := decide_eq_true_eq.mpr hq
    by_cases hp64 : p < 64
    · simp only [hd, Bool.true_and, Matrix.clip, inverter, Nat.testBit_and, Nat.testBit_xor, full_testBit_lt hp64, full_testBit_lt hq]
      cases a.testBit p <;> cases a.testBit q <;> simp [full_testBit_lt hp64]
    · have hge : 64 ≤ p := by omega
      simp only [hd, Bool.true_and, clip_testBit_ge hge]
      split <;> split <;> simp [full_testBit_ge hge]
  · simp [hq]
theorem mask_true_or_inv (a : Nat) :
    mask true a ||| mask true (inverter full a) = mask false a := by
  rw [mask_true_inverter]
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [mask, failureMask, ite_true, Bool.false_eq_true, ite_false, xor_eq, land_eq, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and]
  cases (Matrix.rows a).testBit j <;> cases (Matrix.cols a).testBit j <;> decide
structure WordEntry where
  w : Nat
  rw : Nat
  cw : Nat
  mf : Nat
structure ChildItem where
  ds : List (Nat × Nat)
  bin : Nat
  inv : Nat
def ChildItem.toState (c : ChildItem) : State := ⟨c.ds.map Prod.fst, c.bin, c.inv⟩
def optCons (skip : Bool) (x : ChildItem) (xs : List ChildItem) : List ChildItem :=
  if skip then xs else x :: xs
private theorem mem_optCons {skip : Bool} {x y : ChildItem} {xs : List ChildItem}
    (h : y ∈ optCons skip x xs) : y = x ∨ y ∈ xs := by
  cases skip
  · exact List.mem_cons.mp h
  · exact Or.inr h
private theorem optCons_tail {skip : Bool} {x y : ChildItem} {xs : List ChildItem}
    (h : y ∈ xs) : y ∈ optCons skip x xs := by
  cases skip
  · exact List.mem_cons_of_mem _ h
  · exact h
private theorem optCons_head_of {skip : Bool} (hs : skip = false) {x : ChildItem} {xs : List ChildItem} :
    x ∈ optCons skip x xs := by
  rw [hs]; exact List.mem_cons_self
def mkEntries (ws : List Nat) : List WordEntry :=
  ws.map fun w =>
    let rw := Matrix.rows w
    let cw := Matrix.cols w
    ⟨w, rw, cw, Nat.xor rw cw⟩
def memNat (z : Nat) : List Nat → Bool
  | [] => false
  | h :: t => Nat.beq h z || memNat z t
theorem memNat_iff (z : Nat) (ws : List Nat) : memNat z ws = true ↔ z ∈ ws := by
  induction ws with
  | nil => simp [memNat]
  | cons h t ih =>
    simp only [memNat, Bool.or_eq_true_iff, List.mem_cons, ih]
    constructor
    · rintro (he | hm)
      · exact Or.inl (nbeq_eq he).symm
      · exact Or.inr hm
    · rintro (rfl | hm)
      · exact Or.inl (eq_nbeq rfl)
      · exact Or.inr hm
def allowedFast (ws : List Nat) (z : Nat) : Bool :=
  !(Nat.beq z 0) && !(Nat.beq z full) && !(memNat z ws)
theorem allowedFast_eq (ws : List Nat) (z : Nat) : allowedFast ws z = allowed full ws z := by
  unfold allowedFast allowed
  have h1 : (!(Nat.beq z 0)) = (z != 0) := by simp [bne, beq_eq_op]
  have h2 : (!(Nat.beq z full)) = (z != full) := by simp [bne, beq_eq_op]
  have h3 : memNat z ws = ws.contains z := by
    cases hm : memNat z ws
    · cases hc : ws.contains z
      · rfl
      · exfalso
        have hmem := List.contains_iff_mem.mp hc
        rw [(memNat_iff z ws).mpr hmem] at hm
        exact Bool.noConfusion hm
    · exact (List.contains_iff_mem.mpr ((memNat_iff z ws).mp hm)).symm
  rw [h1, h2, h3]
def insertPair (p : Nat × Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [p]
  | h :: t => if Nat.ble p.1 h.1 then p :: h :: t else h :: insertPair p t
theorem map_insertPair (p : Nat × Nat) (ds : List (Nat × Nat)) :
    (insertPair p ds).map Prod.fst = insertWord p.1 (ds.map Prod.fst) := by
  induction ds with
  | nil => rfl
  | cons h t ih =>
    simp only [insertPair, List.map_cons, insertWord]
    cases hb : Nat.ble p.1 h.1 <;> simp [hb, ih]
theorem mem_insertPair {p x : Nat × Nat} {ds : List (Nat × Nat)} :
    x ∈ insertPair p ds ↔ x = p ∨ x ∈ ds := by
  induction ds with
  | nil => simp [insertPair]
  | cons h t ih =>
    dsimp only [insertPair]
    cases hb : Nat.ble p.1 h.1
    · rw [if_neg (by decide)]; simp [ih, or_comm, or_left_comm]
    · rw [if_pos rfl]; simp
def dropKey (a : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | p :: ps => if Nat.beq p.1 a then dropKey a ps else p :: dropKey a ps
def restFast (a b : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | p :: ps => if Nat.beq p.1 a || Nat.beq p.1 b then restFast a b ps else p :: restFast a b ps
theorem dropKey_eq_filter (a : Nat) (ds : List (Nat × Nat)) :
    dropKey a ds = ds.filter (fun p => p.1 != a) := by
  induction ds with
  | nil => rfl
  | cons p ps ih =>
    by_cases ha : p.1 = a <;> simp [dropKey, List.filter_cons, beq_eq_op, ha, ih]
theorem restFast_eq_rest (a b : Nat) (ds : List (Nat × Nat)) :
    restFast a b ds = rest ds a b := by
  induction ds with
  | nil => rfl
  | cons p ps ih =>
    by_cases ha : p.1 = a <;> by_cases hb : p.1 = b <;> simp [restFast, rest, List.filter_cons, beq_eq_op, ha, hb, ih]
private theorem map_filter_fst (ds : List (Nat × Nat)) (f : Nat → Bool) :
    (ds.filter (fun p => f p.1)).map Prod.fst = (ds.map Prod.fst).filter f := by
  induction ds with
  | nil => rfl
  | cons p ps ih => cases hf : f p.1 <;> simp [hf, ih]
private theorem child_ff (ds : List (Nat × Nat)) (z zm a b : Nat) :
    (insertPair (z, zm) (restFast a b ds)).map Prod.fst = child (ds.map Prod.fst) z a b false false := by
  rw [map_insertPair, restFast_eq_rest, rest, map_filter_fst ds (fun v => v != a && v != b)]; simp [child]
private theorem child_ft (ds : List (Nat × Nat)) (z zm a b : Nat) :
    (insertPair (z, zm) (dropKey a ds)).map Prod.fst = child (ds.map Prod.fst) z a b false true := by
  rw [map_insertPair, dropKey_eq_filter, map_filter_fst ds (fun v => v != a)]; simp [child]
private theorem child_tf (ds : List (Nat × Nat)) (z zm a b : Nat) :
    (insertPair (z, zm) (dropKey b ds)).map Prod.fst = child (ds.map Prod.fst) z a b true false := by
  rw [map_insertPair, dropKey_eq_filter, map_filter_fst ds (fun v => v != b)]; simp [child]
private theorem child_tt (ds : List (Nat × Nat)) (z zm a b : Nat) :
    (insertPair (z, zm) ds).map Prod.fst = child (ds.map Prod.fst) z a b true true := by
  rw [map_insertPair]; simp [child]
private theorem child_u_ff (ds : List (Nat × Nat)) (z zm a : Nat) :
    (insertPair (z, zm) (dropKey a ds)).map Prod.fst = child (ds.map Prod.fst) z a a false false := by
  rw [map_insertPair, dropKey_eq_filter, map_filter_fst ds (fun v => v != a)]; simp [child]
private theorem child_u_tt (ds : List (Nat × Nat)) (z zm a : Nat) :
    (insertPair (z, zm) ds).map Prod.fst = child (ds.map Prod.fst) z a a true true := by
  rw [map_insertPair]; simp [child]
private theorem dropKey_notMem {a : Nat} {ds : List (Nat × Nat)} (h : a ∉ ds.map Prod.fst) :
    dropKey a ds = ds := by
  induction ds with
  | nil => rfl
  | cons p ps ih =>
    have hne : p.1 ≠ a := fun eq => h (eq ▸ List.mem_cons_self)
    have hbf : Nat.beq p.1 a = false := by cases e : Nat.beq p.1 a; rfl; exact (hne (nbeq_eq e)).elim
    dsimp only [dropKey]
    rw [hbf, if_neg (by decide), ih (fun hm => h (List.mem_cons_of_mem _ hm))]
private theorem length_dropKey_add_one {a : Nat} {ds : List (Nat × Nat)}
    (hnd : (ds.map Prod.fst).Nodup) (ha : a ∈ ds.map Prod.fst) :
    (dropKey a ds).length + 1 = ds.length := by
  induction ds with
  | nil => simp at ha
  | cons p ps ih =>
    have hnd' := List.nodup_cons.mp hnd
    dsimp only [dropKey]
    rcases List.mem_cons.mp ha with rfl | hm
    · rw [eq_nbeq rfl, if_pos rfl, dropKey_notMem hnd'.1]; simp
    · have hne : p.1 ≠ a := fun eq => hnd'.1 (eq ▸ hm)
      have hbf : Nat.beq p.1 a = false := by cases e : Nat.beq p.1 a; rfl; exact (hne (nbeq_eq e)).elim
      rw [hbf, if_neg (by decide)]
      have := ih hnd'.2 hm
      simp; omega
private theorem dsFalse_eq_bank (ws : List Nat) :
    (mkEntries ws).map (fun e => (e.w, e.mf)) = bank false ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [mkEntries, bank, mask, failureMask, xor_eq, ih]
private theorem dsTrue_eq_bank (ws : List Nat) :
    (mkEntries ws).map (fun e => (e.w, Nat.xor e.rw (Nat.land e.rw e.cw))) = bank true ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [mkEntries, bank, mask, failureMask, xor_eq, land_eq, ih]
def flagsBinary (ds tail : List (Nat × Nat)) (b' inv tlen base aw am bw bm z zm : Nat) : List ChildItem :=
  let bz := Nat.lor base zm
  let ffCov := Nat.beq (Nat.land Matrix.sparseTarget bz) Matrix.sparseTarget
  let skip2 := Nat.blt (b' + 1) (tlen + 2)
  let r3 := optCons (Nat.blt (b' + 1) (tlen + 3) || (!ffCov && !(Nat.beq (Nat.land Matrix.sparseTarget (Nat.lor (Nat.lor bz am) bm)) Matrix.sparseTarget))) ⟨insertPair (z, zm) ds, b', inv⟩ []
  let r2 := optCons (skip2 || (!ffCov && !(Nat.beq (Nat.land Matrix.sparseTarget (Nat.lor bz am)) Matrix.sparseTarget))) ⟨insertPair (z, zm) (dropKey bw ds), b', inv⟩ r3
  let r1 := optCons (skip2 || (!ffCov && !(Nat.beq (Nat.land Matrix.sparseTarget (Nat.lor bz bm)) Matrix.sparseTarget))) ⟨insertPair (z, zm) (dropKey aw ds), b', inv⟩ r2
  optCons (Nat.blt (b' + 1) (tlen + 1) || !ffCov) ⟨insertPair (z, zm) tail, b', inv⟩ r1
def childrenFast (s : State) : List ChildItem :=
  let entries := mkEntries s.words
  let dsFalse := entries.map fun e => (e.w, e.mf)
  (if Nat.beq s.inv 0 then [] else
    let u := s.inv - 1
    if Nat.beq u 0 then
      let dsTrue := entries.map fun e => (e.w, Nat.xor e.rw (Nat.land e.rw e.cw))
      entries.flatMap fun e =>
        let z := inverter full e.w
        if allowedFast s.words z then
          let tail := dropKey e.w dsTrue
          let base := Matrix.combineOr tail
          if !(Nat.beq (Nat.land Matrix.sparseTarget (Nat.lor base e.mf)) Matrix.sparseTarget) then []
          else
            let zm := Nat.xor e.cw (Nat.land e.rw e.cw)
            let tlen := tail.length
            let r1 := optCons (Nat.blt (s.bin + 1) (tlen + 2)) ⟨insertPair (z, zm) dsTrue, s.bin, 0⟩ []
            optCons (Nat.blt (s.bin + 1) (tlen + 1) || !(Nat.beq (Nat.land Matrix.sparseTarget (Nat.lor base zm)) Matrix.sparseTarget)) ⟨insertPair (z, zm) tail, s.bin, 0⟩ r1
        else []
    else
      let allOr := Matrix.combineOr dsFalse
      if !(Nat.beq (Nat.land Matrix.sparseTarget allOr) Matrix.sparseTarget) then []
      else
        let n := dsFalse.length
        entries.flatMap fun e =>
          let z := inverter full e.w
          if allowedFast s.words z then
            let r1 := optCons (Nat.blt (s.bin + 1) (n + 1)) ⟨insertPair (z, e.mf) dsFalse, s.bin, u⟩ []
            optCons (Nat.blt (s.bin + 1) n) ⟨insertPair (z, e.mf) (dropKey e.w dsFalse), s.bin, u⟩ r1
          else []) ++
  (if Nat.beq s.bin 0 then [] else
    let b' := s.bin - 1
    let isMono := Nat.beq s.inv 0
    let ds := if isMono then entries.map (fun e => (e.w, Nat.xor e.rw (Nat.land e.rw e.cw))) else dsFalse
    entries.flatMap fun ea => entries.flatMap fun eb =>
      if Nat.blt eb.w ea.w then
        let tail := restFast ea.w eb.w ds
        let base := Matrix.combineOr tail
        let tlen := tail.length
        let am := if isMono then Nat.xor ea.rw (Nat.land ea.rw ea.cw) else ea.mf
        let bm := if isMono then Nat.xor eb.rw (Nat.land eb.rw eb.cw) else eb.mf
        let z0 := gateOut full false ea.w eb.w
        let c0 := if allowedFast s.words z0 then
          let rz := Nat.lor ea.rw eb.rw
          let cz := Nat.lor ea.cw eb.cw
          let zm := if isMono then Nat.xor rz (Nat.land rz cz) else Nat.xor rz cz
          flagsBinary ds tail b' s.inv tlen base ea.w am eb.w bm z0 zm
        else []
        let z1 := gateOut full true ea.w eb.w
        let c1 := if allowedFast s.words z1 then
          let rz := Nat.land ea.rw eb.rw
          let cz := Nat.land ea.cw eb.cw
          let zm := if isMono then Nat.xor rz (Nat.land rz cz) else Nat.xor rz cz
          flagsBinary ds tail b' s.inv tlen base ea.w am eb.w bm z1 zm
        else []
        c0 ++ c1
      else [])
private theorem fresh_allowed {ws : List Nat} {z : Nat} (h : allowed full ws z = true) : z ∉ ws := by
  have := (Bool.and_eq_true_iff.mp h).2
  simpa [List.contains_iff_mem] using this
private theorem mkEntries_mem {ws : List Nat} {w : Nat} (hw : w ∈ ws) :
    (⟨w, Matrix.rows w, Matrix.cols w, Nat.xor (Matrix.rows w) (Matrix.cols w)⟩ : WordEntry) ∈ mkEntries ws :=
  List.mem_map.mpr ⟨w, hw, rfl⟩
private theorem bank_mem_fast {ws : List Nat} (mode : Bool) {a : Nat} (ha : a ∈ ws) :
    (a, mask mode a) ∈ bank mode ws :=
  List.mem_map.mpr ⟨a, ha, rfl⟩
private theorem mem_dropKey_sub {a : Nat} {ds : List (Nat × Nat)} {x : Nat × Nat} (hx : x ∈ dropKey a ds) : x ∈ ds := by
  rw [dropKey_eq_filter] at hx; exact (List.mem_filter.mp hx).1
private theorem mem_restFast_sub {a b : Nat} {ds : List (Nat × Nat)} {x : Nat × Nat} (hx : x ∈ restFast a b ds) : x ∈ ds := by
  rw [restFast_eq_rest, rest] at hx; exact (List.mem_filter.mp hx).1
private theorem map_bank_fst (mode : Bool) (ws : List Nat) : (bank mode ws).map Prod.fst = ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp only [bank, List.map_cons]; exact congrArg (List.cons w) ih
private theorem flagsBinary_valid {ws : List Nat} (hnd : ws.Nodup) {ds tail : List (Nat × Nat)}
    {b' inv tlen base aw am bw bm z zm : Nat}
    (hmap : ds.map Prod.fst = ws) (htail : tail = restFast aw bw ds) (hf : z ∉ ws)
    (hds : inv ≠ 0 → ∀ p ∈ ds, p.2 = Matrix.rows p.1 ^^^ Matrix.cols p.1)
    (hzm : inv ≠ 0 → zm = Matrix.rows z ^^^ Matrix.cols z) :
    ∀ c ∈ flagsBinary ds tail b' inv tlen base aw am bw bm z zm,
      (c.ds.map Prod.fst).Nodup ∧ (c.inv ≠ 0 → ∀ p ∈ c.ds, p.2 = Matrix.rows p.1 ^^^ Matrix.cols p.1) := by
  intro c hc
  unfold flagsBinary at hc
  dsimp only at hc
  have go (sub : List (Nat × Nat))
      (hndc : ((insertPair (z, zm) sub).map Prod.fst).Nodup)
      (hsub : ∀ p ∈ sub, p ∈ ds) :
      ((insertPair (z, zm) sub).map Prod.fst).Nodup ∧
      (inv ≠ 0 → ∀ p ∈ insertPair (z, zm) sub, p.2 = Matrix.rows p.1 ^^^ Matrix.cols p.1) :=
    ⟨hndc, fun hinv p hp => (mem_insertPair.mp hp).elim (fun e => e ▸ hzm hinv) (fun hp' => hds hinv p (hsub p hp'))⟩
  rcases mem_optCons hc with rfl | hc
  · subst htail; exact go _ (by rw [child_ff ds z zm aw bw, hmap]; exact nodup_child hnd hf) (fun _ h => mem_restFast_sub h)
  rcases mem_optCons hc with rfl | hc
  · exact go _ (by rw [child_ft ds z zm aw bw, hmap]; exact nodup_child hnd hf) (fun _ h => mem_dropKey_sub h)
  rcases mem_optCons hc with rfl | hc
  · exact go _ (by rw [child_tf ds z zm aw bw, hmap]; exact nodup_child hnd hf) (fun _ h => mem_dropKey_sub h)
  rcases mem_optCons hc with rfl | hc
  · exact go _ (by rw [child_tt ds z zm aw bw, hmap]; exact nodup_child hnd hf) (fun _ h => h)
  simp at hc
theorem childrenFast_valid {s : State} (hnd : s.words.Nodup) :
    ∀ c ∈ childrenFast s,
      (c.ds.map Prod.fst).Nodup ∧ (c.inv ≠ 0 → ∀ p ∈ c.ds, p.2 = Matrix.rows p.1 ^^^ Matrix.cols p.1) := by
  intro c hc
  unfold childrenFast at hc
  dsimp only at hc
  have hdsF : (mkEntries s.words).map (fun e => (e.w, e.mf)) = bank false s.words := dsFalse_eq_bank s.words
  have hdsT : (mkEntries s.words).map (fun e => (e.w, Nat.xor e.rw (Nat.land e.rw e.cw))) = bank true s.words := dsTrue_eq_bank s.words
  have hbankF_val : ∀ p ∈ bank false s.words, p.2 = Matrix.rows p.1 ^^^ Matrix.cols p.1 := by
    intro p hp; obtain ⟨w, _, rfl⟩ := List.mem_map.mp hp; rfl
  rcases List.mem_append.mp hc with hu | hb
  · split at hu
    · simp at hu
    · split at hu
      · obtain ⟨e, _, hu⟩ := List.mem_flatMap.mp hu
        split at hu
        next hal =>
          have hf : inverter full e.w ∉ s.words := fresh_allowed (by rw [← allowedFast_eq]; exact hal)
          split at hu
          · simp at hu
          · rcases mem_optCons hu with rfl | hu
            · exact ⟨by rw [hdsT, child_u_ff (bank true s.words) (inverter full e.w) _ e.w, map_bank_fst]; exact nodup_child hnd hf, fun h => (h rfl).elim⟩
            rcases mem_optCons hu with rfl | hu
            · exact ⟨by rw [hdsT, child_u_tt (bank true s.words) (inverter full e.w) _ e.w, map_bank_fst]; exact nodup_child hnd hf, fun h => (h rfl).elim⟩
            simp at hu
        · simp at hu
      · split at hu
        · simp at hu
        · obtain ⟨e, he, hu⟩ := List.mem_flatMap.mp hu
          obtain ⟨w, _, rfl⟩ := List.mem_map.mp he
          dsimp only at hu
          split at hu
          next hal =>
            have hf : inverter full w ∉ s.words := fresh_allowed (by rw [← allowedFast_eq]; exact hal)
            have hmf : Nat.xor (Matrix.rows w) (Matrix.cols w) = Matrix.rows (inverter full w) ^^^ Matrix.cols (inverter full w) := by
              have h := mask_false_inverter w; simpa [mask, failureMask, xor_eq] using h.symm
            rcases mem_optCons hu with rfl | hu
            · refine ⟨by rw [hdsF, child_u_ff (bank false s.words) (inverter full w) _ w, map_bank_fst]; exact nodup_child hnd hf, fun _ p hp => ?_⟩
              rw [hdsF] at hp
              exact (mem_insertPair.mp hp).elim (fun e => e ▸ hmf) (fun hp' => hbankF_val p (mem_dropKey_sub hp'))
            rcases mem_optCons hu with rfl | hu
            · refine ⟨by rw [hdsF, child_u_tt (bank false s.words) (inverter full w) _ w, map_bank_fst]; exact nodup_child hnd hf, fun _ p hp => ?_⟩
              rw [hdsF] at hp
              exact (mem_insertPair.mp hp).elim (fun e => e ▸ hmf) (fun hp' => hbankF_val p hp')
            simp at hu
          · simp at hu
  · split at hb
    · simp at hb
    · obtain ⟨ea, hea, hb⟩ := List.mem_flatMap.mp hb
      obtain ⟨eb, heb, hb⟩ := List.mem_flatMap.mp hb
      obtain ⟨wa, _, rfl⟩ := List.mem_map.mp hea
      obtain ⟨wb, _, rfl⟩ := List.mem_map.mp heb
      split at hb
      · cases hinv0 : Nat.beq s.inv 0
        · simp only [hinv0, Bool.false_eq_true, ite_false, hdsF] at hb
          rcases List.mem_append.mp hb with hc0 | hc1
          · split at hc0
            next hal =>
              have hf : gateOut full false wa wb ∉ s.words := fresh_allowed (by rw [← allowedFast_eq]; exact hal)
              have hzm : Nat.xor (Nat.lor (Matrix.rows wa) (Matrix.rows wb)) (Nat.lor (Matrix.cols wa) (Matrix.cols wb)) = Matrix.rows (gateOut full false wa wb) ^^^ Matrix.cols (gateOut full false wa wb) := by
                rw [rows_gateOut false wa wb, cols_gateOut false wa wb]; simp [xor_eq]
              exact flagsBinary_valid hnd (map_bank_fst false s.words) rfl hf (fun _ => hbankF_val) (fun _ => hzm) c hc0
            · simp at hc0
          · split at hc1
            next hal =>
              have hf : gateOut full true wa wb ∉ s.words := fresh_allowed (by rw [← allowedFast_eq]; exact hal)
              have hzm : Nat.xor (Nat.land (Matrix.rows wa) (Matrix.rows wb)) (Nat.land (Matrix.cols wa) (Matrix.cols wb)) = Matrix.rows (gateOut full true wa wb) ^^^ Matrix.cols (gateOut full true wa wb) := by
                rw [rows_gateOut true wa wb, cols_gateOut true wa wb]; simp [xor_eq]
              exact flagsBinary_valid hnd (map_bank_fst false s.words) rfl hf (fun _ => hbankF_val) (fun _ => hzm) c hc1
            · simp at hc1
        · have hinv_z : s.inv = 0 := nbeq_eq hinv0
          simp only [hinv0, ite_true, hdsT] at hb
          rcases List.mem_append.mp hb with hc0 | hc1
          · split at hc0
            next hal =>
              have hf : gateOut full false wa wb ∉ s.words := fresh_allowed (by rw [← allowedFast_eq]; exact hal)
              exact flagsBinary_valid hnd (map_bank_fst true s.words) rfl hf (fun h => (h hinv_z).elim) (fun h => (h hinv_z).elim) c hc0
            · simp at hc0
          · split at hc1
            next hal =>
              have hf : gateOut full true wa wb ∉ s.words := fresh_allowed (by rw [← allowedFast_eq]; exact hal)
              exact flagsBinary_valid hnd (map_bank_fst true s.words) rfl hf (fun h => (h hinv_z).elim) (fun h => (h hinv_z).elim) c hc1
            · simp at hc1
      · simp at hb
private theorem cover_bin {ws : List Nat} {z a b : Nat} {ka kb mode : Bool}
    (tail_eq : ∀ v ∈ ws, v ≠ a → v ≠ b → (v, mask mode v) ∈ rest (bank mode ws) a b)
    {v j : Nat} (mem : v ∈ child ws z a b ka kb) (high : (mask mode v).testBit j = true) :
    (flagsMask (Matrix.combineOr (rest (bank mode ws) a b)) (mask mode z) (mask mode a) (mask mode b) ka kb).testBit j = true := by
  simp only [flagsMask, Nat.testBit_or, Bool.or_eq_true_iff]
  rcases memChild.mp mem with hz | ⟨hw, sa, sb⟩
  · exact Or.inl (Or.inl (Or.inr (hz ▸ high)))
  · by_cases ea : v = a
    · exact Or.inl (Or.inr (by simpa [reserve, sa.resolve_left (not_not.mpr ea), ← ea] using high))
    by_cases eb : v = b
    · exact Or.inr (by simpa [reserve, sb.resolve_left (not_not.mpr eb), ← eb] using high)
    exact Or.inl (Or.inl (Or.inl (Matrix.combineOr_mem (tail_eq v hw ea eb) high)))
private theorem emit_binary {ws : List Nat} {b' inv a b z : Nat} {ka kb : Bool}
    (hnd : ws.Nodup) (ha : a ∈ ws) (hb : b ∈ ws) (hlt : b < a) (hf : z ∉ ws)
    (pos : Possible full target ⟨child ws z a b ka kb, b', inv⟩) :
    ∃ c ∈ flagsBinary (bank (Nat.beq inv 0) ws) (restFast a b (bank (Nat.beq inv 0) ws)) b' inv
      (restFast a b (bank (Nat.beq inv 0) ws)).length (Matrix.combineOr (restFast a b (bank (Nat.beq inv 0) ws)))
      a (mask (Nat.beq inv 0) a) b (mask (Nat.beq inv 0) b) z (mask (Nat.beq inv 0) z),
      c.toState = ⟨child ws z a b ka kb, b', inv⟩ := by
  let mode := Nat.beq inv 0
  let ds := bank mode ws
  let tail := restFast a b ds
  change ∃ c ∈ flagsBinary ds tail b' inv tail.length (Matrix.combineOr tail) a (mask mode a) b (mask mode b) z (mask mode z), c.toState = ⟨child ws z a b ka kb, b', inv⟩
  have hne : a ≠ b := by omega
  have htail_eq : tail = rest ds a b := restFast_eq_rest a b ds
  have hcard : (child ws z a b ka kb).toFinset.card = count tail.length a b ka kb := by
    rw [htail_eq]; exact childSize hnd ha hb hf ka kb mode
  have hle : (child ws z a b ka kb).toFinset.card ≤ b' + 1 := possibleCard pos
  have htail_mem : ∀ v ∈ ws, v ≠ a → v ≠ b → (v, mask mode v) ∈ rest ds a b :=
    fun v hv va vb => List.mem_filter.mpr ⟨bank_mem_fast mode hv, by simp [va, vb]⟩
  have hcut (M : Nat) (hcov : ∀ v j, v ∈ child ws z a b ka kb → (mask mode v).testBit j = true → M.testBit j = true) :
      Nat.beq (Nat.land Matrix.sparseTarget M) Matrix.sparseTarget = true := by
    cases e : Nat.beq (Nat.land Matrix.sparseTarget M) Matrix.sparseTarget
    · exfalso
      have hne_st : ((Matrix.sparseTarget &&& M) != Matrix.sparseTarget) = true := by
        rw [bne_iff_ne]; intro eq; rw [land_eq] at e; rw [eq_nbeq eq] at e; exact Bool.noConfusion e
      have hmode : (inv == 0) = mode := rfl
      exact Matrix.cutsSound (s := ⟨child ws z a b ka kb, b', inv⟩) (by rw [hmode]; exact maskCut hcov hne_st) pos
    · rfl
  have hcov_all : ∀ v j, v ∈ child ws z a b ka kb → (mask mode v).testBit j = true →
      (flagsMask (Matrix.combineOr tail) (mask mode z) (mask mode a) (mask mode b) ka kb).testBit j = true := by
    intro v j hv hj; rw [htail_eq]; exact cover_bin htail_mem hv hj
  unfold flagsBinary
  dsimp only
  have hneB : (a != b) = true := bne_iff_ne.mpr hne
  cases ka <;> cases kb
  · have hc0 : ¬ (b' + 1 < tail.length + 1) := by simp [count, hneB] at hcard; omega
    have hblt0 : Nat.blt (b' + 1) (tail.length + 1) = false := by
      cases e : Nat.blt (b' + 1) (tail.length + 1); rfl; exact (hc0 (blt_lt e)).elim
    have hff : Nat.beq (Nat.land Matrix.sparseTarget (Nat.lor (Matrix.combineOr tail) (mask mode z))) Matrix.sparseTarget = true := by
      apply hcut; intro v j hv hj; simpa [flagsMask, reserve, lor_eq] using hcov_all v j hv hj
    refine ⟨⟨insertPair (z, mask mode z) tail, b', inv⟩, ?_, by dsimp only [ChildItem.toState]; rw [child_ff, map_bank_fst]⟩
    apply optCons_head_of; rw [hblt0, hff]; rfl
  · have hc1 : ¬ (b' + 1 < tail.length + 2) := by simp [count, hneB] at hcard; omega
    have hblt1 : Nat.blt (b' + 1) (tail.length + 2) = false := by
      cases e : Nat.blt (b' + 1) (tail.length + 2); rfl; exact (hc1 (blt_lt e)).elim
    have hst1 : Nat.beq (Nat.land Matrix.sparseTarget (Nat.lor (Nat.lor (Matrix.combineOr tail) (mask mode z)) (mask mode b))) Matrix.sparseTarget = true := by
      apply hcut; intro v j hv hj; simpa [flagsMask, reserve, lor_eq] using hcov_all v j hv hj
    refine ⟨⟨insertPair (z, mask mode z) (dropKey a ds), b', inv⟩, ?_, by dsimp only [ChildItem.toState]; rw [child_ft, map_bank_fst]⟩
    apply optCons_tail; apply optCons_head_of; rw [hblt1, hst1]; simp
  · have hc2 : ¬ (b' + 1 < tail.length + 2) := by simp [count, hneB] at hcard; omega
    have hblt2 : Nat.blt (b' + 1) (tail.length + 2) = false := by
      cases e : Nat.blt (b' + 1) (tail.length + 2); rfl; exact (hc2 (blt_lt e)).elim
    have hst2 : Nat.beq (Nat.land Matrix.sparseTarget (Nat.lor (Nat.lor (Matrix.combineOr tail) (mask mode z)) (mask mode a))) Matrix.sparseTarget = true := by
      apply hcut; intro v j hv hj; simpa [flagsMask, reserve, lor_eq] using hcov_all v j hv hj
    refine ⟨⟨insertPair (z, mask mode z) (dropKey b ds), b', inv⟩, ?_, by dsimp only [ChildItem.toState]; rw [child_tf, map_bank_fst]⟩
    apply optCons_tail; apply optCons_tail; apply optCons_head_of; rw [hblt2, hst2]; simp
  · have hc3 : ¬ (b' + 1 < tail.length + 3) := by simp [count, hneB] at hcard; omega
    have hblt3 : Nat.blt (b' + 1) (tail.length + 3) = false := by
      cases e : Nat.blt (b' + 1) (tail.length + 3); rfl; exact (hc3 (blt_lt e)).elim
    have hst3 : Nat.beq (Nat.land Matrix.sparseTarget (Nat.lor (Nat.lor (Nat.lor (Matrix.combineOr tail) (mask mode z)) (mask mode a)) (mask mode b))) Matrix.sparseTarget = true := by
      apply hcut; intro v j hv hj; simpa [flagsMask, reserve, lor_eq] using hcov_all v j hv hj
    refine ⟨⟨insertPair (z, mask mode z) ds, b', inv⟩, ?_, by dsimp only [ChildItem.toState]; rw [child_tt, map_bank_fst]⟩
    apply optCons_tail; apply optCons_tail; apply optCons_tail; apply optCons_head_of; rw [hblt3, hst3]; simp
theorem retainFast {s t : State} (hnd : s.words.Nodup)
    (member : t ∈ SixInputPrefix.children full s) (pos : Possible full target t) :
    ∃ c ∈ childrenFast s, c.toState = t := by
  have hdsF : (mkEntries s.words).map (fun e => (e.w, e.mf)) = bank false s.words := dsFalse_eq_bank s.words
  have hdsT : (mkEntries s.words).map (fun e => (e.w, Nat.xor e.rw (Nat.land e.rw e.cw))) = bank true s.words := dsTrue_eq_bank s.words
  rcases List.mem_append.mp member with un | bi
  · by_cases zero : s.inv = 0
    · simpa [zero] using un
    simp only [zero, ite_false] at un
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp un
    obtain ⟨a, ha, h⟩ := List.mem_flatMap.mp hl
    by_cases al : allowed full s.words (inverter full a) = true
    · simp only [al, ite_true] at h
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp h
      have hf : inverter full a ∉ s.words := fresh_allowed al
      have halF : allowedFast s.words (inverter full a) = true := by rw [allowedFast_eq]; exact al
      have hinv_bf : Nat.beq s.inv 0 = false := by
        cases e : Nat.beq s.inv 0; rfl; exact (zero (nbeq_eq e)).elim
      cases hu : Nat.beq (s.inv - 1) 0
      · have hmode_u : ((s.inv - 1) == 0) = false := hu
        have hall : Nat.beq (Nat.land Matrix.sparseTarget (Matrix.combineOr (bank false s.words))) Matrix.sparseTarget = true := by
          cases e : Nat.beq (Nat.land Matrix.sparseTarget (Matrix.combineOr (bank false s.words))) Matrix.sparseTarget
          · exfalso
            have hne_st : ((Matrix.sparseTarget &&& Matrix.combineOr (bank false s.words)) != Matrix.sparseTarget) = true := by
              rw [bne_iff_ne]; intro eq; rw [land_eq] at e; rw [eq_nbeq eq] at e; exact Bool.noConfusion e
            have hcov : ∀ v j, v ∈ child s.words (inverter full a) a a k k → (mask false v).testBit j = true →
                (Matrix.combineOr (bank false s.words)).testBit j = true := by
              intro v j hv hj
              rcases memChild.mp hv with rfl | ⟨hvw, _, _⟩
              · rw [mask_false_inverter] at hj; exact Matrix.combineOr_mem (bank_mem_fast false ha) hj
              · exact Matrix.combineOr_mem (bank_mem_fast false hvw) hj
            exact Matrix.cutsSound (s := ⟨child s.words (inverter full a) a a k k, s.bin, s.inv - 1⟩) (by rw [hmode_u]; exact maskCut hcov hne_st) pos
          · rfl
        have htail_len : (dropKey a (bank false s.words)).length + 1 = (bank false s.words).length :=
          length_dropKey_add_one (by rw [map_bank_fst]; exact hnd) (by rw [map_bank_fst]; exact ha)
        have hcard : (child s.words (inverter full a) a a k k).toFinset.card = count (dropKey a (bank false s.words)).length a a k k := by
          have hr : dropKey a (bank false s.words) = rest (bank false s.words) a a := by
            rw [dropKey_eq_filter, rest]; congr 1; funext p; simp
          rw [hr]; exact childSize hnd ha ha hf k k false
        have hle : (child s.words (inverter full a) a a k k).toFinset.card ≤ s.bin + 1 := possibleCard pos
        cases k
        · have hc0 : ¬ (s.bin + 1 < (bank false s.words).length) := by simp [count] at hcard; omega
          have hblt0 : Nat.blt (s.bin + 1) (bank false s.words).length = false := by
            cases e : Nat.blt (s.bin + 1) (bank false s.words).length; rfl; exact (hc0 (blt_lt e)).elim
          refine ⟨⟨insertPair (inverter full a, Nat.xor (Matrix.rows a) (Matrix.cols a)) (dropKey a (bank false s.words)), s.bin, s.inv - 1⟩, ?_, ?_⟩
          · unfold childrenFast; dsimp only
            apply List.mem_append_left
            rw [hinv_bf, if_neg (by decide), hu, if_neg (by decide), hdsF, hall, Bool.not_true, if_neg (by decide)]
            apply List.mem_flatMap.mpr
            refine ⟨⟨a, Matrix.rows a, Matrix.cols a, Nat.xor (Matrix.rows a) (Matrix.cols a)⟩, mkEntries_mem ha, ?_⟩
            dsimp only
            rw [halF, if_pos rfl]
            exact optCons_head_of hblt0
          · dsimp only [ChildItem.toState]; rw [child_u_ff, map_bank_fst]
        · have hc1 : ¬ (s.bin + 1 < (bank false s.words).length + 1) := by simp [count] at hcard; omega
          have hblt1 : Nat.blt (s.bin + 1) ((bank false s.words).length + 1) = false := by
            cases e : Nat.blt (s.bin + 1) ((bank false s.words).length + 1); rfl; exact (hc1 (blt_lt e)).elim
          refine ⟨⟨insertPair (inverter full a, Nat.xor (Matrix.rows a) (Matrix.cols a)) (bank false s.words), s.bin, s.inv - 1⟩, ?_, ?_⟩
          · unfold childrenFast; dsimp only
            apply List.mem_append_left
            rw [hinv_bf, if_neg (by decide), hu, if_neg (by decide), hdsF, hall, Bool.not_true, if_neg (by decide)]
            apply List.mem_flatMap.mpr
            refine ⟨⟨a, Matrix.rows a, Matrix.cols a, Nat.xor (Matrix.rows a) (Matrix.cols a)⟩, mkEntries_mem ha, ?_⟩
            dsimp only
            rw [halF, if_pos rfl]
            apply optCons_tail; exact optCons_head_of hblt1
          · dsimp only [ChildItem.toState]; rw [child_u_tt, map_bank_fst]
      · have hu0 : s.inv - 1 = 0 := nbeq_eq hu
        have hmode_u : ((s.inv - 1) == 0) = true := hu
        let tail := dropKey a (bank true s.words)
        let base := Matrix.combineOr tail
        have htail_rest : tail = rest (bank true s.words) a a := by
          dsimp only [tail]; rw [dropKey_eq_filter, rest]; congr 1; funext p; simp
        have hcut_u (M : Nat) (hcov : ∀ v j, v ∈ child s.words (inverter full a) a a k k → (mask true v).testBit j = true → M.testBit j = true) :
            Nat.beq (Nat.land Matrix.sparseTarget M) Matrix.sparseTarget = true := by
          cases e : Nat.beq (Nat.land Matrix.sparseTarget M) Matrix.sparseTarget
          · exfalso
            have hne_st : ((Matrix.sparseTarget &&& M) != Matrix.sparseTarget) = true := by
              rw [bne_iff_ne]; intro eq; rw [land_eq] at e; rw [eq_nbeq eq] at e; exact Bool.noConfusion e
            exact Matrix.cutsSound (s := ⟨child s.words (inverter full a) a a k k, s.bin, s.inv - 1⟩) (by rw [hmode_u]; exact maskCut hcov hne_st) pos
          · rfl
        have hcov_early : Nat.beq (Nat.land Matrix.sparseTarget (Nat.lor base (Nat.xor (Matrix.rows a) (Matrix.cols a)))) Matrix.sparseTarget = true := by
          apply hcut_u
          intro v j hv hj
          rw [lor_eq, Nat.testBit_or, Bool.or_eq_true_iff]
          rcases memChild.mp hv with rfl | ⟨hvw, _, _⟩
          · right
            have h1 : (mask true a ||| mask true (inverter full a)).testBit j = true := by rw [Nat.testBit_or, hj, Bool.or_true]
            rw [mask_true_or_inv] at h1
            simpa [mask, failureMask, xor_eq] using h1
          · by_cases ea : v = a
            · right
              subst v
              have h1 : (mask true a ||| mask true (inverter full a)).testBit j = true := by rw [Nat.testBit_or, hj, Bool.true_or]
              rw [mask_true_or_inv] at h1
              simpa [mask, failureMask, xor_eq] using h1
            · left
              exact Matrix.combineOr_mem (by rw [htail_rest]; exact List.mem_filter.mpr ⟨bank_mem_fast true hvw, by simp [ea]⟩) hj
        have hcard : (child s.words (inverter full a) a a k k).toFinset.card = count tail.length a a k k := by
          rw [htail_rest]; exact childSize hnd ha ha hf k k true
        have hle : (child s.words (inverter full a) a a k k).toFinset.card ≤ s.bin + 1 := possibleCard pos
        have hzm_eq : Nat.xor (Matrix.cols a) (Nat.land (Matrix.rows a) (Matrix.cols a)) = mask true (inverter full a) :=
          (mask_true_inverter a).symm
        cases k
        · have hc0 : ¬ (s.bin + 1 < tail.length + 1) := by simp [count] at hcard; omega
          have hblt0 : Nat.blt (s.bin + 1) (tail.length + 1) = false := by
            cases e : Nat.blt (s.bin + 1) (tail.length + 1); rfl; exact (hc0 (blt_lt e)).elim
          have hcov0 : Nat.beq (Nat.land Matrix.sparseTarget (Nat.lor base (Nat.xor (Matrix.cols a) (Nat.land (Matrix.rows a) (Matrix.cols a))))) Matrix.sparseTarget = true := by
            apply hcut_u
            intro v j hv hj
            rw [lor_eq, Nat.testBit_or, Bool.or_eq_true_iff]
            rcases memChild.mp hv with rfl | ⟨hvw, sa, _⟩
            · right; rw [hzm_eq]; exact hj
            · left
              have hne : v ≠ a := sa.resolve_right (by decide)
              exact Matrix.combineOr_mem (by rw [htail_rest]; exact List.mem_filter.mpr ⟨bank_mem_fast true hvw, by simp [hne]⟩) hj
          refine ⟨⟨insertPair (inverter full a, Nat.xor (Matrix.cols a) (Nat.land (Matrix.rows a) (Matrix.cols a))) tail, s.bin, 0⟩, ?_, ?_⟩
          · dsimp only [base, tail] at hcov_early hblt0 hcov0
            unfold childrenFast; dsimp only
            apply List.mem_append_left
            rw [hinv_bf, if_neg (by decide), hu, if_pos rfl, hdsT]
            apply List.mem_flatMap.mpr
            refine ⟨⟨a, Matrix.rows a, Matrix.cols a, Nat.xor (Matrix.rows a) (Matrix.cols a)⟩, mkEntries_mem ha, ?_⟩
            dsimp only
            rw [halF, if_pos rfl, hcov_early, Bool.not_true, if_neg (by decide)]
            apply optCons_head_of; rw [hblt0, hcov0]; rfl
          · dsimp only [ChildItem.toState]; rw [hu0, child_u_ff, map_bank_fst]
        · have hc1 : ¬ (s.bin + 1 < tail.length + 2) := by simp [count] at hcard; omega
          have hblt1 : Nat.blt (s.bin + 1) (tail.length + 2) = false := by
            cases e : Nat.blt (s.bin + 1) (tail.length + 2); rfl; exact (hc1 (blt_lt e)).elim
          refine ⟨⟨insertPair (inverter full a, Nat.xor (Matrix.cols a) (Nat.land (Matrix.rows a) (Matrix.cols a))) (bank true s.words), s.bin, 0⟩, ?_, ?_⟩
          · dsimp only [base, tail] at hcov_early hblt1
            unfold childrenFast; dsimp only
            apply List.mem_append_left
            rw [hinv_bf, if_neg (by decide), hu, if_pos rfl, hdsT]
            apply List.mem_flatMap.mpr
            refine ⟨⟨a, Matrix.rows a, Matrix.cols a, Nat.xor (Matrix.rows a) (Matrix.cols a)⟩, mkEntries_mem ha, ?_⟩
            dsimp only
            rw [halF, if_pos rfl, hcov_early, Bool.not_true, if_neg (by decide)]
            apply optCons_tail; exact optCons_head_of hblt1
          · dsimp only [ChildItem.toState]; rw [hu0, child_u_tt, map_bank_fst]
    · simp [al] at h
  · by_cases zero : s.bin = 0
    · simpa [zero] using bi
    simp only [zero, ite_false] at bi
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp bi
    obtain ⟨a, ha, h⟩ := List.mem_flatMap.mp hl
    obtain ⟨b, hb, h⟩ := List.mem_flatMap.mp h
    by_cases ord : b < a
    · simp only [ord, ite_true] at h
      obtain ⟨op, _, h⟩ := List.mem_flatMap.mp h
      by_cases al : allowed full s.words (gateOut full op a b) = true
      · simp only [al, ite_true] at h
        obtain ⟨ka, _, h⟩ := List.mem_flatMap.mp h
        obtain ⟨kb, _, rfl⟩ := List.mem_map.mp h
        have hf : gateOut full op a b ∉ s.words := fresh_allowed al
        have halF : allowedFast s.words (gateOut full op a b) = true := by rw [allowedFast_eq]; exact al
        have hbin_bf : Nat.beq s.bin 0 = false := by
          cases e : Nat.beq s.bin 0; rfl; exact (zero (nbeq_eq e)).elim
        have hord_bt : Nat.blt b a = true := lt_blt ord
        obtain ⟨c, hc_mem, hc_st⟩ := emit_binary hnd ha hb ord hf pos
        refine ⟨c, ?_, hc_st⟩
        unfold childrenFast; dsimp only
        apply List.mem_append_right
        rw [hbin_bf, if_neg (by decide)]
        apply List.mem_flatMap.mpr
        refine ⟨⟨a, Matrix.rows a, Matrix.cols a, Nat.xor (Matrix.rows a) (Matrix.cols a)⟩, mkEntries_mem ha, ?_⟩
        apply List.mem_flatMap.mpr
        refine ⟨⟨b, Matrix.rows b, Matrix.cols b, Nat.xor (Matrix.rows b) (Matrix.cols b)⟩, mkEntries_mem hb, ?_⟩
        dsimp only
        rw [hord_bt, if_pos rfl]
        cases hinv0 : Nat.beq s.inv 0
        · simp only [hinv0, Bool.false_eq_true, ite_false, hdsF] at hc_mem ⊢
          cases op
          · apply List.mem_append_left
            rw [halF, if_pos rfl]
            have hzm : Nat.xor (Nat.lor (Matrix.rows a) (Matrix.rows b)) (Nat.lor (Matrix.cols a) (Matrix.cols b)) = mask false (gateOut full false a b) := by
              rw [mask, rows_gateOut false a b, cols_gateOut false a b]; simp [failureMask, xor_eq]
            have ham : Nat.xor (Matrix.rows a) (Matrix.cols a) = mask false a := rfl
            have hbm : Nat.xor (Matrix.rows b) (Matrix.cols b) = mask false b := rfl
            rw [hzm, ham, hbm]; exact hc_mem
          · apply List.mem_append_right
            rw [halF, if_pos rfl]
            have hzm : Nat.xor (Nat.land (Matrix.rows a) (Matrix.rows b)) (Nat.land (Matrix.cols a) (Matrix.cols b)) = mask false (gateOut full true a b) := by
              rw [mask, rows_gateOut true a b, cols_gateOut true a b]; simp [failureMask, xor_eq]
            have ham : Nat.xor (Matrix.rows a) (Matrix.cols a) = mask false a := rfl
            have hbm : Nat.xor (Matrix.rows b) (Matrix.cols b) = mask false b := rfl
            rw [hzm, ham, hbm]; exact hc_mem
        · simp only [hinv0, ite_true, hdsT] at hc_mem ⊢
          cases op
          · apply List.mem_append_left
            rw [halF, if_pos rfl]
            have hzm : Nat.xor (Nat.lor (Matrix.rows a) (Matrix.rows b)) (Nat.land (Nat.lor (Matrix.rows a) (Matrix.rows b)) (Nat.lor (Matrix.cols a) (Matrix.cols b))) = mask true (gateOut full false a b) := by
              rw [mask, rows_gateOut false a b, cols_gateOut false a b]; simp [failureMask, xor_eq, land_eq]
            have ham : Nat.xor (Matrix.rows a) (Nat.land (Matrix.rows a) (Matrix.cols a)) = mask true a := rfl
            have hbm : Nat.xor (Matrix.rows b) (Nat.land (Matrix.rows b) (Matrix.cols b)) = mask true b := rfl
            rw [hzm, ham, hbm]; exact hc_mem
          · apply List.mem_append_right
            rw [halF, if_pos rfl]
            have hzm : Nat.xor (Nat.land (Matrix.rows a) (Matrix.rows b)) (Nat.land (Nat.land (Matrix.rows a) (Matrix.rows b)) (Nat.land (Matrix.cols a) (Matrix.cols b))) = mask true (gateOut full true a b) := by
              rw [mask, rows_gateOut true a b, cols_gateOut true a b]; simp [failureMask, xor_eq, land_eq]
            have ham : Nat.xor (Matrix.rows a) (Nat.land (Matrix.rows a) (Matrix.cols a)) = mask true a := rfl
            have hbm : Nat.xor (Matrix.rows b) (Nat.land (Matrix.rows b) (Matrix.cols b)) = mask true b := rfl
            rw [hzm, ham, hbm]; exact hc_mem
      · simp [al] at h
    · simp [ord] at h
theorem completeFast {s : State} (hnd : s.words.Nodup) (pos : Possible full target s) :
    doneAt target s = true ∨ ∃ c ∈ childrenFast s, Possible full target c.toState := by
  rcases completeStep pos with done | ⟨t, h, p⟩
  · exact Or.inl done
  · obtain ⟨c, hc, rfl⟩ := retainFast hnd h p
    exact Or.inr ⟨c, hc, p⟩
end MorningSuffix.Fused
namespace SixInputCompact
open SixInputPrefix MorningSuffix Petersen1887.LiveSensitivity
inductive Tree4 where
  | e : Tree4
  | l (v : Nat) : Tree4
  | n (c0 c1 c2 c3 : Tree4) : Tree4
def Tree4.getD (d : Nat) : Tree4 → Nat → Nat
  | .e, _ => d
  | .l v, _ => v
  | .n c0 c1 c2 c3, i =>
    let q := Nat.shiftRight i 2
    if Nat.beq (Nat.land i 2) 0 then
      if Nat.beq (Nat.land i 1) 0 then c0.getD d q else c1.getD d q
    else
      if Nat.beq (Nat.land i 1) 0 then c2.getD d q else c3.getD d q
def pow2 : Nat → Nat
  | 0 => 1
  | n + 1 => let p := pow2 n; Nat.add p p
theorem pow2_eq (n : Nat) : pow2 n = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change pow2 n + pow2 n = 2 ^ (n + 1)
    rw [ih, pow_succ]
    omega
def extractRows : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, v => Nat.land v 63 :: extractRows k (Nat.shiftRight v 6)
def rowLePairs (ds : List (Nat × Nat)) (r q : Nat) : Bool :=
  ds.all (fun p => !p.1.testBit r || p.1.testBit q)
def chainPairs (ds : List (Nat × Nat)) (r : Nat) : List Nat → Bool
  | [] => Nat.blt r 64
  | q :: xs => Nat.blt r 64 && rowLePairs ds r q && chainPairs ds q xs
theorem chainPairs_sound {ds : List (Nat × Nat)} {r : Nat} {xs : List Nat}
    (ok : chainPairs ds r xs = true) : chainB full (ds.map Prod.fst) r xs = true := by
  induction xs generalizing r with
  | nil =>
    simp only [chainB]
    rw [show full = 2^64 - 1 by decide, Nat.testBit_two_pow_sub_one]
    simp [blt_lt ok]
  | cons q xs ih =>
    simp only [chainPairs, Bool.and_eq_true_iff] at ok
    simp only [chainB, Bool.and_eq_true_iff]
    refine ⟨⟨?_, ?_⟩, ih ok.2⟩
    · rw [show full = 2^64 - 1 by decide, Nat.testBit_two_pow_sub_one]
      simp [blt_lt ok.1.1]
    · apply List.all_eq_true.mpr
      intro w hw
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hw
      exact List.all_eq_true.mp ok.1.2 p hp
def packedHint (c : Fused.ChildItem) (code : Nat) : Bool :=
  let kind := Nat.land code 3
  let payload := Nat.shiftRight code 2
  if Nat.beq kind 1 then
    let ds' := if Nat.beq c.inv 0 then Matrix.difTable (c.ds.map Prod.fst) else c.ds
    Matrix.matrixCliqueFast ds' payload c.bin
  else if Nat.beq kind 3 then
    let ds' := if Nat.beq c.inv 0 then Matrix.difTable (c.ds.map Prod.fst) else c.ds
    Matrix.binateCliqueFast ds' payload c.bin
  else
    let p := pow2 c.inv
    let rs := extractRows (p + p) payload
    chainPairs c.ds (rs.headD 0) rs.tail && Nat.ble p (successiveDrops target (rs.headD 0) rs.tail)
theorem packedHint_sound {c : Fused.ChildItem} {code : Nat}
    (hnd : (c.ds.map Prod.fst).Nodup)
    (hval : c.inv ≠ 0 → ∀ p ∈ c.ds, p.2 = Matrix.rows p.1 ^^^ Matrix.cols p.1)
    (pass : packedHint c code = true) : ¬Possible full target c.toState := by
  unfold packedHint at pass
  dsimp only at pass
  split at pass
  · cases hi : Nat.beq c.inv 0
    · simp only [hi, Bool.false_eq_true, ite_false] at pass
      have hne : c.inv ≠ 0 := fun e => by rw [eq_nbeq e] at hi; exact Bool.noConfusion hi
      exact Matrix.matrixCliqueFast_sound (inv := c.inv) hnd (hval hne) pass
    · simp only [hi, ite_true] at pass
      have h := Matrix.matrixCliqueFast_sound (inv := c.inv)
        (by rw [Matrix.difTable_map_fst]; exact hnd) (Matrix.difTable_val _) pass
      simpa only [Matrix.difTable_map_fst, Fused.ChildItem.toState] using h
  · split at pass
    · cases hi : Nat.beq c.inv 0
      · simp only [hi, Bool.false_eq_true, ite_false] at pass
        have hne : c.inv ≠ 0 := fun e => by rw [eq_nbeq e] at hi; exact Bool.noConfusion hi
        exact Matrix.binateCliqueFast_sound (inv := c.inv) hnd (hval hne) pass
      · simp only [hi, ite_true] at pass
        have h := Matrix.binateCliqueFast_sound (inv := c.inv)
          (by rw [Matrix.difTable_map_fst]; exact hnd) (Matrix.difTable_val _) pass
        simpa only [Matrix.difTable_map_fst, Fused.ChildItem.toState] using h
    · rintro ⟨b, u, _, ufit, run⟩
      obtain ⟨chain, high⟩ := Bool.and_eq_true_iff.mp pass
      have lo := ble_le high
      have hi := checked_chain_bound run (chainPairs_sound chain)
      rw [pow2_eq] at lo hi
      dsimp only [Fused.ChildItem.toState] at ufit
      have le : 2 ^ u ≤ 2 ^ c.inv := Nat.pow_le_pow_right (by decide) ufit
      omega
def eqWordsPairs : List (Nat × Nat) → List Nat → Bool
  | [], [] => true
  | p :: ps, w :: ws => Nat.beq p.1 w && eqWordsPairs ps ws
  | _, _ => false
theorem eqWordsPairs_eq {ds : List (Nat × Nat)} {ws : List Nat}
    (h : eqWordsPairs ds ws = true) : ds.map Prod.fst = ws := by
  induction ds generalizing ws with
  | nil =>
    cases ws with
    | nil => rfl
    | cons _ _ => simp [eqWordsPairs] at h
  | cons p ps ih =>
    cases ws with
    | nil => simp [eqWordsPairs] at h
    | cons w ws =>
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
      rw [List.map_cons, nbeq_eq h1, ih h2]
def eqStateItem (c : Fused.ChildItem) (s : State) : Bool :=
  Nat.beq c.bin s.bin && Nat.beq c.inv s.inv && eqWordsPairs c.ds s.words
theorem eqStateItem_eq {c : Fused.ChildItem} {s : State}
    (h : eqStateItem c s = true) : c.toState = s := by
  unfold eqStateItem at h
  obtain ⟨hbi, hw⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hb, hi⟩ := Bool.and_eq_true_iff.mp hbi
  rcases s with ⟨sw, sb, si⟩
  dsimp only [Fused.ChildItem.toState]
  rw [nbeq_eq hb, nbeq_eq hi, eqWordsPairs_eq hw]
def edges (book : Tree4) (next : Nat → Option State) : List Fused.ChildItem → Nat → Bool
  | [], _ => true
  | c :: cs, s =>
    let code := Nat.land s 1023
    let tail := Nat.shiftRight s 10
    if Nat.blt code 772 then
      (match next code with
       | none => false
       | some u => eqStateItem c u) && edges book next cs tail
    else
      packedHint c (book.getD 0 (code - 772)) && edges book next cs tail
theorem edges_sound {book next cs s}
    (later : ∀ i t, next i = some t → ¬Possible full target t)
    (valid : ∀ c ∈ cs, (c.ds.map Prod.fst).Nodup ∧ (c.inv ≠ 0 → ∀ p ∈ c.ds, p.2 = Matrix.rows p.1 ^^^ Matrix.cols p.1))
    (ok : edges book next cs s = true) : ∀ c ∈ cs, ¬Possible full target c.toState := by
  induction cs generalizing s with
  | nil => simp
  | cons c cs ih =>
    simp only [edges] at ok
    split at ok
    · obtain ⟨found, rest⟩ := Bool.and_eq_true_iff.mp ok
      intro z hz
      rcases List.mem_cons.mp hz with rfl | tail
      · rw [land_eq] at found
        cases hn : next (s &&& 1023) with
        | none => simp [hn] at found
        | some u =>
          rw [hn] at found
          dsimp only at found
          rw [eqStateItem_eq found]
          exact later _ _ hn
      · exact ih (fun x hx => valid x (List.mem_cons_of_mem _ hx)) rest _ tail
    · obtain ⟨cut, rest⟩ := Bool.and_eq_true_iff.mp ok
      intro z hz
      rcases List.mem_cons.mp hz with rfl | tail
      · have hv := valid z List.mem_cons_self
        exact packedHint_sound hv.1 hv.2 cut
      · exact ih (fun x hx => valid x (List.mem_cons_of_mem _ hx)) rest _ tail
def rowOK (book : Tree4) (next : Nat → Option State) (s : State) (data : Nat) : Bool :=
  !doneAt target s && strictSorted s.words && edges book next (Fused.childrenFast s) data
theorem rowOK_sound {book next s data}
    (past : ∀ i t, next i = some t → ¬Possible full target t)
    (ok : rowOK book next s data = true) : ¬Possible full target s := by
  unfold rowOK at ok
  obtain ⟨hds, steps⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨fresh, hss⟩ := Bool.and_eq_true_iff.mp hds
  have hnd := strictSorted_nodup hss
  intro run
  rcases Fused.completeFast hnd run with terminal | ⟨c, mem, r⟩
  · simp [terminal] at fresh
  · exact edges_sound past (Fused.childrenFast_valid hnd) steps c mem r
def wordsForMask : List Nat → Nat → List Nat
  | [], _ => []
  | w :: ws, m =>
    if Nat.beq (Nat.land m 1) 1 then w :: wordsForMask ws (Nat.shiftRight m 1)
    else wordsForMask ws (Nat.shiftRight m 1)
def extras (dict : Tree4) : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, v =>
    if Nat.beq v 0 then []
    else dict.getD 0 ((Nat.land v 511) - 1) :: extras dict k (Nat.shiftRight v 9)
def decodeState (dict : Tree4) (total code : Nat) : State :=
  let u := Nat.land code 7
  let xs := wordsForMask roots (Nat.land (Nat.shiftRight code 3) 63) ++ extras dict 6 (Nat.shiftRight code 9)
  ⟨xs.foldr insertWord [], total - u, u⟩
def SafeN (bank : Nat → Option State) (first len : Nat) :=
  ∀ i, first ≤ i → i < first + len → ∀ t, bank i = some t → ¬Possible full target t
theorem appendSafe {bank start a b} (x : SafeN bank start a) (y : SafeN bank (start + a) b) : SafeN bank start (a + b) := by
  intro i lo hi
  by_cases cut : i < start + a
  · exact x i lo cut
  · exact y i (by omega) (by omega)
theorem noNext (i : Nat) (t : State) (h : (none : Option State) = some t) : ¬Possible full target t := by contradiction
def treeBank (dict : Tree4) (total n : Nat) (codes : Tree4) (i : Nat) : Option State :=
  if Nat.blt i n then some (decodeState dict total (codes.getD 0 i)) else none
def chunk (book : Tree4) (bank next : Nat → Option State) : Nat → Nat → List Nat → Bool
  | _, 0, [] => true
  | start, len + 1, row :: rows =>
    match bank start with
    | none => false
    | some s => rowOK book next s row && chunk book bank next (start + 1) len rows
  | _, _, _ => false
theorem chunkSafe {book bank next len start rows}
    (later : ∀ i t, next i = some t → ¬Possible full target t)
    (pass : chunk book bank next start len rows = true) : SafeN bank start len := by
  induction len generalizing start rows with
  | zero => intro i lo hi; omega
  | succ n ih =>
    cases rows with
    | nil => simp [chunk] at pass
    | cons row rest =>
      cases e : bank start with
      | none => simp [chunk, e] at pass
      | some t =>
        obtain ⟨ok, tail⟩ := Bool.and_eq_true_iff.mp (by simpa only [chunk, e] using pass)
        intro i lo hi z get
        by_cases eq : i = start
        · subst i
          rw [e] at get
          exact Option.some.inj get ▸ rowOK_sound later ok
        · exact ih tail _ (by omega) (by omega) _ get
theorem treeAfter {dict total n codes} (safe : SafeN (treeBank dict total n codes) 0 n) :
    ∀ i t, treeBank dict total n codes i = some t → ¬Possible full target t := by
  intro i t get
  by_cases h : i < n
  · exact safe i (Nat.zero_le i) (by omega) _ get
  · have hb : Nat.blt i n = false := by
      cases e : Nat.blt i n
      · rfl
      · exact (h (blt_lt e)).elim
    simp [treeBank, hb] at get
end SixInputCompact

end Core

open Core Core.SixInputPrefix Core.SixInputCompact
namespace ExactFront
section Trees
open Tree4
def book : Tree4 := (n (n (n (n (l 0x13) (l 0x15) (l 0xb1) e) (n (l 0x1b) (l 0x205) (l 0x3df3490) e) (n (l 0x2208610) (l 0x1443080) (l 0x3d71400) e) (n (l 0xb3) (l 0x4d) e e)) (n (n (l 0xf) (l 0x169) (l 0x155) e) (n (l 0x1d71410) (l 0x123) (l 0xe3) e) (n (l 0x60a280) (l 0xb9) (l 0x75) e) (n (l 0xab) (l 0xa1) e e)) (n (n (l 0x17) (l 0x111) (l 0x285) e) (n (l 0x33) (l 0x281) (l 0x1c1) e) (n (l 0x2282820) (l 0x3a2c904) (l 0x163) e) (n (l 0x9b) (l 0x89) e e)) (n (n (l 0x1d71400) (l 0x87) (l 0x50492c) e) (n (l 0x93) (l 0x3871410) (l 0x738600) e) (n (l 0x109) (l 0x129) e e) (n (l 0xd) (l 0x9228b0) e e))) (n (n (n (l 0x63) (l 0x25) (l 0x8d) e) (n (l 0x47) (l 0x35) (l 0x3df3860) e) (n (l 0x611440) (l 0x1d3c70c) (l 0x39) e) (n (l 0x149) (l 0x191) e e)) (n (n (l 0x43) (l 0x2183040) (l 0x1d1) e) (n (l 0x904510) (l 0x19) (l 0xf1) e) (n (l 0x37) (l 0x291) (l 0xd5) e) (n (l 0x3b) (l 0x131) e e)) (n (n (l 0xa3) (l 0x2104510) (l 0x3a38d30) e) (n (l 0x8b) (l 0x230c610) (l 0x251) e) (n (l 0x57) (l 0x115) (l 0x421) e) (n (l 0x2883040) (l 0xc1) e e)) (n (n (l 0x7) (l 0x141) (l 0x510638) e) (n (l 0x27) (l 0xcb) (l 0x1d71440) e) (n (l 0x2aba690) (l 0x2690504) e e) (n (l 0x73) (l 0x373cd30) e e))) (n (n (n (l 0x23) (l 0x145) (l 0x99) e) (n (l 0x53) (l 0x1f) (l 0x69) e) (n (l 0x2a2c904) (l 0x29) (l 0x49) e) (n (l 0x2282104) (l 0x55) e e)) (n (n (l 0x4b) (l 0x2aae30c) (l 0x221) e) (n (l 0x2f) (l 0x2d) (l 0x139) e) (n (l 0xd3c70c) (l 0x2a28600) (l 0xd9) e) (n (l 0x2a38d30) (l 0x273cd30) e e)) (n (n (l 0xb) (l 0x151) (l 0xe5) e) (n (l 0x504920) (l 0x95) (l 0x2a1) e) (n (l 0x3860904) (l 0x171) (l 0x2df3860) e) (n (l 0x211) (l 0xd1) e e)) (n (n (l 0x610504) (l 0x143) (l 0x230c904) e) (n (l 0x103) (l 0x119) (l 0x3082104) e) (n (l 0xd3) (l 0x2a28904) e e) (n (l 0xd71440) (l 0x3a3cd30) e e))) (n (n (n (l 0xc3) (l 0x105) (l 0xc5) e) (n (l 0x5b) (l 0x34b2820) (l 0x91) e) (n (l 0x73cd30) (l 0xb5) (l 0x65) e) (n (l 0x67) (l 0x85) e e)) (n (n (l 0x83) (l 0xa9) (l 0x229) e) (n (l 0x510608) (l 0x165) (l 0x161) e) (n (l 0x4f) (l 0x289) (l 0xe1) e) (n (l 0x173cd30) (l 0x3041410) e e)) (n (n (l 0x2db2820) (l 0x26b2820) (l 0x121) e) (n (l 0x2b) (l 0xe9) (l 0x501) e) (n (l 0x183) (l 0x45) e e) (n (l 0x2882208) (l 0x181) e e)) (n (n (l 0x6b) (l 0xc9) (l 0x2a2a200) e) (n (l 0x1410504) (l 0x1410608) (l 0x3490504) e) (n (l 0x209) (l 0x2db2880) e e) (n (l 0xa5) (l 0x59) e e))))
def extraWords : Tree4 := (n (n (n (n (n (l 0xfffffffff0f0f0f0) (l 0xcceecceecceeccee) e e) (l 0xaaffaaaaaaffaaaa) (l 0x5ff05ff00000000) (l 0xffc0ffc0ffc0ffc0)) (n (n (l 0x3333333333333333) (l 0xff00ff55ff00ff55) e e) (l 0x5555555500000000) (l 0xf8f8f8f8f8f8f8f8) (l 0xfffff0f0fffff0f0)) (n (l 0x5050505050505050) (l 0xff000000ff0000) (l 0x550055005f005f00) (l 0x505555505055555)) (n (l 0xffff0000f0f00000) (l 0x5ff05cc05ff05cc) (l 0xccffcceeccffccee) (l 0x5555555555550000))) (n (n (n (l 0xeeeeeeeeeeeeeeee) (l 0xdddddddd55555555) e e) (l 0xfffffa00fffffa00) (l 0x4444444444444444) (l 0xfff0ff00fff0ff00)) (n (n (l 0xffffeeeeffffeeee) (l 0xffaaaaaaffaaaaaa) e e) (l 0xa0a0a0a0a0a0a0a0) (l 0xfffafffafff0fff0) (l 0xffffffffaaaaaaaa)) (n (l 0xfff0fff0fff0fff) (l 0xaaaaaaaaa0a0a0a0) (l 0x55555555ffffffff) (l 0x1111111110101010)) (n (l 0xf000f000f000f) (l 0xddffddccddffddcc) (l 0xddffccccddffcccc) (l 0x5757575757575757))) (n (n (n (l 0xdddddddddddddddd) (l 0xeeaaeeaaeeaaeeaa) e e) (l 0xf0c0f0c0f0c0f0c0) (l 0x55ff55aa55ff55aa) (l 0xffff04ccffff04cc)) (n (n (l 0x5500550055005500) (l 0xffccffccfcccfccc) e e) (l 0xdd55dd55dd55dd55) (l 0x3ff03ff03ff03ff) (l 0xfffffffff0f00000)) (n (l 0xfaaafaaafaaafaaa) (l 0xffccffccffc0ffc0) (l 0xaaaaaa00aaaaaa00) (l 0x1111111155555555)) (n (l 0xf0f0f0f000000000) (l 0xfaf8faf8faf8faf8) (l 0xfafafafafaf0faf0) (l 0xaa00aa0000000000))) (n (n (n (l 0xffffaaaaffffaaaa) (l 0xeeeeeeeeecececec) e e) (l 0xfafafafaaaaaaaaa) (l 0xddeeddeeddeeddee) (l 0xffffcc00ffffcc00)) (n (n (l 0xffffffff) (l 0xffff5555ffff5555) e e) (l 0xffddffccffddffcc) (l 0x5ff04cc05ff04cc) (l 0x55005500550055)) (n (l 0xcdffcdffcdffcdff) (l 0xffffffccfffcffcc) (l 0xc0c0c0c0c0c0c0c0) (l 0x1313131313131313)) (n (l 0xffffff00fff0ff00) (l 0xfffffeccfffffecc) (l 0xff44ff44ff44ff44) (l 0xaaaaaaffaaaaaaff)))) (n (n (n (n (l 0x5555555555555555) (l 0xd5d5d5d5d5d5d5d5) e e) (l 0xc800c800c800c800) (l 0xa0a0a0a0a0a0a0a) (l 0xffccff00ffccff00)) (n (n (l 0x1111111111111111) (l 0xff00ffffff00ffff) e e) (l 0x555f555f555f555f) (l 0xfc00fc00fc00fc00) (l 0xffffff00ff00ff00)) (n (l 0xffaaffaaffaaffaa) (l 0x5544554455445544) (l 0x55005500ff00ff00) (l 0xfff0f000fff0f00)) (n (l 0x33003300330033) (l 0xf3f0f3f0f3f0f3f) (l 0xddd5ddd5ddd5ddd5) (l 0x555555555555ffff))) (n (n (n (l 0xffccffccffccffcc) (l 0xddffcceeddffccee) e e) (l 0x333300003333) (l 0x5550555055505550) (l 0xfff0fff0ff00ff00)) (n (n (l 0xf0f0f0f) (l 0xffaaff00ffaaff00) e e) (l 0xaa88aa88aa88aa88) (l 0xffff4444ffff4444) (l 0xffffffffc0c0c0c0)) (n (l 0x3300330033003300) (l 0xaaffaaffaaffaaff) (l 0x555555ff555555ff) (l 0x1111111113131313)) (n (l 0xffffffffaa00aa00) (l 0xeaeaeaeaeaeaeaea) (l 0xf0f00000f0f00000) (l 0x5f005f005f005f00))) (n (n (n (l 0xff00ff00ff00ff) (l 0xeeeeaaaaeeeeaaaa) e e) (l 0xfcfcfcfcfcfcfcfc) (l 0xaaaa0000aaaa0000) (l 0xffff8888ffff8888)) (n (n (l 0xccffccffccffccff) (l 0xfff5ff00fff5ff00) e e) (l 0xdddd0000dddd0000) (l 0x4cc04cc04cc04cc) (l 0xffffffffffff0000)) (n (l 0xddddccccddddcccc) (l 0xffffaa00ffffaa00) (l 0xaaaaaaaaaa00aa00) (l 0x1111555511115555)) (n (l 0xffffffaaffffffaa) (l 0xffaaffaaff00ff00) (l 0xff00aa00ff00aa00) (l 0xaa00aa00ffffffff))) (n (n (n (l 0xaa00aa00aa00aa00) (l 0xefffeeeeefffeeee) e e) (l 0xfeccfeccfeccfecc) (l 0xddffddeeddffddee) (l 0xffffccccffff0000)) (n (n (l 0xfafafafaf0f0f0f0) (l 0xffffff00ff55ff00) e e) (l 0xffffccccf0f0c0c0) (l 0x5ff05ff0fff0fff) (l 0x55005555555555)) (n (l 0x505050505050505) (l 0xaa00aa00aa00aa) (l 0xcc44cc44cc44cc44) (l 0x5454545454545454)) (n (l 0xff00ff0fff0fff) (l 0xff000000ff) (l 0xff55ff44ff55ff44) (l 0xaaaaffffaaaaffff)))) (n (n (n (n (l 0xffffccccffffcccc) (l 0xdddd5555dddd5555) e e) (l 0xfffffffffa00fa00) (l 0x1111000011110000) (l 0xffccffccff00ff00)) (n (n (l 0xf0f0f0f0f0f0f0f) (l 0xff50ff50ff50ff50) e e) (l 0x5577557755775577) (l 0xff000000ff000000) (l 0xffffffff00f000f0)) (n (l 0xf0f0f0f00000000) (l 0x5555554455555544) (l 0x5500555555005555) (l 0x1100110011001100)) (n (l 0x5ff05ff00f000f0) (l 0x5555555550505050) (l 0xdddddd00dddddd00) (l 0x55ff00aa55ff00aa))) (n (n (n (l 0xfa00fa00fa00fa00) (l 0xecececececececec) e e) (l 0xccc0ccc0ccc0ccc0) (l 0x5555444455554444) (l 0xfffcfffcfffcfffc)) (n (n (l 0x8888888888888888) (l 0xffaaffaaaaaaaaaa) e e) (l 0xaaa0aaa0aaa0aaa0) (l 0x555500005555) (l 0xffffffffcccccccc)) (n (l 0xddccddccddccddcc) (l 0xccffccccccffcccc) (l 0x55ff000055ff0000) (l 0x1111111115151515)) (n (l 0xf000f000f000f00) (l 0xfa00fa00f000f000) (l 0xf5fff5fff0f0f0f0) (l 0x5f5f5f005f5f5f00))) (n (n (n (l 0xffffff00ffffff00) (l 0xeeeeeeeeaaaaaaaa) e e) (l 0xf0f0f0f0ffffffff) (l 0xaaaaaaaaffffffff) (l 0xffffa0a0ffffa0a0)) (n (n (l 0xdd00dd00dd00dd00) (l 0xffff000055550000) e e) (l 0xfaeafaeafaeafaea) (l 0x50f050f050f050f) (l 0x33003303330333)) (n (l 0x5555000055550000) (l 0xffffff00ffff0000) (l 0xaaffaaff00ff00ff) (l 0x1155115511551155)) (n (l 0xff55ff00ff55ff00) (l 0xffff5500ffff5500) (l 0xff00ff00aa00aa00) (l 0xaaaaaaaa88888888))) (n (n (n (l 0x55ff55ff55ff55ff) (l 0xf5f50000f5f50000) e e) (l 0xffffffffff00ff00) (l 0xeeeeeeeeeaeaeaea) (l 0xffffddccffffddcc)) (n (n (l 0xffff0000ffff) (l 0xffffffff50505050) e e) (l 0xffffccccfcfccccc) (l 0xfff0fcc0fff0fcc) (l 0xff00ff55ff55ff)) (n (l 0x5555550055555500) (l 0x133013301330133) (l 0xcccc0000cccc0000) (l 0x5555550055550000)) (n (l 0x50f050f050f050f0) (l 0xff00aa00ff00aa) (l 0xff88ff88ff88ff88) (l 0xaeeeaeeeaeeeaeee)))) (n (n (n (n (l 0xfafafafafafafafa) (l 0xddddddccddddcccc) e e) (l 0xff55ff55ff55ff55) (l 0x3333000033330000) (l 0xffeeffeeffeeffee)) (n (n (l 0xffffffccffffffcc) (l 0xff550000ff550000) e e) (l 0x55ff550055ff5500) (l 0xffddff00ffddff00) (l 0xffffffffa0a0a0a0)) (n (l 0xaaaaaaaa00000000) (l 0x5f5f5f5f5f5f5f5f) (l 0x5555555555ff55ff) (l 0x1111110011111100)) (n (l 0xfffffffffaf0faf0) (l 0x555555555f5f5f5f) (l 0xdddddddddcdcdcdc) (l 0x5700570057005700))) (n (n (n (l 0xfff0fff0fff0fff0) (l 0xee00ee00ee00ee00) e e) (l 0xd0d0d0d0d0d0d0d0) (l 0x55aa55aa55aa55aa) (l 0xffff000000000000)) (n (n (l 0xf000f000f000f000) (l 0xffccffccf0c0f0c0) e e) (l 0xccccccccc0c0c0c0) (l 0xf000f000f000f0) (l 0xfffffffff000f000)) (n (l 0xf0fff0fff0fff0ff) (l 0xcdffcccccdffcccc) (l 0x55ff55ff50f050f0) (l 0x111111111f1f1f1f)) (n (l 0xddddddccddddddcc) (l 0xfac8fac8fac8fac8) (l 0xfafaaaaafafaaaaa) (l 0xa8a8a8a8a8a8a8a8))) (n (n (n (l 0x5ff05ff05ff05ff) (l 0xeeeeeeeee0e0e0e0) e e) (l 0xfafafafa00000000) (l 0xdcdcdcdcdcdcdcdc) (l 0xffffc0c0ffffc0c0)) (n (n (l 0xcc00cc00cc00cc00) (l 0xffff00aaffff00aa) e e) (l 0xff00ff0000000000) (l 0x515051505150515) (l 0x3300330f3f0f3f)) (n (l 0xc8c8c8c8c8c8c8c8) (l 0xffffffccfff0ffc0) (l 0xbbbbaaaabbbbaaaa) (l 0x11ff11ff11ff11ff)) (n (l 0xfff0fff00f000f0) (l 0xffffaaaaffff0000) (l 0xff11ff00ff11ff00) (l 0xaaaaaaaaaaaa0000))) (n (n (n (l 0xfaf0faf0faf0faf0) (l 0xff00ff00ff000000) e e) (l 0x555055505550555) (l 0xf5f5f5f5f5f5f5f5) (l 0xfffff000fffff000)) (n (n (l 0x2222222222222222) (l 0xffffffff55555555) e e) (l 0xffffccccffffc0c0) (l 0x1515151515151515) (l 0x50505050f0f0f0f)) (n (l 0xff00ff00f000f000) (l 0x537053705370537) (l 0xcccccccc00000000) (l 0x5555555555005500)) (n (l 0x55ff55ff00000000) (l 0x5ff000005ff0000) (l 0xffa0ffa0ffa0ffa0) (l 0xccccffffccccffff)))))
def pd0 := treeBank extraWords 12 3 (n (l 0x1fc) (l 0x1fb) (l 0x1fa) e)
def pd1 := treeBank extraWords 11 66 (n (n (n (n (l 0x5f3) (l 0x1b5fa) e e) (l 0x3f7a) (l 0xbfa) (l 0x7fa)) (n (l 0x15bb) (l 0xbfb) (l 0x95fa) (l 0x177a)) (n (l 0x5f2) (l 0xdfb) (l 0xdfa) (l 0x49fa)) (n (l 0x27da) (l 0x177b) (l 0x1b7a) (l 0x3fa))) (n (n (n (l 0x5fb) (l 0x191fa) e e) (l 0x3ffa) (l 0x2ffa) (l 0x15ffa)) (n (l 0x15fb) (l 0x9fb) (l 0x15bfa) (l 0x17fa)) (n (l 0x5fa) (l 0x11fb) (l 0x39fa) (l 0x1affa)) (n (l 0x27fa) (l 0x49fb) (l 0x1bfa) (l 0x73fa))) (n (n (l 0x23eb) (l 0x3afa) (l 0x9fa) (l 0x1a3fa)) (n (l 0x3f7b) (l 0x45fb) (l 0x45fa) (l 0x127fa)) (n (l 0x23ea) (l 0x1b7b) (l 0x11fa) (l 0x161fa)) (n (l 0x15ba) (l 0x2fb) (l 0x115fa) (l 0x9ffa))) (n (n (l 0x27db) (l 0x3bfa) (l 0xabfa) (l 0x16dfa)) (n (l 0x3afb) (l 0x1dfb) (l 0x1dfa) (l 0x1abfa)) (n (l 0x23fa) (l 0x77b) (l 0x31fa) (l 0x2fa)) (n (l 0x15fa) (l 0x5f9) (l 0x77a) (l 0xb9fa))))
def pd2 := treeBank extraWords 10 423 (n (n (n (n (n (l 0x1fa) (l 0xe40bfa) e e) (n (l 0x404fa) (l 0x601dfa) e e) (n (l 0x1815ba) (l 0x185fa) e e) (l 0x5c05f9)) (n (n (l 0x4415ea) (l 0xffa) e e) (n (l 0x1823ea) (l 0xadfa) e e) (n (l 0x383f7a) (l 0xf97a) e e) (l 0x6005f9)) (n (n (l 0x11005f2) (l 0xcab7a) e e) (n (l 0x4c15f9) (l 0x438fa) e e) (n (l 0x117fa) (l 0x13cb8fa) e e) (l 0x8a3f9)) (n (n (l 0x121fa) (l 0x881dba) e e) (n (l 0x28c33a) (l 0x2c317a) e e) (l 0x2c1d7b) (l 0x100bfa))) (n (n (n (l 0x815b2) (l 0x182fea) e e) (n (l 0x8823ea) (l 0x341d7a) e e) (n (l 0x34157a) (l 0x2d537a) e e) (l 0x1005f9)) (n (n (l 0x4c15da) (l 0xc09fa) e e) (n (l 0x422fa) (l 0xc0d7a) e e) (n (l 0x43e7a) (l 0x217fa) e e) (l 0x340579)) (n (n (l 0x85772) (l 0x8895fa) e e) (n (l 0x6ffa) (l 0x34117a) e e) (n (l 0x200bfb) (l 0x1f9fa) e e) (l 0x2c005f9)) (n (n (l 0x8805f2) (l 0xc457a) e e) (n (l 0x414ba) (l 0x34497a) e e) (l 0xc117b) (l 0x189fa))) (n (n (n (l 0x823ea) (l 0xc2f6a) e e) (n (l 0x34236a) (l 0x2c1dfa) e e) (n (l 0x9015fa) (l 0x153fa) e e) (l 0x11005f9)) (n (n (l 0x283f3a) (l 0x409da) e e) (n (l 0x8827da) (l 0x1849fa) e e) (n (l 0x103afa) (l 0x4b0fa) e e) (l 0xc05f9)) (n (n (l 0x404f2) (l 0x34957a) e e) (n (l 0x46fa) (l 0x2049fa) e e) (l 0x2009db) (l 0x13c05f9)) (n (n (l 0x577a) (l 0x444fa) e e) (n (l 0xddfa) (l 0x22dfa) e e) (l 0xfd7a) (l 0x340b7a))) (n (n (n (l 0x83f7a) (l 0x1809fa) e e) (n (l 0x41fa) (l 0x41cfa) e e) (n (l 0x143f7a) (l 0x7849da) e e) (l 0x3805f9)) (n (n (l 0x7c3a7a) (l 0x181fa) e e) (n (l 0xc275a) (l 0x213fa) e e) (n (l 0x203afa) (l 0x61fa) e e) (l 0x2c0579)) (n (n (l 0x83ff9) (l 0xedfa) e e) (n (l 0x6815ba) (l 0x53fa) e e) (l 0x1bbfa) (l 0x25f9)) (n (n (l 0xc057a) (l 0x401dda) e e) (n (l 0x1015fa) (l 0x4077a) e e) (l 0x13f9) (l 0x2c0b7a)))) (n (n (n (n (l 0x5fa) (l 0x123fa) e e) (n (l 0x4441ea) (l 0xd57a) e e) (n (l 0x2015ba) (l 0x171fa) e e) (l 0x24005f9)) (n (n (l 0x443f6a) (l 0x100ffa) e e) (n (l 0x2023fa) (l 0x18adfa) e e) (n (l 0x183f7a) (l 0x1f0497a) e e) (l 0x47405f9)) (n (n (l 0x833f2) (l 0x2cab7a) e e) (n (l 0x105fa) (l 0xaffa) e e) (n (l 0x903afa) (l 0x155fa) e e) (l 0x35405f9)) (n (n (l 0x1005f2) (l 0x881df2) e e) (n (l 0x34153a) (l 0x1b0fa) e e) (l 0x65fa) (l 0x141df2))) (n (n (n (l 0x815f2) (l 0x202ffa) e e) (n (l 0x3823ea) (l 0x341df2) e e) (n (l 0xc157a) (l 0x2c497a) e e) (l 0x15405f9)) (n (n (l 0x4c3f5a) (l 0x2c097a) e e) (n (l 0x4d05da) (l 0x2c0d7a) e e) (n (l 0x22c3afa) (l 0x187fa) e e) (l 0x3405f9)) (n (n (l 0xc0572) (l 0x1895fa) e e) (n (l 0x1827fa) (l 0xc117a) e e) (n (l 0x40afb) (l 0x221fa) e e) (l 0x404f9)) (n (n (l 0x3805f2) (l 0x2c457a) e e) (n (l 0x283bf9) (l 0x41a7a) e e) (l 0x12f7a) (l 0x211fa))) (n (n (n (l 0x827da) (l 0x42efa) e e) (n (l 0x2c236a) (l 0x6cfa) e e) (n (l 0x414fa) (l 0x22bfa) e e) (l 0x33f9)) (n (n (l 0x283aba) (l 0x99fa) e e) (n (l 0x3827da) (l 0x40cfa) e e) (n (l 0x883afa) (l 0x460fa) e e) (l 0x2bc05f9)) (n (n (l 0x823f9) (l 0xc957a) e e) (n (l 0x426da) (l 0x410fa) e e) (l 0xffb) (l 0x17005f9)) (n (n (l 0x8577a) (l 0x1ff9) e e) (n (l 0x35fa) (l 0x2d157a) e e) (l 0x14bfa) (l 0xc0b7a))) (n (n (n (l 0x83afa) (l 0x1039fa) e e) (n (l 0x1423ea) (l 0x1701dfa) e e) (n (l 0x103f7a) (l 0x3dfa) e e) (l 0x1805f9)) (n (n (l 0x5f9) (l 0x18abfa) e e) (n (l 0x2c275a) (l 0x2039fa) e e) (n (l 0x343a7a) (l 0x637a) e e) (l 0x2c05f9)) (n (n (l 0x83bf9) (l 0x183fa) e e) (n (l 0x1415ba) (l 0x34317a) e e) (l 0x1ffa) (l 0x1425f9)) (n (n (l 0x2c057a) (l 0x21fa) e e) (n (l 0x8815ba) (l 0xc737a) e e) (l 0x2405f9) (l 0x1449f2)))) (n (n (n (n (l 0x823e2) (l 0x102ffa) e e) (n (l 0x1023ea) (l 0x1a81d7a) e e) (n (l 0xc37a) (l 0x18bfa) e e) (l 0x43f9)) (n (n (l 0x443aea) (l 0x34097a) e e) (n (l 0x1097a) (l 0x1893fa) e e) (n (l 0x203f7a) (l 0x448fa) e e) (l 0x85779)) (n (n (l 0x1805f2) (l 0x1a8fa) e e) (n (l 0x1427fa) (l 0x20affa) e e) (n (l 0x25fa) (l 0x22ffa) e e) (l 0x9005f9)) (n (n (l 0x89fa) (l 0x881dfa) e e) (n (l 0xc153a) (l 0x430da) e e) (l 0x40cfb) (l 0x180bfa))) (n (n (n (l 0x83f72) (l 0x1957a) e e) (n (l 0x2023ea) (l 0xc1d7a) e e) (n (l 0x2c153a) (l 0x4167a) e e) (l 0x12805f9)) (n (n (l 0x4c3ada) (l 0x408da) e e) (n (l 0x1427da) (l 0x297a) e e) (n (l 0x143afa) (l 0x19d7a) e e) (l 0x22805f9)) (n (n (l 0x2c0572) (l 0x18ffa) e e) (n (l 0x2027da) (l 0xc11fa) e e) (n (l 0x5dfa) (l 0x1a5fa) e e) (l 0x405f9)) (n (n (l 0x1805fa) (l 0x757a) e e) (n (l 0xcdfa) (l 0x35277a) e e) (l 0x8d7a) (l 0x200bfa))) (n (n (n (l 0x815ba) (l 0x42ffa) e e) (n (l 0x9023ea) (l 0xd81cfa) e e) (n (l 0x1fd7a) (l 0x177fa) e e) (l 0x833f9)) (n (n (l 0x283f7a) (l 0xc9f9) e e) (n (l 0x1827da) (l 0x40dfa) e e) (n (l 0x383afa) (l 0x4627a) e e) (l 0x34405f9)) (n (n (l 0x827f9) (l 0x2c957a) e e) (n (l 0x19815ba) (l 0x2073da) e e) (l 0xc097b) (l 0x36805f9)) (n (n (l 0x340572) (l 0x381ff9) e e) (n (l 0x1415fa) (l 0xc497a) e e) (l 0x3ddb) (l 0x2b7a))) (n (n (n (l 0x4427ca) (l 0x2009da) e e) (n (l 0x1023fa) (l 0x200dfa) e e) (n (l 0x2257a) (l 0xf5fa) e e) (l 0x7005f9)) (n (n (l 0x2405f2) (l 0x1977a) e e) (n (l 0x4c46da) (l 0x19b7a) e e) (n (l 0xc3a7a) (l 0x9bfa) e e) (l 0x24c05f9)) (n (n (l 0x13fa) (l 0x1997a) e e) (n (l 0xa015ba) (l 0xc317a) e e) (l 0x21db) (l 0x142fea)) (n (n (l 0xa3fa) (l 0x181dfa) e e) (n (l 0x3815ba) (l 0x406fa) e e) (l 0x90bf9) (l 0x40afa)))) (n (n (n (n (l 0x827d2) (l 0x17ffa) e e) (n (l 0x444dea) (l 0x341d72) e e) (n (l 0x28c37a) (l 0x1b2fa) e e) (l 0x843f9)) (n (n (l 0x4c159a) (l 0xc097a) e e) (n (l 0xc236a) (l 0x340d7a) e e) (n (l 0x903f7a) (l 0x1f7fa) e e) (l 0x857f9)) (n (n (l 0x2005f2) (l 0x1f1fa) e e) (n (l 0x1027da) (l 0x208ffa) e e) (n (l 0x100bf3) (l 0xd77a) e e) (l 0x35c05f9)) (n (n (l 0x33fa) (l 0x34457a) e e) (n (l 0x9015ba) (l 0x35757a) e e) (l 0x6bfa) (l 0x1439ea))) (n (n (n (l 0x83af2) (l 0x342f7a) e e) (n (l 0x45096a) (l 0x2c1d7a) e e) (n (l 0x2c157a) (l 0x13c177a) e e) (l 0x2b405f9)) (n (n (l 0x15fa) (l 0x408fa) e e) (n (l 0x4c6fda) (l 0x500d7a) e e) (n (l 0x96fa) (l 0x4cafa) e e) (l 0xc0579)) (n (n (l 0x8a3f2) (l 0x125fa) e e) (n (l 0xc277a) (l 0x2c117a) e e) (l 0x1809fb) (l 0xe405f9)) (n (n (l 0x2005fa) (l 0xe8457a) e e) (n (l 0x19815fa) (l 0x175fa) e e) (l 0x4067b) (l 0x600bfa))) (n (n (n (l 0x815fa) (l 0x1059fa) e e) (n (l 0x422ea) (l 0x1f3fa) e e) (n (l 0x2017a) (l 0x3dda) e e) (l 0x8805f9)) (n (n (l 0x283afa) (l 0x20ffa) e e) (n (l 0x34275a) (l 0x1873fa) e e) (n (l 0x183afa) (l 0xcbfa) e e) (l 0x2d805f9)) (n (n (l 0x815f9) (l 0xedf2) e e) (n (l 0x28ddba) (l 0x4bf9) e e) (l 0x408db) (l 0x32005f9)) (n (n (l 0x34057a) (l 0x21da) e e) (n (l 0x51fa) (l 0x4067a) e e) (l 0x2cfa) (l 0x540b7a))) (n (n (n (l 0x4415aa) (l 0x2009fa) e e) (n (l 0x4dfa) (l 0x1831fa) e e) (n (l 0x883f7a) (l 0x1e849fa) e e) (l 0x2005f9)) (n (n (l 0x24005f2) (l 0x34ab7a) e e) (n (l 0x9027da) (l 0xc396a) e e) (n (l 0x2c3a7a) (l 0x18dfa) e e) (l 0x48005f9)) (n (n (l 0x1405f2) (l 0x1acfa) e e) (n (l 0x1015ba) (l 0x1a17a) e e) (l 0x341d73) (l 0x100bf2)) (n (n (l 0x9005f2) (l 0x201dfa) e e) (n (l 0x3815fa) (l 0x215fa) e e) (l 0x1405f9) (l 0x40bfa)))))
def pd3 := treeBank extraWords 9 772 (n (n (n (n (n (l 0x5f9) (l 0x2c215b) (l 0x144bf9) (l 0x149f9)) (n (l 0x18100572) (l 0x400843d9) (l 0x1820097a) e) (n (l 0x4827f9) (l 0x81805f9) (l 0x2c1f79) e) (n (l 0xcf6a) (l 0x1ac0579) (l 0x183dda) e)) (n (n (l 0x8ddf1) (l 0x1813e9) (l 0x1340bf2) e) (n (l 0x7805d2) (l 0x24805f9) (l 0x10c0efa) e) (n (l 0xc467a) (l 0xa405f1) (l 0xd020da) e) (n (l 0x8103e5a) (l 0x401425f9) (l 0x18208f6a) e)) (n (n (l 0x86ff9) (l 0x302405e9) (l 0x8c02efa) e) (n (l 0x1841ea) (l 0x1833f9) (l 0x1edf9) e) (n (l 0x19c152a) (l 0x80c0479) (l 0xa41df2) e) (n (l 0x68383a72) (l 0x8100ad2) (l 0x343d5a) e)) (n (n (l 0x68081571) (l 0x2fc05f9) (l 0x81808da) e) (n (l 0x81822ea) (l 0x1a80579) (l 0x8821da) e) (n (l 0xc517a) (l 0x2ec05f9) (l 0x81830da) e) (n (l 0x45cda) (l 0x8141cf2) (l 0x78efda) e))) (n (n (n (l 0x1805f9) (l 0x182cfa) (l 0x8340a7a) e) (n (l 0x4005d2) (l 0x301005f9) (l 0x1380ffa) e) (n (l 0x1446fa) (l 0x3340579) (l 0x1701ff9) e) (n (l 0xff7a) (l 0x1c7f9) (l 0x81860ba) e)) (n (n (l 0xa80562) (l 0x2013f9) (l 0x40102fda) e) (n (l 0x84440ea) (l 0x3300579) (l 0x834085a) e) (n (l 0x206815ba) (l 0x86004d9) (l 0x58401d5a) e) (n (l 0x12c0afa) (l 0x542f6a) (l 0x203dda) e)) (n (n (l 0x1ff9) (l 0x18240569) (l 0x1810596a) e) (n (l 0x201423e2) (l 0x343379) (l 0x2cc979) e) (n (l 0x78159a) (l 0x207f9) (l 0x2c1d7a) e) (n (l 0x1025f2) (l 0x40100bda) (l 0x80cca7a) e)) (n (n (l 0x14415f9) (l 0x185c0569) (l 0x401039da) e) (n (l 0x284c6fda) (l 0x401805f9) (l 0x7fd9) e) (n (l 0x4010159a) (l 0x20bf9) (l 0x18f3fa) e) (n (l 0x106bda) (l 0x588fa) (l 0x4e8f9) e))) (n (n (n (l 0xc0579) (l 0x48c7a) (l 0x82c0a7a) e) (n (l 0x86bf9) (l 0x18100579) (l 0xc0f7a) e) (n (l 0x1810275a) (l 0x210df9) (l 0x68381f71) e) (n (l 0x7815da) (l 0x490779) (l 0x1d7f9) e)) (n (n (l 0x82cf1) (l 0xc1379) (l 0x68182f6a) e) (n (l 0x81022ca) (l 0x2b805e9) (l 0xc997a) e) (n (l 0x201415b2) (l 0xec0579) (l 0xc217a) e) (n (l 0x2096da) (l 0x201439e2) (l 0x2c4b79) e)) (n (n (l 0x280815f1) (l 0x40090bf9) (l 0x30100fba) e) (n (l 0x104dfa) (l 0x13c33f9) (l 0x35257a) e) (n (l 0x1035fa) (l 0x36404f9) (l 0xd8167a) e) (n (l 0x40100bd3) (l 0x8100ada) (l 0x1d5f9) e)) (n (n (l 0x2013fa) (l 0x1843f9) (l 0x40108fda) e) (n (l 0x5838275a) (l 0x312405f9) (l 0x181ff9) e) (n (l 0x40159a) (l 0x96004f9) (l 0x18b7fa) e) (n (l 0x40edb) (l 0x68200b7a) (l 0x4c07a) e))) (n (n (n (l 0x402405f2) (l 0x1c1da) (l 0x814caf2) e) (n (l 0xa8056a) (l 0x35004f9) (l 0x2c0f7a) e) (n (l 0x1846fa) (l 0x18200579) (l 0x34215a) e) (n (l 0x8143e7a) (l 0x424f9) (l 0x34af72) e)) (n (n (l 0x90979) (l 0x412f9) (l 0x18202f6a) e) (n (l 0x5838236a) (l 0x9c33e9) (l 0x43cda) e) (n (l 0x1810153a) (l 0xa805e9) (l 0x501d7a) e) (n (l 0x1c3afa) (l 0x201c0bf2) (l 0x452da) e)) (n (n (l 0x1100815b1) (l 0x201405f1) (l 0x1818097a) e) (n (l 0x1810236a) (l 0x1103805b1) (l 0x110381ff1) e) (n (l 0xa00bfa) (l 0x82c0479) (l 0x50117a) e) (n (l 0x142cfa) (l 0x40141df2) (l 0x2d557a) e)) (n (n (l 0x81404f2) (l 0x2c4379) (l 0x1820095a) e) (n (l 0x284c15f9) (l 0x58180579) (l 0x341f71) e) (n (l 0x81814ba) (l 0xc005f9) (l 0x80c0c7a) e) (n (l 0x341f72) (l 0x58200b7a) (l 0x47a7a) e)))) (n (n (n (n (l 0x815f9) (l 0x392f72) (l 0xa40bf2) (l 0x173da)) (n (l 0x81004d2) (l 0x18084379) (l 0x82008da) e) (n (l 0x201427d2) (l 0x30e405f9) (l 0x2c1ff9) e) (n (l 0x1041572) (l 0x1e3f9) (l 0x183dfa) e)) (n (n (l 0x9c05e2) (l 0x1813f9) (l 0x2123da) e) (n (l 0x82cf9) (l 0x205f9) (l 0x1019f9) e) (n (l 0x80c265a) (l 0x18600579) (l 0x17021da) e) (n (l 0x403f5a) (l 0x542579) (l 0x1820497a) e)) (n (n (l 0x300827f9) (l 0x6c05f9) (l 0x301059ea) e) (n (l 0x2041fa) (l 0x7033f9) (l 0x18c9f9) e) (n (l 0x28ff3a) (l 0x80c0579) (l 0x18601d7a) e) (n (l 0x58383a7a) (l 0x8100af2) (l 0xc3d5a) e)) (n (n (l 0x68081579) (l 0x305c05e9) (l 0x81808fa) e) (n (l 0x1820236a) (l 0x68380571) (l 0xe81d7a) e) (n (l 0x450da) (l 0x7805d9) (l 0xa7f9) e) (n (l 0x1065fa) (l 0x8180afa) (l 0x1e83dda) e))) (n (n (n (l 0x2005f9) (l 0xc6b7a) (l 0x80c0a7a) e) (n (l 0x58380572) (l 0x401005d9) (l 0x1c85fa) e) (n (l 0x81426da) (l 0x18700569) (l 0x387fd9) e) (n (l 0x80c147a) (l 0x1825f9) (l 0x630fa) e)) (n (n (l 0xec0572) (l 0x6013f9) (l 0x1c2ffa) e) (n (l 0x20444dea) (l 0x35804f9) (l 0x80c085a) e) (n (l 0x1868152a) (l 0xa80569) (l 0xd820da) e) (n (l 0x20143af2) (l 0x8142eea) (l 0x209bda) e)) (n (n (l 0x3c15f9) (l 0x1680579) (l 0x81058da) e) (n (l 0x144dea) (l 0xc3379) (l 0x1dbf9) e) (n (l 0x22c15f9) (l 0x30805f9) (l 0x1b0341c72) e) (n (l 0x2025fa) (l 0x1c0bfa) (l 0x80c607a) e)) (n (n (l 0x80814f9) (l 0x85c04f9) (l 0x1c39fa) e) (n (l 0x284c46da) (l 0x306005f9) (l 0x3c7fd9) e) (n (l 0x1c15ba) (l 0x30c05f9) (l 0x50ad7a) e) (n (l 0x1820095b) (l 0x1d9f9) (l 0x61afa) e))) (n (n (n (l 0x2c0579) (l 0xc2c7a) (l 0x780bd2) e) (n (l 0x1820057a) (l 0x81004d9) (l 0xc0ffa) e) (n (l 0xc6f7a) (l 0x411c05f9) (l 0x58381f79) e) (n (l 0x282cf9) (l 0x342579) (l 0x1820396a) e)) (n (n (l 0x25f9) (l 0xc13e9) (l 0x8182eea) e) (n (l 0x8444cea) (l 0x59100579) (l 0x80c08da) e) (n (l 0x81414ba) (l 0x1d8085779) (l 0x2c217a) e) (n (l 0xc967a) (l 0x40100bd2) (l 0x44ad9) e)) (n (n (l 0xa005f9) (l 0x2580579) (l 0x180ffa) e) (n (l 0x301023ea) (l 0x9c05e9) (l 0x1d941f1) e) (n (l 0xc356a) (l 0x5f79) (l 0x1b02c1c7a) e) (n (l 0x1c0bf3) (l 0x141ff1) (l 0x1c3f9) e)) (n (n (l 0xc136a) (l 0x2043d9) (l 0x21da) e) (n (l 0x304c46da) (l 0x30085779) (l 0x201ff9) e) (n (l 0x68381532) (l 0x8c004f9) (l 0x50937a) e) (n (l 0x108d7a) (l 0x18200b7a) (l 0x47cf9) e))) (n (n (n (l 0x18240562) (l 0x1413e9) (l 0x618fa) e) (n (l 0xec057a) (l 0x1ddf9) (l 0x40eda) e) (n (l 0x81826da) (l 0x182005f9) (l 0xc215a) e) (n (l 0x30103f7a) (l 0x425f9) (l 0x2caf7a) e)) (n (n (l 0x80822f9) (l 0x413f9) (l 0x8342e7a) e) (n (l 0x2b0236a) (l 0x4ff9) (l 0x8c008da) e) (n (l 0x810149a) (l 0xec05f9) (l 0x8181cfa) e) (n (l 0x18103a7a) (l 0x18100b72) (l 0x834305a) e)) (n (n (l 0x8c379) (l 0x401405f9) (l 0x5818097a) e) (n (l 0x81022da) (l 0x1103805f1) (l 0x110401dd2) e) (n (l 0x201415f2) (l 0x2782c0579) (l 0x184bf9) e) (n (l 0x185dfa) (l 0xc0141df2) (l 0x14df9) e)) (n (n (l 0x301005f2) (l 0x442d9) (l 0x182009da) e) (n (l 0x184c1579) (l 0x500579) (l 0x341f79) e) (n (l 0x1820153a) (l 0xc40579) (l 0x82c0c7a) e) (n (l 0x2c1f7a) (l 0x401449f2) (l 0xe9f9) e)))) (n (n (n (n (l 0x13f9) (l 0x38fd7a) (l 0x54317a) (l 0x1bdf9)) (n (l 0x4fea) (l 0x47c04f9) (l 0x19f9) e) (n (l 0x146ffa) (l 0xb3f9) (l 0x3c80f9) e) (n (l 0x104157a) (l 0x34805f9) (l 0x81848fa) e)) (n (n (l 0x81804f2) (l 0x37f9) (l 0x522da) e) (n (l 0x204441e2) (l 0x1d805f1) (l 0x18100f7a) e) (n (l 0x69981532) (l 0x3400579) (l 0x1a8215a) e) (n (l 0x8183e7a) (l 0x81424f9) (l 0x80c107a) e)) (n (n (l 0x18082779) (l 0x402405f9) (l 0x401059da) e) (n (l 0xc416a) (l 0x2033f9) (l 0x34c979) e) (n (l 0x80c143a) (l 0x18e40579) (l 0x8601cda) e) (n (l 0x18203a7a) (l 0x8100bd2) (l 0xc3d7a) e)) (n (n (l 0x18081579) (l 0x405c05f9) (l 0x81809da) e) (n (l 0x1597a) (l 0x58380579) (l 0x80c447a) e) (n (l 0xb815f9) (l 0x1e805f9) (l 0x2cad7a) e) (n (l 0x180fbb) (l 0x401439ea) (l 0x1f03d5a) e))) (n (n (n (l 0x85779) (l 0x208d7a) (l 0x42a7a) e) (n (l 0x865f9) (l 0x1c05f9) (l 0x400fda) e) (n (l 0x301027da) (l 0x87004f9) (l 0x401fd9) e) (n (l 0x29415f9) (l 0x2025f9) (l 0x8c40c7a) e)) (n (n (l 0x80c0472) (l 0x341379) (l 0x18102f6a) e) (n (l 0x401023ca) (l 0x11033b9) (l 0x80c087a) e) (n (l 0x86814ba) (l 0x150085769) (l 0x1821fa) e) (n (l 0x40143afa) (l 0x201459e2) (l 0x344b79) e)) (n (n (l 0x6805f9) (l 0x82404f9) (l 0x401809da) e) (n (l 0x401423ea) (l 0x2c3379) (l 0x1ebf9) e) (n (l 0x34cd72) (l 0x2e005f1) (l 0x8341c72) e) (n (l 0x424fa) (l 0x68100b72) (l 0x4bc7a) e)) (n (n (l 0x1013f2) (l 0x43c0579) (l 0x1810396a) e) (n (l 0x184c6f5a) (l 0xc5f9) (l 0x3c33b9) e) (n (l 0x1810157a) (l 0x3380579) (l 0x818acfa) e) (n (l 0x19fa) (l 0x4014aff2) (l 0x51efa) e))) (n (n (n (l 0x404f9) (l 0x1fb7a) (l 0x780bf2) e) (n (l 0x556a) (l 0x30005f9) (l 0x1140f7a) e) (n (l 0x46eda) (l 0x40085779) (l 0xd81ef9) e) (n (l 0x20143f72) (l 0xc2579) (l 0x80c386a) e)) (n (n (l 0x84df9) (l 0x24b579) (l 0x8182fea) e) (n (l 0x4023ca) (l 0x4500579) (l 0x82c085a) e) (n (l 0x18a0153a) (l 0x1445779) (l 0x420da) e) (n (l 0x30103afa) (l 0x40100bf2) (l 0xa1f9) e)) (n (n (l 0x6415b9) (l 0x8090af9) (l 0x18f1fa) e) (n (l 0x401023da) (l 0x1ec0579) (l 0x141f9) e) (n (l 0x434fa) (l 0x85f79) (l 0x82c1c7a) e) (n (l 0x8100ad3) (l 0x400bd2) (l 0x2d4d79) e)) (n (n (l 0x412fa) (l 0x344379) (l 0x2021da) e) (n (l 0x184c465a) (l 0x68180579) (l 0x601ff9) e) (n (l 0x4015da) (l 0x8c40479) (l 0x81892da) e) (n (l 0x80c085b) (l 0x54117a) (l 0x632fa) e))) (n (n (n (l 0x82404f2) (l 0x1013f9) (l 0x8c00afa) e) (n (l 0x80c047a) (l 0x12833f9) (l 0x40efa) e) (n (l 0x1820275a) (l 0x58200579) (l 0x2c215a) e) (n (l 0x40103f5a) (l 0xe425f9) (l 0x20a5f9) e)) (n (n (l 0x2427f9) (l 0xe413f9) (l 0x80c2e6a) e) (n (l 0x7823ca) (l 0x3833b9) (l 0x8c4085a) e) (n (l 0x1041532) (l 0x8340479) (l 0x18201d7a) e) (n (l 0x1f4fa) (l 0xa8100b72) (l 0x80c305a) e)) (n (n (l 0x1028c379) (l 0x540579) (l 0x50097a) e) (n (l 0xc4d6a) (l 0xe80579) (l 0xe81d72) e) (n (l 0x401415ba) (l 0x5ff9) (l 0x1853fa) e) (n (l 0x205dda) (l 0x541d72) (l 0x1bff9) e)) (n (n (l 0x401005d2) (l 0x44c05f9) (l 0x5820095a) e) (n (l 0x8c14f9) (l 0xa0180579) (l 0x341ff1) e) (n (l 0x8372) (l 0x31805f9) (l 0x4287a) e) (n (l 0x80fa) (l 0x8200afa) (l 0x7df9) e)))) (n (n (n (n (l 0x33f9) (l 0x464fa) (l 0x8600ada) (l 0x1e5f9)) (n (l 0x343372) (l 0x80842d9) (l 0x1c19f9) e) (n (l 0x401427da) (l 0x407005f9) (l 0x41ef9) e) (n (l 0x19c156a) (l 0x1025f9) (l 0x818cafa) e)) (n (n (l 0x18200572) (l 0x2437f9) (l 0x30102fea) e) (n (l 0x404441ea) (l 0x30405f9) (l 0x8100eda) e) (n (l 0x286815aa) (l 0x36004f9) (l 0x68401d52) e) (n (l 0x783f5a) (l 0x40142fea) (l 0x1820735a) e)) (n (n (l 0x846f9) (l 0x245779) (l 0x1c59fa) e) (n (l 0x440fa) (l 0x1ec3379) (l 0xcc979) e) (n (l 0x2ac15ba) (l 0x80c04f9) (l 0x341d72) e) (n (l 0x783ada) (l 0x1300bf2) (l 0x80c487a) e)) (n (n (l 0x58081579) (l 0x3280579) (l 0x1899fa) e) (n (l 0x80c226a) (l 0xd804f9) (l 0x3cddf1) e) (n (l 0x301015ba) (l 0x1f00579) (l 0x18a7f9) e) (n (l 0x81808db) (l 0x81438ea) (l 0x1d3f9) e))) (n (n (n (l 0x340579) (l 0x2237a) (l 0x8540a7a) e) (n (l 0x81804fa) (l 0x68100571) (l 0x340f7a) e) (n (l 0x1c27da) (l 0x10df9) (l 0x1a81f79) e) (n (l 0x157fa) (l 0x6025f9) (l 0x189bfa) e)) (n (n (l 0x85f72) (l 0xc1369) (l 0x8102eda) e) (n (l 0x1c23ea) (l 0x11033f9) (l 0x80c095a) e) (n (l 0x1401415ba) (l 0xa80579) (l 0xffa) e) (n (l 0x1896fa) (l 0x30100bf2) (l 0xc4b79) e)) (n (n (l 0x2415f9) (l 0x2f405f9) (l 0x180fba) e) (n (l 0x81422ea) (l 0x432f9) (l 0x133f9) e) (n (l 0x1435ea) (l 0x31405f9) (l 0x80c1c7a) e) (n (l 0x145df2) (l 0x54097a) (l 0xc9b7a) e)) (n (n (l 0x1813ea) (l 0x119f9) (l 0x81038da) e) (n (l 0x68382752) (l 0x18c5f9) (l 0x3c33f9) e) (n (l 0x81014da) (l 0x4e6f9) (l 0x18e5f9) e) (n (l 0xc0f7b) (l 0x40148fea) (l 0x4d2fa) e))) (n (n (n (l 0x302405e2) (l 0x145fa) (l 0x81448f2) e) (n (l 0x777a) (l 0x32c0579) (l 0x2c0f3a) e) (n (l 0x4c65f9) (l 0x68200579) (l 0x1821da) e) (n (l 0x40143f7a) (l 0x2c2579) (l 0xa5f9) e)) (n (n (l 0x400823f9) (l 0x2c1379) (l 0x68202f7a) e) (n (l 0x68382362) (l 0x4fe9) (l 0x810b0da) e) (n (l 0x8a0149a) (l 0x8085679) (l 0x30601dba) e) (n (l 0x40103ada) (l 0x1c0bf2) (l 0xc537a) e)) (n (n (l 0x6415f9) (l 0x1443f9) (l 0x6818097a) e) (n (l 0x1c23fa) (l 0xac3379) (l 0x881ff1) e) (n (l 0x4815f9) (l 0x2c5f79) (l 0x1ac1d7a) e) (n (l 0x146bfa) (l 0x400bf2) (l 0x2c3d5a) e)) (n (n (l 0x401405f2) (l 0xc4379) (l 0x6820095a) e) (n (l 0x6827f9) (l 0x18180579) (l 0x3d4f79) e) (n (l 0x5838153a) (l 0xe7f9) (l 0x8340c7a) e) (n (l 0x102cda) (l 0xa8200b7a) (l 0x4be7a) e))) (n (n (n (l 0x905f1) (l 0x2491f9) (l 0x8c40a7a) e) (n (l 0x5f7a) (l 0x31c05f9) (l 0x40fda) e) (n (l 0x2046da) (l 0x82004f9) (l 0x2c21da) e) (n (l 0x1c3f7a) (l 0x201425f1) (l 0x1820af7a) e)) (n (n (l 0x200827d1) (l 0x2443f9) (l 0x80c2f6a) e) (n (l 0x1041f2) (l 0x3833f9) (l 0x3dda) e) (n (l 0x104153a) (l 0x90f79) (l 0x384bf9) e) (n (l 0x403ada) (l 0x58100b72) (l 0x82c305a) e)) (n (n (l 0x10ac1579) (l 0x81404f9) (l 0xa018097a) e) (n (l 0x44cfa) (l 0x4005d9) (l 0x881ff9) e) (n (l 0x81414fa) (l 0x46c0579) (l 0x50317a) e) (n (l 0xc5d7a) (l 0x58141d72) (l 0x2543dda) e)) (n (n (l 0x1c05f2) (l 0x300843f9) (l 0x2099da) e) (n (l 0x84c14d9) (l 0x81804f9) (l 0xc1f79) e) (n (l 0x837a) (l 0x1e1f9) (l 0x8500c7a) e) (n (l 0x137da) (l 0x40e40bda) (l 0x7b7a) e)))))
def pd4 := treeBank extraWords 8 746 (n (n (n (n (n (l 0x1813e9) (l 0x58201379) (l 0x8144ad9) e) (n (l 0x10301004d2) (l 0xd040100551) (l 0xb419f9) e) (n (l 0x10286814aa) (l 0x2165f9) (l 0x1d0401d52) e) (n (l 0x81c0ad3) (l 0xa8202579) (l 0x850305a) e)) (n (n (l 0x18082c71) (l 0x824b0e9) (l 0x1018c02e6a) e) (n (l 0x38444daa) (l 0xc4f69) (l 0x181c1979) e) (n (l 0x80c346a) (l 0x8ec0479) (l 0x501f79) e) (n (l 0x80c0e5b) (l 0x1040100ad2) (l 0x34a571) e)) (n (n (l 0x10014f9) (l 0x1018240469) (l 0xa0180f3a) e) (n (l 0x8144cea) (l 0x1d0380571) (l 0x80c0e7a) e) (n (l 0x181c153a) (l 0x9a404f9) (l 0x82c1e79) e) (n (l 0x68101371) (l 0x1018100a52) (l 0x80c7c79) e)) (n (n (l 0x8ff71) (l 0x10185c0469) (l 0x105818085a) e) (n (l 0x10284c14d9) (l 0x1068180479) (l 0x978085a) e) (n (l 0x8020143ad2) (l 0xa425f1) (l 0x50217a) e) (n (l 0x81813e9) (l 0x541f71) e e))) (n (n (n (l 0x4fe9) (l 0x86012d9) (l 0xf1dc0bd2) e) (n (l 0x81c04d2) (l 0x81c04d9) (l 0x341979) e) (n (l 0x114014149a) (l 0x40090f79) (l 0x4041fe1) e) (n (l 0x18205d5a) (l 0x381459e2) (l 0x50f37a) e)) (n (n (l 0x8084cf9) (l 0x402443d9) (l 0x304010594a) e) (n (l 0x301041e2) (l 0x68383371) (l 0x10c18f9) e) (n (l 0x8a00ada) (l 0x1018c00479) (l 0x18601f79) e) (n (l 0x2d375a) (l 0x801c0bd2) (l 0x18209b5a) e)) (n (n (l 0x18241569) (l 0xa580479) (l 0x218180eba) e) (n (l 0x301c23aa) (l 0x1b02c0479) (l 0x9140e5a) e) (n (l 0x5840151a) (l 0xf40579) (l 0x58387f59) e) (n (l 0x402491d9) (l 0x1180100ad2) (l 0x793dd9) e)) (n (n (l 0x401013d2) (l 0x504379) (l 0x1030c0089a) e) (n (l 0x486ff9) (l 0xc779) (l 0x8107cd9) e) (n (l 0x3040103a5a) (l 0x8490679) (l 0x80c205a) e) (n (l 0x2037b9) (l 0x1a0400ad2) e e))) (n (n (n (l 0xec0579) (l 0x80c1369) (l 0x301c2faa) e) (n (l 0x80864f9) (l 0x2b833e9) (l 0x3102f9) e) (n (l 0x2c4152a) (l 0x8a404d1) (l 0x683c7f51) e) (n (l 0x1819ba) (l 0x381439e2) (l 0x818e4d9) e)) (n (n (l 0x2446f9) (l 0x10302404e9) (l 0x101810584a) e) (n (l 0x81040d2) (l 0x18703369) (l 0x9380eda) e) (n (l 0x10201414d2) (l 0x7179) (l 0x3de771) e) (n (l 0x1437e9) (l 0x581c0b32) (l 0x82c4a59) e)) (n (n (l 0x18a00579) (l 0x80201405d1) (l 0x500f7a) e) (n (l 0x181c236a) (l 0x10306004d9) (l 0x81cb0da) e) (n (l 0x18282c79) (l 0x68102571) (l 0x38a979) e) (n (l 0x306013e9) (l 0x1419f9) (l 0x5b6f9) e)) (n (n (l 0x81812ea) (l 0x80c4259) (l 0x181c396a) e) (n (l 0x401446da) (l 0x818e6f9) (l 0x1e9f9) e) (n (l 0x1c25f2) (l 0x82c2479) (l 0x8501c7a) e) (n (l 0x402437b9) (l 0x28384bf1) e e))) (n (n (n (l 0x3040240562) (l 0x2501379) (l 0x181c2f6a) e) (n (l 0x716a) (l 0x33c4f69) (l 0x1c5bf9) e) (n (l 0x685df9) (l 0x8a80469) (l 0x9c1fe9) e) (n (l 0x40108d5a) (l 0x3040100b52) (l 0x3078ef9a) e)) (n (n (l 0x300846f9) (l 0x40245779) (l 0x68180f3a) e) (n (l 0x20144de2) (l 0x9c5769) (l 0x58400f1a) e) (n (l 0x18b81579) (l 0x2c7169) (l 0xa979) e) (n (l 0x301013e9) (l 0x81c0bd2) (l 0x80c525a) e)) (n (n (l 0x19c0569) (l 0xa8200579) (l 0x50f17a) e) (n (l 0x286827e9) (l 0x10312404d9) (l 0x81018d9) e) (n (l 0x301c3f3a) (l 0x68202579) (l 0x1a00c205a) e) (n (l 0x58181369) (l 0x1068100a52) e e)) (n (n (l 0x242cf9) (l 0x1018084259) (l 0x2c215a) e) (n (l 0x8c64f9) (l 0x4b2f9) (l 0x1103c80f1) e) (n (l 0x40145dd2) (l 0x80201425d1) (l 0x504b79) e) (n (l 0x18201369) (l 0x4014a5f1) e e)))) (n (n (n (n (l 0x2013f9) (l 0x82012f9) (l 0x8a40ad2) e) (n (l 0x20086bd1) (l 0x3040100559) (l 0x3135f9) e) (n (l 0x302068152a) (l 0x30411c0569) (l 0x111f9) e) (n (l 0x20142cd2) (l 0x8542479) (l 0x2ca779) e)) (n (n (l 0xe00562) (l 0x8c012f9) (l 0x85c7cf9) e) (n (l 0x1020444cca) (l 0x44ef9) (l 0x1141979) e) (n (l 0x682cf9) (l 0x2f80579) (l 0x8181ef9) e) (n (l 0x1c2cda) (l 0x1419f1) (l 0x2ca579) e)) (n (n (l 0x18680569) (l 0x2500579) (l 0x8180e9a) e) (n (l 0x1c4dba) (l 0x68400551) (l 0x80c0f5a) e) (n (l 0x81c149a) (l 0x9800479) (l 0x150f9) e) (n (l 0x18101369) (l 0x10a8100a52) (l 0x4d87a) e)) (n (n (l 0x1018081479) (l 0x4680579) (l 0x850085a) e) (n (l 0x188c1479) (l 0x1018180479) (l 0x8111ed2) e) (n (l 0x38143af2) (l 0x86024d9) (l 0x81820da) e) (n (l 0x30e413e9) (l 0x58141f71) e e))) (n (n (n (l 0x81804f9) (l 0x8341279) (l 0x5d0f9) e) (n (l 0x1018100452) (l 0x1068100451) (l 0xc1979) e) (n (l 0x1020141492) (l 0x1018200479) (l 0x4701f71) e) (n (l 0x80c5c5a) (l 0x301c0bb2) (l 0x818f2da) e)) (n (n (l 0x246ff9) (l 0x18244369) (l 0xb019f9) e) (n (l 0x401041d2) (l 0xd832f9) (l 0x1cdff9) e) (n (l 0x28b815f1) (l 0x9780479) (l 0x8601ed9) e) (n (l 0x40fd5a) (l 0x181c0b72) (l 0x8344a59) e)) (n (n (l 0x82414f9) (l 0x401443d9) (l 0x1030100e9a) e) (n (l 0x10301022ca) (l 0x20c5f9) (l 0x82c0e1a) e) (n (l 0x1054771) (l 0x1df79) (l 0x68401f51) e) (n (l 0x18249169) (l 0x1188100a52) (l 0x542f9) e)) (n (n (l 0x1c13f2) (l 0x81842d9) (l 0x118818085a) e) (n (l 0x4846f9) (l 0x8500479) (l 0x97c085a) e) (n (l 0x181c3a7a) (l 0x8342479) (l 0x82c205a) e) (n (l 0x343779) (l 0x1c0bf2) e e))) (n (n (n (l 0x80c0479) (l 0x18e41369) (l 0x1030102eca) e) (n (l 0x30082cf9) (l 0x1105f79) (l 0x418d9) e) (n (l 0x28815b9) (l 0x1018600459) (l 0x583c7f59) e) (n (l 0x8180e9b) (l 0x10201438c2) (l 0x1939f9) e)) (n (n (l 0x60200827d1) (l 0x406c05b9) (l 0xa020095a) e) (n (l 0x81840ea) (l 0x87032f9) (l 0x181c856a) e) (n (l 0x28282cf9) (l 0x45e79) (l 0x683c8071) e) (n (l 0x401413e9) (l 0x581c0b72) (l 0x78d9) e)) (n (n (l 0x8a004d9) (l 0x381405f1) (l 0x8180eda) e) (n (l 0x81c22da) (l 0x4c4f9) (l 0x8c00e9a) e) (n (l 0x8020143f52) (l 0x81024d9) (l 0x1b02c1e79) e) (n (l 0x312413e9) (l 0x681c0b72) (l 0x143f9) e)) (n (n (l 0x246bf9) (l 0x82c4259) (l 0x81c38da) e) (n (l 0x301c279a) (l 0x1188180479) (l 0x353379) e) (n (l 0x81024d2) (l 0x5caf9) (l 0x18384b79) e) (n (l 0x18243769) (l 0x10c0141cd2) e e))) (n (n (n (l 0x1018240462) (l 0x824b479) (l 0x81c2eda) e) (n (l 0x80204441c2) (l 0x2c4f69) (l 0x13819f9) e) (n (l 0x1c35ba) (l 0x1d8a80569) (l 0x1ec1f79) e) (n (l 0xc197a) (l 0x15040100b52) (l 0x818e8f9) e)) (n (n (l 0x18084679) (l 0x3040240569) (l 0x18180f3a) e) (n (l 0x80201423c2) (l 0xa83369) (l 0xd00eda) e) (n (l 0x8b814d9) (l 0x71e9) (l 0x3ca979) e) (n (l 0x1037f9) (l 0x2181c0af2) (l 0x1a543d5a) e)) (n (n (l 0x208081571) (l 0x8540479) (l 0x818f0da) e) (n (l 0x18682769) (l 0x30a80569) (l 0x1018100e5a) e) (n (l 0x1030103e5a) (l 0x18202579) (l 0x1a02c205a) e) (n (l 0x501369) (l 0x854085a) e e)) (n (n (l 0x28086bf1) (l 0x301c05b9) (l 0x1820215a) e) (n (l 0x84c64d9) (l 0x3040700569) (l 0x110401fd1) e) (n (l 0x8145cd2) (l 0x381425f1) (l 0x8184ad9) e) (n (l 0x18201379) (l 0x40780bd2) e e)))) (n (n (n (n (l 0xc1369) (l 0xa413f1) (l 0x854305a) e) (n (l 0x3040100552) (l 0x681c0571) (l 0x3131d9) e) (n (l 0x102068149a) (l 0x40a80569) (l 0xe81f79) e) (n (l 0xb865f9) (l 0xa8202f6a) (l 0x50a779) e)) (n (n (l 0x2025f9) (l 0x8c41279) (l 0x301c59aa) e) (n (l 0x81c22ca) (l 0x68383331) (l 0x581c1939) e) (n (l 0xa025f9) (l 0x8090e79) (l 0x18201f79) e) (n (l 0x8108c5a) (l 0x381419f1) (l 0x1820a579) e)) (n (n (l 0x86804f9) (l 0xaf404f9) (l 0x8180eba) e) (n (l 0x18104d6a) (l 0x58400559) (l 0x2180c0e7a) e) (n (l 0x101810145a) (l 0x97c0479) (l 0x1ac1f79) e) (n (l 0x81012d9) (l 0x1058100a52) (l 0x2d4979) e)) (n (n (l 0xbc1579) (l 0x1919e9) (l 0x10a018085a) e) (n (l 0x10184c1459) (l 0x185f79) (l 0x9a408da) e) (n (l 0x1820965a) (l 0xa82569) (l 0xc0f7a) e) (n (l 0x18181369) (l 0x8141ef1) e e))) (n (n (n (l 0x18200579) (l 0x245569) (l 0x8147cf9) e) (n (l 0x20082cd1) (l 0x1018100459) (l 0xc19f9) e) (n (l 0x1018a0141a) (l 0x205f79) (l 0x347f59) e) (n (l 0x1c65ba) (l 0x1030100ad2) (l 0x850ac7a) e)) (n (n (l 0x302427e9) (l 0x82442d9) (l 0x181c596a) e) (n (l 0x1c41f2) (l 0x81832f9) (l 0x1f40f7a) e) (n (l 0x8020141592) (l 0x7169) (l 0x2d41f69) e) (n (l 0xc82cf9) (l 0xa81c0b72) (l 0x80c4a59) e)) (n (n (l 0x1401405f1) (l 0x544379) (l 0x1819f9) e) (n (l 0x304010234a) (l 0xa0200579) (l 0x2182c0e3a) e) (n (l 0x20a8c1571) (l 0x401025d9) (l 0x58401f59) e) (n (l 0x82490d9) (l 0xd040100b52) (l 0x5ccf9) e)) (n (n (l 0x18101362) (l 0x18204359) (l 0x304010394a) e) (n (l 0x381427d2) (l 0x18c779) (l 0x8f4085a) e) (n (l 0x58403a5a) (l 0x80c2479) (l 0x30384bb9) e) (n (l 0xc3769) (l 0x58400b72) e e))) (n (n (n (l 0x5f79) (l 0x80c1279) (l 0x3040102f4a) e) (n (l 0x18086b79) (l 0x9c1de9) (l 0x418f9) e) (n (l 0x201435e2) (l 0x2e8a80569) (l 0x1007ed9) e) (n (l 0x30102cda) (l 0x8020148fc2) (l 0x818b6da) e)) (n (n (l 0x3020082751) (l 0x186c0569) (l 0x301c19b9) e) (n (l 0x1820416a) (l 0x18203379) (l 0x81c84da) e) (n (l 0x80c505a) (l 0x13c5f79) (l 0x8341e71) e) (n (l 0x541369) (l 0x81c0ad2) (l 0xca179) e)) (n (n (l 0x68641531) (l 0xa8100571) (l 0x18e1f9) e) (n (l 0x101810224a) (l 0x818c4f9) (l 0x8c40e5a) e) (n (l 0x38143f72) (l 0x81824f9) (l 0x50215a) e) (n (l 0x68181369) (l 0x540f7a) e e)) (n (n (l 0x1820136a) (l 0x10300842d9) (l 0x101810384a) e) (n (l 0x181c275a) (l 0x20b3f9) (l 0x3d11f1) e) (n (l 0x486bf9) (l 0x8c024f9) (l 0x8384ad9) e) (n (l 0x82436f9) (l 0x8541c72) e e))) (n (n (n (l 0x48082cf1) (l 0x16779) (l 0x1018102e4a) e) (n (l 0x384441e2) (l 0x44ee9) (l 0x10819f9) e) (n (l 0x1810356a) (l 0x8a80479) (l 0x683c3371) e) (n (l 0x418da) (l 0xb040100b52) (l 0x5b8f9) e)) (n (n (l 0x341f71) (l 0xec1379) (l 0x228180f3a) e) (n (l 0x381423e2) (l 0xec3379) (l 0x8340e5a) e) (n (l 0x103010149a) (l 0x4780579) (l 0x2ca979) e) (n (l 0x401013d9) (l 0x201419f1) (l 0x1878ef5a) e)) (n (n (l 0x338081569) (l 0x10305c04e9) (l 0x106818085a) e) (n (l 0x6846f9) (l 0x1740579) (l 0x80c3c5a) e) (n (l 0x81c3e5a) (l 0x58202579) (l 0x1ac215a) e) (n (l 0xa0181369) (l 0x40141ff1) e e)) (n (n (l 0x28082cf1) (l 0xd030100571) (l 0x1820995a) e) (n (l 0x1820465a) (l 0x1018700469) (l 0x3911f1) e) (n (l 0x20146bd2) (l 0xa8102571) (l 0x18a1f9) e) (n (l 0x182013e9) (l 0x41340bd2) e e)))) (n (n (n (n (l 0x412f9) (l 0x18601369) (l 0x4a8780bd2) e) (n (l 0x181c0572) (l 0x181c0579) (l 0x310179) e) (n (l 0x101868142a) (l 0x40a80579) (l 0xe8215a) e) (n (l 0x8185cda) (l 0x8542e6a) (l 0x818a6f9) e)) (n (n (l 0x424f9) (l 0x302443e9) (l 0x10301058ca) e) (n (l 0x5840234a) (l 0x4033d9) (l 0x81c18d9) e) (n (l 0x84814f9) (l 0x80ce679) (l 0xa41ff1) e) (n (l 0x18102c5a) (l 0x381485e2) (l 0x18203d5a) e)) (n (n (l 0xa013f9) (l 0x4b0200579) (l 0x8180f9a) e) (n (l 0x8104cda) (l 0x385f79) (l 0x80c0eda) e) (n (l 0x20282cd9) (l 0x8f40479) (l 0x68387f51) e) (n (l 0x302491e9) (l 0x8780ad2) (l 0x2d735a) e)) (n (n (l 0x301013e2) (l 0xd1969) (l 0x8183cda) e) (n (l 0x204827d1) (l 0x1058180479) (l 0x980085a) e) (n (l 0x301c3aba) (l 0x2f02579) (l 0x40eda) e) (n (l 0x81812f9) (l 0x58400b52) e e))) (n (n (n (l 0xa80569) (l 0x80c1269) (l 0x8f40a7a) e) (n (l 0x58400552) (l 0x1104fe9) (l 0x2c1979) e) (n (l 0x101810141a) (l 0x18a40571) (l 0x2c7f59) e) (n (l 0x81064da) (l 0x80201439c2) (l 0x50e579) e)) (n (n (l 0x18242769) (l 0x30245769) (l 0x81c58da) e) (n (l 0x18104162) (l 0x407033b9) (l 0x59380f3a) e) (n (l 0x381415b2) (l 0xe05f69) (l 0x1014e79) e) (n (l 0x201413e1) (l 0x2281c0b72) (l 0x1c579) e)) (n (n (l 0x10280814f1) (l 0x81442d9) (l 0x58180f3a) e) (n (l 0x4419f9) (l 0x30a405f1) (l 0x82c0e5a) e) (n (l 0x1636a) (l 0x1c25f9) (l 0x1b0341e71) e) (n (l 0x401813e9) (l 0xa820095a) (l 0x5cef9) e)) (n (n (l 0x81012d2) (l 0x8344259) (l 0x7019f9) e) (n (l 0x8146eda) (l 0x10a0180479) (l 0x1ef79) e) (n (l 0x401025d2) (l 0x1c979) (l 0x1030601c9a) e) (n (l 0x436f9) (l 0x8400ad2) e e))) (n (n (n (l 0x10302404e2) (l 0x80c12e9) (l 0x5c19f9) e) (n (l 0x18082c79) (l 0x344f69) (l 0x419d9) e) (n (l 0x81434ea) (l 0xa8a369) (l 0x683c3331) e) (n (l 0x18106b5a) (l 0x40400bd2) (l 0x850925a) e)) (n (n (l 0x18086f79) (l 0x86c04f9) (l 0x30400f9a) e) (n (l 0x80c406a) (l 0x80c3279) (l 0x18400f5a) e) (n (l 0x19f9) (l 0xe00569) (l 0x80c1e79) e) (n (l 0x81412e9) (l 0x81c0af2) (l 0x4a0d9) e)) (n (n (l 0x1040571) (l 0x10201404d1) (l 0x180fba) e) (n (l 0x80c4c6a) (l 0x316c05f1) (l 0x18101979) e) (n (l 0x1020143e52) (l 0x40490779) (l 0x1a01820da) e) (n (l 0x3024b569) (l 0x81c0ada) e e)) (n (n (l 0x80c126a) (l 0x3040084359) (l 0x3040108f4a) e) (n (l 0x80c6e5a) (l 0xcb369) (l 0xe81f71) e) (n (l 0x482cf9) (l 0x8c42479) (l 0x1018601c5a) e) (n (l 0x68201379) (l 0x1058141c72) e e))) (n (n (n (l 0x30082cf1) (l 0x82c1279) (l 0x1068182e6a) e) (n (l 0x10204440c2) (l 0x1ec4f69) (l 0x4019d9) e) (n (l 0x81034da) (l 0xec5f79) (l 0x30601fb9) e) (n (l 0x1c8d7a) (l 0x41300bd2) (l 0x4da7a) e)) (n (n (l 0x2c1f79) (l 0x8245679) (l 0x500f3a) e) (n (l 0x10201422c2) (l 0x1104005d1) (l 0x80c0e5a) e) (n (l 0x304010151a) (l 0x568f9) (l 0x583c8079) e) (n (l 0x1c13f9) (l 0x10201c0ad2) (l 0x80ce879) e)) (n (n (l 0x150081569) (l 0x30405c0569) (l 0x101818085a) e) (n (l 0x288c14f9) (l 0x1030085679) (l 0x1018c0085a) e) (n (l 0x412c0ada) (l 0x82024f9) (l 0x1b02c205a) e) (n (l 0x81812e9) (l 0xc0141ff1) e e)) (n (n (l 0x301c05b2) (l 0x10301004d9) (l 0x101820085a) e) (n (l 0x40286815a2) (l 0x18210d79) (l 0x1d0381f71) e) (n (l 0x1419f2) (l 0x10201424d1) (l 0x81852da) e) (n (l 0x4024b579) (l 0x544b79) e e)))))
def pd5 := treeBank extraWords 7 381 (n (n (n (n (n (l 0x81812e9) (l 0x10181c2e4a) e e) (n (l 0x1038141492) (l 0x2180c1879) e e) (l 0x1018181269) (l 0xaf80479)) (n (n (l 0x10301012c2) (l 0x10a0180e1a) e e) (n (l 0x81c649a) (l 0x97c0e5a) e e) (l 0x56679) (l 0x10a8102451)) (n (n (l 0x1038444c8a) (l 0x3fc19f1) e e) (n (l 0xa8201369) (l 0x8501e79) e e) (l 0x10a8100451) (l 0xb038141931)) (n (n (l 0x18441969) (l 0x2dc18d9) e e) (n (l 0x1018101249) (l 0x13f79) e e) (l 0x405f59) (l 0x541979))) (n (n (n (l 0x6048082ce1) (l 0x8b018d9) e e) (n (l 0x1018b81459) (l 0x581cdf39) e e) (l 0x80c3669) (l 0x47079)) (n (n (l 0x1018101242) (l 0x1058180e1a) e e) (n (l 0x80c185a) (l 0x1018107c59) e e) (l 0x8f41279) (l 0x10381438c2)) (n (n (l 0x8019f1) (l 0x34c18d9) e e) (n (l 0x10301012c9) (l 0xeb69) e e) (l 0x20d030100451) (l 0x1a01c0ad2)) (n (n (l 0x18684669) (l 0x8c01899) e e) (n (l 0xa0201369) (l 0x850a679) e e) (l 0x1030a404d1) (l 0x10c0141ed1))) (n (n (n (l 0x18244669) (l 0x10301c1899) e e) (n (l 0x1038143e52) (l 0x10181c844a) e e) (l 0x1018201269) (l 0x81c24d9)) (n (n (l 0x18242c69) (l 0x8180e9a) e e) (n (l 0x201437e1) (l 0x1d03c8071) e e) (l 0x1030245669) (l 0xa8141971)) (n (n (l 0x1020144cc2) (l 0x8341859) e e) (n (l 0x18103769) (l 0x1d41d69) e e) (l 0x404fc9) (l 0x10581c0a12)) (n (n (l 0x28682ce9) (l 0x81c5ad9) e e) (n (l 0x10312412c9) (l 0x347859) e e) (l 0x4c679) (l 0x81c0ad2))) (n (n (n (l 0x1018241469) (l 0x1018180e1a) e e) (n (l 0x20482cd1) (l 0x81d1ed2) e e) (l 0x8245469) (l 0x8f42479)) (n (n (l 0x10181c0452) (l 0x87018d9) e e) (n (l 0x10201412c1) (l 0x11be9) e e) (l 0x8544259) (l 0x38145be1)) (n (n (l 0x81c4c9a) (l 0x80c1879) e e) (n (l 0x681c1371) (l 0x80c0e5a) e e) (l 0x68403351) (l 0x10201418d1)) (n (n (l 0x20682cd9) (l 0x90818d9) e e) (n (l 0x1058181269) (l 0x18793d59) e e) (l 0x80cb269) (l 0x1478d9)))) (n (n (n (n (l 0x18201369) (l 0x10185c7c69) e e) (n (l 0x4028282cd1) (l 0x9141859) e e) (l 0x68203739) (l 0x80d6869)) (n (n (l 0x3040101342) (l 0x1188180e1a) e e) (n (l 0x20c82cd9) (l 0x8f40e1a) e e) (l 0x9a412e9) (l 0x28b019e1)) (n (n (l 0x301c41a2) (l 0x3241979) e e) (n (l 0x8541269) (l 0x1018601e59) e e) (l 0x8504259) (l 0x10381418d1)) (n (n (l 0x84418d9) (l 0x66d9) e e) (n (l 0x10302490c9) (l 0x8504a59) e e) (l 0xe01d69) (l 0x81418d9))) (n (n (n (l 0x3048082c61) (l 0x10181c584a) e e) (n (l 0x10181c141a) (l 0x81cded9) e e) (l 0x3040243729) (l 0x20969)) (n (n (l 0x20242cd1) (l 0x8500e5a) e e) (n (l 0x302cd9) (l 0x9b0085a) e e) (l 0x10302442c9) (l 0x28b419e1)) (n (n (l 0x181c4162) (l 0x1a01969) e e) (n (l 0x40103799) (l 0x1d41f69) e e) (l 0x10681c0451) (l 0x10181c0a52)) (n (n (l 0x204028681482) (l 0x8c41859) e e) (n (l 0x30a413e1) (l 0x850f25a) e e) (l 0x10316c04d1) (l 0x8541e71))) (n (n (n (l 0x1018680469) (l 0xa0400f1a) e e) (n (l 0x10301c3e1a) (l 0x1a00c0e5a) e e) (l 0x18a41361) (l 0x1068102451)) (n (n (l 0x10301c0492) (l 0x850f05a) e e) (n (l 0x80201413c1) (l 0x1d0401f51) e e) (l 0x30406c0529) (l 0x58141971)) (n (n (l 0x284419e1) (l 0x313b79) e e) (n (l 0x81036d9) (l 0xd8a879) e e) (l 0x689c1d61) (l 0x430581c0a32)) (n (n (l 0x18685d69) (l 0x1f41979) e e) (n (l 0x1068181269) (l 0xc7859) e e) (l 0x818c679) (l 0x1058400a52))) (n (n (n (l 0x11401404d1) (l 0x1228180e1a) e e) (n (l 0x81418d2) (l 0x9a40e9a) e e) (l 0x1018c01269) (l 0x15040102551)) (n (n (l 0x38082cd1) (l 0x10181c384a) e e) (n (l 0x401437a9) (l 0x11379) e e) (l 0x15040100551) (l 0x290819e1)) (n (n (l 0x1018104c4a) (l 0x80c1959) e e) (n (l 0x181c1369) (l 0x1030384a99) e e) (l 0x3040703329) (l 0x1020147cd1)) (n (n (l 0x18682c69) (l 0x18401959) e e) (l 0x8501269) (l 0x18216569) (l 0x10301c2e8a)))) (n (n (n (n (l 0x80c1269) (l 0x10301c588a) e e) (n (l 0xc1979) (l 0x10581c1819) e e) (l 0x18203729) (l 0x9b00479)) (n (n (l 0x181c1362) (l 0x501979) e e) (n (l 0x818189a) (l 0x1018101859) e e) (l 0x9801269) (l 0x10301c0a92)) (n (n (l 0x10301040c2) (l 0x83134d9) e e) (n (l 0x301c13a9) (l 0x2d48069) e e) (l 0xd0301c0531) (l 0x2181418f1)) (n (n (l 0x10181c224a) (l 0x3066d9) e e) (n (l 0x3040249149) (l 0x1878d9) e e) (l 0xd85e79) (l 0x10681c0a52))) (n (n (n (l 0x18246f69) (l 0x301c5ba9) e e) (n (l 0x38282c99) (l 0x9f40e5a) e e) (l 0x1018243669) (l 0xd040102551)) (n (n (l 0x30242ce9) (l 0x50e179) e e) (n (l 0x81c8c5a) (l 0x2341fe1) e e) (l 0x3040244349) (l 0x28310171)) (n (n (l 0x81c40d2) (l 0x1a01979) e e) (n (l 0x1c37b9) (l 0x2d5079) e e) (l 0x10181c0459) (l 0x10a81c0a52)) (n (n (l 0x20302068140a) (l 0x181c5b69) e e) (n (l 0x10306012c9) (l 0x850e459) e e) (l 0x9740479) (l 0x1058141e71))) (n (n (n (l 0x18a01369) (l 0x1a0180e9a) e e) (n (l 0x20486bd1) (l 0x1a02c0e1a) e e) (l 0x8a412d1) (l 0x8a424d1)) (n (n (l 0x6020082cd1) (l 0x9b4085a) e e) (n (l 0x381413e1) (l 0x2341de1) e e) (l 0x10186c0469) (l 0x283102f1)) (n (n (l 0x10381422c2) (l 0x18310279) e e) (n (l 0xd040101351) (l 0x1a050205a) e e) (l 0xb3c4e69) (l 0x10581c0a52)) (n (n (l 0x81c349a) (l 0x93818d9) e e) (n (l 0x1741369) (l 0x2c7859) e e) (l 0x9b40479) (l 0x1028384ad1))) (n (n (n (l 0x1018a00459) (l 0x8500e1a) e e) (n (l 0x38142cd2) (l 0x9800e5a) e e) (l 0x9781269) (l 0xa81c2571)) (n (n (l 0x3020082c51) (l 0x18b41969) e e) (n (l 0x543769) (l 0x689c1f61) e e) (l 0xa81c0571) (l 0x801419d1)) (n (n (l 0x304419a9) (l 0x80c18d9) e e) (n (l 0x81c12d9) (l 0x1018384a59) e e) (l 0x1018703269) (l 0x11e8100a52)) (n (n (l 0x8a024d9) (l 0xd018d9) e e) (l 0x10a0181269) (l 0x1018a40451) (l 0x185c1969)))) (n (n (n (n (l 0x7169) (l 0x18b01969) e e) (n (l 0x418d9) (l 0x1c66d9) e e) (l 0x8343679) (l 0x47069)) (n (n (l 0x81c12d2) (l 0x81818d9) e e) (n (l 0x301c2c9a) (l 0x1066d9) e e) (l 0x97c1269) (l 0x287019e1)) (n (n (l 0x3040104142) (l 0x18313159) e e) (n (l 0xd030101361) (l 0x4181f61) e e) (l 0x10301c0499) (l 0xb0801c0b12)) (n (n (l 0x286846e9) (l 0x96018d9) e e) (n (l 0x1018249049) (l 0x818a0d9) e e) (l 0x20c779) (l 0x8540e5a))) (n (n (n (l 0x302446e9) (l 0xa01c1939) e e) (n (l 0x3020282c59) (l 0x1059380e1a) e e) (l 0x40245569) (l 0x681c2571)) (n (n (l 0x18246b69) (l 0x818e0d9) e e) (n (l 0x181c2c5a) (l 0x3d1371) e e) (l 0x1018244249) (l 0x18141971)) (n (n (l 0x1018104042) (l 0x8310059) e e) (n (l 0x68103771) (l 0x40a959) e e) (l 0x1107169) (l 0x12281c0a52)) (n (n (l 0x10201434c2) (l 0x581c5b39) e e) (n (l 0x316c13e1) (l 0x81938d9) e e) (l 0x8185e79) (l 0x34058400a52))) (n (n (n (l 0x8a012d9) (l 0x1068180e1a) e e) (n (l 0x81c24d2) (l 0x9780e5a) e e) (l 0x1018601249) (l 0xaf02479)) (n (n (l 0x3020086b51) (l 0x18701969) e e) (n (l 0xa8101361) (l 0x391371) e e) (l 0x8ec1279) (l 0x81418f1)) (n (n (l 0x9819b9) (l 0x80c1859) e e) (n (l 0x3040101349) (l 0x850205a) e e) (l 0x80c4e69) (l 0x11881c0a52)) (n (n (l 0x101810344a) (l 0x19081969) e e) (n (l 0x103024b469) (l 0x80ca059) e e) (l 0x1820b369) (l 0x8544a59))) (n (n (n (l 0x301c13a2) (l 0x218500e3a) e e) (n (l 0x8b864d9) (l 0x81c7c99) e e) (l 0xa501279) (l 0x10381424d1)) (n (n (l 0x10384440c2) (l 0x8b418d9) e e) (n (l 0x81436e9) (l 0x1030601e99) e e) (l 0x10381404d1) (l 0x228141971)) (n (n (l 0x10301c228a) (l 0x82c1859) e e) (n (l 0x1068101251) (l 0x3878d9) e e) (l 0x1d0400551) (l 0x68141971)) (n (n (l 0x1419f1) (l 0x10181c1859) e e) (l 0x1188181269) (l 0x12e8a80469) (l 0x85c18d9)))))
def pd6 := treeBank extraWords 6 111 (n (n (n (n (l 0x1018a01249) (l 0x547859) e e) (n (l 0x1018441849) (l 0xb241859) e e) (n (l 0x10a8101241) (l 0x13866d9) e e) (l 0x1018a41241)) (n (n (l 0x38242cd1) (l 0x10301c5a89) e e) (n (l 0x7028282c91) (l 0x9a01859) e e) (n (l 0x10301c1289) (l 0x581c6619) e e) (l 0x68404f41)) (n (n (l 0x308019a1) (l 0x1a0500e1a) e e) (n (l 0x38c82c99) (l 0x18306659) e e) (n (l 0x1068103651) (l 0x2381d61) e e) (l 0xb038145b21)) (n (n (l 0x10181c4042) (l 0x850e059) e e) (n (l 0x10201436c1) (l 0x97c1859) e e) (n (l 0x1030a412c1) (l 0x18387859) e e) (l 0x340581c0a12))) (n (n (n (l 0x10301c1282) (l 0x10185c1849) e e) (n (l 0x4028682cc1) (l 0x6980c1859) e e) (n (l 0xa8203729) (l 0x1019081849) e e) (l 0x9b01269)) (n (n (l 0x3020242c41) (l 0x1ce339) e e) (n (l 0x80c1859) (l 0x346659) e e) (n (l 0x20d030101241) (l 0x10581cde19) e e) (l 0x407149)) (n (n (l 0x10301c4082) (l 0x9b40e1a) e e) (n (l 0x18302c59) (l 0x9781859) e e) (n (l 0x1018103649) (l 0x11d69) e e) (l 0x1038145ac1)) (n (n (l 0x10284418c1) (l 0x1018701849) e e) (n (l 0x15040101341) (l 0x10181c5a49) e e) (n (l 0x10316c12c1) (l 0x53e59) e e) (l 0x11e81c0a12))) (n (n (n (l 0x6020242cc1) (l 0x1018b01849) e e) (n (l 0x38682c99) (l 0x871a01961) e e) (n (l 0x8543669) (l 0x1a00c1859) e e) (l 0x10a81c0451)) (n (n (l 0x6038082c91) (l 0x10a01c1819) e e) (n (l 0x3038282c19) (l 0x8313a59) e e) (n (l 0xd040103711) (l 0x9b00e1a) e e) (l 0x10681c2451)) (n (n (l 0x18801961) (l 0xe379) e e) (n (l 0x8020143781) (l 0x2c6659) e e) (n (l 0x10681c1251) (l 0x40eb49) e e) (l 0x20b038141811)) (n (n (l 0x8981899) (l 0x1018b41849) e e) (n (l 0xa81c1361) (l 0x10581c5a19) e e) (n (l 0x9741269) (l 0x507859) e e) (l 0x8541859))) (n (n (n (l 0x10181c1242) (l 0xa01c5b29) e e) (n (l 0x3020682c49) (l 0x9a01849) e e) (n (l 0xd0301c1321) (l 0x181c6659) e e) (l 0x20d0301c0411)) (n (n (l 0x3038082c51) (l 0x301c6699) e e) (n (l 0x38482cd1) (l 0x1adc1859) e e) (n (l 0x3040103709) (l 0x2381f61) e e) (l 0x10a81c2451)) (n (n (l 0x88018d1) (l 0x8501859) e e) (n (l 0xa8103761) (l 0x9801859) e e) (n (l 0x10181c1249) (l 0x30387899) e e) (l 0x381466d1)) (n (n (l 0x1030441889) (l 0xb466d9) e e) (n (l 0x10381412c1) (l 0x9f41859) e e) (l 0x9b41269) (l 0x283878d1))))
def pd7 := treeBank extraWords 5 15 (n (n (l 0x6038242c81) (l 0x15040103701) (l 0x20b038145a01) (l 0xa01c6619)) (n (l 0x3038242c41) (l 0x10a8103641) (l 0xb038146611) (l 0x4e259)) (n (l 0x1030801881) (l 0x10a81c1241) (l 0x10a01c5a09) (l 0x18b46649)) (n (l 0x1018801841) (l 0x20d0301c1201) (l 0x81ce219) e))
end Trees
namespace Cpd7
def R := chunk book pd7 (fun _ => none)
theorem cs {i n : Nat} {rs : List Nat} (ok : R i n rs = true) : SafeN pd7 i n := chunkSafe noNext ok
theorem c0 : R 0 8 [0xc1344,0xc1344,0xd1311,0xd1311,0x308,0x308,0xc3b08,0xc3b08] = true := by decide +kernel
theorem c8 : R 8 7 [0x30c,0x0,0x304,0x327c1304,0x0,0x0,0xc9f04] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, pd7 i = some t → ¬Possible full target t := by
  apply treeAfter
  exact (appendSafe (cs c0) (cs c8))
end Cpd7
namespace Cpd6
def R := chunk book pd6 pd7
theorem cs {i n : Nat} {rs : List Nat} (ok : R i n rs = true) : SafeN pd6 i n := chunkSafe Cpd7.safe ok
theorem c0 : R 0 8 [0x308c4704,0xc3800c4b23c4b10,0xc1800,0xc3801cff12c4b10,0xc180100366,0x306c270600706c1b06,0x306d5400,0x306d5401] = true := by decide +kernel
theorem c8 : R 8 8 [0xb11,0xc3b19c3f1b00b12,0x3c1b11,0xd171100c02,0xc3b19c6f0f00f12,0x355c4744,0xd1340c3344,0x355c4402] = true := by decide +kernel
theorem c16 : R 16 8 [0xd5711d0003,0x366,0x359d5766,0xc1359,0xd5766,0xd1711,0xd1759,0xc1b55] = true := by decide +kernel
theorem c24 : R 24 8 [0x345,0x30e,0x130c,0x5c3004,0x170c,0xc1004,0x1b04c3304,0xc1006c3b0c] = true := by decide +kernel
theorem c32 : R 32 8 [0x304c1304c130601805c1304,0xc2004,0xc2005,0x7c130c,0xc1007c130e,0x304c3007,0x1304,0x1304] = true := by decide +kernel
theorem c40 : R 40 8 [0x5c130c,0x5c1344,0xc1006c1007,0x304c3806c130ed1304,0x304c2312,0x304c2312,0xc2312,0xc2312] = true := by decide +kernel
theorem c48 : R 48 8 [0x304c1304c1306c4b0ec1304,0x308c4712,0x304c3006,0x304c3007,0x311c3b0ec4704,0x30ec3b06c3b0e,0xc130c,0x304c3006] = true := by decide +kernel
theorem c56 : R 56 8 [0x2306,0x230c,0x33b02706c4408,0x2755,0x318c3f3bc8f10,0x319c3f3bc8f10,0xd1711,0x30ec3b0e] = true := by decide +kernel
theorem c64 : R 64 8 [0x306c130ec3b06,0x355c4708,0xd1711,0x2b06,0x2b04,0x37a02f27c1b06,0x3270300bc440a,0x3345] = true := by decide +kernel
theorem c72 : R 72 8 [0x318c3f27c4312,0x319c3f27c4312,0x3708,0x34003711,0x304,0xd1711,0x3b27c1304,0x33bc100ec9f3a] = true := by decide +kernel
theorem c80 : R 80 8 [0xd1711,0xd1711,0xceb09,0x304c1304c1b5ac9f0cc1306ceb0c,0x340c4704c470e,0x304d1706d1704d1704,0xd6711c1311,0xc4745] = true := by decide +kernel
theorem c88 : R 88 8 [0x327d640e,0xd1727,0x340c1306d0306c1344,0xd1711,0xd1727,0xac3b04,0xc1b0602808,0xd1711] = true := by decide +kernel
theorem c96 : R 96 8 [0x33bd1745,0xd1711,0xd1727,0xcd1745,0x3304c1b3bc1b0ec1009,0x304,0x319c3f27c4312,0x30ec1304c131cc2306c1304c1304c1b04] = true := by decide +kernel
theorem c104 : R 104 7 [0x30ec1304c1308c1b04c1b04c3304,0xc3b04c130cc1304c1b04,0x30ec3b06c3b0e,0x30ec3b0e,0xc3b0ec1b0ed5706,0xc1b0ec3b04c1b06,0x306c130ec3b06] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, pd6 i = some t → ¬Possible full target t := by
  apply treeAfter
  exact (appendSafe (appendSafe (appendSafe (cs c0) (appendSafe (cs c8) (cs c16))) (appendSafe (appendSafe (cs c24) (cs c32)) (appendSafe (cs c40) (cs c48)))) (appendSafe (appendSafe (cs c56) (appendSafe (cs c64) (cs c72))) (appendSafe (appendSafe (cs c80) (cs c88)) (appendSafe (cs c96) (cs c104)))))
end Cpd6
namespace Cpd5
def R := chunk book pd5 pd6
theorem cs {i n : Nat} {rs : List Nat} (ok : R i n rs = true) : SafeN pd5 i n := chunkSafe Cpd6.safe ok
theorem c0 : R 0 8 [0x306c2312,0x308c1304c4712,0x306c1b06c1b09c2306c1b06c4706c1b06c1b12c1b06,0x30ac230ac2308c1708c1708c2b08c1b0cc1304c330ac170ac1704,0xc2704,0xc270ac2f17c1f04c2709c3b09c2709c2709c2709,0x331c1304c3b04,0xc2704] = true := by decide +kernel
theorem c8 : R 8 8 [0x309c2b0bc5f09c2731c3b09c2706c1b09c2709,0x304c477cc4b0ec1b06,0xc1308c4706,0x30800311c2306,0xc4704df711c3b11c4800c1b06,0x311,0xc477cc1b06c4800,0x704c4b12c8f12c9310] = true := by decide +kernel
theorem c16 : R 16 8 [0xc100100b12c8f12c4b10,0x304c4b3fd7712c4b10,0x3c1304c4b3fc4b12c9310,0x30400c0101312c4b12c4323,0x304c1304c1803c1304c1805c1b3fc4b12c1b12c1b10,0x309c2f06c2405c240400b09c2709c1709,0x309c1002,0x304c3b5dc1304] = true := by decide +kernel
theorem c24 : R 24 8 [0x309c2b0bc5f09c2709c270ec2709c270901709c2709c2709,0xc100101b12c8f12cab10,0xc270401802,0x35d,0xc100301f3dc4b12c8f10,0xc1304c730401f06c1006c1704c170ec13550130c,0x309c2f0901f09c2705c1309c270901705,0x304c671bc6f1bc4323] = true := by decide +kernel
theorem c32 : R 32 8 [0x30cc671bc6f2ac431b,0x2704c430fc6c08c6712,0xc1009c670fc6f0fc6312,0x304c431bc630fc6312,0xbc271102808,0xcc1304c431bc3c0ac6712,0x30403009c670fc3c0bc6f12,0x304c1304c100cc1b19c1b1bc3f1ec1b18c1b12] = true := by decide +kernel
theorem c40 : R 40 8 [0x344c670fc3f18cab0f,0x3709c4759,0xc1344c670fc3c0dcab10,0x3b59c3359,0x344c1344c670f03b1bc4b0f,0x344c671bc3f18c4b0f,0xfc4408,0xc1009c670fc6c0fcab10] = true := by decide +kernel
theorem c48 : R 48 8 [0x10c2711c1b5902b04,0xd13110430603c0e0340b,0x304d100cc671bc3c10c8f10,0xc3b17,0x30ec3b0ac3b17c3b0ec2b06c3b11c3b09,0xc9f1ecb323c3f0f,0x30cc9f1bcb30fc4b0f,0x3440470fc7b31c8f10] = true := by decide +kernel
theorem c56 : R 56 8 [0x30e04717,0xcc704c330c,0xd034404b0fcb310c6f12,0xc1b4004f1bc7b31c4312,0xc101304811,0x30ec3b0ac3b17c3b0ec3b0ac1b0e04f11c3b09,0xc1306,0x33ac2711] = true := by decide +kernel
theorem c64 : R 64 8 [0x3440530fcb323c3f10,0xc3b0b0530ec2411,0x15c2711c1b0c,0xc1304c1304c1b5ac3304c3015c1306c9f0cc1306ceb0c,0xc477dc4711cc415,0x34005b0fcb30fc4b10,0x30605b06c2704c1b06c1306c1306d681404b05c1b06,0xc3b1905b0ec2413] = true := by decide +kernel
theorem c72 : R 72 8 [0xc670fc973dc3f10,0xc670fc970fc4b10,0x0,0x30405f3dc8f23cab10,0xc2709c2f0905f09c1705c2709c2705,0xd5711ceb25cb32303710,0xc1b66c6414ce817c6710,0xc1704] = true := by decide +kernel
theorem c80 : R 80 8 [0x630fc9f1bc8f10,0x30d06304,0xd1711c9f25c9c0fc4b10,0xc1b55c6418c9f1901b10,0xd171106749cb010c4b10,0x306c1b1f06706c2706c9f06c1704c1b3ac4f06c1b06,0xc670fd271bcf710,0xc1b55c64160671901f10] = true := by decide +kernel
theorem c88 : R 88 8 [0x701bc181a,0x1dc101a,0x7f0607b04c1b04,0xc1b04c1820c1b06c1b06c241e0741bc1b06,0x306c1b06c1b04c1820c241fc101cc1b06c1b06,0x21c201a,0xc1022c1304c1304c1021c1304c201bc1304,0x22c201c] = true := by decide +kernel
theorem c96 : R 96 8 [0x308c13040841d,0x306c1b06c1b09c230608b06c1b06c1820c1b06,0x24c1823c1b04,0x9706c1823,0xc1825c1b0409377,0x9c26c101a,0x30cc1b06c3b06c1308c1b06,0x2806f0609b06] = true := by decide +kernel
theorem c104 : R 104 8 [0x2906f0e09f43,0x3060a428c1b43c181c,0x1dc1026,0x30e0770409f77,0xab0607b0608f04,0xc102bc1b04c381ec3b04c1343c1306,0xc1b0e0ac2ac1824c1343c181f,0x306c1b04c1b06c1b09c13060802a0a025c1b06] = true := by decide +kernel
theorem c112 : R 112 8 [0x306c1b06c1306c1b09c7f06c13060802b0a706c1306c1b76c1b06,0x306c3312,0xc3306c4712,0xc1b06c1b06c270cc1b06c4706c1b06c1b06c1b12,0x308c1304c4712,0xb306c3312,0xc1b08c482c,0xb706c3312] = true := by decide +kernel
theorem c120 : R 120 8 [0x306c202d,0xc1b08c1825,0x2ec130cc1708c1304c3306c1312c1304,0x30a0bb12,0xc1b08c2312,0x306c1b06c1b09c2306c1b06c4712c1b06c1b12c1b06,0x308c1b06c4b12,0x2fc2312] = true := by decide +kernel
theorem c128 : R 128 8 [0xc1b08c1b06c1b12,0x21c1026,0x308c4711c471108704c3027,0xc2022c13080a306,0x311c2311c4711c4422c4711c13110a706,0xc4706c4712,0x311c1b0ec4706c4b06,0xc1708c1711c3312] = true := by decide +kernel
theorem c136 : R 136 8 [0x308c1b06c4712,0xc1b04c1830c1b06c1b09c4b04c1306c1b06,0xc1b06c1306c1b06c2704c1830c4b040b306c1b06,0x306c1b06c1b06c2708c1b06c4712c1b06c1830c1b06,0xc2b08c2709c2711c202ec270cc270cc2b09c2712c2709c2706,0xc1b08c1b06c1b12,0xc1831c2706c1b06c4706c1b06c1b12c1b06,0x3090bb08c2312] = true := by decide +kernel
theorem c144 : R 144 8 [0x308c1304c2708c2309c2709c2708c230a,0xc1b08c4712,0x306c1b06c2706c1b06c4706c1b06c1b12c1b06,0xc1b05c182fc1b09c2306c1b06c4706c1b06c1b12c1b06,0x3090bf11c2312,0x306c1312,0xc1306c3b12,0xc1b06c1b06c2714c1b06c3b06c1b06c1b06c1b12] = true := by decide +kernel
theorem c152 : R 152 8 [0x3040bb12,0xc9b0ec1308c4b0e,0xc9b0ec1308c4b0ec1b06,0xc242ec2711c2312,0x306c1b06c1b06c1b06c1b04,0xc101d,0xc3032c1b0cc1b04c101e,0xc1832c3f04c181f] = true := by decide +kernel
theorem c160 : R 160 8 [0x306c1b04c1b06c2432c1b06c1b04c1b06c1820,0x306c1b06c1b06c1b06c1b04,0xcf06c1823,0x3060cf0fc1306c4824,0x306c1b060cc25,0x30ec130ec3b04c130ec530e0cb0ec1033c3b04c3304c102a,0x3060cb0fc1306c1b06c482b,0xc2308c3b04c2b08c1305c2304c1304c2b06c1304c1b04] = true := by decide +kernel
theorem c168 : R 168 8 [0xc3b04c130ec1034c3b06c3b0e,0x30ec1304c1304c2306c47040d304,0xc1b06c1b06c1b06c4706c1b06,0x306c1b06c1b06c1b06c4706c1b06,0xc3b08c1304c1304c3b06c1304c1034,0xc4711,0xc4706c3b11,0xc3b04c1304c3b04c1304] = true := by decide +kernel
theorem c176 : R 176 8 [0xc1304c1304c1b06c1035c1304,0xc1305c2304c230cc2704c3305c3b040d704c170c,0x304c2308c1b06c1308c2308,0xc1708,0x306c1b04c482c,0x306c1b04c482d,0xc1b09c4b0eddc2e,0xc1306c4708] = true := by decide +kernel
theorem c184 : R 184 8 [0x315c2709c2706c4709c2709c2709c2708c1b06,0xc2706c4708,0xc1b09c4b0eddc2f,0x308c1304c4712,0x306c1b06c1b09c2306c1b78c4706c1b06c1b12c1b06,0x308c1304c4712,0x306c1b04c1b06c2712de304c1b04c1b06c1830,0x304c1306c2708c4b0eddc2e] = true := by decide +kernel
theorem c192 : R 192 8 [0x306c2709c1b0ac4b0eddf11,0xc1b06c1b09c2306c1b11c1b06c1306c5306,0xc1b09c4b0eddc31,0xc2308c2708c1308c230ac2308c4711c1306c330cc2b04c2b1fc2706,0x309c1308c1309c4709c2309c330ac2706c270a,0x30ac230ac2308c1708c1708c2b08c1b0cc1308c330ac170ac1704,0x304,0xdb06c1b04] = true := by decide +kernel
theorem c200 : R 200 8 [0xc1836c1304c1306,0x306c1b04c1b06c1b06c2436c1b06c1304c1b06,0xc1b06c1306c1b06c2723de304c1304c1b06,0xc1309c5f23,0xc1323,0xc101d,0x37c1b06c101e,0xc1837c3f04c181f] = true := by decide +kernel
theorem c208 : R 208 8 [0xc1b06c1306c1b090df06c1b04c1306c1820,0xc4711,0x304c670fc3f27c8f10,0x33ac2711,0x304c670fc3f3ac8f10,0xceb09cef08,0x33ac2f11c470e,0xceb09c4706] = true := by decide +kernel
theorem c216 : R 216 8 [0xceb09c4706,0xceb09c2711,0x30ec2f66ceb09,0xd1311,0xe438c1b04,0xc4711,0x33ac273bc1704,0x38dc2711] = true := by decide +kernel
theorem c224 : R 224 8 [0xe043ac2709cef11c1838,0xce83b0eb8dc3f06c4439,0x33ac2781,0x3cc430fc633bc8f10,0x3cc630fc3f3ac8f10,0x304c670fc3f3ac8f10,0x304c6742c3f3a0df10,0x304c6725c3f8dc8f10] = true := by decide +kernel
theorem c232 : R 232 8 [0x3040f304c1304c1304c1b19c1b0f0eb3bc1b23c1b10,0x3cca30fe0719c8f10,0x304c670fc3f3ac8f10,0x3dc670fc3f3ac8f10,0xdbf11c270ec4706,0x309c1b06,0x3dc670fc3f18c8f10,0x382c2711] = true := by decide +kernel
theorem c240 : R 240 8 [0x3ec2711c1b04,0xdbf110fb82c4711,0x304c6725c3f820db10,0x304c6742c3c3ec4032,0xd1311c4711,0xc1b06c2711c1b09c4706c1b0ec1b06,0xc2711c2711,0x3cc630fc3f18c8f10] = true := by decide +kernel
theorem c248 : R 248 8 [0x304c670fc3f3ac8f10,0x304c630fc3f18c8f10,0xff0ec3b0e,0xc1b06c1040c1b04c3b0ec3b04c1b06,0x309c5f06c2440c2709c2f04c1b6f0ff04c5f09c2709,0x304c670fc6f27c4b10,0x41c2711c1b06,0x344c4441c1327c1306] = true := by decide +kernel
theorem c256 : R 256 8 [0x304c671bc3c41c4b10,0xdfb06,0x304c670fc3f27c4312,0x42c2711c1b0c,0xd031110b04c9f04c470e,0x304c670fc3c42c4312,0x4410f06,0xde846c2445c9f11c1843] = true := by decide +kernel
theorem c264 : R 264 8 [0xc9c4711b3bc3f06c4444,0x48c430fc6327c4312,0x48c630fc3f27c4312,0x304c6725c3f27c4033,0x304c670fc3f27c4312,0x304c6725c3f3bc4312,0x30412304c1304c1304c1b19c1b0f11b27c1b10c1b12,0x48ca30fdeb19c4312] = true := by decide +kernel
theorem c272 : R 272 8 [0xc670fc3f27c4312,0x49c670fc3f27c4312,0x4bc244ac470c,0x34012f3bc1b11,0x304c670fc3f3bc4312,0x304c670fc3c4bc4312,0x4cc130c,0x13304] = true := by decide +kernel
theorem c280 : R 280 8 [0x304c670fc3f27c4312,0x304c670fc3c4cc4312,0x49c670fc3f18c4312,0x4dc2711c1b0c,0x340c444dc1311ceb0e,0x304c671bc3c4dc4312,0x13b09c9f04c4f04,0xc104fcef0413b11c9f3a] = true := by decide +kernel
theorem c288 : R 288 8 [0x382c2711,0x50c2711c1b0c,0x359c3850c9f82,0x3591470e,0x304c1304c1b5ac3304c3051c1306c9f0cc1306ceb0c,0xc3304c1053c1306c5b08c1304c9f0cc1306c5f06c2852c1b05c170c,0x54c2f11c1311c1b0ec4f05,0x306c3706c2783c1b27c1b05c1304c1b0cce854c1853c4f06c1b0c] = true := by decide +kernel
theorem c296 : R 296 8 [0x304c1304c13061570cc130c0fb06c9f04c3304c1b82c330c,0x15b86c4713c1311,0x30ee1b5915f09,0x16711c2f661635ac444bc9c3e1584dc9f11c1b0e1073a13b06,0xd0311d4f06,0xd1711c1b11,0x345c4711,0xc1304c1304c13061684bc1304c1b1cc473bc1b0cc1306ceb0c] = true := by decide +kernel
theorem c304 : R 304 8 [0xc3304c330415f04c1b04c9f0cc1306c1304c1b5aceb0c,0xc130416b06d175ac1b0415706e0f04d0340d6b06c1306c1344dbf55d67a6c1b06,0xc1b06cec58c1b06c2783c1309c9f06c1b09c273ad644fc1b06,0x340c445bc9f3a,0x304c1306c3304c3311c1306c470cc1b11,0x304c1304c1b5ac1304cec5cc1306c9f0cc1306ceb0c,0xc305d10f0cc3b06c1304,0x17b0ac2443c1038] = true := by decide +kernel
theorem c312 : R 312 8 [0x30e17b0e1770611039,0x5fc2711c1b0c,0x1833b17f27,0x61c2711c1b0c,0xc1340c4461c1311c470e,0x62c2727c1b04,0x304c1304c1304c1b5ac1304cec62c1306c9f04c1306ceb0c,0x188631185fc3f061845d] = true := by decide +kernel
theorem c320 : R 320 8 [0x62c277ac1b0c,0x304c1304c1306d6b0cc130c17f04c1306cef0cc1306e370c,0xc1304c1304cef04c13061930e11b04c1306c7311cef06c303ac185ec1304,0xc130419304c1304d6863c130611f04c1b4018306c130ec103b,0x19704,0x65c1304,0x304c6749c3c5fc4312,0x304c670f1973bc4312] = true := by decide +kernel
theorem c328 : R 328 8 [0x304c671bc3c61c4312,0x48c630fc3c62c4312,0xc3b0ec3848c383cc1318c130fc133bc431bc1312,0x66c670fc3c59c4312,0x304c670fc3f3ac8f10,0x304c670fc3f27c4312,0x304c670fc3c5bc4312,0xc1304c1304c1b04c1b04c1b04c1306c1b04] = true := by decide +kernel
theorem c336 : R 336 8 [0x49c670fc3c5cc4312,0x304c3b0ec5c49c103dc1319c130fc133bc431bc1312,0x36fc477d10b06,0xc1304c136fc1306c1304dbf40c1306c136f,0x37dc1b06,0x66c670fc3f18c4312,0xc3b04c131cc1304c1308c1b04c1304c1b04,0x304c1706c1708c1304c1304c2317c1b08c2b05c1b06c1067] = true := by decide +kernel
theorem c344 : R 344 8 [0xc1b04c1b05c1305c1306c3b06,0xc3b04c1304c131cc3b04c1304c1304,0xc3b04c1304c1304c2306c1b04c3304,0x304c1708c1308c1304c2305c2b04c7305c1b06c1068c2308,0x30ec1304c1304c3304c1b04,0x304c1708c2304c230cc2b08c170ac1706c1b041a713c2308,0x30ec1304c7304c1304c1308c1b04c1304c3b04,0xd0311c4711] = true := by decide +kernel
theorem c352 : R 352 8 [0xc2711c2711c1b11,0xd0311c4753c4704c1b06,0xc1304c2706c1f05c1f05c1f0dc1f04c3704c2b07c171cc1f07c1f05,0xc2308c2b08c2305c2305c1708c2308c1b0cc1308c330cc1304c530ac1705,0x30ac230ac2308c1708c1708c2b08c1b0cc1304c330ac170ac1704,0xc1305c1b05c230cc2704c3305c2b04c1b08c1304c1706c1304,0x304c2704c1b04c1306c2b09,0xc1304c1304c1b06c106ac1304] = true := by decide +kernel
theorem c360 : R 360 8 [0xc1305c2304c230cc2704c3305c3b041ab04c170c,0x304c2308c1b06c1308c2308,0x48c630fc3f18c4312,0x304c630fc3f18c4312,0x304c670fc3c15c4312,0x1af0ec3b0e,0xc186cc3b0ec1b0ee1306,0x306c1b1f1b304c1b14c1704c1b14c246bc1306c53090ff44c2b06c1b06c4f0c] = true := by decide +kernel
theorem c368 : R 368 8 [0xc1b091b70ec270ec3b04c3309c1709,0xc1b06c106ec1b06c106dc3b0ec3b04c1b06,0x304c1b0e1bb0ec3b0ec1305c1b04c130ec386bc1344,0x306c1306,0xc4709c1b11,0x304c630fc3f18c4312,0x306c1b04c1b06c1314c1b0ec1b06,0x306c1304] = true := by decide +kernel
theorem c376 : R 376 5 [0xc1304c5309c1840c1705c130ec3b06c5304c1304c2709c1304c1705,0x30ec186ec270610304c5b06c3b5ac386cc1b04c1b09d5709c130ac270a,0xc27061bb05c1314c1705c130ec3b06c7f04c1304c2709c1304c1705,0xc1b0dc1b06c1b09de306c1b06c1b06c1b06,0x34bc2706] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, pd5 i = some t → ¬Possible full target t := by
  apply treeAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (appendSafe (cs c8) (cs c16))) (appendSafe (cs c24) (appendSafe (cs c32) (cs c40)))) (appendSafe (appendSafe (cs c48) (appendSafe (cs c56) (cs c64))) (appendSafe (cs c72) (appendSafe (cs c80) (cs c88))))) (appendSafe (appendSafe (appendSafe (cs c96) (appendSafe (cs c104) (cs c112))) (appendSafe (cs c120) (appendSafe (cs c128) (cs c136)))) (appendSafe (appendSafe (cs c144) (appendSafe (cs c152) (cs c160))) (appendSafe (cs c168) (appendSafe (cs c176) (cs c184)))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c192) (appendSafe (cs c200) (cs c208))) (appendSafe (cs c216) (appendSafe (cs c224) (cs c232)))) (appendSafe (appendSafe (cs c240) (appendSafe (cs c248) (cs c256))) (appendSafe (cs c264) (appendSafe (cs c272) (cs c280))))) (appendSafe (appendSafe (appendSafe (cs c288) (appendSafe (cs c296) (cs c304))) (appendSafe (cs c312) (appendSafe (cs c320) (cs c328)))) (appendSafe (appendSafe (cs c336) (appendSafe (cs c344) (cs c352))) (appendSafe (cs c360) (appendSafe (cs c368) (cs c376)))))))
end Cpd5
namespace Cpd4
def R := chunk book pd4 pd5
theorem cs {i n : Nat} {rs : List Nat} (ok : R i n rs = true) : SafeN pd4 i n := chunkSafe Cpd5.safe ok
theorem c0 : R 0 8 [0xc1304c131cc1306c130cc1708c1304c3306c1312c1304,0xc2001c1708c1711c2312,0xc1304c1304c270600b05c1305c7304c1304c7305c1305c3305c6b04c171cc131cc2401c1b0cc1305c7304c2704c1709c4b05c731c,0xc270ac2309c2709c2b0bc2b08c1b0900b09c2711c2000c270ac2708c2b09c2712c2709c2709,0xc2308c2b08c2b08c2305c2305c230ac2308c1708c170cc3305c131cc2b08c1b0cc1304c330ac170ac1704,0xc2711c3b04c1306c2708c4b0ed1c00,0x311cc305c170cc170cc4b0ed1c01,0x30dc1704c1316c1f05c1f05c1708c1f05c1708c1304c2706c1f05c1708c1f05c1708c1f0dc1f05c130ac3717c370ac1f05c171cc1f05c1f05] = true := by decide +kernel
theorem c8 : R 8 8 [0x304c1308c1308c1b04c2305c2304c1f05c2304c1308c1708c1307c4f08c330ec1304c1b06c1b06,0xc2709c1b09c1b09c2706c2721c270bd4f06c2709c2706c2706c5709c2712c2b09c7f09c2709d0f09c2709c2402,0xc3704c1304c5b07c1707c1707c1704c1307c1b06c1708c1f04c2307c3707c130dc3707c1f05c1f07c170500f05c2308,0x306c2004c4b23c4b36ca800,0x308c1304c4712cff36c4b36d2801,0xc1b06c1b06c2708c170ac1b11c1b06c1b06c2405c273fc4b12c2736c274ac2402,0x30bc1322c5317c270b01722c2f0bc3b170130bc130bc5f04c2f0bc2f0bc3704c1304c2f0b,0xc5f0ac3b0ac3b0ec130ec3b04c5f04c2f17c3709c3b0ac1b0ec1311c3804] = true := by decide +kernel
theorem c16 : R 16 8 [0xc3b0ac2b1dc2b0bd7b0ac130ac2b1dc2b0ec770ac3b0bc2704c3b1dc7704c5b0bc7715c2b0bc2c05c131dc130b,0x30ac230ac2308c1708c1708c2b08c1b0cc1704c330ac130ac1705c1712c5312c5b24c172ac1403,0xc1305c1705c2323,0x309c2709c2309c2709c5f0bc5f06c2709c2704c1b09c2723c5f0ac2709c2709c2709,0xd970ec1304c4b04cab4cc2b04c1309,0x331c1006c170ec1305c1b05,0xcc407c2704d7704,0x309c1b09cc709c270b02306c2715c1b0ac2f17c2709c1704c2731c3b0901b06c2715c5709c275dc2709c2705c1709c7309] = true := by decide +kernel
theorem c24 : R 24 8 [0xc2f04c8b14c5f09c2c08c2f31c3b1701f0bc1304c2f09c270bc2f0dc130bc2f0b,0xc2704c2324c475d,0x309c230bc1b09c5708c2f24c2309c1b09c5721c2b05c1305c2b09c275dc1705,0xcc70ed3305cc006c1709c2705,0x30bc3b04c3709c2f17c4807,0x30bc2f0ac2f0ac2f22d7b0acc70bc2f09c2f09c770bc130bc2709c2f0bc4b0bc2f0bc2c08c2f1dc2f04,0x308c2308c230ac2308c1708c1705c230ac2308c1708c170cc3305c2b05c2308c170cc1308c3305c1304c530ac1705,0xc1305c1b05c2306c2304c2304c1b05c3308c3305c2b04c1b08c1306c1706c1304] = true := by decide +kernel
theorem c32 : R 32 8 [0xc1b06c1b15c2706c1f09c1f05c1b06c2f09c5706c5706c1306c1309c1f09c1f07c1f07,0x2706c3306c3306c1b05c2705c1b0cc1b0cc1b09d2f0cc1705c1b0cc1b0cc1b12c3b04c1b05c7306c1b06c170c,0xc1009c470ec4b0ec270ac1315d2b30,0xbc370802b11c2b0ac1709,0xc1b0603306c1704c1b06c1b21c1b09c5306c1b06c27abc1311d3f06c271fc1b06c5721c1b12c240ac1b06c1b05c1b0cc1705c1b1c,0xc47040330bc470ec234fc4704c480bc1315c2709,0x370dc4705c2b04,0x311c3b0bc4704c3b11c440dc270ad2b09] = true := by decide +kernel
theorem c40 : R 40 8 [0x3b0dc4730c1709c2704d1c0a,0xc1304c1304c2304c2304c100ec3308c1308c1306c5308c1304c1308c1308c330ec131fc1305c530ed1c0dcc00b,0xc330cc330cc330ac1306c330ac130cc330ac1b21c1b05c330cc1317c5b0cc1b04c130cc1304c1b15c3304c2b06c330c,0xc3705c1304c5b07c1707c1707c1705c2304c1309c1b07c1708c1f05c1708c1f0dc1f04c3717c370ac1f07c1707c1707c1707c4f13,0x30dc1704c1316c1f05c1f05c1708c1f05c1708c1304c2706c1f05c1708c1f05c1708c1f0dc1f05c130ac3717c370ac1f05c1f05c1f05c1f05,0xc1b06c1b06c1307c1706c1b0bc2715c1306c2306c5715c1306c2304c130dc1309c270ac2709c1304c1f04c1707c1f04c1707c1b05,0x306c1b06c1b04c1b04c1f05c1b06c2f09c1b15c5704c1b0cc1b15c5704c1b0cc1b04c1304c3704c2709c2709c2709c1f04c1707c1b05c1f04c1707c1b05,0x306c1b06c1b04c1b04c1f05c1b06c2f09c1b15c5704c1b0cc1b15c5704c1b0cc1b04c1304c3704c2706c2709c2709c1f04c1707c1b05c1f04c1707c1b05] = true := by decide +kernel
theorem c48 : R 48 8 [0x304c1704c1316c2b05c1f05c1f05c1304c2b06c1b16c2b05c1308c1706c370dc3707c1307c1f07c2b05c174ac1f13c1f05,0xc470ed337fc4711c470ec470ec4b0403b3003009c2709c2709,0x306c1b06c1f04c1b06c2f09c2704c1b0cc5704c1b14c3704c270ac1b14c1f09c1304c1b04c4f07c1f04c4f06,0x430603f12c4b23c4b12d7710,0x11c1312c4b5dc4b12c4323,0x4f060480fc1312c4b12c4b24c4323,0x306c130605306c1b0904811c1b06c2712c273fc4b12c2712c275dc2710,0x306c1b04c1b06c2704c181404c10c1b06c2415c2712c4b12c2712c2710c2723] = true := by decide +kernel
theorem c56 : R 56 8 [0xc1b0804016c9763d3f31c4312,0xc1017c3b04d7713c1705,0xc2304c131104728cfc17d3f31c4312,0x306c1b06c1b09c2306c1b06c4706c1b06c1814c1b06c2418c273f0332cc2731c2710c2712,0xc2f04c8b14c5f09c2c18c2f0bc2f0ec5c16c2f04c2f17c130bc2c15c2f0bc2f0bc3704c2f0bc2f0b,0x30ec1705c1b05,0xc2f04c2b0bc2b0bc8b0bc2f04c270bc2f04c130bc2f0bc2f0bc2f0dc2f0bc2f0b,0x670603f12c4b23c4b24cab10] = true := by decide +kernel
theorem c64 : R 64 8 [0x306c18190401ac4b23c4b12cab10,0xc1306c101bc1b04c1306c3304c1305c135dc170c,0x30404712cf41bc4b12c8f10,0xc301cc1b0cc130404b12cf712c4b24c8f10,0x30ec130ec3b04c130ec530e0730406704c1013c101dc1312c1312c1312c8f2ac1310,0x306c1b04c1b0907306c1b04c1b06c1814c241ec273dc4b12c2712c2723c2710,0x304c1316c1304c370907b0dc3704c3704c5b0407704c2c1ac3704c3704c2f04c3705c170dc1316c2f0b0570dc2f0dc3705,0x30ec1304c3b04c1312c1312c1312c1324c1b2ac1310] = true := by decide +kernel
theorem c72 : R 72 8 [0xc3b04c3723c1304cc363c5f09c2704,0xc2f0ec130dc3709c2f1706b04d0016,0x30ed301bc133005f06c1705c4f05,0xc2f0bc2b0bc2b0bc8b5ec2b0bc2f0bc2f09c2f09c770bc2c1ec130bc5b0bc2f0bc2f0bdd30bc2f0bc2c18c130bc130b,0x30ac230ac2308c1708c1708c2b08c1b0cc1304c330ac170ac1704c1728c534fc5b19c171bc1712,0xc131bc6f18c6f18c4323,0x7f06c131bc6f1bc6f19c4323,0xc1b06c1b0dc1b09c130607f04c2719c271bc6f1bc2718c2710c2723] = true := by decide +kernel
theorem c80 : R 80 8 [0x8306c131bc6f1bc672ac431b,0x30608319c6f1bc632ac431b,0x311c1311c4704c3311c3311c470ec3020c181fc3b19c3b1bc3b1bc3b1bc472ac4310,0x311c1306c4704c1b1bc1b1bc1b1bc3b18c1b2ac1b10,0x8b0608710c3f1bc3f18c6712,0x23c1310c3f18c3f18c6f12,0x9b0609421c1310c3f0f09319c6f12,0x306c130609f06c1b0609423c2710c271bc3f1ec2718c2719c2712] = true := by decide +kernel
theorem c88 : R 88 8 [0x306c1b06c3706c130609f0609822c1b06c2719c270fc3f1ec2718c271bc2712,0x30608b18c3f1bc3f18ca800,0xc130408f10c6f18c3f18d2801,0xc1b06c1b06c1b13c1b06c1b06c1b0609f06c2718c271bc3f1ec2718c274ac2402,0x28d0310c3f0fc6319cab0f,0xc1310c3f18c3f18cab10,0x2ac1b40c1310c3f0f0a719cab10,0xc1b06c3706c1b090a828c1b06c1b06c2719c270fc3f1ec2718c272ac2710] = true := by decide +kernel
theorem c96 : R 96 8 [0x30e0a318c3f0fc632acab0f,0xb340c1b04d0310c3c2bc671bc4b0f,0xb740c1310c6f0fc6319c4b0f,0x2dc182c0a319c3f0fc631bc4b0f,0xbf0608710c3f1b0bb19cab10,0x306c182f08b19c3f1bc3f18cab10,0x30408f10c6f18c3f18c8f10,0xc70bc4430c1b070b82b0a705c4c24c4f05] = true := by decide +kernel
theorem c104 : R 104 8 [0x3040cb06c1340c130409710c6f0f0c319c8f10,0xc1832c102f0b02a09b19c3f0f0c723,0x306c1b0dc1b06c170a0c82dc1b06c1827c2719c271bc3f1ec2718c2723c2710,0xc3b0ec3b0ec3b13c3b0e0b706c1318c131bc130fc1318d9712c3b0f,0xcc433c3b4dc5f06,0x30ec3b0ecc70ec1034c470ec3b08c230ac3b17c3b06c330ec3b0ac1b0ec470ec2304d3709c3b06c1b11,0x30ec130ec5317c3b0e0d30ec3b1dc2b0ac3b0dc3b13c1311c3b0bc130dc1033,0x311c1322c9f04c1311c470bc13040cf0b] = true := by decide +kernel
theorem c112 : R 112 8 [0x311c130bc1304c4711c9f04c1331c2709,0xc130cc130cc1304c1b86c2b0cc1304c9f04c330cc1311c1306c330ec1304c1b16c3b66c130ec1034c130bc1304,0xc1304c3304c1b04c1b04c3304c3304c1306dfb06c130cc3304c4704c1306c9f0ce3f04c3b04cc70ec1309c1304c131f,0x309c2f06c2709c2f7bc2706c2715c1715c170ac2709c1705,0xd8304c1705c4f05,0xc2f0bc2f0dc8b0dc2b60c2f0bc3709c2f0dc1309c270bc2f0bc2f0bc2f0bc370d,0xc1b19c6724c937bc6710,0xc3b19c9727d8310c9b10] = true := by decide +kernel
theorem c120 : R 120 8 [0xc3b25c6327d8310c9b10,0xc1b19c674dc9319c9310,0x308c1b08c1b19c6724c9319c9310,0xc3b0ec1b0ec3b0ec3b0ee5f06c1319c1349c1327c1310cc712c3b10,0x304c1304c3706c370ac1304c330ac330ec130dc1366c3b04c370bc370d,0xc1304c1306c1304c1304c1305c1b05c1b04c3304c1b0ce3f0ec130ec1709c1305c1314,0xc3b0ec3b0ec1b0ec2b44c1349c1318c1327c1310cc712c3b10,0xd71ec7b2ccb323c3f0f] = true := by decide +kernel
theorem c128 : R 128 8 [0xc3835c2327c7b2cd8f0fcb30f,0x36c3306c1b1ec6f2ccb30fc4b0f,0xc30360d727c7b2cc3f1bc4b0f,0x30ec3b08c3b08c3b0ac1036c3b11c1327c131bc132cc130fcb312c3b0f,0x30ec4727c7b27d5f1ecb310,0xc4711c3711c470ec2306c4435c3b27c3b1ec472cc4723c471ec3f10,0x30ec230ec3b0ec3b04e5b11e5f0ec1327c131ec1327c131ecb312c3b10,0xc4711c3711df311c4711c4436c3b27c3b1ec472cc471ec4712c3f10] = true := by decide +kernel
theorem c136 : R 136 8 [0xc330cc330ac3306c3304c3306c3304c3304c1315c5704c2b0ac1b0cc2b1ec7324c5b0fc572cc530f,0xc1b06c230ac2706c3308c1b08c270cc1309c1b0ac2b17c330ac1b06,0x37d0328c3f1ed2b4dc8f10,0xc4437c2038c3f1ecc763c434a,0xcc7040e706c1705c174a,0xeb40d0328c3f2cc9310c6f12,0x3bc2b40c1328c6f1e0e74dc4312,0x30a0ec3a0dc3cc3f1ecc710c6f12] = true := by decide +kernel
theorem c144 : R 144 8 [0x311c4711c4706c4708c4711c1b0c0ef06c383dc3b1bc3b1ec3b31c3b1002712,0x30ec130ec5317c3b0e0f70ec3b0ec770ac2b0ec3b0dc103cc470ec2f04c37040e30e,0xfb0dc1309c170a,0xc4704c2f11c4711c130ec8c3ed8f09c2704,0x311c1b18c3f1ec403ec400d,0x33ac470bc9f11c4709d283f,0xc1b28c3f0fc9f23c3f10,0x10306d0328c3f2cc9323c3f10] = true := by decide +kernel
theorem c152 : R 152 8 [0x311c2440c47060dc41c3f3ac8f0f,0xc3b04c8b0ec1304c3b0e10718c13040e30b,0xc4711c1b11c4711c4706c1b11c1b7cc3b18c3b0fc3b1ec3b10c3b1003b12,0x30cc130410f04c1b16c230cc130c10b04c4f06c4f08c1304c9f0cc1306c5f06c283fc1705c170c,0x11311dff27c4711c1b09c1839c4c42,0xc1b06c1b06c1b06c1306c1b06c8444c1b05c2705c1311c9f15c1b06c5721c1b3ac2731c1b06c1705c1706c1843,0x311c3327c3f1ec9f0fc4b10,0x36fc1b28c3f0fc9f0fc4b10] = true := by decide +kernel
theorem c160 : R 160 8 [0x30811708c1b06d0328c3f2cc930fc4b10,0xc1304c130dc130411704c1b04c3304c30400eb04c1846c1b0fc1b2cc3f1bc1b12c1310,0x311df445c47060ec47c3c44c3f12,0xc1b06c1b1f11f06c3709c3704c1b06c1846c1b0ec9f0ac1b04c1b06c1306c5b061070b0f30dc3706c3706,0x304c1b04c170ac1306c1b28c1b0fc1b24c271bc1b12c1310,0x30dc1704c1316c1f05c1f05c1708c1f05c1708c1304c2706c1f05c1708c1f05c1708c1f0dc1f05c130ac3717c370ac1f05c1f05c1f05c1f05,0x306c1b06c1b04c1b04c1f05c1b06c2f09c1b15c5704c1b0cc1b15c5704c1b0cc1b04c1304c3704c2709c2709c2709c1f04c1707c1b05c1f04c1707c1b05,0xc2308c2b08c2305c2305c230ac2306c3305c2308c330ac170ac1705c1728c531ec5b24c170fc174a] = true := by decide +kernel
theorem c168 : R 168 8 [0xc1304c1314c1304c1b5ec2b04c1304c5304c1304c5304c3b04c130411f04c3b04c630ec1345c130ec103dc130bc1304,0xc1725c3f0fc9b3dc3f10,0x48c1725c3f25c673dc3f10,0xc2705c2448c2706c2b05c2709c2f19c3f1ec2f26c2f3dc2f0fc2710,0x12725c3f25c670fc4b10,0xc130612719c3f0fcc70fc4b10,0xc1304c130dc1049c1305c3b04c3848c3b04c1b19c1b0fc1b25c3f1bc1b12c1310,0xc4725c6328c4364c4328] = true := by decide +kernel
theorem c176 : R 176 8 [0xc1725c6328c6323c4310,0xc2705c2725ca328c6723c4310,0xc4711c4715c4705c4759c3b42c3b18c3b28c3b10c3b10ca312,0xc2725d9328c6710c4b10,0xc1742c6328c6310c4b10,0xc2713c1705c2742ca328c6710c4b10,0x306c1304c3b06c1b25c1b28c1b18c271bc1b12c1310,0xc1323cf44ac8f23cab10] = true := by decide +kernel
theorem c184 : R 184 8 [0x12f06c1323cf723c8f7bcab10,0xc1b06c1306c1b0912f06c1304c1b06c244cc273dc8f23c2723c272ac2710,0xc104ac1b05c4f05,0x30bc2f0bc3722c370ac2f0bc2f0bc3709c2f0b1330dc130bc2f0bc2f0bc2f0bc2f0bc3704,0x318c9b18c9f23c6310,0xc1b0dc1b06c1b06c1b06c2306c2719c2726ceb2cc2723c2718c2710,0x318c3f0fc604ac6310,0x13709c4728c972cc93230a710] = true := by decide +kernel
theorem c192 : R 192 8 [0x304138481004d12c2a,0xc2709c270913b09c2b05c2705c2f1910727c2f19c2c4cc2f19c2710,0x13f0dc1b06c4f04,0x306c1319cc44fc9f18c4b10,0x318cf718c9f18c4b10,0xc1b0dc1b06c1b06c1b06c1b06c1b06c2719c273d1132cc2718c2712c2710,0x14364c3f27d371bc8f10,0xc1050c1851c3f1e13f1bc8f10] = true := by decide +kernel
theorem c200 : R 200 8 [0x52c4728c9727c902ec4b10,0x30414c49140520bc19,0xc270414f1914727c671906b10,0x318c3f0fc631806f10,0x305df742c3f0fcf71bcf710,0x15309c4706c3328d272cc9030c4b10,0xc1304c1304c1b5ac3304c3054c130614b0cc13061370cc1855c1b25c1b2c0c71bc1b12c1310,0xc4c56c1705c1342c3f49c671bcf710] = true := by decide +kernel
theorem c208 : R 208 8 [0x30415c56114540c81c,0xc1304c730415f04c1053c1304c130ec135513b04c1b19c1846c1855c6719c181dc1310,0xc2705c2456c2778c2709c270ac5709c2f19c3f1ec2f3dc2f1bc2f3dc2710,0xc2709c2457c2709c2709c2705c2f1911f27c2f19c2f19c2c1ec2710,0x306c4704c3311c1b18c1b24c1b24c4718c1b24c1310,0x304c1304c3306c1b04c1b25c1b0fc1b24c271bc1b12c1310,0xc1304c130dc1b0dc2b04c1304c130ac13041470dc1304c530ec1345c3b04c370bc3704,0x309c1b0917309c1b0916f0b16859c1858c1709c2705c2709] = true := by decide +kernel
theorem c216 : R 216 8 [0xc185fc1b06c130617b06c185dc2b04c1b04c2058c1704c1b05,0x18305c145d16708,0x304c1304c1309c1861c1704c171cc1304c131cc2704c171cc171ac2460c185ec1305c7304c2704c170916f05c731c,0xc2709c2709c1b091870bc2709c185fc2709c270917309c2708c2709,0x64c2463c2b0618b47,0x69c286819c6619746c230ac2858,0x30e1ac6ac1465d1c59,0x3051bb09c170e1b46c19862c1b05d1b08c1305c245a] = true := by decide +kernel
theorem c224 : R 224 8 [0xc2706c246fc2704c1709c2f06c245b1b06a19c63c2709c1706,0xc2704c1b091c309c1b09c1304c270bc2b09c1b0916c6dc106b1a309c1b09c2743c2705c2709,0xc2709c2b06c2709c1b09c2b0bc2b06c1b091c309c1b091bc6e1a70619309c1b09c2743c2709c2709c245c,0x71c1309c3312,0xc2072c2304c4712,0x306c2473c2704c271cc2709c570bc3305c1309c2472c4709c1309c270ac1309c2709c1709c2712,0xc270ac2309c2709c2b0bc2b08c1b091cf09c4708c2471c2709c2709c2712c2709,0x1d304c1308c4712] = true := by decide +kernel
theorem c232 : R 232 8 [0x76c1309c130ac4875,0x1e304c2704c2877,0x1e704c1304c7304c1306c2304c171cc1304c1306c1063c1304,0x1ef06c1b07c1704c187ac1b05c1b09c1306c4b06c1b04,0x7cc1304c131cc3306c2304c130cc1708c1304c3306c1312c1304,0x304c1304c1309c187dc1704c171cc1309c1305c330500f04c171cc131cc2474c1b0cc1306c4b04c2704c1709c4b05c731c,0x304c107ec130cc1b08c1304c2704c3305c3304c1306c4b04c3306c1312c1304,0x1ff06d4726c187e1f47c1ec791e311c2708c4b061db11d47121c71219312cc330] = true := by decide +kernel
theorem c240 : R 240 8 [0xc1304c1304c4b06c2312,0x309c2b71,0x304c1080c1304c1304c7304c130cc1b08c1304c2704c3305c3304c1305c7304c3306c1312c1304,0x309c4480c2709c2309c4711c4b30,0x30cc4711c4711c448220706c170ac1865c445d,0xc1083c1708c1b04c1b05c2306c2304c185e20704c1b06c171cc2b0a19f05c1b05c7306c1708c1b06,0x30cc330cc3308c471121306c3306c130cc330cc1b04c1b0cc330cc1b0417b11c4482c1b1cc1311c47061a306c7304,0xc470cc2308c4711c470ac2311c2311c448420f11c4711c4706c2b11c230a1a715c4709c2309c205f] = true := by decide +kernel
theorem c248 : R 248 8 [0xc4485c2304c4712,0x30621b06c1305c1306c1b06c2721c1306c1306c7306c1885c1306c1b04c7f11c1309c2712c1b06c1b05c7304,0x311c2486c2351c1311c2712c2709,0xc4460c1708c1481c206a,0xc1306da888c4b04c13511d31121f08cc060c4705c7304cdb05c7304c1b06c448520b121cb121af12cc330,0xc4705c3305c1305c4711c4b30,0x308c1304c1304c4712,0x307c1707c4708c4887] = true := by decide +kernel
theorem c256 : R 256 8 [0xc4474c1708c1b11c2312,0xc2088c2708c2711c2312,0xc2706c248ac2709c2f06c2489c4b06c1875c2709c2705c2705,0x306c248bc2704c271cc2709c1704c271cc570bc2b09c2706c1b11c4b09c2704c1709c2489c2709,0x309c2b08c2709c2709c2b0bc2b08c1b0922f09c47081db12c2b09c2309c2709c248ac2709c2709,0xc270ac2309c2709c270bc5706c2461c2483c2079c270ac2708c2b09c246fc2709c2709,0xc3705c2f0923307c1705c2307c1707c1705c2c87c2721c1708c27061eb07c1705c2f0cc370ac1f0dc1f0bc4b07c1705c1f05c171c,0xc188ec188dc1b09c1b09c9b06d47061f709c1b09c848cc6b06c274bc1861c248b2208621306c2712c1b091cf09c2709c4870c4b09d2f4b] = true := by decide +kernel
theorem c264 : R 264 8 [0x306c131cc1304c1b05c1306c171cc1306c1b09c1b06c2709c1b06c2712c1b06c1b09c2306c1b06c4706c1b06c1b12c1b06,0x306c2709c2705c1315c2f0ac2709dab09c1311c2709c2704c1709c2771c2709,0xc2709c1b09c1b09c2715c2f15c1b09c2709c4706c2480c2715c2721c5709c2709c2712c2709c2709d2f09,0xc1b06c1b06c1b06c2708c1b06c2706c2706c3709c1b09c1b06c4706c1b06c1b12c1b06,0x23f08c2306c1b07c1708c13061eb06c1706c2708c2304c1b08c2312c1b06c1b06,0xc770ac2f0bc2f0bc470a23c7bc2f08c2f0ac230bc2f12c2f0bc2f0b23309c2f0b,0xc3706c2f0924307c1707c1707c170bc4715c1b08c1f06c2309c170bc3707c3707c2f07c1f05c1403c1f05c2307c1f05,0x309c2708c2709c2709c2c90c2306c247dc2709c2711c207cc4b0ac2708c2309c2712c2709c2709] = true := by decide +kernel
theorem c272 : R 272 8 [0xc2708c2709c2f06c2492c2709c4491c2709c2b09c2712c2709c2709,0x309c208dc2351c2709c2308c1b09c2312,0x30ac2309c2494c2b0bc2b08c1b0924f09c2711c207fc270ac2708c2b09c2712c2709c2709,0x95c1309c1312,0x30425b0ac3b12,0xc1b0925f09c2704c271cc270ac2f17c2709c170425b0ec2709c1315c2709c2709c2712,0xc2704c1309c2709c5f0bc5f04c1b0925f09c3b0425709c2709c2709c2709c2712,0x98c1b06c1f05c1b05c13061eb06c2706c1312c1b06c1304] = true := by decide +kernel
theorem c280 : R 280 8 [0x309cb898c1306c271225747,0x99cbb0ec1704c4b0ec9b0e,0xc109ac1b04c1b04c1b06c1b06c1306c9b06c271fc1099c1b05c7304c1b04c1308c1b12c3b04c1b05c7304c1b06c171c,0xc109acbb0ec1b04c1312c3b04c2708c1309c9b0e,0x307c1707c3b04c4887,0xc1326c3b05c1704c17042671225b47,0x26f08c2306c1b07c1708c13061eb06c170bc1b09c8708c1306c1708c2312c1b06c1b06,0x304c5f0bc2f0bc2f0ec1098c2c9bc130bc5f04c2f0bc4b0bc2f0bc2f0bc2c8cc2709] = true := by decide +kernel
theorem c288 : R 288 8 [0x309c2706c2706c2709c2f16c2706c2726c270bc2b06c249ac2706c2706c2709c2709c4b09c2497c2709c2743,0xc1304c2304c2306c1308c1708c1307c1708c1308c1308c330ec1304c1b06c1b06,0xc2711c3b04c1304c1b09c2309c1b09c4b0ed1f11,0x311cc305c170cc170cc4b0ed1f11,0x309c2706c2706c2709c2706c2721c270bd4f06c2709c2706c2706c5709c2712c2b09c7f09c2709d0f09c2709c2721,0xc3b17c2b10,0x306c249cc2b0cc270cc2709c170cc3b09c2709c3304c1b09c1705c271cc2706,0xc2709c1309c2717c1b0927309c2704c1b09c2709c1704c2709c2709c2710] = true := by decide +kernel
theorem c296 : R 296 8 [0x2770fc1705c1059,0x30527f09c149ec3f06c2705c1704c145a,0x309c3306c24a0c2704c3309c270b27b0c27709c2709c171cc1306c2706c1709c245b,0x309c2709c1b09c1b09c2b06c24a0c2709c2f0fc189fc2706c2709c1b0ac2b09c2709c2709c2709c245c,0xcc305c170cc170c2770ecb860,0x309c2706c2706c2709c2f53c2709c2706c2706c2709c24a0c270927309c2709cbb09c2709c2461,0xc272ed3306c2712d3000,0xcbb4cc1704c1705c1312d3001] = true := by decide +kernel
theorem c304 : R 304 8 [0xc2709c1b09c1b09c2706c272ec270bdfb06c2709c1b09c2706c2709c2712c2709c2784c2709c2402,0x304c1308c1308c1b04c2305c2304c1f05c2304c1308c1308c330ec1304c1b06c1b06,0x311c1304c7304c130ac3305c2304c3306c1304,0x304c1304c1315c1b21c1704c1704c1304c7315c1305c3304c1704c7315c4706c3304c1704c5704c1709c7305c7304,0x306c24a1c2b0cc270cc2709c330ec2709c3304c1b09c4f05c271cc2706,0xc3b06c130ec1306c38a1c3b0ec3b05c1b0ec1714c1306c2b0ed330ec4304,0xc1b0ec3b0ec3b0ec3b15c3b06d330ec4304,0xc1314c1304c1309c1305c1304c1314c270627305c1309c3b05c5304c1714c1309c2705c2704c7f14] = true := by decide +kernel
theorem c312 : R 312 8 [0xc1b1fc1b0ec1b0ac1b09c1b0ec18a1c270627304c1b0ac7f0ec2706c131fc3b09e1309c130ac7f09c431c,0xc1314c1304c1309c1305c1309c18a1c1704c5305c5304c270ec1b04c1714c1309c2705c2704c7f14,0x309c3b04c1706c2704c173025712,0x30ed3315c1b3025b12,0xc2709c1b09c1b09c2706c2726c270bdfb06c2709c1b09c1b09c2709d2f09c2709c2497c2709c2712,0x28f0928b0fc1b09c4862,0x29309c2b08c24a2c1063,0xc24a4c3f04c1306c270628f0ec4864] = true := by decide +kernel
theorem c320 : R 320 8 [0xc1b0ec130e2770ec130ec2b1cc3b04c1b06c3b04c106a,0x2770fc1705c130ec486b,0x306c2b08c3b08c3b0e29706c3b1fc2b08c3b0827b0ec1306c10a2c3b04c7f0ac3b0ac7305c1306c1308c186c,0xc14a6c270527b0fc1b09c1705c1709c2b0cc486d,0xc1304c1304c130ec130ec1304c730429b04c3b0429704c1b0fc38a3c130ec1314c1305c730ec130ec131fc1305c530ec489fc406e,0xc1b1fc1b0ec1b0ac7f06c2706c131cc1b0ac1b1fc2b06c270628304c7f16c38a5c1b0929304c7f06c270ac1314c5309c246f,0x309c2709c1b09c1b09c2706c24a0c270bc3f0629b09c2706c2706c2709c271fc2709c4b09c2709c2470,0x308c230ec1308c1308c1304c1304c2b08c1305c2304c1304c2b06c1304c1b04] = true := by decide +kernel
theorem c328 : R 328 8 [0xc3304c1708c1306c2304c2313c2304c2304c1b06c2304c2b05c1705c1308c2308,0x305c1304c1708c1304c1307c1704c1306c1304c2305c2b07c2305c2b05c1b06c10a7c2308,0x304c1708c1308c1306c13042a705c2304c230cc2704c3305c3b042a304c170c,0x304c130ac130ac1b1fc1704c171cc1304c131cc1704c1704c730ac3b06c13042a704c130ac170ac8705c7304,0x30cc330cc3309c18aac170cc1704c330cc3309c1305c131cc2711c1b0cc3306c1309c1305c2705c7304,0x308c230ac230ac2308c1708c1708c2b08c170cc3305c131cc2b08c1b0cc1304c3304c170ac1704,0xc2308c2308c2309c2304c2308c2b08c230ac230cc18aac1306c7f0ac2308c4711c1306c330cc2b04c2b1fc2706,0xc2308c2b08c2b08c2305c2305c230ac2308c2b08c170cc3305c131cc2b08c1b0cc1304c3304c170ac1704] = true := by decide +kernel
theorem c336 : R 336 8 [0x30cc330cc3309c18abc170cc1704c330cc3306c1305c330cc3305c131cc2711c1b0cc3306c1309c1305c2705c7304,0xc2709c2309c2309c270ac1b09c870cc1b092af09c2711c4709c470ac2708c2b0cc2b09c2706c2709,0x30cc330cc330cc2b0cc130cc3304c330cc330ac1b21c2b04c5306c1304c330cc1304c5715c2b0ac5304c2308,0x304c1304c1306c13042b305c1304c4304c5706c1304c3b06c1706c10a8c1304,0xc130cc1305c2304c2304c230cc1304c5306c1708c1308c1304c5706c330ec10acc130ec1b06c1706c10a9,0x304c1304c2304c1b08c1308c4f08c1308c5706c2317c3b06c1706c1308c2308,0x309c4711c1306c3b11,0x2b711c4711] = true := by decide +kernel
theorem c344 : R 344 8 [0x3062bb05c3306c3306c3306c3306c30adc570cc3b09c1b06c1706c1b0cc330c,0x2bb04c4715c3b26c270ac1311,0xc4711c18adc1b11,0x309c2709c1b09c1b09c9b09c1b09c87092bb0ec1b09c2b09c7f09c2709c2709c24abc1b06,0xc3704c1304c5b0ac1707c1707c1704c130ac1b06c1707c1308c370dc1f04c1f0dc1f05c1f0ac170500f05c730a,0x30dc1304c1316c1f05c1f05c1f05c1708c1304c2706c1b0ac1708c3704c3704c3717c130ac1f05c7307c1707c170500f05c2308,0xc3717c1304c2306c2305c2304c5f09c4f06c2305c4f04c3b06c1306c1308c2308,0xc1304c3b04c13042bf04c1304c2b04c1704c1304c3b05c130ac1304] = true := by decide +kernel
theorem c352 : R 352 8 [0x304c1708c1308c1308c1b04c1b04c1304c5308c170ec10afc1304c1706c1b06c2308,0x304c1304c130ac1b1fc1704c1704c2b042bf05c1305c131cc171cc170ec3b05c13042b304c170ac1314c1305c171c,0x304c1304c1304c1b04c13042bf04c18b0c1304c1304c1304c130ec1304c1b06c1b06,0x306c1f04c18b2c1b04c2b05c1304c1f04c18b0c2707c2709c18b1c1304c2304c1308,0xc1304c2304c2306c1308c1308c13062cb08c1308c1308c330ec1304c1b06c1b06,0x311c4705c1708c1308,0x3112cf05c1b0cc170cc4b0ed1c74,0xb4c270cc2b0cc2712c1075] = true := by decide +kernel
theorem c360 : R 360 8 [0x309c470ec1306c2708c4b112d30ed1c76,0x309c2709c2309c2706c272ec5f06c2721c2709c1b04c4709c5f09c530ac2709c2709c2708c1b06,0x309c4711c2706c3b11,0xb5c270cc2b0cc2712c1077,0x309c470ec1306c27082d70ed1c78,0xc1705c1304c2304c2304c1307c1b04c1f05c2305c2304c1f05c2305c2305c1308c1308c330ec1304c1b04c1b06,0x2db06c3306c3306c3305c3306c1f05c3305c1b0cc1b0cc1b12c3b04c1b06d7b06c1b06c187a,0xc370dc270bc10b6c4b04cc098c1311] = true := by decide +kernel
theorem c368 : R 368 8 [0x309c3b04c1306c27082930ecb879,0xc2711cc309c2706c2706c4b0ed1c80,0xc17042df04c1306c3305c3307c3306c3305c170cc3306c1b06c1b08c330c,0xc27112df04c1306c2708c4b0ed1c7c,0xc3706c2f092e307c1707c1707c170b2cf07c1706c2705c3307c1b0cc1f0dc1f0bc2f0dc1f05c1f05c1f07c170500f05c330c,0xc2709c1b09c1b09c2706c2721c270b2e306c2709c4b06c2711c2709c2712c270928709c2709d0f09c2709c247d,0xc17062e70bc1b09c3305c3307c3306c3305c170cc3306c1b06c1b08c330c,0x3112e709c4b06c2711c4b0ed1c7e] = true := by decide +kernel
theorem c376 : R 376 8 [0x309c3b04c1309c2304c3b11,0x2eb11c3b04c1306c2708c4b0ed1c7f,0x3082ef05c2305c4708c4b08,0xc1304c1304c27062f305c1305c7304c1304c7305c1305c3305c6b04c171cc131cd44bbc1b0cc1305c7304c2704c1709c4b05c731c,0xc270ac2309c2709c2b0bc2b08c1b092f309d4711c2306c270ac2708c2b09c2712c2715c2309c2709c2709,0xc4730c170cc170cc44adc4b0ed1cbb,0x309c2706c2706c2709c1b09c8709c2f53c1b51c27112bb06c5709c2712c2b09c7f09c2709d0f09c2709c24bc,0xc4705c3304c3b11] = true := by decide +kernel
theorem c384 : R 384 8 [0x3082f705c2305c4708c4b08,0xc4730c170cc170cc4b0ed1cbd,0x305c1304c1304c2304c2307c1304c1f05c2305c2304c1f05c2305c2304c137fc1308c1308c330ec1312c1306c530ed1f26cc087,0xc1f04c1f05c1f05c4b0ec4730d1f0ec1087,0x307c1f05c1f05c4b4ccc30ec1311,0x311cc309c2706c2706c4b0ed1c88,0xc1704c1304c1f04c1b05c1f04c1304c2308c1306c9b11c1308c2308,0xc270cc1b092fb09c130cc270cc2f12c3306d4709c5709c2705c7304c170ac1709c2489] = true := by decide +kernel
theorem c392 : R 392 8 [0x306c7f06c3b06c2b1fc1b09c1b04c7306c2b06c7f0ac1b1fc13062fb04c5b06c3b12c1b512d304c7f0ec2709c1314c5309c248a,0xc2709c1b09c1b09c2709c1b09c9b09c2f53c1b51c4b06c2711c5709c24bec2b09c7f09c2709d0f09c2709c248b,0x305c14bfc1b0cc1b0cc1304c1b07c170cc170cc1b07c170cc1708c1705c1b0cc1b0cc1b12c3b04c1b06d7b04c1b06c187a,0xc3705c1704c1316c1f05c1f07c1708c1304c2706c1f05c1f05c1708c1f0dc1f04c3717c130ac1f05c7307c1707c1705c2308,0x304c130bc130dc5b04c230dc5b04c2304c5b04dfcbfc3716c1308c3716c1308c3704c370cc130ac5b12c3717c1739c130ac2f87c2726c2f53c2c8c,0x305c1704c1308c1308c1304c1f06c1307c1708c1708c1307c1708c1708c1309c1308c1708c1307c1708c330ec1304c1b04c1b06,0x30bc3704c2f15c2f15c2cb6c2f04c2f09c2f09c3704c2f0bc2f12c770bc2b0bc2f09c2721c2f0bd4f0bc2f0be1f0bc130ac2f0dc5f0bc2c8c,0x305c1304c1308c1304c1f06c1b08c1708c1308c1708c1307c4f04c1306c1306c1308c2308] = true := by decide +kernel
theorem c400 : R 400 8 [0x304c1304c2304c23042db04c2304c2304c3716c2304c1316c1308c1308c130dc5f08c330ec1312c1306c530ed1f26cc09b,0xc0c1b0cc1b0cc1b06c1b0cc170cc1b07c170cc2f06c1b0cc170cc1b07c4f0cc1b12c3b04c1b06d7b06c1b06c1b0c,0xc2f09c2f09c2f0bc2f0bc270bc24c0c2f0bc2f12c2f0bdfb0bc2f0bd4f0bc2f0bc2f0ac2f0bc5b09c2721,0xc2709c2f06c2709c270bd4f06c2709c2709c1b09c271cc2b09c7f09c2709c2709c24c1c1b06,0xc2711c3f09c1b09c2706c2706c4b0ec488d,0x309c2706c270630b09c2706c2721c270bd4f06c2709c2706c2706c5709c2712c2b09c7f09c2709d0f09c2709c248e,0x30ac230ac20c3c1708c1708c2b08c870c2c71cc330ac170ac171c,0xc3704c1304c5b07c1707c1707c1705c2304c1309c1b06c171cc1f05c1308c370dc1f04c3716c370ac1f05c7305c731c] = true := by decide +kernel
theorem c408 : R 408 8 [0x30dc1b0bc24c4c1f05c1f05c1708c1f05c2f11c5706c3307c1706c2309c170bc3707c170dc2b07c2f07c170cc1f05c1f05,0xc1304c2f04c3716c130dc5b04c1316c130b2df06c1308c3704c230dc130dc1316c3705c130bc2f26c370b3131630f04c2308,0x304c1307c1306c1707c1304c1304c1306c2308c1b06c1308c2308,0x30dc1304c1316c1f05c1f05c1708c1f05c1708c1304c2706c1b12c171cc1f05c10a7c370dc1f05c130ac3716c370ac1f05c171cc1f05c1f05,0x308c2308c230ac230ac2308c1708c1708c2b0ac2308c1705c330cc1705c131cc2b08c1b0cc1304c3304c170ac1704,0x308c2308c230ac230ac2308c1708c1708c2b0ac2308c1705c2308c1705c330cc1705c131cc2b08c1b0cc1304c330ac170ac1704,0xc1304c2304c2306c1308c1708c1307c1708c1308c1308c330ec1304c1b06c1b06,0xc270ac2309c270ac2f0ac2306c24c1c2709c4708c4709c2b09c230ac1b09c7309c2309] = true := by decide +kernel
theorem c416 : R 416 8 [0x309c470ec1304c1306c2708c4b0ed1c91,0x309c2706c2706c2709c2706c2721c270bd4f06c2709c2706c2706c5709c2712c2b09c7f09c2709d0f09c2709c2492,0x309c1f09c1b09c18bac2706c2721c270bd4f06c2709c2706c2706c5709c2712c2b09c7f09c2709d0f09c2709c2493,0x304c1304c2304c23042eb04c2304c2304c3716c2304c1308c1308c330ec1312c1306c530ed1f26cc094,0xc1304c2304c2306c1308c1708c1307c1708c1308c1308c330ec1304c1b06c1b06,0x30dc1304c1316c1f05c1f05c1f05c1304c1f06c1b05c1f04c2307c3707c130dc3707c1f05c1f07c170531705c2308,0x31b04c1704,0xc14c8c270531f04c1b04c1705c1709c4f04] = true := by decide +kernel
theorem c424 : R 424 8 [0x309c1b0932709c1305c2709c2b0b31cc6c270ac2705c2b04c2b05c2709,0xc2709c2706c2706c2709c2706c24c9c130bc5b0632309c2706c1306c2704c2b09c2709c2709c2709,0x309c3b09c2704c2309c8c00,0x307c1f07c1723c130e,0xc1305c1705c20c6,0x304c1705c170cc8c01,0xc1305c1b05c2323,0xc1309c2704c2323] = true := by decide +kernel
theorem c432 : R 432 8 [0xc2706c24cac2709c270bc8f06d470ac2709c1713c1313c2709,0x309c2709c2309c2709c2717c2f17c1b51c8f04c4709c24cac5f09c2709c2709c2709,0xc3705c1304c5b07c1707c1705c1f05c1708c1304c2706c1f05c1707c1705c2307c3707c130ac1f17c370ac1f05c1707c4f07c1707c1705,0x32f06c1308c1b06c1b05c1307c170cc2f06c1706c1704c1f13c3323c1308c1b06c1b06c1b06,0x30bc1317c2f0bc2f0bc370932f0bc2f23c3704c2f0bc2f0bc2f0bc5b0bc2f0bc2f0a,0x309c2709c2309c2709c130bc5f06c2709c2704c1b09c24c9c130ac2709c2709c2709,0xc2709c2706c2709c270ac2f17c1b09c2709c2706c2709c8f0ac5709c2709c2402c2709,0x30dc1304c1316c2b05c1f05c1f05c1304c2b06c1b05c1f04c2307c3707c1307c3707c1f0ac170500f07c1705] = true := by decide +kernel
theorem c440 : R 440 8 [0x309c2709c2309c2709c2709c130bc5b06c2709c8f04c4709c2723c130ac2709c2709c2709,0x309c2709c2717c1317c1b09c2709c1306c1b09c7317c2b09c2709c2709,0x309c1309c1b09c2704c1b23,0xc2709c20ccc2709c5f0bc5f06c2709c2704c1b09c2723c5f0ac2709c2709c2709,0x3370fc1705c1059,0x33f0933b0fc1b09c1705c105a,0xc2706c24d0c2704c2709c2cce33709c2709c1706c1306c1709c245b,0xc2709c2706c2706c2709c1b0934309c270bc3f0633f09c1b09c2706c2709c1709c2709c245c] = true := by decide +kernel
theorem c448 : R 448 8 [0x304c1705c170c33460,0x309c2709c1b09c270bc5f09c2709c2706c270934309c5709c2709c2461c2709,0x304c1310d0b18c3f18cbb10,0x306c1b06c1b06c1b06c2718c2742c3f1ec2718c272ec2710,0x304c1306c1310c3f0f34719c8f10,0xd2c1b10c3f0fc9f19c8f10,0xc1b0634b19c3f0fc3f18c8f10,0xc1310c3f18c3f18c8f10] = true := by decide +kernel
theorem c456 : R 456 8 [0x35306c1310c3f0f34f19c8f10,0xc1b06c3706c1b0635304c2719c270fc3f1ec2718c2723c2710,0xc1310c3f18c3f18c8f10,0xc1310c3f18c3f18c8f10,0xc1310c3f18c3f18c8f10,0xc1310d0b18c3f1833710,0xc1310c3f18c3f18c8f10,0x310c3f18c3f10c8f10] = true := by decide +kernel
theorem c464 : R 464 8 [0x306c1b18c3f18c3f18c8f10,0x311ce8dbceb0936b76c44d9cecd835cd6c1b06c44d3c9f09c3b3ac1305c14d5,0xe238710380dfc3f09378ddc3cdc,0x304c1306c1310c3f0f37719c8f10,0x3930438f04c1310c3f0fc60dec8f10,0x39706c1310c3f0f35f19c8f10,0xe6c1b04c1310d0b0f3631933b10,0x39f06c1310c970f37f19c8f10] = true := by decide +kernel
theorem c472 : R 472 8 [0xe9c13063a306c1b0638f06c2710c270f3833bc2719c2723c2710,0x3ab06c1310c3f0f36719c8f10,0xebc134b39304c10ea3a0e7398e5c10d434b04c6319c3f0fc3f0f3873a33f23c4310,0x306c1b18c3f0f36f18c8f10,0x304c1319c430fc3f3ac8f10,0xe43a704c1328c3f0f38b19c8f10,0x3b30bc470bc1b06c38d1c2709,0x306c1306c4704c1319c3f0fc60ecc8f10] = true := by decide +kernel
theorem c480 : R 480 8 [0x306c1b0dc1b0639706c1b04c2719c270fc3f1ec2718c2723c2710,0x306c1b0dc18e6c1b06c1b04c2719c2742c3f1ec2718c24d0c2710,0x306c1b0dc1b06c1b063ab043a306c1b04c2719c270fc3f0fc2718c2723c2710,0xc1b06c1b06d2f06c2718c270fc3f1ec2718c2723c2710,0xc1b04d2f19c3f1e3b718c8f10,0x306c34eec1b063af06c1b04c2719c270fc3f1ec2718c2723c2710,0xc1310c9718c3f1831b10,0xc1310d0b18c3f18c409d] = true := by decide +kernel
theorem c488 : R 488 8 [0xf1c2f113c0efc1f11c4705c1705,0xf2c1b04c2310c970f3bf1931f10,0xc30f3c1b0cc1304c3310d0b0f3c319c409e,0x3063ccf2c1304c1b19c3f0f3c4c8c409f,0x306c1b0dc1b06c1b06c18f2c1b06c1b04c2719c2725c3f1ec2718c24c9c2710,0xc1b06c37063cf06c1b06c1b06c2719c2742c3f1ec2718c2710c24a0,0xd1311c1709,0xf4c175ec4705c4711c1304] = true := by decide +kernel
theorem c496 : R 496 8 [0xc330cc330cc27063d705c3305c170cc330cc3309c3305c3305c4711c170cc3306c3321c1704c2721c1305c171c,0xf6c1709c170cc1b0cc1b06c1b09c1711c3306c170ac4704c1b06c1706,0x309c2709c270bdd8f6c1b093d709c2cf4c4709c270ec2709c2709c2709,0xf7c1304c10e3c1304c1b10c1b0fc1b0fc6318c1b23c1b10,0xc1b06c1b063df06c18e4c1b06c2718c270fc3f0fc2718c2723c2710,0x3e306c1310c3f0f0ff19c8f10,0xf9c1b10c3f0fc6318c8f10,0x306c1306c1b043e706c18f8c1b04c2718c270fc3f0fc2718c2723c2710] = true := by decide +kernel
theorem c504 : R 504 8 [0xfac2f0ec3b07c3b05c1705,0x311c47113e319c3f0f3eb23c40f4,0xc1b06c1b11c4706c1b06c2718c2742c3b0fc2718c2710c24f5,0xc47113e718c3f0fc6323c40f6,0x344c4708c1705,0x304c1310c3f18c3f18c8f10,0x310c3f18c3f26d8310,0xc1b093ef0ac130ac3309c2705c1305c3306c1b0ec3b0ec1309c1309c1705c1709] = true := by decide +kernel
theorem c512 : R 512 8 [0x309c2704c2709c2cfcc2717c1b093ef09c270bc1306d44fac4311c1317c2709c2709,0xc1b06c3706c1b06c18f8c3378c1b04c2719c270fc3f1ec2726c24cac2710,0x306c1b06c4711c1b06c2719c2742c3b1ec24fbc2710c2726,0x304c1310c3f18c3f18c8f10,0xd2f04c1310c3f1ec6726c8f10,0x309c2709c2704c2709c2717c1317c1b09c2709c1306c1b09c3717c2b09c5f0ac5f09,0x30ec2f04c38edc2709c2b09,0x3063bb18c3f0fc60ccc4326] = true := by decide +kernel
theorem c520 : R 520 8 [0xfdc1b10c3f1bc9f19c4b10,0x3063f719c3f1bc3f18c4b10,0xc1310c6f18c3f18c4b10,0xffc2f113fb04c1f27c1305c4f0a,0x30440306c1304c1310c6f0f3fb19c4b10,0x3064030e3f70ec1b19c3f0f3ff1bc4b10,0x306c1b0dc1b0640306c2719c271bc3f1ec2718c2712c2710,0xc1b18c971bc3f18cbb10] = true := by decide +kernel
theorem c528 : R 528 8 [0x306c1b18c6f1e40718c4b10,0x40704c2f4ec1304c2709c5f04,0x102c1b10c3f0fc9f19c4312,0x30640b19c3f0fc3f18c4312,0xc1310c3f18c3f18c4312,0x104c2f1140f04c1f27c10d1c170ec4f05,0x30441706c1304c1310c3f0f40f19c4312,0x3064170e40b0ec1b04c4719c3f0f41310c4312] = true := by decide +kernel
theorem c536 : R 536 8 [0x306c1b0dc1b0641706c1b06c2719c270fc3f1ec2718c2710c2712,0xc1310c3f18c3f18c4312,0x37a4231041f3bc3f09c9f11c3d06,0x10a42710c3f0fc6327c4312,0x10bc1b10c970fc9f19c40a2,0x10cc1b10c3f0fc9f19c4312,0x10dc1b10c970fcef19c4312,0x10fc130643b0642706c1b06c2710c270f41f27c2719c2710c2712] = true := by decide +kernel
theorem c544 : R 544 8 [0x44310c3f0fc9f19c4312,0x111c134342b04c11104390d4310bc13043f4d2c6319c3f0fc3f0f42327c431028f12,0xc1b18c3f0fc9f18c4312,0x304c1319c430fc3f27c4312,0x10a43f28c3f0fdeb19c4312,0x30440b19c3f0fc6327c4312,0x44f4044b3bc1b09c470c,0x114c1b10c3f0fcef19c4312] = true := by decide +kernel
theorem c552 : R 552 8 [0xc3115c1b04c1310c3f0f44b19c4312,0x45514c1319c3f0fc3d13c4312,0x45d16c1b04c330c,0x118c1b10c3f0fc9f19c4312,0x46706c1310c3f0f45b19c4312,0x11946319c3f0fc3d17c4312,0x306c1b0642f19c970fc3f18c40a4,0xc1b0643319c3f0fc3f18c4312] = true := by decide +kernel
theorem c560 : R 560 8 [0xc1b0e45319c3f0fc3f18c4312,0xc1b06c3706c1915c110ec1b06c1b06c2719c270fc3f0fc2718c2710c2712,0x11944319c3f0fc3f18c4312,0xc1b06d0f18c3f0fc3f18c4312,0x304d0f19c3f1ec9f18c4312,0x46b0644719c3f0fc3f18c4312,0xc1310c6f18c3f18c4312,0x11cc2f1146f04c2b11c10d3c170ec1705] = true := by decide +kernel
theorem c568 : R 568 8 [0x30c47706c3304c1310c6f0f46f19c4312,0x3064770ec10d4c4719c3f0f4731bc4312,0x306c1b0dc1b0647706c1b06c2719c271bc3f1ec2718c2710c2712,0xc1310c3f18c3f18c4312,0x30ec1304c3b04c1310c130fc130fc1318c1b1bc1312,0xc1310c3f18c3f18c4312,0x310c3f18c3f10c4312,0x306c1b18c3f18c3f18c4312] = true := by decide +kernel
theorem c576 : R 576 8 [0x47f04c2f3bc111ec2b11c9f0635713,0x48b0bc3b0948727c4d20,0x306c1b09e0f04c1924c1b06c7d23c1b09c9f06c1704c1306ceb13,0x306c1b0649f0dc270dc4f05c1727c1b0dc1304c1b0cc3709c34d6c270a49b0649707c3706c1b0c,0x30cc13044a304c1b16c230cc130c3c305c1b05c2304c1327c130cc1306c3304c1b0a3bf05c1705c330c,0xc452d4b12bc252add30cc4512c9cf0c1929d7f0cc1b0646f27c4709c3b0a48f043f8d7c170547b0cc1715,0x12ec2711c1b08c4713c330c,0x30cc1304c112fc1306c5b0844b04c1306c5b0cc1304c473bc1b0cc1306c1306c10d9c1706c130c] = true := by decide +kernel
theorem c584 : R 584 8 [0xc1b06c7d2ac1b0dc270dc1305c1727c1b0dc1304c1b09e0f04c13064c0dac2f0bc370d,0x3044d704c1134c1133c1306c8304c1ba54c931c1304c130c4bf3bc192e4af06c1128c1927c111c44f27c1b04c3306c731f3fcf1ce92247f06c1b0c,0xc1304c1304c1b74c230cc130cc13044b304c5f06c5f08c1304c1327c3304c1b06c1306c1317c1b0ac10dbc2715c130c,0x304c1304c1304c1b5ac1304c3304c3304c1b04c1b04c1306c7304c3304c312dc1306c9f0cc1306ceb0c,0xc1938c3937c170e4db0941b05c170cc10dc,0x4eb0bced39c3727c170c,0x13cc130bc453bc1309c470437705c3b05,0xc1304c113ec1306c5b04c1304ced3dc1305c1b05c1304c1327c1304c1b04c18dec1705c1704] = true := by decide +kernel
theorem c592 : R 592 8 [0x1404ff1041d39c3f094f53bc3d36,0xc3304c1141c1306c5b08c3304c3139c1304c1b13c1304cef0cc1306c5f06c28dfc1705c170c,0x30cc1304e0704c1142c1306c5b0e41f04c1306c5b0cc1304cef11cef06c3304c1b1cc38e0c2537c1304,0xc1304c1304c113ec1304c1943c3b04c1142c1304c11414ff04c1306c3f0e42304c1306c713c4eb06c10e1c4138c1304,0xc1304c113ec1306c5b04c138150304c4f06c4f08c1304deb04c1306c5f06c28e2c1706c170c,0x30a51544c4f04c1305c1704,0xc3146c1b04c1310d270f4e719c4312,0x147c1b10c3d44cef19c4312] = true := by decide +kernel
theorem c600 : R 600 8 [0x51d4646319c3f0f5153ac4312,0xc1148c1b04c1310c6f0f4ef19c4312,0xc3b065230ec1304c4719c3f0f4f31bc4312,0x5270442704c1310c3f0fc613dc4312,0x30ec394ac3909c38e3c1310c130fc1318c133bc431bc1312,0xc3b0ec3b0ec3b0e52b0e5270e42b0ec18e4c1318c130fc130fc113ec431bc1312,0xc3b04c3b0ec1304c3b14c38f342f0ec130ec18f2c1319c1325c130fc1128c431bc10a5,0x14bc134352704c1115439463cd1d4330452306400e5c6319c3f0fc3f0f4fd2bc431029b12] = true := by decide +kernel
theorem c608 : R 608 8 [0x306c1b06c1b06c1b18c3f0f4b318c4312,0x304c1319c430fc3d2dc4312,0x5250fc3304c1328c3f0f50319c4312,0x304c1319c3f0fc3d2ec4312,0xc3b04c3b0ec1304c3b1451b0e43704c18e7c1319c1325c130fc1141c431bc1312,0xc1314c130ec394ac1b04c1317c1306c110ec1304c530651f04c1306c18e8c7319c730f50b3bc431bc7312,0x30ec394a43f0ec38e9c1328c130fc1381c1319c431bc1312,0xc3b04c3b0ec3b044570ec1914c1304c18eac1319c130fc130fc112fc431bc1312] = true := by decide +kernel
theorem c616 : R 616 8 [0x3065394d53319c3f0f4cf10c4312,0x304c3b04c1304c5304c1304c3b04c1304c1319c130fc114fc1134c1b1bc1312,0xc130ec3b04c3b0e5470e5430e44704c18ebc1319c130fc130fc1135c431bc1312,0x54b0bc477fc1b0640f06c2709,0xc1304c1304c1304c1953c1b0cc130cc130454b04c1306c5b06c1304c3327c3304c1904c1304c18ecc2709c1304,0xc1b04c1905c1b19c3f0fc6152c4312,0x306c3306c1b43c1b06c1b06c2718c270fc3f1ec2718c2710c2712,0xc1b04d0f19c3f1e55318c4312] = true := by decide +kernel
theorem c624 : R 624 8 [0x306c1b0d55706c194bc1b06c1b06c2719c270fc3f1ec2718c2710c2712,0xc1b06c3706c1b0653306c1b06c1b06c2719c270fc3f1ec2718c2723c2710,0x306c1b0653719c3f0fc3f18c4312,0x306c1b0dc1b06c194ec1b06c1b06c2719c270fc3f1ec2718c2710c2712,0xc130cc1304c1304c1b0455304c1306c5b06c130453f27c1b04c1b04c2b04c7cedc270ac1304,0x306c1b05c351ac1950c1b06c1b06c2719c270fc3f1ec2718c2710c2712,0x306c3b0ec130e46b06c3b0e544eec1319c130fc130fc1318c431bc1312,0xc1304c1304c5b0ac1707c1707c1704c130ac1b06c1304c1708c1f0dc1f04c3705c1f07c1f0ac1707c1708] = true := by decide +kernel
theorem c632 : R 632 8 [0xc1305c2304c1b04c4f08c1308c5706c5f0ec1b05c1b04c4f08,0xc1305c2304c1b05c1305c2304c1b04c1304c130ac4f05c1705,0xc1305c1b05c2304c1b05c1b05c2308c1308c1305c1304c2317c1b08c2b05c1b06c1156,0xc2308c2308c2308c2304c230456308c2308c1b0cc3304c2157c6b08c2308c1b0cc1308c530cc1304c5304c1b06,0xc130456304c1b06c1b04c1b05c1305c1306c3b06,0xc3b04c130456704c1304c1304c131cc3b04c1304c1304,0xc1305c2304c2304c1b05c2304c2308c1308c1304c2305c2b04c7305c1b06c115ac2308,0x304c1308c1308c1306c4308c1b04c195bc1304c1b14c330ec1159c1306c5304c1b06c1b06] = true := by decide +kernel
theorem c640 : R 640 8 [0x30ec1304c3b04c1310c1312c130fc1318c1b1bc1159,0xc2308c1305c2305c2308c2304c2306c1708c1308c4f08c1308c2308c5708c1306c230cc170ac230cc330ac5f04c1706c1706c115cc1705c2308,0x304c1308c1706c1708c1b04c195dc3304c230cc170ac330ec1306c5304c1b06c1706c1304,0xc3b04c3b04c1304c1310c130fc130fc1318c1b1bc10af,0x308c2308c230ac2308c1708c1705c230ac2308c1708c170cc3305c1708c2308c170cc1308c3305c1304c530ac1705,0x308c2308c230ac2308c1708c1705c230ac2308c1708c170cc3305c1708c2308c170cc1308c3305c1304c530ac1705,0x304c1304c1305c1305c1305c1314c1304c5315c1b21c1704c570ec1714c1305c1315c5705c5705c1314,0x308c2308c2308c2305c1305c1314c2308c2305c1314c1704c2308c1b04c1704c5715c1715c1704] = true := by decide +kernel
theorem c648 : R 648 8 [0xc1304c1304c1b04c1705c1305c1314c1304c5315c1b21c1716c1705c1315c3b06c5308c1304c2b15c2b15,0xc1b09c5708c1b11c1306c5306c2705c1306c1704c1311c2b08c1304,0x30dc1b15c1f15c5707c1705c1f05c1f05c2f11c1f06c1f05c2706c2f0bc5707c2f07c2f07c1707c3707c1f05,0x30cc330cc330cc2b0cc1316c3304c330cc330ac1b21c1b0cc570ac1314c1b04c1308c3304c130ac570ac2b14,0x304c1706c1708c1306c130457b05c1b05c230cc2704c3305c2b04c1b08c1304c1706c1304,0x304c1706c1708c3304c1b08c1308c1706c1708c3308c3305c2b04c1b08c1306c1706c1304,0x304c3304c1706c1708c1308c3304c1314c1b04c1b0cc1708c1308c1304c5706c1306c5304c130ec1b06c1706c115e,0x15fe1711c4711] = true := by decide +kernel
theorem c656 : R 656 8 [0x160c1709c170cc3306c3306c2705c4706c3306c170ac2711c2304c1b06c1706c1b0cc1b06,0xd0160c470ec1311c255fc3b11,0x340c4730c1709c3b11,0x304c271cc130ec2309c2309c1308c130ac1304c1b04c4f04c2305,0x161c1785c4705c4730c470ac270ac1315,0x304c1304c1306dd308c3304c330458708c1308c5f06c5f0857f08c3308c1306c3b04c7317c1b14c38f4cd715c1304,0xc1305c1304c5b07c1707c1707c170758b05c2304c1309c1b07c1308c1706c170ac1b0dc1f04c3717c171ac370ac1f05c7307c1707c1707c1705,0xc1b06c2f09c2707c2707c2706c1709c1b09c1b09c1b20c2706c2f0bc1f09c2f09c2f07c1d62c2707c2707c1705c2709] = true := by decide +kernel
theorem c664 : R 664 8 [0xc1305c1304c5b0ac1707c1f05c1f05c1304c2b06c1b0cc5707c1308c1f0dc3705c3707c3707c1f07c2b05c1563,0x30dc1158c1f05c1f05c1707c1707c1f05c1304c1f06c1b05c5b06c1707c370dc170dc3704c2b07c1f05c1f07,0x308c2308c2308c2309c2304c5b08c2b08c230ac2309c18f5c130ac5b08c2308c2711c1308c330cc2704c530ac2709,0xc2709c2709c2f74c1960c1b093d709c2f53c1961c2711c2709c3b09c2b09c7f09c2709c2715c2721c2709,0x30dc1304c1316c1f05c1f05c1f05c1304c1f06c1b05c2307c1308c1f0dc1f04c370dc1f07c1707c1f05c1564c1f05c2308,0xc1b07c2707c1306c130ac1f04c1304c3709c1704c2707c2709c1965c1b06c4f04c1308,0xc1704c1305c2304c1307c1b06c2305c230cc230cc170ac1304c1b05c1b04c2304c2308,0xc2704c1958c1b09c1f06c130ac1f04c1b09c5704c1309c1f09c1b06] = true := by decide +kernel
theorem c672 : R 672 8 [0xc1304c1304c1966c230458308c1308c1306c5b04c330cc230cc1306c1304c1b14c38f6c2711c1304,0x304c1166c1304c3709dd30dc1316c370dc1304dd304c2f40c3704c1b04c3704c3704c5b0dc1704c2b0bc2f76c2f0bc3704,0xc1305c1b05c2304c1b08c1308c1706c1708c3308c3305c2b04c1b08c1306c1706c1304,0x304c1304c1306c1305c131cc1704c5304c1314c5706c8705c1315c3b04c1315c570ac5704c7314,0xc1b08c1b08c1b11c1306c5304c1b04c4715c2304c1310,0xc1304c1304c2b06c7f05c1305c1704c2b0456705c1305c131cc171cc170ec3b05c13042b30cc1704c1314c5305c171c,0x304c1306c4304c1b04c1159c130659f04c1304c1306c1306c2306c1b06c1304,0x308c2308c230ac2308c1708c1708c170ac2308c1708c170cc3305c2b05c2308c170cc1308c3305c1304c730ac1705] = true := by decide +kernel
theorem c680 : R 680 8 [0xc1b07c13065a706c130ac1304c1f04c1967c2707c2709c1968c1304c2304c1308,0x304c1306c1706c2304c2304c1969c1308c1304c1b04c1b08c1306c1b06c1304,0x16ac1109c1304c1304c1b10c1b0fc1b0fc6318c1b10c1b12,0x5ab0642b18c3f0fc3f18c4312,0xc1b06c1b065ab0652706c1b06c1b06c2718c270fc3f0fc2718c2710c2712,0xc3b0ec3b0ec396ac3b0ec394ac38f7c1318c130fc130fc1318c431bc1312,0xc3b04c1304c3b04c1310c1325c130fc1318c1b1bc1312,0x30ec1304c3b04c1328c130fc130fc1318c1b1bc1312] = true := by decide +kernel
theorem c688 : R 688 8 [0x3115af06c1310c3f0fc6318c4312,0x5af0646318c3f0fc3f18c4312,0x30c5b306c3304c1310c3f0f10b19c4312,0x30ec130ec3b04c130ec530e5b30e46304c18f8c1319c130fc130fc1043c431bc1312,0x306c1306c1b045af065b306c1b06c1b06c2718c270fc3f0fc2718c2710c2712,0x30ec1306c3b04c396bc3b0ec3b14c18f9c1318c130fc130fc1318c431bc1312,0x5b70ec3b0e,0x311c471146319c3f0f5b710c495f] = true := by decide +kernel
theorem c696 : R 696 8 [0xc4711c456bc1b18c3f0fc6310c4960,0x16ec2b0bc3b0ec2b09c3b09d3b05c1715,0x306c1b06c1b04c1b14c1b095bf06c1b1f5bb04c1b14c1704c1b14c256dc1306c5306c24fad3b0ac1b06c1b06c4f0c,0x306c4711c1b11c116cd2f19c3f0f5bb10c4961,0xc1b095c70ac130ac3309c27045c30ec270ec3b0ec1309c1309c4f05c1709,0x30ec1b04c3b0ec1172c1306c3971c3b0ec3b04c1706c3b04c430ec396dc3b04d3311,0x173c2706c1309c2304,0x306c1b0446319c3f0fc3d73c40b4] = true := by decide +kernel
theorem c704 : R 704 8 [0xc1b06c4711c1b06c2719c270fc3b0fc2571c2710c2712,0x304c1708c1b08c1308c1306c1708c2305c2304c1306c1706c1304,0x174c170cc3306c3306c2705c170cc170cc2704c1b06c1706c1b0cc1b06,0x5d311c3b04c4709c3b11,0x5d706c1310c3f0fc6318c4312,0x5d70646318c3f0fc3f18c4312,0xc4575c1b18c3f0fc6310c4974,0x306c2576c2b04c2b0cc2709c1316c3b0ac3b0cc5705c2b09c4f05c1709] = true := by decide +kernel
theorem c712 : R 712 8 [0xc3b06c130ec3b04c1306c3976c3b0ec3b04c1706c3b04c5306c1b0ed3311,0x5df09c1b04c1308c3304,0x306c1b0446319c3f0fc3d77c40b5,0xc1b06c1b06c1b06c2719c270fc3b0fc2576c2710c2712,0xd0f10c3f1ec6727c4312,0xc270ec1304cc308c130e,0xc270ec2709c1309c2709c5f04c5f06c270ac5f06c2717c2b09c2309c5f0ac5f09,0xc1b11c4706c470646b7cc3b18c3b0fc3b0fc3b18c3b102eb12] = true := by decide +kernel
theorem c720 : R 720 8 [0x308c2308c230ac2308c1708c1705c230ac2308c1708c170cc3305c2b05c2308c170cc1308c2305c2b04c530ac1705,0xc1304c1706c1708c1b08c1308c1306c1708c3308c1708c1304c1306c1306c1706c1304,0x340c4730c170cc1704c3b11,0x304c1310c3f18c3f18c4312,0x310c3f18c3f31c436a,0x304c5304c1304c2704c1704c1714c1578c1304c5309c18fbc1705c130ec3b06c5304c1314c7309c2704c1305c170c,0xc1b1fc1b0ec1b0ac1b09c1b04c7f165e70ec1971c27063ef04c5b06c3b4bc396ec1b04c430cc2784c2704c2b09c2b21,0x304c1304c1314c5b31c3704c3704c3704c1304c530ec3b06c1304c1308c3704c3704c3704c2f0bc370bc170dc370c] = true := by decide +kernel
theorem c728 : R 728 8 [0xc1314c1304c1309c1305c1305c53055eb09c1971c1704c5305c5305cc70ec3b06c7f04c1314c7309c2704c1305c170c,0xc5f145eb13c7d79c17145e305d0714dd1725bf14c7314dd8fcc5b17c1713,0x306c257bc270cc2709c170bc170cc1b51c2709c3306c4f04c2709c1705c271cc5715,0x304c7304c1304c2704c170dc1305c7304c1304c7305c197bc1704c7305c1704d4573c1b21c1305c7304c2709c9b09c2705c330c,0xc1b06c3706c1b065b378c1306c1b06c2719c270fc3f1ec257bc2710c24be,0x304c1310c3f18c3f18c4312,0xd0f04c1310c3f1ec657cc4312,0x309c1b09c270bc2709c270bd4f06c2709c2730c1b09c270dc2b09c7f09c2709c2709c2b0a] = true := by decide +kernel
theorem c736 : R 736 8 [0xc3b08c3b0ec130ec3b0ec1353c1b0ec3b0ec3b11c2b045530ac570ec8501c2b09c2709,0xc1b11c4711c4706c47115577cc3b18c3b0fc3b0fc3b18c3b1030b12,0x304c2304c1706c2306c2304c2304c1b05c2308c1708c3304c1b08c1306c1706c1304,0x30ec2304c130ec1304c1310c130fc130fc1318c1b1bc1312,0x304c134bc1304c1b16c13045f304c1706c1704c1304c9f04c1b04c1b26c1705c1704,0xc1304c1308c1330c1317c2304c2304c4706c1317c1b14c3b4cc1311c5f08,0xc2709c2708c2709c2717c1317c1b09c2709c1306c1b09c3717c2b09c2b15c5f09,0xc2709c2708c2709c2717c2f17c1b09c2709c1306c2709c8f17c2b09c2717c2709c2709] = true := by decide +kernel
theorem c744 : R 744 2 [0x309c2709c2309c2709c5f04c5f06c270ac5f06c2717c2b09c2309c2b08c5f09,0x304c1708c1306c1313c2304c2315c1b17c3b06c1706c4f08] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, pd4 i = some t → ¬Possible full target t := by
  apply treeAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (cs c8)) (appendSafe (cs c16) (appendSafe (cs c24) (cs c32)))) (appendSafe (appendSafe (cs c40) (appendSafe (cs c48) (cs c56))) (appendSafe (cs c64) (appendSafe (cs c72) (cs c80))))) (appendSafe (appendSafe (appendSafe (cs c88) (appendSafe (cs c96) (cs c104))) (appendSafe (cs c112) (appendSafe (cs c120) (cs c128)))) (appendSafe (appendSafe (cs c136) (appendSafe (cs c144) (cs c152))) (appendSafe (cs c160) (appendSafe (cs c168) (cs c176)))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c184) (appendSafe (cs c192) (cs c200))) (appendSafe (cs c208) (appendSafe (cs c216) (cs c224)))) (appendSafe (appendSafe (cs c232) (appendSafe (cs c240) (cs c248))) (appendSafe (cs c256) (appendSafe (cs c264) (cs c272))))) (appendSafe (appendSafe (appendSafe (cs c280) (appendSafe (cs c288) (cs c296))) (appendSafe (cs c304) (appendSafe (cs c312) (cs c320)))) (appendSafe (appendSafe (cs c328) (appendSafe (cs c336) (cs c344))) (appendSafe (cs c352) (appendSafe (cs c360) (cs c368))))))) (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c376) (cs c384)) (appendSafe (cs c392) (appendSafe (cs c400) (cs c408)))) (appendSafe (appendSafe (cs c416) (appendSafe (cs c424) (cs c432))) (appendSafe (cs c440) (appendSafe (cs c448) (cs c456))))) (appendSafe (appendSafe (appendSafe (cs c464) (appendSafe (cs c472) (cs c480))) (appendSafe (cs c488) (appendSafe (cs c496) (cs c504)))) (appendSafe (appendSafe (cs c512) (appendSafe (cs c520) (cs c528))) (appendSafe (cs c536) (appendSafe (cs c544) (cs c552)))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c560) (appendSafe (cs c568) (cs c576))) (appendSafe (cs c584) (appendSafe (cs c592) (cs c600)))) (appendSafe (appendSafe (cs c608) (appendSafe (cs c616) (cs c624))) (appendSafe (cs c632) (appendSafe (cs c640) (cs c648))))) (appendSafe (appendSafe (appendSafe (cs c656) (appendSafe (cs c664) (cs c672))) (appendSafe (cs c680) (appendSafe (cs c688) (cs c696)))) (appendSafe (appendSafe (cs c704) (appendSafe (cs c712) (cs c720))) (appendSafe (cs c728) (appendSafe (cs c736) (cs c744))))))))
end Cpd4
namespace Cpd3
def R := chunk book pd3 pd4
theorem cs {i n : Nat} {rs : List Nat} (ok : R i n rs = true) : SafeN pd3 i n := chunkSafe Cpd4.safe ok
theorem c0 : R 0 8 [0x305c170dc1704c1316c1f05c1f05c1708c1f05c1708c3705c1707c1707c1705c1f05c1708c171ac1f13c1f13c1708c1304c1f06c1f05c1708c1f05c1708c1f0dc1f05c130ac3717c370ac1f05c1f05c1f05c1f05,0xc1b06c1b06c1306c1307c1706c1b06c5709c2b04c1b14c1309c5b04c1f09c1f05c1b06c2f09c1b15c5704c1b0cc1b15c5704c1b0cc1b04c1304c3704c2709c2709c1f09c1f04c1707c1b05c1f04c1707c1b05,0x305c170dc170bc2403c1f05c1708c1f05c1f05c170dc1705c1f05c1f05c1f2bc1708c1f05c730500b07c1705c2c01c2721c1708c1f0600307c1705c2f0ac370ac1f0dc1f0bc4b07c1705c1f05c1f05,0xc1705c3704c1304c5b07c1707c1707c1705c230dc1705c1f05c1f05c1707c1708c172ec1f13c1708c171ac1304c2706c1b0ac1708c3704c3704c3717c130ac1f07c1707c1707c170501305c2308,0x305c1405c1b0cc1b0cc1705c1b05c1b06c1b0cc1b0cc1b09c7f0cc1304c1b07c170cc170cc1b07c170cc1708c1705c1b0cc1b0cc1b12c3b04c1b06db706c1b06c1800,0xc1704c1304c1308c1308c1705c1006c3308c1308c1306c5308c1f04c1307c1708c1708c1307c1708c1708c1304c1308c1308c330ec1312c1306c530ed5326ccc01,0x306c1f06c370dc2707c2707c1f13c2707c1f13c2707c1b06c2f09c2707c1f05c2707c1f05c270602309c1b09c1f06c8309c3706c3709c1b0bc1f0bc1f0bc1f0bc1f09c2f07c1c07c1f05c171a,0x305c170dc1704c1316c1f05c1f05c1708c1f05c1708c3705c1707c1707c1705c1f05c1f13c1304c1f06c1f05c1708c1f05c1708c1f0dc1f05c130ac3716c370ac1f05c1f05c1f05c1f05] = true := by decide +kernel
theorem c8 : R 8 8 [0x305c170dc170bc2409c1f05c1f05c170cc1f05c170cc1b05c1707c1707c1705c3305ca707c1707d7f05c330b01b07c1706c1f05c170cc1f05c170cc1f0dc1f05c2f12c2f0ac3716c1f05c1767c1f05c1f05c1f05c1402,0xc1705c3704c1304c5b07c1707c1705c2307c1705c2304c1707c1705c1f05c1708c171ac1f05c1c0ac1708c1304c1f06c1b12c1708c1f05c1308c1f0dc1f05c130ac3716c370ac1f05c1f05c1f05c1f05,0xc1316c1304c130bc130dc5b04c230dc5b04c2304c1316c1304c37090270dc3304c2316c6b0dc5f0dc5f04c2304c5b04c2c05c3716c1308c3716c1308c3704c370cc130ac5b12c3717c1739c130ac2f46c2f26c2f35c2c03,0xbc1304c131cc1306c1b0cc1708c1305c3306c130ec1b12c1b12c1b23c1b12cdb24c1b2ac1800,0x30803305c2305c4708c4b12cdb12cdb4ac8c01,0x304c1304c1309c180dc1704c171cc1304c131cc1704c170cc171ac1305c1713c130903306c3304c171cc1309c1309c131fc1712c173fc4b12cdb24c174ac1402,0x309c2b08c2709c270ac2f0ac2306c240dc2f09c470802f09c2b09c230ac2709c2b0ac2c0ec2f12c4b12c2f36c2f4ac2f23c2c03,0x305c1704c1704c1316c1f05c1f05c1f05c1708c3705c1707c1707c1705c1f07c1707c4f05c2305c6b04c1307c1b0dc1707c1704c2307c370dc1705c3704c2b05c1f07c1707c1707c1707c1705] = true := by decide +kernel
theorem c16 : R 16 8 [0xc1705c1305c1304c5b0ac1707c1707c4f05c230dc1314c2b05c2b05c1707c1f05c1f13c1708c171ac1304c2b06c1b05c2b05c1308c1707c370dc3707c4f04c2b07c1f07c4f0ac1705c6b07c1705,0xc2308c2b08c2b08c2305c2305c230ac2308c1708c170cc3305c1704c2b08c1b0cc1704c330ac130ac1705c1712c1712c5312c5b24c172ac1404,0xc4706c2311c2306c4721c4711c3b11c2b08c2309c2311c1b0cc380bc380fc3b12c3b23c3b12c3b36c3b2a01710,0xc3306c4711c330cc4711cc311c170cc3305c3306c1b11c380cc3b12c3b4ac3b36c3b12c3b36c3b2301b10,0x30ac230ac231ac1708c1708c2b08c870cc1708c170ac5f0ac1705c4f12c4b12c5f24c4f2a01f0f,0x308c2308c2308c2308c3308c1308c2308c1b0cc3304c1708c230ac2306c3304c4f08c3308c1304c1b06c5312c5312c5312c5324c7f2a02310,0x306c8706c4706c5706c2706c4706c8715c1b09d4f06c5721c4715c8711c2706c5715c2b1fc2709c240dc2810c2b4ac4b12c2b36c2b2302710,0x30dc1304c1316c1f05c1f05c1f05c1304c1f06c1f04c2307c1308c1f0dc370dc370dc1f07c1707c1f05c1411c1f12c4b12c3724c1f2ac1c0ac1f12] = true := by decide +kernel
theorem c24 : R 24 8 [0x314c5f17c5317c370a0430dcd317c3717c5f14c5f14c740fc3716c3714c3714c3741c8314caf17d780ec371dc370d,0xc1705c3705c2f0904f07c1707c1705c1f13c1708c3705c1707c1707c1705c1f05c1707c4f07c4f05c330b04b07c1706c1f05c1707c1705c3307c3707c2f23c1f17c370ac1f05c1707c1f05c1707c1705,0x14c2706c2706c1f05c2706c2765c2b06c271fc130bc5b06c1f05c2705c2f06c2706c2706c2712c1306c1f04c2709c272ac2709de709c1b06c1f04c4f07c2705c1f04c1707c2705,0xd970ec1306c1f06c1f13c1f05c2705c8f04ccf2acfb3fd2b5404b33,0x306c1f06c370dc2707c2707c1f13c2707c1f13c2707c1b06c2f09c2707c1f05c2707c1f05c2707c1709c1b09c1f06c8309c3706c3709c1b0bc1f0bc1f0bc1f0bc1f07c1705c2707c2707c1f2ec2707c1f13c2707,0x30bc2f15c2f0ac2f0ac2f04c2f0bc270bd971dc2b0bc2b04c8b20c2b0dc8b0dc270bc2f2ac2f09c2f0905309c2f0bc770bc2f23c130bc5b0bc3704c2f0bcd70bc2f2ac2f0bd3b0bc2f3fc2f0bd2b0bc2f46c2f0b04f0bc2f35,0xc2f09c2f31c1317c2f0bc8818c270bc2f15c1322c5317c270b05f0bc1f05c2f31c3b1705b0b05709c130bc5f04c2f17c2f0bc2f0bc2f5dc2f0bc2f0dc5f07c1305c2f0bc1f07c1f0bc170b,0x304c1304c1304c5b04c230dc130dc130dc3704c7f04c1316c1317c1308c370906b0dc3704c3704c1324c1308c2c19c3704c1b04c7f0bc5704c5f0dc1705c3705c170bc2f5dc3704c370dc1705] = true := by decide +kernel
theorem c32 : R 32 8 [0x306c1b31c1b04c1b04c3705c181bc1b04c1b14c1309c7304c1f05c1b05c1b06c1b04c1b04c1b04c1304c1306ccf26cf815c1f09c1f06c170dc1b0cc3706c5b07c1305,0x3310730bc3b04c3706c3709c2f17c1b05c3819c1311ccc16c1b11c6306,0xc2f09c2f31c2f0ac2f0ac2f2207709c2f0bc570bc2b0bc2b0bc8b75c2b07c170bcc70bc2f09c2f0906f09c2f0bc770bc2b0bc2c1ac130bc5b0bc2f15c2f0bcd70bc2f0bc2c17c1f07c1f0bc170bc7715c2f0bc6307c1305,0xc1b0dc3706c3709c2c1dc270dc3717c3717c270dd4b34c3717c270dc1b06cc72207309c370dc5b09c370dc5b09c3709c1b09c3706c8309c3706c830dc5b05c8b12c8b26c8b5ec8818c2706c270dc270dc270dc270d,0x305c1704c1704c1316c1f05c1f05c1f05c1f10c1708c370407f07c1707c1705c1f05c230507b07c4f07c4f05c2304c1307c1b07c1308c1706c170ac1f0dc1f04c3717c171ac370ac1f07c1707c1707c1707c1705,0x306c1b06c1b0908304c1b05c1b06c1b57c2704c1b14c1309c5b04c1f09c1f04c1b06c2f09c5704c1b14c1b09c5704c2714c1306c1309c270ac1f09c1304c1f04c1706,0x22c1f05c2706c2706c2707c2f07c1706c2421c5706c2721c2b0bc2b06c1f07c1f06c2706c2706c3704c2712c3b06c2707c1715c1f05c2707c1715c1f05c2709c274ac2709dc309,0x315c5425c2b04c2707c1715c5709c570ac2f0ac1306c2424c2707c2f07c1711d3f0ac2f0ac1315c230bc1b09d3f09c2f15c5704c1312c2c23c2709c2704c5307c2b05c2709c1f09c1709c1f07c2705] = true := by decide +kernel
theorem c40 : R 40 8 [0x315c5427c2b04c2707c1715c5709c570ac1b09c7f09c2f07c2f07c1711d3f0ac2f0ac1b15c8709c2f15c2709c2f15c5704c1306c2c26c2709c1f04c1707c2b05c2709c1f09c274ac1f07c2705,0x304c1704c1029c1308c1308c130dc130dc1428c3308c1308c1306c5308c1304c1304c1308c1308c1f04c3307c170ec130ac130dc5b0ec370ac330ec130ed5026ccc23,0x306c1b06c1b21c5706c5706c5715c1b08c2b06c1b06c5715c5715c1b0cc542ac570cc1b08c571ac2b0ac1b15c1b15c1b15c3306c330ac1b0bc2f15c5715c2f0ac574fc2f0bc1b0cc3309c2b0ac5709c2b15,0x306c1b06c1b04c1f04c1b06c1b15c2704c1b14c1304c1b14c1f09c1f05c1b06c2f09c2704c1b0cc1304c3704c2706c2b06c5309c2704c1306c1305c1f06c1b05,0xc330cc3308c3308c330cc330ac1306c330ac130cc230cc230cc6b0ac330ac1b21c1316c330ac2b0cc3308c3308c2b0ac1b21c1b0cc5704c170ac1b04c130cc1304c5715c130ac2b06c1714,0x306c1f06c370dc2707c2707c1f13c2707c1f13c2707c1b06c2f09c2707c1f05c2707c1f05c1b05c1f09c1b09c1f06c8309c3706c3709c1b0bc1f0bc1f0bc1f0bc1f09c2f07c1c2cc2707c2707c1c2bc2707c1f13c2707,0x30ac2b09c2704c2704c2707c2b09c8b0bc271dc2b04c2b0ac271dc2b04c2b0ac1b09c5704c1b05c1b09c1b0bc2f0bc2f0bc2f0bc242ec2705c1f09c2707c1709c242dc2705c1f09c2707c2705c5b09,0x315c5709c2704c2704c2707c5709c470bc270bc5704c5716c270bc5704c5716c2f06c2757c1306c1706c2706c2f0bc2f0bc2f090bf0bc2f06c1b14c2705c1f09c2707c2705c1f09c2707c2709c1f09] = true := by decide +kernel
theorem c48 : R 48 8 [0x304c1304c2304c2304c1314c2b04c1b04c1313c1308c130cc1308c531ac1304c2b06c7f06c3716c1305c5830c1308c130cc1314c2b0ac1b1fc1b14c542ac130cc1b04c1304c1316c1308c2709c1313c2b21c1305c1b05c501e,0x306c1b06c1b04c1b04c1f05c1b06c1b15c2706c2716c1f09c1f05c1b06c2f09c1b15c5704c1b0cc1b15c5704c1b0cc1b04c1304c3704c2709c2709c1f09c1f04c1707c1b05c1f04c1707c1b05,0x315c5431c2706c2706c1f05c2715c2715c2706c271fc270bd3b06c270be7305c474fc270bc5709c270bc5706c5721c270bc5706c5721c2712c1306c2c28c2709dc309c2709c2424c1f09c2421c1f04c1707c2705c1f04c1707c2705,0x306c1b06c1b04c1b04c1f04c2706c1306c5306c2432c1306c2707c1b06c2f09c1b09c4b04c1b0cc1b15c5704c1b14c1b04c1304c3704c2709c2709c1f09c1b04c5307c1b05c1f04c1706c181f,0xc1b06c1b15c1b09c1307c2707c1706c1b06c5709c1b04c1307c2707c1706c1b0bc2715c1b06c5715c1306c3304c130dc1309c1b0ac1f09c1304c1f07c1f04c4f07c1b05,0xc1b06c1b06c1306c1306c1306c1b06c8431c1b04c1b14c1309c7304c3709c3704c1b06c8706c474fc1b15c8704c1b0cc1b15c8704c1b0cc1b04c1b12c1309c7304c3704c1829ccc27cf825c2c22c3704c5b0dc1b16c3704c5b0dc1b16,0xc2706c2437c270bc1b090d8350d033c2709c1705c2f12c2f12c4b12c2f12c2f5dc2f10c2f23,0x38c1304c131cc1306c130cc1708c1304c3306c1033c1304c1b28c1b25c1b63c1b4f05b24c1b10c1b12] = true := by decide +kernel
theorem c56 : R 56 8 [0xc203ac1708c1711c2034ca3250e74fcc710cff12,0xc1304c1304c27060ef05c1305c7304c1304c7305c1305c3305c6b04c171cc131cc243ac1b0cc1305c7304c2704c17090db05c731cc1728c173f0932c05f24c1710c1712,0xc270ac2309c2709c2b0bc2b08c1b090ef09c2711c2038c270ac2708c2b09c2437c2709c2709c2c3cc2f250972cc2f31c2f10c2f3fc2f12,0x311c1708c1705ca3250f74fc9b23cab10,0xc2709c2309c270ac1b09c8709c2f09c2306c2709c2b0ac2709c2709c2709c2c3ec2f2509f2cc2f26c2f23c2f2ac2f10,0x40c270ac203fc1033c4b12c8f12c4819cab10,0x306c3b0e10b04c3b0ac7304c1306c1b04c1034c1312c1312c1041c1312c1312c8f2ac1310,0xc1b0ac230ec230ec3844c1b0ec7f0ac230ec2043c1306c103fc130ac3b0ac7305c3317c2035c1312c1312c1312c1312c1324c8f2ac1310] = true := by decide +kernel
theorem c64 : R 64 8 [0xc270cc1b0911709c130cc2c43c3042c2709c171cc3305c2b05c1709c2436c2f12c2f3dc4b12c2f12c2c1ac2f23c2f10,0x306c7f06c3b06c2b1fc1b09c1b04c7306c2b06c7f0ac1b04c1845c1316c1b0e11306c2440c1306c270ac1314c5309c2437c5846c5b12c4b12c5b12c8f2ac5b10,0xc2308c2b08c2b08c2305c2305c230ac2308c1708c170cc3305c131cc2b08c1b0cc1304c330ac170ac1704c1728c1725c534fc5b19c171bc1712,0x308c230ac230ac2308c1708c1708c2308c2308c2b08c170cc3305c4f08c230ac2306c330cc1304c2b05c171cc1728c1712c502ac5b19c171bc170f,0x304c1304c130ac1b1fc1704c1704c2b0411f05c1305c131cc1705c130ec3b05c1304c1305c2b04c1305c171cc1712c1712c4b12c5b24c172ac1710,0xc1305c2304c2306c1b08c1304c2305c3b0411f05c1b06c2308c1b12c1b12c1b12c1b24c272ac1b12c1b10,0x48c2706c2706c1f05c2709c2b06c271fc130bc5b06c1f0bc1f05c1f07c2706c2706c1715c2723c1306c1f04c2709dc309c2709c2763c2709c1f04c4f07c2705c1f04c1707c2705,0xc2711c3b04c1306c27081030ed1c38127251234fcc72a] = true := by decide +kernel
theorem c72 : R 72 8 [0xc1b06c1b04c1b04c1f04c184ac1b04c1b14c1309c7304c1f05c370dc1b04c1b04c1306c1b04c1841c1309c7304c1306ccc3dcf839c1f09c1f04c1707c1b05c1f04c4f07c1b05,0x311cc305c170cc170c10b0ed1c3aca33d12b4fcc765,0x30ac230ac231ac1708c1708c2b08c870cc1708c170ac5f0ac171cc4f28c3f1ec5f19c4f1b01f12,0x308c2308c2308c2308c3308c1308c2308c1b0cc3304c2308c230ac2306c3304c2308c3308c130ec1b06c5310c530fc530fc5319c7f1b02312,0x30dc1704c1316c1f05c1f05c1708c1f05c1708c1304c2706c1f05c1708c1f05c1708c1f0dc1f05c130ac3717c370ac1f05c171cc1f05c1f05c1f280bf2cc3724c1f2a,0x304c1308c1308c1b04c2305c2304c1f05c2304c1308c1708c1307c4f08c330ec1304c1b06c1b06c1b28c1b25c1b57c1b24c272a,0xc2709c1b09c1b09c2706c2721c270bd4f06c2709c2706c2706c5709c2445c2b09c7f09c2709d0f09c2709c243bc2c4bc2f3d0c72cc2f31c2f65,0xc3704c1304c5b07c1707c1707c1704c1307c1b06c1708c1f04c2307c3707c130dc3707c1f05c1f07c170513305c2308c1f280cb57c3719c1f1bc1f12c1f0f] = true := by decide +kernel
theorem c80 : R 80 8 [0xc1304c2b04c2b06c7f05c1305c1704c2b04c7305c1305c131cc1705c130ec3b05c1305c1305c2b04c1305c171cc1712c1712c4b12c5b24c172ac1710,0x306c370dc1b0dc270b12f09c370dc5f0dc5f09c3752cd30dc5f09c370dc1b0dc1b2212709c370dc5b09c370dc5b09c1b09c1b09c3706c830d11b09c3707d0706c8306c830dc8b85c883ec8b5ec883cc2722c270dc270dc270dc270d,0x309c1b0913f09c2f06c244e13706c5f13c2f1bc2f1bc6f1bc2f18c2f19c2f10c2f23,0x308c1705c230813708c6f1bc631bc632ac433f,0x309c2709c2b08c2709c2f06c5f08c2708c2709c1b04c2309c244fc5f0ac2708c2b0ac2f18c2f1bc6f1bc2f18c2f2ac2f10c2f3f,0x1471514305c1311c6f1bc6f18c672ac431b,0x306c4711c470ec4715c7304c1706c184dc3b1bc3b1bc3b18c3b1bc3b18c472ac4310,0xc1b15c2311c2311c4452c1b11c8717c2311c2311c3b06c33061430ac4715c7305c5705c104ec3b1bc3b1bc3b1bc3b1bc3b19c472ac4310] = true := by decide +kernel
theorem c88 : R 88 8 [0xc1b21c1b11c1b15c8706c570dc1b09c1b15c1b21c5706c5706c870ac2b06c4452c1b15c1851c1b09c570913f09c2b19c2b1bc6f1bc2b18c572ac4310,0xc1304c130ac2304c1306c3b17c2304c2304c1b0c14717c2330c1315c1b18c1b1bc1b1bc1b18cab2ac1310c131b,0x304c1304c1315c1b21c1704c1704c130414f05c1305c131cc1705c1311c4705c1306c1305c5705c1305c7305c171bc171bc6f1bc2b18c172ac1710,0x308c2308c2308c2308c1708c2305c2308c2308c1708c1705c1308c2304c1305c571cc1704c1705c171bc172ac531bc2b19c171bc1710,0x311c1708c1b08c2306c2309c2308c2305c470614f06c1305c271bc271bc271bc3b19c272ac271bc2710,0x30dc170bc5715c1f05c1f05c1f05c2f11c1f05c2307c1705c2705c1f0dc1f0bc1f0dc1f05c1f07c4f07c1f1bc6f1bc7719c1f2ac1f2ac1f10,0xc1304c1304c5706c8705c1308c1704c1304c7305c1305c131cc1705c1311c4705c1306c1305c5705c1305c7305c171bc171bc6f1bc2b19c172ac1710,0xc2706c2458c2706c2457c245615454c1713c2709c2f10c2f0fc3f1ec2f18c2f19c2f1bc2f12] = true := by decide +kernel
theorem c96 : R 96 8 [0x16704c1304c7304c1304c1304c1304c1304c1054c1b10c1b0fc1b1bc1b0fc6319c1b2ac1800,0x16b08c1705c230815708c430fc630fc631bd2801,0xc1304c1304c270616f05c7304c1704c1304c7305c1305c7304c7305c4f04c730916b05c7304c1714c1305c2457c1709c1710c171bc3f1ec6319c174ac1402,0xc2709c2704c2309c1b0916f09c5f08c2708c2459c270ac2309c2458c5f0ac2708c2709c2709c2f18c2f0fc3f1ec2f18c2f1bc2f4ac2c03,0x309c1b0917f09c270b1785d17315c1708c2704c1705c2709c2f10c2f0fc3f1ec2f18c2f19c2f2ac2f10,0x18306c1b04c1b14c1b06c5704c185cc1704c1706c2710c270fc270fc6319c272ac272ac270f,0xc3b05c2305c185dc430fc630fc632acab10,0x309c2708c2709c2b06c271fc270bc2708c1b091830ac2b09c245fc2709c2709c2f18c2f0fc3f1ec2f18c2f2ac2f2ac2f10] = true := by decide +kernel
theorem c104 : R 104 8 [0x18c62c2861c4f0ac385cc430fc3f18c671bc4b0f,0x65c2715c2064c1054c430fc6f0fc6319cab10,0x66c130517455c430fc630fc6323,0x3131a709c4c68c106418705c1717c4f0417856c430fc3c67c6723,0xc2704c1b091ab09c1304c2707c7468c106618b09c1714c1305c1709c2457c2f10c2f1bc3f1ec2f18c2f19c2f23c2f10,0xc2709c2706c1709c1b09c5706c246ac2704c2f16c1869c246518f06c2715c270ac2709c245fc270916309c2f19c2f0fc3f1ec2f18c2f23,0x304c1304c130ec386bc1b04c1304c1314c1314c1b04c1b04c5304c4f04c530ec3b06c130418b04c3b04c5306c7310c731bc730fc6319d9712c7f0f,0x30ec3b0ec1308c3b0ec386bc3b17c230ec230ec230e18f17c2060c470ec2b04c1318c130fc130fc1318c131b05312c3b0f] = true := by decide +kernel
theorem c112 : R 112 8 [0xc3b06c230ec2306c3b1fc3b0ec130ec2b08c2315c1b0ec130ec3b0a19459c1318c130fc131bc130fc1318cab2ac3b10,0xc1306c3b0ec1304c3b0ec3b1dc1305c130ec1314c1306c2b0e1985ac1310c131bc1318c130fc1318d9723c3b10,0x30dc1704c1316c1f05c1f05c1f05c1304c1f06c1f05c2307c1705c1f0dc1f0dc1f04c1f05c3307c1f05c1f10c3f1ec3719c1f1bc1f25c1f2e,0xc1b1fc1b0ec1b09c1b04c1b0ec1b1fc2b06c2706c7f04c4f17c2b1fc3b09c1b041af06c13091ab04c2b0916f09c5b18c5b1bc3f1ec5b18d9723c2b10,0x304c5717c570ac6719c937bc6724c4318,0xc2f0dc130bc5b0bc2f04c130bc2f09c170dc170dc2f0bc2f0bc8b19c9324c8b7bc8b19c8b24c8b10c8b19,0x306c3b04c2304c1304c5f08c1308c1306c338fc5f08c2b09c1b19c1b19c1b24c1b19c9324c1310c1318,0x308c2308c2308c2305c2308c1705c1308c2308c2308c2305c2308c2304c1315c570ac1305c170cc1719c1724c5324c3319c1724c5b10] = true := by decide +kernel
theorem c120 : R 120 8 [0x305c2306c2309c4708c1b08c2308c1b11c5708c1b04c1708c2719c2724c2724c4719c2724c2724c1b10,0x305c1304c5b04c1304c1f04c1705c1705c1304c3b45c1b19c1b4dc1b24c1b19c9324c1310c1319,0x304c1316c2f04c5b0dc130dc1304c5b04c2f04c1b04c7f0dc130be9f0bc3704c3704c2f04c2f04c3719c9324c3719c9324c8310c8319,0xc3b0ec3b31c1317c3b041bb11c3b08c2304c3b14c5f0ec386dc3b0ac1b0ec3b1dc2b0ac3b0ec470dc3b13c1308c2308c3b04d370bc130ec1314c5704c146cc2b09c2711,0x701bf11c1322c4727c1304c4711c9f11c1304d370bc6304c1304c106cc270bc630b,0xc330cc1304c1072c13061c70ec130ac130cc130cc1304c1304c1b04c1b75c2b04c330cc1304c9f04c330cc1311c1304c1b27c3b0cc2304c1306d3704c1b16c3b04c638ac1309c130ec106dc270ec130bc1304c6304c130a,0x304c3304c331cca704c1304c1071c1704c7305c1305c3705cd304c5f04c3304c731cc9f04c3304c9f09c5704c7305c1704c3304c1305c1b04c531cc170dc1741c1314d986fc1704c1b20c106ec2704c170dc270dc170dc170d,0x304c7304c131cc130cc1304c2704c171cc1705c7304c5304c3304c331cca704c1072c1704c7305c1305c1705d0704c5304c3304c9f09c5704c7305c7305c9f04c338a1c305c1306c5b04cc709c131fc1705c2705c171cc1705c7339] = true := by decide +kernel
theorem c128 : R 128 8 [0xc2f09c2f60c2f0dc5f0bc8875c270bc2f15c2f0bc3722c370ac1f05c2f60c2f0bc37091d309c2f0bc2f0bc2c73c370bc1704c2f17c2f0bc2f0bc1f07c2f0bc1f0bc170bc1f0dc4f07c3717,0xc270bc1b09c27091db09c1b0ac570cc2715c170ac1713c2f19c2f19d372cc2f19c2c73c2f19c2f10,0x1df0ec1713c1705c4325c9f191d310c9b10,0x1e30ec1308c5715c6349c6327d8318c9b10,0xc2f04c2b0bc2b0bc2c78c1309c2f0bc1304c2f09c270dc130bc2f0bc8b251bf1ec8b19c8875c8b10c8b26c8b10,0xc2709c1309c270bc2717c1b09c7f09c2704c1b09c2477c1717c2709c2709c2f19c2f491c32cc2f60c2f18c2f26c2f10,0x309c13081e711c6719d374dc671906710,0xc1304c2304c2306c3b04c131cc5f08c13081eb041e704c1b0ec570ac1704c170ec1076c1b19c1b19c1b24c1b24c6719c1b24c1310] = true := by decide +kernel
theorem c136 : R 136 8 [0xc2708c2f06c2715c23091eb08c2706c2715c870ac170ac2709c1705c2f19c2f19d372cc2f19c2f19c2c1ac2f10,0xc3b0e1ef0ac330ec3b0ec4f0cc3b0cc230ec3b11c3b4cc4f06c1709c1310c1349c1327c1319c131006f12c3b10,0xc1314c1304c5304c3b04c1b04c1314c1304c1314c1b0e1ef04c1314c1304c530ec3b06c134c1df04c3b06c1b0cc7319c7325c7327c431bcc712c5310,0xc1304c107dc13061f30ec3717c1304c1304c1304c1b0dc1b0dc2b04c1304c3304c3b0ac3304c1306d370dc1317c1304c538ac1309c3b04c270ec370bc1304c530dc1317,0x317c2b0ec2b0ec3b0ec1304c3709c3717c3b0ac1b11c3b44c1325c107cc1327c1319c131007312c3b10,0xc3b06c130ec3b04c1306c3b1fc3b0ec3b05c1b0ec1314c1306c2b0ed3311c1319c1349c107dc1327c1318cc736c3b10,0x308c1b0ec107ec2308c3b0ec3b0ec2b08c2315c230ec130ec3b0ad3311c1318c1349c1318c1327c1318cc736c3b10,0x304c1304c1314c1b0e1fb04c1314c1304c3b04c1b04c1304c530ec3b06c1304c1317d1078c1304c1b06c7325c7318c7327c431bcc712c5310] = true := by decide +kernel
theorem c144 : R 144 8 [0xc3b0ac2b1dc2b0bc2b0ac130ac770e1fb1dc2b0ec2f09c130ac771dc130bc2b21c7f0bddb0bc131dc2f1dc83491c71ec8319c831007712c7710,0xc1b1fc1b0ec1b0ac1b09c1b04c7f16c3b06c7f09c1b1fc1306c2b1fc3b09c1b041ef06c2784c2704c2b09c2b21c5b19c5b491cb2cc5b18cc736c2b10,0xc330cc330cc330ac1306c330ac130cc330ac1b21c1b0cc571ac3304c5f16c3306c1304c3304c1315c230cc130ac2b1ec2b12c7324c5b1bc542ac530f,0x80c2706c271fc2f09c2c7fc570ac2305c2b09c5709c2f1ec2f1ecb324c2f63c2f0fc2f2cc270f,0x20b0c20715c230ac187fc7b1ecb32cc3f1bc4b0f,0xc1b06c3b0e20f0ac1b09c1b04c1b0ac1b0ac230ac6b06c2706c7f04c4f17c1b0ec1b0420704c3b09c870ac1309c5b1ec5b1bcb324c5b0fcb312c7f0f,0x30ec3308c3b0ec230ec2308c3b0e20f0ec1308c1082c3b11c3080c1304c1327c131ec132cc130fc131bcb312c3b0f,0x21315c3b15c2311c7b1ec9f24d5f1ecb310] = true := by decide +kernel
theorem c152 : R 152 8 [0x311c471121711c470ec2315c2311c5711c2b06c387fc3b1ec3b1ec472cc472cc4723c471ec3f10,0x311c3b08c4708c2311c2311c470ec2308c471121484c130cc471120311c3b27c3b1ec472cc4757c471ec472cc3f10,0x308c230ec3886c230ec2308c3b0ec1353c2b06c1311c2b04d330ec131ec131ec1327c1324c131ecb312c3b10,0xc1314c1304c2304c3b04c1b04c1314c1304c5304c1b0e21b04c1314c131cc130ec1304c130cd3084c130ec1306c7327c731ec7327c7b1bcb312c5310,0x311c2311c4487c1b08c4730c4715c8708c1311c1b0cc3b11c4481c3b1ec3b1ec472cc472cc471ec4712c3f10,0xc330cc330cc330cc470cc1b0cc3306c330cc3306c4487c1b0cc3306c7f0cc470cc1b0cc3311c4485c3882c1b06c7f27c7f1ec872cc7b1bc8712c3f10,0x308c2356c2b08c5708c2b08c2b08c330cc5314c5715c5b0ac2b15c5f1eca724cb71bcb312c3f0f,0x306c1b21c5706c5706c5715c1b08c2b06c5706c5706c570cc1b0cc2b06c2f0bc570bc570bc2b0bc2f0ac2b15c2b17c5715c2b1ec5724d431bc572cc572cc3f0f] = true := by decide +kernel
theorem c160 : R 160 8 [0x308c2356c2b08c5708c2b08c2b08c330cc5314c5715c5b0ac2b15c5f1eca724cb71bcb312c3f0f,0x304c131cc130ac2b0ac170ac170ac130ac1706c1704c1704c771dc3704c1704c2b0a22305c2708c5b05c2b15c2b1ac171ec1724c371bc2b2cc5b0fc2b0f,0x308c2308c2308c4708c1308c2308c4708c2304e1b08c2308c331121f04c3886c475ec4704c3883c1311c5327c531ec332cc331ecb312c3f10,0xc1b06c2304c270ac270ac2306c270cc1315c2b09c1306c1b04c271ec271ec2724c2f1bc2489c2712c1b0f,0xc330cc330cc3306c3306c3308c2b0cc330cc1b06c8706c330cc2b0ac3306c3306c3306c1315c5721c2b09c2b06c2b1ec2b1ec8724c571bc5712c3f10,0xc1b06c1b15c1b06c2709c1307c2707c1706c1b06c5709c1304c1b07c2707c1706c1b0bc2706c5715c1306c2315c1b04c130dc1309c2b09c1f09c1f04c1707c1b05c1f07,0x308c230ac230ac2308c1708c1708c2308c2308c2b08c170cc3305c2305c6b08c2b08c1b0cc1308c330cc1304c2b05c7305c1728c1712c531ec5b19c171bc172e,0x8bc1b06c3306c3309c1b0ac3305c130622b05c1b08c1b05c2728c270fc271e1b324c2763c2710c274a] = true := by decide +kernel
theorem c168 : R 168 8 [0x23f1d2388dc170ac108aca30fc788cd3710c6f12,0x30cc330cc3311c4490c1b0cc1b0cc330cc330cc1b0cc1b0cc871ac3306c330cc4711c1b0cc3306c3311c330623b06c7306c7f28c7f1bc7f1e1b724c7f1008712,0x311c470ac2311c470ac470ac2311c4490c4711c5706c1b11c330823f09c288bc3891c3b0fc3b1ec3b31c3b10c3b1b08b12,0x315c5493c2704c1307c1715c5709c5709c2704c2f16c1b07c2f07c1711d5f09c2f15c2709c2f15c5704c2f16c1b15c8723c1304c2c92c2709c2709c1f09c2763c2709c1f07c2705c1f04c1707c1305,0x2530dc4705c2b09c430fc7b10c6092c4026,0x26311c2c9725b11c1309c248aca30f2574dc8f0f,0xc3b0cc2315c5496ca30fc3f27d5f0fd3f10,0xc470ec2f11c130ec471126094c270a22f092670f1c093c3c27] = true := by decide +kernel
theorem c176 : R 176 8 [0xc570cc471126b11c470cc470cc3311c5715c5711c4705c3305c2730c3b10c3b0fc3b1ec3b10c3b18c3b100a312,0x308c2308c2308c2308c2308c4708c1308c2308c2308c2308c331126b04c2308c2308c2311c4704c2311c2304c3b1fcc094c5318c530fc531ec5310c431b0a712,0xc1b06c1b0627706c130dc1306c1b06c849cc1b04c130dc270dc1306c1b06c9f11c9f15c1b06c5721c1306c5305c1704c1b0dc2705c1095c1b0ac2c8cc1b06c370dc3704c4f06c189b,0x27b11c3308c1b06ca30fc7b27d370fc4b10,0x30cc109fc1306c130cc3304c1304c1b04c1096c1b28c1b0fc1b0fc1b27c3f1bc1b12c1310,0x30cc2304c2304c10a1c1308c2304c20a0c1306c1b08c130cc3315c2306c3306c3306c389723704c1b28c1b0fc1b2cc1b24c3f1bc1b12c1310,0x28b11dfca0c209fc4706c1b09c248eca30f2734dc3f12,0xc1304c3304c1304c1b0cc3304c30a2c1304c1b16c1b04c10a1c331127b06c3304c2b04c7c98c248fc1304c18a3c1b0fc189dc3f1bc1b12] = true := by decide +kernel
theorem c184 : R 184 8 [0x30cc330cc330cc1b0cc1b0cc1b0cc330cc1b06c8706c330cc2b0ac1315c3306c3306c1315c5721c2b09c2b06c2b28c2b0fc8724c571bc5712c3f10,0xc330cc330cc330ac3306c330cc130cc330cc2b06c870ac2b04c1b04c130cc3304c1315c570ac2b06c330cc2b28c2b12c7324c5b1bc572cc5310,0xc130cc1304c130cc130429306c1305c1b05c1304c1315c1b06c1304c3b06c1706c1704c1b28c1b0fc1b24c271bc1b12,0x306c1b04c1b14c2704c1b14c1f0ac1304c18a4c1b09c570ac1306c1b06c2728c270fc2724c2f1bc2712c2757c1b10,0xc3b0ec230ec2308c3b08c3b0ec130ec2308c1306c3b0ac109ec3b4cc2b0ec1327c130fc131ec1327c130fd3f12c3b10,0x308c230ec3b08c230ec3b04d4f0ec2b08c1b15c230ac109fc2b0ed330ec1328c130fc130fc1327c130fd3f12c3b10,0x30ac230ac231ac1708c1708c2b08c870cc1708c170ac5f0ac1705c4f28c3f1ec5f19c4f1b29712,0x30dc1704c1316c1f05c1f05c1f05c1708c1304c2706c1f05c2307c1705c2307c3707c1307c4f04c2b07c1f05c1f05c1f05c1f28c3f1ec3719c1f1bc1f25c1c2b] = true := by decide +kernel
theorem c192 : R 192 8 [0x30ac230ac231ac1708c1708c2b08c870cc1708c170ac5f0ac1705c4f28c3f1ec5f19c4f1b0b312,0x304c3304c2304c1314c2b04c1b04c1305c1308c1308c1314c2b0ac1b1fc1b15c130cc2b04c1304c1317c1308c2709c131fc2b21c1305c1b05c5b28c7324c5b1b29b12,0xc1b06c1b06c1307c1706c1b0bc2715c1306c2306c5715c1306c3304c130dc1309c270ac2709c1f04c1707c1f04c4f07c1b05c2728c2724c2f1bc2725c242d,0x304c3304c2304c1314c2b04c1b04c1305c1308c1308c1314c2b0ac1b1fc1b15c130cc2b04c1304c1317c1308c2709c131fc2b21c1305c1b05c5b28c7324c5b1b0bb12,0xc1305c1304c5b0ac1707c1707c1704c130ac1b07c1704c1704c2305c1b0dc1f04c1f04c1f07c1f0ac170529f07c1f05c171ac1f28c5b1ec3724c1f1bc1c30c170f,0xc3b0ec230ec1b0ec230ec230ec3b04d4f06c3b08c230ec3b08c230ec470e28b0ac470e26b4cc2b11c3890c2709c10a8c130fc1072c130f0c712,0xc1b06c1b04c1306c2707c1706c1b06c5709c1b04c2716c1307c2707c1706c1b0bc2715c1b06c2489c1306c2304c2714c130dc1309c270ac1f09c1304c1f07c1b04c5307c1b05,0xc1304c1708c1306c1706c1708c130ac1704c1317c3b05c2306c1705c1b28c1b0fc1b1ec1b24c271bc1b10c1b12] = true := by decide +kernel
theorem c200 : R 200 8 [0x30cc3304c1305c130cc3304c3306c1305c1b05c1304c1315c1b06c3304c3b06c1706c1705c1b28c1b0fc1b24c271bc1b12,0x304c5304c531cce704c1304c10a8c1704c7305c3705cd304c5f05c131cc131cc5339c131cc1314c1327c270ac131cc1705c131cc1304c170628f05c3704c531cc6304c531cd1499c1b20c1091c1704c170dc270dc1709c170dc171c,0x30bc270b2acaa2a70bc271dc1f17c2f07c2b07c2f0bc8b25c3f1ec8b26c8b19c8b3dc8b0fc2f10,0xc1f13c1f072a708c970fc3f49cf70fc9710,0x30bc5f0bc2f0bc1309c2f0bc2704c130bc2cabc130bc130ac2f0bc2f0bc8b73c3f1ec8b49c8b3dc8b0fc8b25c2f10,0x2b704c4f0a2b306c970fc3f3dc670fc4b10,0x304c1304c1305c1307c1304c38a9c3b04c1b25c1b0fc1b0fc1b31c3f1bc1b12c1310,0x304c1313c1313c13042bb04c10acc130dc3b04c1304c1707c3707c1307c3b0dc28aac3b04c1b25c1b0fc1b25c1b19c3f1bc1b12c1310] = true := by decide +kernel
theorem c208 : R 208 8 [0xc1304c1316c130bc130dc1704c3716c13042bb04c2cadc3704c3704c7f0bc130dc130bc2cabc2f04c2b0dc3716c3719c3f1ec3731c3f1bc3712c5b10,0x304c1704c1316c1f05c1f05c1f05c1304c1f06c1f04c1b05c7307c3707c1307c3707c1f05c1f07c1707c1f05c1f25c3f0fc3724c1f1bc1f12c1710,0xc2717c3b0ec3b04c5f04c3709c1311c5f08c3b0ac1b112b74cc4711c1373c130fc130fc1349c130fc9712c3b10,0xc3705c1304c5b07c1707c1713c1f05c1304c1f06c1f05c1f05c7307c3707c1307c3707c1f05c1f07c1707c1f05c1f25c3f1ec3719c1f1bc1f12c1710,0xc2f08c570bc570bc2cafc2309c2f0bc2308c2f08c230bc2f0bc8b25ca31ec8b10c8b19c8b64c8b10c8b28,0xc2f0bc2cb12c30bc7707c5f0bc1f0bc2b07c2f0bc8b25ca31ec8b18c8b19c8b23c8b10c2f10,0x30ec1f13c1f072c0afc9718ca318d9310ca310,0x30ac5711c5711c4711c230ac2308c1309c4715c3366c3b25c3b64c3b28c3b10c3b19c3b10ca312] = true := by decide +kernel
theorem c216 : R 216 8 [0x308c2308c2308c2308c33112cb04c2308c230ac2311c2304c2308c4f08c4711c1308c3308c130ed98afc5325c5318c5328c5310c431bca312,0x311c5715c2f15c2f15c2f15c570bc570bc44b2c2f15c470bc270bc2f1dc2f0bc2f1dc2f0be5b0bc7742ca31ec7710c7719c7710ca312,0x30bc13132cf06c9764ca318c6710c4b10,0x3042d304c1304c1704c1f0dc1304c10b0c1b25c1b18c1b28c1b18c431bc1b12c1310,0x304c1316c3713c13132d704c13042cf04c1304c1304c1707c3707c1307c3b04c2b06c38b1c1b25c1b28c1b28c1b19c431bc1b12c1310,0xc2f0dc4f0b2d7132d30bc2f07c170dc1f0bc1f07c2f0bc2f0bc8b42ca31ec8b18c8b19c8b10c8b12c2f10,0x30dc1705c1f05c1f05c1707c1705c1f05c1304c1f06c1f05c1f05c1f0dc1f04c3704c2b07c1f05c1f07c1f07c1f25ca31ec3719c1f1bc1f12c1f10,0x30dc10b6c1f05c1f05c1707c1705c1f05c1304c1f06c1f04c1f04c1f0dc1f04c3704c2b07c1f05c1f07c1f07c1f25ca328c3718c1f1bc1f12c1710] = true := by decide +kernel
theorem c224 : R 224 8 [0x30dc1314c1f05c2b05c1707c1704c130ac1b07c1307c3707c1305c3704c2b07c1f07c2b07c1f05c1f12c5b28c3719c1f1bc1f28c1710,0x309c1306c5306c130ac1f04c18b6c1309c1f0ac1306c1f05c2725c2728c2719c2f1bc2712c2728c1b10,0x313c4f0ec3b0ec3b0ac4f06c1f13c1313c2b0ac38b4c470e2cb44c1342c1318c1328c1318c1310ca312c3b10,0xc3705c1707c1707c1705c1f05c1707c1704c1307c1b07c1707c1707c3707c130dc130ac1f07c1707c1f07c1f05c1f25ca31ec3719c1f1bc1f12c1710,0xc2706c24b9c2709c2cb82df09c2705c4f04c4f05c2709c2f23c2f3dc8f23c2f23c2c73c2f2ac2f10,0xc1305c1705c20b7d933d2eb57d832ac8f10,0x309c2709c2309c2709c5f0bc5f06c2709c2704c1b09c24b9c5f0ac2709c2709c2709c2cbbc2f3d24f57c2f60c2f2ac2f23c2f10,0xc1b092f709c2709c24bcc2709c1705c1315c170ac1709c2f18c2f262572cc2f19c2f23c2f18c2f10] = true := by decide +kernel
theorem c232 : R 232 8 [0xc10b02a4be258bc2dc5d,0x30306c10b12a8972fc762e05e,0xc1b06c3706c1b0630306c1b04c24c1c24ab26085c24bdc24b9c245f,0xc38bec1705c1b05c630fc3f182eb180f710,0x30bc130ac2f0ac2f0bc2f0bc1309c2f0bc1304c2f0b3070bc2f0dc2f0bc2f0bc8b7326727c8b19c88bbc8b18c883ec2f10,0x30f09c1308c330cc633d30b27c6718c4b10,0xc1304c10c4c1304c1704c1304c10bcc330cc1b18c1b31c1b18c1b27c6318c1b12c1310,0x306c24c5c270cc2709c170c31309c270cc1704c1315c2709c1705c270cc5715c2f18c2f3d2732cc2f19c2f18c2f12c2f10] = true := by decide +kernel
theorem c240 : R 240 8 [0x304c7304c1304c2704c170dc1305c7304c1304c7305c18c5c1704c7305c130930f05c1305c7304c27092f705c2705c330cc1719c17312772cc6318c1712c5b10,0x31f0431b06c170ad930fc78c2d371bc8f10,0xc9c18b32b0c6320791903f,0xc1b06324ca2b4c7278c319440,0xc1306c10cbc1304c1306c3305c10bec1704c1b18c1b0fc1b0fc1b18c6318c1841c1310,0xc10b4330cb27cc419842,0x30cc130433b04c1b16c230cc130c33704c4f06c4f08c13043230cc1306c5f06c28bfc1705c170cc1b28c1b25c1b2cc1b2419f1bc1b12c1310,0x30c34306c3304c10b533ca03347a1a043] = true := by decide +kernel
theorem c248 : R 248 8 [0x30ec130ec3b04c130ec530e3430e32704c18c0c10d1c10aec10a1c10ce1a452c1044,0x30bc4f09c2cd233f133330bd470bc1f05c3707c3707c1f0bc2f1dc2f0bc8b42c3f1ec8b3dc8b19c8b1bc8b3dc2f10,0xc1b06c3706c18d0c1b06c1b06c24d3c24d228887c24c5c246ac2445,0xc1304c5b04c130dc24d3c3704c5b0dc1316c10d1c130b32b0dc130dc130bc130dc1316c2f0b3070dc2f0dc3705c371928f27c3719c6719c3446c5b10,0x308c2308c230ac2308c1708c1705c230ac2308c1708c170cc3305c2b05c2308c170cc1308c3305c1304c530ac1705c1728c1712c532cc5b24c171bc1710,0xc1305c1b05c2306c2304c2304c1b05c3308c3305c2b04c1b08c1306c1706c1304c1b28c1b25c1b57c1b24c271bc1b12c1b10,0x30dc1705c1f05c1f05c1707c1705c1f05c1304c1f06c1f05c1f05c1f0dc1f04c3704c2b07c1f05c1f07c1f05c1f250831ec3719c1f1bc1f12c1f10,0x304c1304c1305c1305c1305c1704c130435305c1b21c1704c7305c1315c4705c1306c1315c5721c1715c1705c1718c1724c9324c5718c1724c5b10] = true := by decide +kernel
theorem c256 : R 256 8 [0x30ec1304c3b04c10b6c10d5c10a4c10d4c1853c1047,0xc1305c1304c5b0ac1707c1705c1f05c1304c2b06c1305c2307c3707c1305c1f0dc1f07c1f0ac1707c1705c1f12c5b12c3724c1f2ac1f12c1710,0x306c1f04c1b14c1b04c2b05c1b07c130635709c1f0ac2704c1b06c1b05c2725c270fc2724c2f1bc2712c2725c1b10,0xc3b0ec2708c3b0ec3b17c1317c1b0ec2b08c1b0831f17c230ec234cc470ec5f09c10d6c130fc131ec107dc131b12323c3b10,0xc5f0ac3b0ac3b0ec3b0ec3b04c5f04c3709c3709c3b0ac1b0e32b11c3b44c1373c10d6c1327c1319c13181240fc3b10,0xc3b0ec4f06c3b0ec3b13c330ac2b0ec1b0832f11c3b4cc4f06c3b0cc1705c1318c130fc130fc1318c131812b36c3b10,0x313c2b0ec3b0ec2b13c1b07c4f07c4f0ac2b0ec470ee1cccd3308c2347c1342c130fc130fc1349c131bcf74ac3b10,0x308c2308c230ac2308c1708c1708c2b08c1708c2308c1708c2308c2308c1b0cc1708c230ac3304c170ac1705c1725c170fc530fc5b24c170fc1712] = true := by decide +kernel
theorem c264 : R 264 8 [0xc3b0ac770ac2f0ac130ac2b1dc2b0ec770ac3b0bc2704c3b43c771dc130b34b04c770bdfb0bc770ac2b04c2f87c8373c3f1ec8349c831bcf74ac2b10,0xc3b0ac2b1dc2b0bc2b0ac130ac2b1dc2b0ec770ac3b0bc2704c3b1dc7704c2cd3c7715c2b0bddb0bc131dc130bc83732a327c8319c831812c10c2b10,0xc3704c1304c5b07c1707c1707c1704c1307c1b06c1708c1b05c2307c3707c1307c1307c1707c1707c1f05c1f25c3f1ec3719c1f1bc1c0ac1f12,0xc3304c1708c1306c1313c2304c2315c1b17c3b06c1706c4f08c1b10c1b25c1889c1b19c271bc1b12c1b0f,0xc1304c1304c1704c1704c2305c1704c1304c7305c1b21c1704c7305c1315c4705c1306c1315c5721c1704c1705c1719c1719c9324c5719c1724c5b10,0x305c170dc170bc24dbc1f05c1f05c1f05c170dc1705c1f05c1f05c730536b07c1f05c1f05c170b36707c171cc24d8c1707c1705c1f0dc2f0dc1f0b35f07c1705c6b07c1705,0xc2f05c270b38b1dc2b0bc270bc3705c7722c770ac270b3870bc270b380dfc14de3770a3730bc270bc2f46c1f0dc771dc2f07c2f0bc2f0bc2cd7,0xc270b39b1dc2b0bc170bc170bc2f08c8b08c2b07c1709c2ce5c2ce4c470ac2f0638f0bc2f04c5f04c370bc2f0bc1f07c1f0bc2f12c2f0b] = true := by decide +kernel
theorem c272 : R 272 8 [0xc1304c1304c13043c4f03bf06c1306c4b04c1304c70ee3b704c10ecc1b04c18ebc1306c10ea3a704c1b0cc1404c1306c4b04c70e839f06c339bc1306c4b0438f04c18dcc4b06d8b62,0xc17053cf06c3306c1306c1705c1b05c1b06c2721c3306c13063cb06c2f06c1b07c170cc1708c1b07c1705c1b09c870cc1b07c1b11c3306c1312c1b06c1b06d8b06,0xc1b06c1b06c3311c44f7c5705c1b08c5706c2706c1b06c8715c1b15c1706c2321c6b15c1b0cc84f6c2b063d711c44f4c5706c3321c2705c1b11c2b11c2b09c1b0937715c1715c870501309c1706c2309c24d8,0x3043eb15c1b07c1709c2715c2f15c1b07c1709c1706c24f9c24f8c1b04c2306c279bc270dc5b11c1b0bc2f12c2709c1f09c1f05c2707c1705c2709,0x305c276a40708c2312c1705403083ff08c20fe3f4fc3ef11c1f05c2305c2307c1b36c1f05c1709c27113e0f4c20e7c4b0839308c231237b12cfb33cf8d9,0xc270b4130bc170bc1708c2b0bc2f07c170bc1708c8b08c2b09c2d03c2f09c2711c28e8c4b08c230bc230bc2b0bc370ac1f0bc3716c1f0bc2d02c2f0bc2f0b,0xc1705c3705c2f0941707c1705c2307c1707c1705c3705c1707c1707c1707cdf07c171cc14dac2cfbc24f5c1708c1f063ab07c1705c2f0ac370ac1f0dc1f0b38307c1705c1f05c1f05,0xc731cc5b1c4250841f05c7305c4b1cd3b1c3b705c7305ca506c3f1cc1768c70da40cfc3e4f6c7305c4b1c39716c14e1c4b05da368] = true := by decide +kernel
theorem c280 : R 280 8 [0xc1705c3705c2f0942b07c1705c3307c1705c7307c1705c1b05c1707c1707c1707cdf05c3307c1705c170b3f709c8705c3307c17063cb07c1705c2f15c370cc1f05c3716c1f0bc4b07c1705c1f05c1768c1f05,0x304c1304c7304c7304c1309c190bc1704c171cc1304c131cc1704c170cc171ac1305c7304c7304c5b04c7305c1704c7305c3305c131cc1705c131cc24fec1b0cc1305c7304c2704c1709c4b05c731c,0x309c1f22c2d0dc2f08c1f05c2f07c2f07c2f07c1f223ff0bc5707c170bc250cc2f093af0bc1f07c8b08c2708c2f09c2f09c2f22c4b0bc1f07c2f0bc1f0741b0bc1f05c2f07c2f07,0x305c170dc1b0bc250fc1f05c1708c1f05c1f05c170bc1707c170743b05c2307c171cc14edc1f05c1705c2d00c2721c1b08c1f063b309c4b05c2f0ac3708c1f0dc1f0bc4b07c1705c1f05c1f05,0x30944b0944709c2f0ac2708c2d10c270bc9b09c2f0943f0bc270bc290dcaf09c230bc250b42907c2f094170b411013e8f7c2708c2cf33bf0bc4b09c2f0a39b1ac2f0ac2f0bc2f0bc48e2c4b0bd3b35c2f4ec2cdb,0x309c1705c1706c270ac1f05c2305c2309c1f05c1709c1f05c1709c270bc2709c2f0ac2f0ac2309c230bc2709c2f12c2709c2b0bc2b08c1b0942309c2711c20f0c270ac2708c2b09c2712c2709c2709,0xc270bc230ac2f0bc1f05c2322c230ac270b4270bdab0bc1b11c28f1c2f08c230bc230bc2b08c370ac1f0dc1f0bc2f71c2f0bc2f0b,0x309c2d16c1317c2f0bc170bc170bc1322c5304c270b4570bc1f054530ec1113c2f0bc1b04c130bc2f0bc2f0bc2f07c1f0bc2f12] = true := by decide +kernel
theorem c288 : R 288 8 [0x46306c1306c1305c1b05c1b09c1b04c1b2ec1b0945f04c1b07c1706c1305c7306c1f05c1306c2706c1306c1306c4913c1306c1b6d,0x30546f07c1709c1b09c1b09c1f05c2705c1b0946b15c1b09cbb0ac2f0ac1919c1b09c2707c1706c2706c171cc1304c2712c3b06c1f09c1f05c2707c1706c1708c2707c1709c1f05c2709c2726c2709c7f09,0x3044772e47307c1707c1707c1519c131245354c9b0e,0x309c1f22c2d1fc2f0ac1f13c2f07c2f07c1f0bc1f224730bc2b07c170bc2517c2f07c1f0bc251ec8b14c270dc2f09c2f22c4b0bc270bc1f07c2f07c2f07c2f0bc1f0741b07c1705,0xc1705c3705c2f0948307c1707c1705c7307c1705c7306c1705c1f05c1f05c1c07c1707c1705c7305c9b07c1707c4f05c730b4770946b05c1f05c171cc1f05c171cc2f0dc1f05c2f12c2d15c3716c1f05c1767,0x304c1f04c1320c1307c1b07c1b07c1f05c1b07c1f05c1304c13044870bc2706c1f07c1706c1f07c1704c1306c1306c3304c7706c5304c3706c2f07c1c07c1b0cc1f05c171ac1b0ac1f13c1307c2f07c2f07c2f07c2f07,0xc2f04c130bc2f09c2f09c2f04c8b20c1309c2d20c2f09c2f2ec2f2247f09c2d1bc1118c2f09c2f09c130bc5b04c2f0bc2f12c2f0b45b0bc2f0bd1b0bc2f0bc9b0bc2f0a,0xc170548b06c3306c3305c1706c1706c1b06c3306c3306c271fc3304c1306c1f05c1b06c1f05c3305c3306c1f05c3305c230bc1b07c1b0cc170cc1b07c170cc1b12c3b04c1b06db706c1b06c1b0c] = true := by decide +kernel
theorem c296 : R 296 8 [0x32ecf923c1f07c1707c1707c1312cfb33c3b26,0xc1705c3705c2f0949307c1707c1705c3307c1705c330dc1705c1f05c1f05c1707c1705c3305ca707c1707d7f05c330b48f07c1706c1f05c170cc1f05c170cc1f0dc1f05c2f12c2f0ac3716c1f05c1767c1f05c1f05c1f05c1729,0x30bc2f09c2f09c2f04c2f0bc2f09c2f2ec2f22dd709c3709c2d24c2f0bc2f09c2f09c3522c2f0bc2f12c2f0bd3b0bc3704c2f0bcd70bc2f0bc2b0bc2f26,0x309c2d27c1317c2f0bc170bc170bc1309c2d26c2f0bc1f0549704c270bc2f0bc1b04c2f17c130bc2f07c3713c3704c2b0bc2f07c1f0bc170bc2f10,0x30bc1709c2d2bc770ac2f09c2f0dc171dc270b4ab0bc2f22c3f094a7054a30bc270bc2f09c7707c171dc370ac2f07c170dc2f0bc7707c171dc2f0bc1f05c2f0bc2f0bc2cd7,0x12cdb30fc1f05c1f07c1707c152849733dc8d9,0x305c170dc170bc252dc1f05c1f05c170cc1f05c170cc1b05c170bc1707c1707d7f0b4b307c1706c1f05c170cc1f05c170cc1f0dc1f05c2d2ac2d26c3716c1f05c172ec1f05c1f05c1f05c14da,0x30bc2f04c2f09c2f09c2f04c270b4b70bc2f09c2f6cc2f22c3f09c2f04c270bc2f09c2f09c1304c2f0bc2d2bc2f0b49f0bc2f0bcd70bc2f72c2f0bc2cdb] = true := by decide +kernel
theorem c304 : R 304 8 [0xc1705c1304c2304c2305c1704c1704c1b0cc2304c2304c1b14c2304c1307c1b04c1f05c2305c2304c1f05c2305c2305c1307c1708c1308c370ac330ec1304c1b06c1b06,0x4bb06c1306c1305c1b05c1b06c1306cbb06c1b09de704c1b04c171cc1b07c1704c1b04c1706c1306c4b3ec1306c1800,0x4bf2ec133ec1f05c1f04c1f05c4b04cfb72cf801,0x305c170dc1704c1316c1f05c1f05c1708c1f05c1708c3705c1707c1707c1705c1f05c1708c171ac1f05c1f13c1708c1304c1f06c1f05c1708c1f05c1708c1f0dc1f05c130ac3717c370ac1f05c1f05c1f05c1f05,0x305c170dc170bc2530c1f05c171cc1f05c1f05c171cc1b05c1707c1707c1705c7305cbb07c1707e6705c730b4bf07c1705c7307c1706c1f05c171cc1f05c2f12c1f0bc2f4ec3716c1f05c1402,0xc2f0bc2f09c3704c2f09c2f09c2d30c2f09c2f2ec3704c2f16c2f22dd709c2d2ec2f09c2f04c2f09c2f0bc2f12c3704c2f16c2f0bd3b0bc2f0bdcb0bc2f4ec2f0bc2c03,0x304c3704c3704c1320c1b0dc1b0dc370ac1b0dc370ac13044c704c1309c1b06c370dc2b06c370dc2b04c1306c1b0dc1b0cc370ac171ac1b0dc1f13c1320c1b04c1b0cc131dc1b14c1320c270dc270dc270dc270d,0xc1705c3706c2f15c5707c1705c2307c1707c170dc1705c1f05c1f05c1708c1f05c73054cf07c1705c2f11c2721c1b08c27064cb07c170bc2b0dc2b0bc170dc1f0bc1707c170dc2b07c1f05] = true := by decide +kernel
theorem c312 : R 312 8 [0xc1317c3b0e4d70ec330ec3317c270e4d30ec3b0ec1b0cc1304c3709c3b0dc5f0cc1308c3b09c1b0ec3304c1b3ec1b06c3932c4306,0x304c1304c1314c1304c1b04c1b04c1314c1314c1304c1304c5306c3936c1304c5304c130ec1306c1704c3b0ec1b04c1314c133e49704c3b04c4314,0x304c1304c1304c1314c5937c3704c3704c3717c1308c5b1ac1304c5b04c5b04c2f0949b0dc1704c2304c1314c2f0ec3716c130dc5b04c230dc130dc1704c2b0bc2f0dc5f0bc1704c2b0a,0x30ac2b0bc2b1dc2b1fc2938c770ac2f0ac130ac2b0cc2b29c3b094d31dc2b0bc2526c1313c2b0cc770e4db1dc2b0ec2f09c130ac3b0cc771dc1316c2f05c2f4ec2f04c4f1dc170a4cf0bc4305,0x304c1304c1304c1314c5939c3704c3704c3717c1308c5b1ac1304c2f094d30dc1316c3716c1308c1304c530bc3b06c130dc5b04c230dc130dc1704c2b0bc2f0dc4f0bc1704c2b0a,0xc5339c5314c530ac5305c5317c5139c4f1f4e305c5137c1714c2935c1714c1739c534e49f05c2b16c4339,0xc1705c1304c2304c2305c1704c1b0cc2304c2304c1b14c2304c1307c1304c1f05c2305c2304c1f05c2305c2307c1308c1708c1307c1708c330ec130ec1b06c1b06,0x13ac1b0bc3b04c3709c2f04c3704c3b0eccd13c1b12] = true := by decide +kernel
theorem c320 : R 320 8 [0x305c1b04c1b04c1b06c193bc1b04c1b14c1309c7304c1b07c1704c1b04c1714c1b04c1b04c1733c9b3e45304c1312,0xc270b4f30bc2b0bc2b0bc170bc170bc2f09c2f26c2f22dd709c1f054ef0bc2f09c2f09c2f06c770bc2b0bc2f0bc2b0bc2f35c2f0bc2f0b45707c1f0bc170bc2f12,0xc1705c170dc1704c1316c1f05c1f05c1708c1f05c1708c3705c1707c1707c1705c1f05c1708c171ac1f13c1f13c1708c1304c1f06c1f05c1708c1f05c1708c1f0dc370cc130ac3717c130ac1f05c1f05c1f05c1f05,0xc1705c1706c170bc1707c1705c5307c1705c530dc1705c1f094f307c4f05c5305cbb07c1707d0705c5307c170b4eb07c1705c5307c1705c5307c1706c2f35c2f26c2f4ec2d16c1f0bc3716c5b12,0x13fc2d3ec3f04c1704c270bc293dc1b0ec1b06c48dc,0xc1304c130ec130ec1141c130ec1140c1306c3f0ec1304c1704c1f05c3b04c3b05c7304c1304c3b04c3b04c1b14c4928c40de,0x304c1305c1305c130451304c3b04c3b04c1316c3705c130550f04c3b0450b04c1b0fc3b04c113dc130ec131fc130dc5b0ec1304c1305c1f0dc1307c170ec130ac130dc5f0ec1708c130ec130ec4929c40df,0x30ac2b1dc2b1dc2b0ac231dc2b1fc2945c130ac130ac770ac2b1dc2b0ac231dc170ac2f094ab04c2b20c3942c2b08c770e5030b4fb04c2b0ac2f05c770ac130ac5b04c7704c2b1dc170bc2ce0] = true := by decide +kernel
theorem c328 : R 328 8 [0xc2f05c270b51b0bc270bc270bc3705c2f09c2d2ac2f22c3f0950f055070bc2f09c2f09c2f07c170dc2f0bc2b0bc1f05c2f0bc1f05c2f0bc4b0bc2f0bc2ce1,0x304c5b04c1304c1316c130bc130dc5b04c7f0dc5b04c7f04c1316c1304c370951b0dc5b04c7f165170dc5b0dc3f04c7f0451304c2d3fc3716c131fc3716c131fc2f04c3716c1739c2f12c2d2bc2f10c2ce2,0x305c1704c1308c1308c1705c1305c1306c3308c1308c1306c5308c1304c1f06c1307c1708c1708c1307c1708c1708c1307c1307c1708c1308c370ac330ec1308c1306c5304c1b06c1b06,0x305c170dc1704c1316c1f05c1f05c1708c1f05c1708c3705c1707c1707c1705c1f05c1708c171ac1f17c1f13c1708c1304c1f06c1f05c1708c1f05c1708c1f0dc1f05c130ac3717c370ac1f05c1f05c1f05c1f05,0x305c1704c1704c1316c1f05c1f05c1708c1f05c1708c3705c1707c1707c1705c1f05c1708c171ac1f13c1f13c1708c1304c1f06c1f05c1308c3716c1708c1f0dc1f05c130ac171ac3717c1739c370ac1f05c1f05c1f05c1f05,0x305c170dc1304c1316c1f05c1f05c1f05c1708c3705c1707c1707c1705c1f05c1707c4f05c2304c1309c1b07c1707c1704c230bc3707c130ac3717c370ac1f07c1707c1707c170dc2b0a,0x30dc1304c130ac130dc1706c1304cbb0dc2304c2304c1306c1306c3704c1f05c2304c2b07c1304c7706c130dc130ac1304,0x305c1704c1308c1308c1705c1306c3308c1308c1306c5308c1307c1708c1708c1307c1708c1708c1308c1308c330ec1304c1b06c1b06] = true := by decide +kernel
theorem c336 : R 336 8 [0x30dc1704c1308c1308c130dc1704c1706c3304c132ec1306c5304c1306c1304c1304c1304c1f0dc1307c1704c370ac1307c1704c370ac130ec1304c1b06c1b06,0xc1705c3705c770ac2b07c1705c2307c1707c1705c230dc1705c1f05c1f05c1f2bc1708c1f05c1707c5f05c2305c6b1dc3b09c2b05c2307c1b07c170ac231dc2b0dc2b07c3707c5f1dc5707c1707c1707c5f13c1f05c1f05,0xc1705c3705c770ac2b07c1705c2307c1707c1705c230dc1705c1f05c1f05c1708c171ac1f05c1707c5f07c5f05c231dc3b07c1705c2307c1b07c1705c2307c171dc2b07c2f04c5f0dc5b07c1707c1707c5f13c1f05c1f05,0x305c1704c1308c1308c1705c1305c1306c3308c1308c1306c5308c1304c1f06c1307c1708c1708c1307c1708c1708c1307c1308c1308c330ec1304c1b06c1b06,0x305c170dc1704c1316c1f05c1f05c1708c1f05c1708c3705c1707c1707c1705c1f05c1708c171ac1f13c1f13c1708c1304c1f06c1f05c1708c1f05c1708c1f0dc1f05c130ac3717c370ac1f05c1f05c1f05c1f05,0x305c170dc1704c1316c1f05c1f05c1708c1f05c1708c3705c1707c1707c1705c1f05c1708c171ac1f13c1f13c1708c1304c1f06c1f05c1308c3716c1708c1f04c1f05c130ac3717c370ac1f05c1f05c1f05c1f05,0x305c170cc330cc330cc2b05c1f05c1f05c330cc170cc170ac1705c1f05c170ac1705c330cc2b0cc3306c330ac3704c370cc3704c1f07c2b0ac1705c2b0a,0xc1704c370cc1305c2304c2305c1305c170cc1704c1706c3308c1308c1708c1308c1304c130952304c1306c1304c5706c1306c3308c170ac330ac130ec1b06c1706c1147c2308] = true := by decide +kernel
theorem c344 : R 344 8 [0x305c170dc1704c1316c1f05c1f05c1708c1f05c1708c3705c1707c1707c1705c1f05c1708c171ac1f13c1f13c1708c1304c1f06c1f05c1308c1948c1708c1f0dc1f05c130ac3717c370ac1f05c1f05c1f05c1f05,0x305c1304c1308c1308c130402305c1b04c2304c2304c1949c2304c1304c1f05c1304c1b12c1304c2305c2304c1f05c330ec1304c1b06c1b06,0x305c170dc1704c1316c1f05c1f05c1708c1f05c1708c370402307c1707c1705c1f05c1708c171ac1f13c1f13c1708c1304c1f06c1f05c1708c1f05c1708c1f0dc1f05c130ac3717c370ac1f05c1f05c1f05c1f05,0xc2308c2b08c2b0853b05c2305c230ac214dc1708c170c53305c714bc2b08c870c52b1cc330ac170ac171c,0xc1705c3704c1304c5b07c1707c1707c1705c230dc1705c1f05c1f05c1707c171cc172ec1f05c1708c154fc1304c2706c1b0ac171cc3704c3704c3716c130ac1f05c7305c731c,0x305c170dc1b0bc2551c1f05c1708c1f05c1708c1f05c3705c1707c1707c1705c3305ca707c1705c33055430ac1705c2f11c5721c1b0cc5705c1b0cc2705c2f0ac370ac270cc370ac1f0bc1f05c170cc1f05c1f05,0xc2b0ac1b06c870ac2b0ac2b04c1b15c130ac1b0ac2b0ac2b0ac2b0cc2952c130ac2b0ac2b0ac2b06c1306c1306c5704c1b04c770ac2f0bc131dc2b0ac1714c1b05c171a,0xc2b06c1b07c130655706c170ac2b06c2b09c130655307c1706c1707c1306c4306c1b0bc2704c2b14c3704c1953c1b04c2709c2707c270652b04c1308] = true := by decide +kernel
theorem c352 : R 352 8 [0xc170455b06c3305c1706c1706c1b0cc1b0cc1b0cc1b0cc1304c1b0cc170cc1b09c270cc3b10c1b06c1b06c1b0cc330c,0x31556707c1307c1709c1b0956307c1709c1706c2721c2b05c270555f06c270bc1b0dc130ec2f09c2726c1f15c2705c2709c1f05c1f07c1715c2721c1b06,0xc1704c1304c1308c1705c115ac2304c2304c2304c2309c1306c1704c1157c1b08c1304c1b14c3b26c1311c1308c2308,0xc1705c3704c1304c5b07c1707c1707c1705c230dc1705c1305c1f05c1707c1708c1726c1304c2706c1b0ac1708c3704c3704c3716c130ac1f07c1707c1707c170553f05c2308,0x305c170dc1304c1316c1f05c1f05c1708c1f05c1708c1305c1705c1305c1f05c1707c1705c2305c6b04c1309c1b065530a54b05c230dc130dc3304c2b0dc5b04c2b07c1707c1707c1707c170552f05c2308,0x305c170dc1b0bc255bc1f05c1f05c1f05c170cc1b05c1709c1707c170cc1726c1f05c170cc1729c2d5ac2558c1b09c2b05c3309c1b09c2f0bc2b0bc4307c1707c1707c1707c170554305c330c,0x305c170dc1304c1316c1f05c1f05c1f05c1708c1305c1f05c1707c1708c1726c1304c2706c1b0ac1708c3704c3704c3716c130ac1f07c1707c1707c170553705c2308,0x304c5b04c1304c2f04c3716c130dc5b04c2304c1316c1304c370956f0dc1308c5b2ec3717c1308c5b1ac1316c115955b06c8704c230dc130dc1316c3717c1739c130ac2f0bc9b0dc5b0b5471653b04c2308] = true := by decide +kernel
theorem c360 : R 360 8 [0x305c1704c1309c1306c1704c1304c1304c1b10c2304c1b08c1308c4f08c1308c5706c2317c3b06c1706c1308c2308,0x305c170dc1304c1316c1f05c1f05c1708c1f05c1708c3705c1707c1707c1705c1f05c171cc172ec1f05c1d5cc171cc1304c2706c1b12c171cc1f05c1147c370dc1f05c130ac3716c370ac1f05c171cc1f05c1f05,0x305c170dc1304c1316c1f05c1f05c1708c1f05c1708c3705c1704c1707c1705c1f05c1708c171ac1f05c1c0ac1708c1304c1f06c1b12c1708c1f05c1308c1f0dc1f05c130ac3716c370ac1f05c1f05c1f05c1f05,0x306c1b06c370dc2707c2707c2707c2707c1f13c1b06c2f09c2716c1f05c270657b07c4f09c1b09c1b09c1b09c3706c830bc2f07c270bc1f0757709c1f0bc2b0757307c1705cbb07c1705c2707c2707c1c0a,0xc1705c1305c1304c5b0ac1707c1705c1f05c3704c530ac170ac1705c1f05c1707c1f05c1304c2b06c1314c5b07c3707c1305c3716c3707c1f07c2b0dc2b0a,0xc1305c1305c1305c2304c2304c2305c13045830dc1304c5306c1708c1308c1306c5308c1304c1f06c1306c1304c1f06c1304c5308c370ac330ec115fc1304c1b06c1b06c2308,0xc1705c3704c1304c5b07c1707c1705c2307c1705c2304c1707c1705c1f05c1c0ac1304c1f06c1960c1708c1f05c1308c1f0dc1f05c130ac3716c370ac1f05c1f05c1f05c1f05,0x305c1704c1704c1316c1f05c1f05c171cc1f05c171cc370458b07c1707c1705c1f05c171cc1561c1f05c1f0fc171cc1304c1f06c1f05c115fc1953c171cc1f0dc1f05c130ac3716c171cc1f05c1f05c1f05c1f05] = true := by decide +kernel
theorem c368 : R 368 8 [0x305c170dc1704c1316c1f05c1f05c1708c1f05c1708c3705c1707c1707c1705c1f05c1708c171ac1f05c1f13c1708c1304c1f06c1f05c1708c1f05c1708c1f0dc1f05c130ac3717c370ac1f05c1f05c1f05c1f05,0x305c1704c1704c1316c1f05c1f05c1708c171ac1f05c1708c370458307c1707c1705c1f05c1f04c1307c1b065531654b05c2307c3707c1704c2b055870dc5b0dc2b07c1707c1707c1707c1705c2308,0x306c1b04c1f04c1964c1b04c2706c130658306c2563c1306c130ac5306c130ac1306c1307c130658b06c1309c2707c2709c2704c1308,0x305c1704c1704c1316c1f05c1f05c1708c1f05c1708c370459307c1707c1705c1f05c1708c171ac1f13c1f13c1708c1304c1f06c1f05c1308c1955c1708c1f0dc1f05c130ac3717c370ac1f05c1f05c1f05c1f05,0x166c470ec1304c1b06c3306c3304c131159708c4b0ed50e7,0x5a306c2f06c470ec1309c2f0ac4b11c1967c3b04d50e8,0x305c170dc1b0bc2569c1f05c1f05c1f05c1708c3705c1707c1707c1705c1f05c3305cbb07c4f05c3305ca70b59709c1706c2705c3307c1706c3309c3707c2f0bc5f0dc2b07c1707c1707c1707c170501305c330c,0x305c196ac1b0cc1705c1b05c1b06c3306c3306c3306c330bc1b09c3305c3305c170cc1b0cc3b04c1b06c1b06c1b0cc330c] = true := by decide +kernel
theorem c376 : R 376 8 [0x16cc1b0bc1b11c3b05c1309c2f0ac196bc3b04d50e9,0xc1f075bf09c1b09c1b06c1b09c2707c1b07c1709c2f07c1b07c1709c1b095bb07c1f09c1b09c1b06c2712c1306c2709dc309c2709c2517c27095b706c1b0c,0x305c1570c1b0cc1b0cc1705c1b05c1b06c1b06c271fc1304c1b07c170cc170cc1b07c170cc1708c1705c1b0cc1b0cc193ec3b04c1b06cbb06c1b06c18ea,0x305c1571c1b0cc1b0cc1705c1b05c1b06c1b0cc1b0cc1b09dc30cc2f06c1b07c170cc170cc1b07c170cc170cc1705c1b0cc1b0cc1b12c3b04c1b06db706c1b06c18f2,0x305c1173c1b0cc1b0cc1305c1b05c1b06c1b0cc1b0cc1b095cb0cc1304c1b06c4b0cc170cc1b07c170cc1308c1705c1b0cc1b0cc1b12c3b04c1b06db706c1b06c18ec,0xc1705c3706c2f095d707c1707c1705c3307c1705c330bc1707c1705c3305ca707c17075d305c330b59b07c1706c2712c170cc1f05c1b0cc1f0dc1f05c2f12c2d34c3716c1f05c1767c1f05c1f05c1f05c14ed,0x305c1977c1b0cc1b0cc1b0cc1b0cc1b095db0cc2f06c1b09c4b0cc170cc1b07c170cc1b0cc1705c1b0cc1b0cc1b12c3b04c1b06db706c1b06c18ee,0x179c2704e4b26c4578c4704c25775d5735c711c4570cbb0e5bf0fc456cc1316c1312c3716c4709c996ac2d69c4704c2168c2706c4b1155b11c47124ff12c393a4d710d512ec4b26cccf3460ef] = true := by decide +kernel
theorem c384 : R 384 8 [0xc1b05c1706c1b0cc1b0cc1304c4b11c4311c2711c3b04c1306c2708c4b0ec48f0,0x30bc470ec1304c1309c2f0ac1b71c3b04d50f1,0x305c170dc170bc257cc1f05c1708c1f05c1f05c170dc1705c1f05c1f05c1f2bc1708c1f05c73055ef07c1705d717ac2721c1708c1f06c7307c1706c2f0ac370ac1f0dc1f0bc4b07c1705c6b07c1707c1705c1f05c1f05,0x5f704c470ec1f05c1f05c4557c4b0ec9b33d530ec117a,0x305c170dc1704c1316c1f05c1f05c1708c1f05c1708c1305c1707c1707c1705c1f05c1708c171ac1f05c1f5fc1708c1304c1f06c1f05c1708c1f05c1708c1f0dc1f05c130ac3717c370ac1f05c1f05c1f05c1f05,0xc1705c3705c2f095fb07c1707c1705c3307c1705c3306c1705c1f05c1f05c170cc1729c1f05c1f5fc170cd717dc1f05c1b0cc2558c170cc1f0bc1f05c2f12c2f0ac3716c1f05c1767c1f05c1f05c1f05c157b,0x30bc2f0dc130bc570bc570bc270b5fb0dc130bc5b0bc570bc571dc8b1dc575cc2706c2f1156709c3704c2f0bc2f12c770bc2b0bc2f0bc2f26c2f0bcd70bc2f0bd1b0bc130ac2f0dc5b0bc2d7c,0x305c170dc1304c1316c1f05c1f05c1707c1705c230dc1705c1f05c1f05c1707c1708c171ac1f13c1708c1304c1f06c1b05c2307c1704c2307c370dc130ac3717c130ac1f07c1707c1707c1705c2308] = true := by decide +kernel
theorem c392 : R 392 8 [0x305c1304c1304c1308c1705c117fc2304c2304c2307c1306c2305c2304c1308c1308c3b04c4b04c1b14c3b26c1311c2308,0x181c1311c3b05c1f05c1f05c4b0ec9b33d530ec1180,0x307c3706c1b06c1306c130bc1b06c2707c1307c1706c2707c1307c1709c1b0dc3706c1306c1304c1b04c1b12c1309c7304ccf26cf91c60f0660b04c1308,0x305c1304c1304c2304c2305c17044b304c1b14c1f04c1307c1708c1708c1307c1708c1708c1304c1308c1308c330ec1140c1306c530ecbb6cc40fb,0x305c276a61712c4710c4705c175c59b54c452cc9b336130fc4581c1f05c1b36c1f05c4705c317fc1f05c4705c3309c257dc4b1156b11c471250712c393b4db10d512fc4b26cccfd474fc,0xc1705c1304c4733c2305c1711c470ec4705c170cc170cc4b0ed50fe,0xc1704c1304c1308c1308c1305c1166c1308c1308c130661b08c1f04c1306cdb08c1708c1307c1708c1308c1304c1308c1308c330ec1312c1306c530ed5326ccd00,0xc1304c1304c1308c1308c1304c1185c3308c1308c1306c5308c2f04c130dc5b08c1308c130dc5b08c1308c1304c1308c1308c330ec1312c1306c530ed5326ccd01] = true := by decide +kernel
theorem c400 : R 400 7 [0x30ac2b1dc2b1dc2b0ac231dc2b1fc2988c130ac130ac770ac2b1dc2b0ac230ac6b1dc2b04c2587c1320c2b0ec4b0ac231dc3b1fd7167c130ac3b1dc2b1dc2b0bc170bc5b04c4f17c130bc1313c770bc2d02,0x309c2d89c2f05c2f05c2f15c2f15c2f07c170bc170bc270bc9b0bc8b0fc2709c275cc4b09c2f11c2f0bc770bc1f0dc2f07c170bc2d87c770bc2b0bc3716c2f0bd1b0bc2f0bc2d03,0x305c170dc1304c1316c1f05c1f05c1708c1f05c1708c1305c1704c1707c1705c1f05c1708c171ac1f17c1f17c1708c1304c1f06c1f05c1708c1f05c1708c1f0dc1f05c130ac3717c370ac1f05c1f05c1f05c1f05,0x305c1704c1704c1316c1f05c1f05c1708c1f05c1708c3705c1707c1707c1705c1f05c1708c171ac1f13c1f13c1708c1304c1f06c1f05c1308c3716c1708c1f04c1f05c130ac3717c370ac1f05c1f05c1f05c1f05,0xc1316c1304c130bc130dc5b04c230dc5b04c2304c1316c1304c5b0dc2589c370cc1308c5b2ec3717c3717c1308d7168c1b12c1308c3716c1308c370bc370cc130ac5988c3717c1739c130ac2f46c2f26c2f35c2d04,0x30dc1720c598cc1f05c1f12c171ac1d8bc171ac8182e718ac1f12c1726c1d5dc170fc1f0dc1f2dc8312c3717c370fc1f8ec1726c1f5fc1d06,0x306c1f06c370dc2707c2707c1f13c2707c1f13c2707c1f05c1b06c2f09c2707c1f05c2707c1f05c2707c198dc2706c2707c1b20c270dc1b0dc2707c1b0dc2f07c1f05c2f07c2f07c1f05c172e] = true := by decide +kernel
theorem c407 : R 407 7 [0xc2707c8b0b63b0bc1f0bc1f07c170bc1f07c170bc1f07c172260f0bc256ec2f07c256dc2f07c1f05c2f07c1f05c2f09c2f07c270dc2f07c8b12c8b1dc270dc2f07c1f05c1729c2f07c1f5fc2f07c2f07c1f8ec2f07c1f26c2f07c1f13c2f07c1d06,0x304c1304c1304c1190c1b04c1b12c1308c1b10c1308c1304c27065bb06c4b04c2305c6b0663f0702b04c2304c8304c2706c1b12c1308c1726c195ec1f13c1308c1b04c1b0cc1312c1b14c1310c2712c2726c2770c251e,0x307c1f06c1b04c1b04c1b04c1b06c2f09c1b09c1f04c1f05c1b09c1f04c1f05c1b06c1307c1706c2707c1306c2706c1304c1306c1309c2709c2706c270663704c1308,0xc1b07c1f06c370dc2707c272fc1f13c2707c1f06c1b0bc2709c1f09c1f07c1709c1b10c2706c2706c270dc1b20c2706c2f0bc1f09c1f0bc2b09c2f07c1d8bc1f13c4f07c1705c2707c2707,0xc1b0dc8b0dc270dc3717c270dc3717c270dc3706c3706c896fc270dc3716c270dc3716c270664309c1b09c3706c830dc4b09c3707d0706c8309c1b22c4b22c9b22dd72247f09c898ec358cc3716c5b1a,0x305c1705c170dc1704c1316c1f05c1f05c1708c1f05c1708c370dc1705c1f07c1705c1f07c1705c1f05c1f2dc171cc172ec1f13c1f13c171cc171ac1304c2706c1f05c1708c1f05c1708c1f0dc1f05c130ac3717c370ac1f05c171cc1f05c1f05,0x304c1305c1704c1308c1308c1704c1705c1305c3704c1304c1306c1b0cc1b0cc2304c2304c1b14c2304c2304c1307c1b04c1f05c2305c2304c1f05c2305c2304c1308c1708c1307c1708c330ec1304c1b06c1b06] = true := by decide +kernel
theorem c414 : R 414 7 [0xc1316c1304c130bc130dc5b04c230dc5b04c2304c1316c1304c2f094b70dc5b0dc5f04c5b04c2d70c3716c1308c3716c1308c3704c370cc130ac5945c3716c1537c130ac2f2ec2f6cc2f10c2d05,0xc2707c8b0b64b0bc1f0bc1f07c170bc1f07c170bc1f226130bc1f09c2f07c1f05c2f07c1f05c2f096470bc270bc1f22c4b22dd709c370bc270bc1f07d7f0bc1f0bc1f0bc1f07c4f0bc2f07c1c07c1f05c1729,0xc2595c2594c270bc270bc9b09c870b64f09c875cc2575c2f09c2f46c27214b726c2f3564b0fc2721c2d896170b5f971c2f12c2726c2d5bc2710c2f0bc2f15c2f1251b12c2f0a4f138c2f10c2f464c312c2f26c2f35c2d0a48107,0x309c1705c1706c2707c1709c1f05c1b05c3309c1f05c1b05c3309c270bc2709c2f0bc2709c2f12c1b09c8709c2f10c1b09c8709c2706c2721c270bc3f06c2709c2706c2706c5709c2712c2b09c7f09c2709c4b09c2709c2508,0x309c2f0bc570bc570bc1f05c2f15c2f15c2f22c3f15dab0bc1b0bc2f09c2f09c2f0bc770bc1f0dc2f07c170bc2f71c770bc2b0bc3716c2f0bd1b0bc2f0bc2d09,0xc2704c2709c2706c2706c1309c1304c270dc5b06c2721c270bcd706c1308c2f09c2f09c270bc570bc5706c2721c2b0bc2b06c2721c2709c2706c2706c5709c2712c2b09c7f09c2709c4b09c2709c250b,0x305c170dc171dc2b0ac1f05c1708c1f05c1f05c170dc1705c1f05c1f05c1f2bc1708c1f05c3705c1f17c1705c770ec1f05c1708c1f06c1f05c171dc2b0dc2b07c3707c7715c1f05c1f05c1f17c4f07c1707] = true := by decide +kernel
theorem c421 : R 421 8 [0x305c1704c1308c1308c1705c1305c3704c1b0cc2304c2304c1b14c2304c1307c1b04c1f05c2305c2304c1f05c2305c2305c1308c1308c330ec1304c1b06c1b06,0xc2b0ac2b04c2b04c2b0ac231dc2b0ac370ac370ac130ac2b04c2b0ac230ac6b0dc2b17c3704c5b0dc4f0dc4f0ac130ac2b08c770ec3704c370ac2b0dc171dc2b0dc1704c5b0dc4f13c3704c1313c130dc3716,0x304c1705c1304c2304c2305c1704c170dc1304c1b0cc2304c2304c1b14c2304c1307c1b04c1f05c2305c2304c1f05c2305c2304c1308c1308c330ec1304c1b06c1b06,0xc1705c170dc1704c1316c1f05c1f05c1708c1f05c1708c3704c5b07c1307c1705c1f05c1708c171ac1f13c1f13c1708c1304c1f06c1f05c1708c1f05c1708c1f0dc1f05c130ac3717c370ac1f05c1f05c1f05c1f05,0xc359ac831666707c1707c1707c172061b075c963c1726c1d8fc4307c3707c830dc3707c1f26c1f076619765b05c6b1a,0x306c1b06c370dc2707c2707c1f05c2707c1f05c2707c1b06c2f09c2712c1f05c2707c1949c270602309c1b09c1f06c8309c3706c3709c1b0bc1f0bc1f0bc1f0bc1f09c2f07c1d9bc1f05c171a,0xc1705c1705c3704c1304c5b07c1707c1707c1705c2304c8305c1707c1f05c1707c1f05c2305c6b04c1307c1b06c1708c1f05c1308c1f0dc1f04c3716c370ac1f07c1707c1707c170567305c2308,0xc1316c1304c130bc130dc5b04c230dc5b04c2304c5b04c2f095d70dc5b04c2316c6b0dc5b0d66704c2304c5b04c2d73c1b12c1308c3716c1308c3704c370cc130ac5b12c3716c1539c130ac2f46c2f26c2f35c2d0f] = true := by decide +kernel
theorem c429 : R 429 7 [0x304c1704c1307c1304c1b12c2305c2304c1f05c2304c2304c1304c1304c2304c2304c1b10c2306c1308c1308c130666b08c1308c1308c330ec1304c1b06c1b06,0xc1705c1705c3704c1304c5b07c1707c1707c1705c230dc3705c1707c1f05c1707c1f05c1707c1f05c2305c6b07c4f07c4f05c2305c6b04c1307c1b06c1708c1f05c1308c1f0dc1f04c3717c370ac1f07c1707c1707c170567705c2308,0x305c170dc1704c1316c1f05c1f05c1708c1f05c1708c370467b07c1707c1705c1f05c1708c171ac1f13c1f13c1708c1304c1f06c1f05c1708c1f05c1708c1f0dc1f05c130ac3717c370ac1f05c1f05c1f05c1f05,0xc1704c3705c1305c1304c2304c2304c3705c1305c1b0cc2304c2304c1b14c2304c1308c1708c1307c1708c1304c1f06c1307c1708c1708c1307c1708c1708c330ec1304c1b06c1b06,0x305c170dc1704c1316c1f05c1f05c171cc171ac1f05c1f10c171cc3705c1707c1707c1705c1f05c171cc172ec1f05c1f0fc171cc1304c1f06c1f05c171cc1f05c171cc1f0dc1f05c130ac3716c171cc1f05c1f05c1f05c1f05,0x305c170dc1304c2304c2304c1b10c2305c1704c1704c1b0cc2304c2304c1b14c2304c1307c1b04c1f05c2305c2304c1f05c2305c2307c1307c1708c1308c370ac330ec1304c1b06c1b06,0x305c170dc1704c1316c1f05c1f05c1708c1f05c1708c3705c1707c1707c1705c1f05c1708c171ac1f05c1f13c1708c1304c1f06c1f05c1708c1f05c1708c1f0dc1f05c130ac3716c370ac1f05c1f05c1f05c1f05] = true := by decide +kernel
theorem c436 : R 436 7 [0x305c170dc171dc2b0ac1f05c1708c1f05c1f05c170dc1705c1f05c1f05c1f2bc1708c1f05c1707c1705c770ec1f05c1708c1f06c1f05c171dc2b0dc2b07c3707c7715c1f05c1f05c1f05c1707c1707,0x305c170dc1304c2304c2305c1704c1704c1b0cc2304c2304c1b14c2304c1307c1b04c1f05c2305c2304c1f05c2305c2307c1308c1308c330ec1304c1b06c1b06,0x305c170dc1704c1316c1f05c1f05c1708c1f05c1708c3705c1707c1707c1705c1f05c1708c171ac1f05c1f5fc1708c1304c1f06c1f05c1708c1f05c1708c1f0dc1f05c130ac3717c370ac1f05c1f05c1f05c1f05,0xc1316c1304c1316c2f04c370dc1308c1304c5b04c130dc2593c3704c5b0dc5f0dc5f04c2304c5b04c2d78c3716c130dc5b04c230dc130dc130ac5b12c3717c1739c130ac2f0bc9b0bcd70b67f04c2308,0xc2f04c2f0bc570bc570bc2f0dc270b6870bc570bc571dc8b1dc570bc2f0d6830bc270bc2704c3704c2f0bc2f12c770bc2b0bc2f0bd1b0bc2f0bc2d10c2f0dc5b0bc2f26c2f0bcd70bc130a,0xc1304c1304c2304c2304c1304c13166530cc2304c2304c1b14c2304c1392c130dc5b08c1308c1308c1304c5b04c3709c130dc5b08c1308c130dc5b08c1308c330ec1312c1306c530ec4b26c4111,0x304c130bc130dc5b04c230dc5b04c2304c11a3c1304c370968b0dc3304c2316c6b0dc5f0dc5f04c2304c5b04c2d79c3716c1308c3716c1308c3704c370cc130ac5b12c3717c1739c130ac2f46c2f26c2f35c2d12] = true := by decide +kernel
theorem c443 : R 443 8 [0x305c170dc1705c1304c5b07c1707c1f05c2307c1705c2305c6b0dc1705c1f05c1f05c1707c1705c1f13c1f13c1708c1304c1f06c1f05c1707c1705c2307c370dc130ac3717c130ac1f07c1707c1707c1705c2308,0x305c130dc1704c1704c1308c1308c130dc1704c1706c3308c1308c1306c5308c1306c1307c1708c1308c1708c1304c1f05c1307c1708c1708c1307c1708c1708c330ec1304c1b06c1b06,0xc1705c170dc1704c1316c1f05c1f05c1708c1f05c1708c370469307c1307c1705c1f05c1708c171ac1f13c1f13c1708c1304c1f06c1f05c1708c1f05c1708c1f0dc1f05c130ac3717c370ac1f05c1f05c1f05c1f05,0x305c170dc1304c2304c2305c1704c1b0cc2304c2304c1b14c2304c1307c1304c1f05c2305c2304c1f05c2305c2307c1308c1308c330ec1304c1b06c1b06,0x305c170dc1704c1316c1f05c1f05c2307c1705c230dc1705c1f05c1f05c1707c1708c171ac1f13c1708c1304c1f06c1f05c2307c1705c2307c3707c1704c3717c130ac1f07c1707c1707c1705c2308,0x305c170dc1304c1316c1f05c1f05c1708c1f05c1708c3705c1704c1707c1705c1f05c1708c171ac1f05c1da5c1708c1304c1f06c1b12c1708c1f05c1308c1f0dc1f05c130ac3716c370ac1f05c1f05c1f05c1f05,0xc1705c170dc1704c1316c1f05c1f05c2307c1705c230dc1705c1f05c1f05c1707c1708c171ac1f13c1f13c1708c1304c1f06c1f05c1f05c1708c1f0dc1f04c3717c370ac1f07c1707c1707c1705c2308,0x305c1704c1304c1308c1308c1704c1705c1304c1f06c1307c1708c1708c1307c1708c1708c1304c1306c3308c1308c1306c5308c1308c1308c330ec1304c1b06c1b06] = true := by decide +kernel
theorem c451 : R 451 8 [0xc2f05c270b6a70bc2704c2b0bc3705c2f0bc270b6a304c8b20c25a7c15a6c2f0bc2704c270bc1f05c3704c1f17c770dc2b0bc1f04c7707c170bc2f0bc2f0bc2f0b,0x305c170dc1304c1316c2b05c1f05c1f13c1708c3705c170ac170ac1705c1f05c1707c4f05c2305c6b04c130ac1b06c170dc3707c1307c4f04c2b07c1f0ac170501307c1705,0xc17056ab06c1b0cc1705c1b05c1b06c1b06c271fc330bc1b06c1f05c1706c1f05c3305c2306c1f06c1b0cc370cc8f06c1306c1b06c1800c1b06,0x305c27606bf23c1308c17056b9ad6b3046af14c473fc1f05c1ba2c1f05c1704c1f05c2305c2309c273fc8f04c472369b23c1308d533f0073fd5354,0xc270b6c70bc170bc170bc130ac2f07c170bc170bc2f04c8b14c2709c275cc8f04c470bc1308c1f0dc1f0bc2db0c1307c4f0bc3716c2f0bc2f0bc2f0b,0xc2707c8b0b6d30bc1f0bc1f07c2f07c1f13c2f07c89abc2f07c270bc1f07c2f07c1f05c2f096cf0bc270bc8b23c2f07c270dc2f09c2f07c1f0bc2f07c1f0bc1f076cb0bc1f07c2f07c1f13,0xc1705c3705c2f096d707c1707c1705c1f17c1708c3705c1707c1707c1705c1707c1707c4f05c330b6b307c1706c1f05c1707c1705c3307c3707c2da8c1f05c370ac1f05c1707c1f05c1707c1705,0x305c170dc170bc25b6c1f05c1f05c1707c4f05c3306c1705c1f05c1f05c1705c1f13c1f13c170cc2dadc1f05c1b07c1705c1f05c170cc1f0dc1f0bc8f07c170dc5b07c1705c1f07c170500b07c1705] = true := by decide +kernel
theorem c459 : R 459 8 [0x305c170dc1b0bc25b8c1f05c1f05c1707c4f05c230bc1707c1705c1707c1705c1707c17076df05c330b6bb07c1706c2723c1707c1706c3307c3707c2f23c1f05c370ac1f05c1707c1f05c1707c1705,0x3096ef096eb09c2f09c2f26c270b6e709c230bc25b8c2f09c2f096db0bc25b5c2f176d317c2721c2db16bf0bcfdaac2f23c270bc5b09c430bc2f0bc2f236a723c2f17c2f0ac2f46cff0bc2c03cff0bd1b46,0x309c1705c1706c2707c1709c1f05c1709c1f05c2305c2309c270bc2709c2f0bc2709c2f23c2717c2f17c2309c2309c2709c5f0bc5f06c2709c2704c1b09c2723c5f0ac2709c2709c2709,0xc270bc2f04c2b0bc1f05c2f0bc1322c5315d830bc1b0bc2f04c270bc1308c1f0dc1f0bc2fa3c1307c4f08c370ac2f0bc2f0bc2f0b,0xc2f09c2dbfc2f09c2f09c2f0bc270b6fb0bc2f22c3f096f5bcc2f09c2f0bc270bc1f05c2f0bc1f0bc2f0dc5b0bc1f05c2f0bc2f07c170bc2cd7,0x1c0c3f07c1707c1f07c15bc3673e,0x305c170dc170bc25c1c1f05c1f05c1707c1705c3306c1705c2f05c1f05c1f13c2dc0c1f05c1b07c1705c1f05c170cc1f0dc1f0b6fb07c170dc5b07c1705c1f07c170536b07c1705,0x30bc2f09c2f0bc270bc2f09c2dc1c2f0bc2f22c3f09c2f0bc270bc2f0bc270bc2f0bc2dbfc2f0bc2f0bc2f0b36f0bc2f4e] = true := by decide +kernel
theorem c467 : R 467 8 [0x1c2c1705c430fc630fc633fdcb10,0xc1304c1304c270670f05c1305c1304c131cc2704c25c2c171cc1305c7304c1709c1709c1710c1742c3f1ec6319c172ec1710,0xc2709c2706c25c3c2709c2706c2709c2709c2f18c2f0fc3f1ec2f18c2f3fc2f72c2f10,0xc1304c271cc2709c25c4c1309c1705c2f10c2f0fc3f1ec2f18c2f19c2f23c2f10,0x1c6c270971704c430fc3f0fc6319c8f10,0xc2706c25c9c2709c25c871f05c2705c1709c2f10c2f0fc3f1ec2f18c2f19c2f23c2f10,0xc19cf739cd731cbc271cc330572b06c19c7c4704c4310c3f0fc6318c3f0fc63186f323c4310,0x74309c1309c1308c430fc630fc6318c8f10] = true := by decide +kernel
theorem c475 : R 475 8 [0x306c25dd771db76b06765d875dd675706c1306721c575309c730574f05c4310c3f0fc3f0f749d1c63196f723c4310,0xc25dfc1b09c1306c45c4c2709c430fc3f1877b19c8f10,0x309c1b0978309c1309755ccc2709c1714c2705c1705c2f10c2f0fc3f1ec2f18c2f19c2f23c2f10,0xc2706c25e1c2704c25d673709c2709c171cc2705c1305c2f10c2f42c3f1ec2f18c2f19c2dbec2f10,0xc2706c25e2c2709c270976706761cec2715c1708c2705c1305c2f10c2f0fc3f0fc2f18c2f19c2f23c2f10,0xc19e5c19e4c1b0978f06c270dc1b09c1b09c19e2c2706c270678709c19e077ddac1b09c1b09725c6c2721c2709c7309c6319c3f0fc3f1ec63186ff23c4310,0xc2709c1b09c2706c270976f0974309c5709c2309c2705c2709c2709c2f18c2f0fc3f1ec2f18c2f18c2f23c2f10,0x306c1b06c271cc1305c1b06c2706c1b09c1b09c1b09c1b06c1b0677306c1b04c2719c2710c270fc3f1ec2718c2723c2710] = true := by decide +kernel
theorem c483 : R 483 8 [0x306c2709c2709c25cfc2709c271cc1705c2f10c2f0fc3f1ec2f10c2f19c2f23c2f10,0x79de6c1705c430fc630fc61a6c4128,0xc15ebc27057a9e9c1b06c1705c1305c1709c430fc3de8c65a7c4129,0xc2706c25ecc2704c1715c2709c25e979b09c2715c1708c2705c1305c2f10c2f25c3f1ec2f18c2f19c2da8c2f10,0xc270cc1b097b709c130cc25eac31e7c2709c2705c7304c1305c2709c2f10c2f42c3f1ec2f18c2f19c2f10c2d2a,0x309c2709c1b09c1b09c2b06c25edc2709c1b097b1ebc2706c2709c1b0ac2b09c2709c2f19c2f0fc3f1ec2f18c2da9c2f10c2d2b,0xc1705c1b05c2f097cb07c1707c1707c1707c4305c37067c707c1707c170cc15f0c1f05c1707c1f057bdeec1f06c3307c1706c2705c2b07c3707c370bc570dc5b07c1705c1f05c1f05,0xc1304c1304c27067d305c1305c1304c11f3c1704c1704c7305c131c751cbc1704c171cc1305c1305c7304c1710c170fc3f0fc6318c1723c1710] = true := by decide +kernel
theorem c491 : R 491 8 [0xc2709c1b06c25f77db05c1309c25f5c15cbc2705c2705c1704c1704c2f10c2f0fc3f0fc2f18c2f18c2f23c2f10,0x311c15cbc430fc630fc6323c41ee,0x1f9c1711c1711c4705c11f5c430fc3f197e323c41ef,0xc330cc330cc27067eb05c3305c330cc330cc3309c3311c4705c330cc1704c1709c7305c7305c1710c1742c7f0fc6319c1710c15f0,0x7ef05c1b0cc1b0cc1b06c470cc19f6c19f3c1706c2710c270fc270fc6319c2723c2710c25f1,0x309c2709c27097ef06c25fac27097e711c2709c25f7c2709c2f18c2f0fc3f0fc2f18c2f23c2f10c2df2,0xc2711c2715c1b09c25c6c630fc3f0fc61aac4326,0x311c15c7c430fc630fc633fc4326] = true := by decide +kernel
theorem c499 : R 499 8 [0x309c2709c2706c2721c2709d4706c2709c25c9c2709c2f18c2f0fc3f1ec2f18c2f3fc2f10c2f26,0x306c1b08c2306c1b21c1b06c1b06c2b08c2306c1b11c1b06c2718c270fc270fc3b1ec2718c2710c2726,0x305c1704c1704c1314c2b05c1f05c1f13c1708c1304c530ac170ac1705c1f05c1707c4f07c4f05c2304c130ac1b05c1f04c1704c170ac1f04c1f04c1317c370ac1f07c1f13c2b05c1f05c1f05,0xc4708c15cbc430fc630fc63a2c41fc,0xc4708c15cac430fc630fc633fc4326,0xc4705c2305c15e6c4325c630fc61acc436c,0xc4705c3305c15ccc430fc630fc61adc4326,0xc3306c4711c1b0cc4711c4705c330cc4705c330cc1b06c471179dc2c3b10c3b42c3b18c3b0fc3b18c3b104b326] = true := by decide +kernel
theorem c507 : R 507 8 [0x305c3305c15cdc4342c630fc61c0c4326,0xc4708c2305c19cec430fc630fc61aec4326,0xc1705c15fdc430fc630fc6323c4310,0xc470ac2309c25d0c630fc630fc61afc4326,0xc45fec430fc630fc4360c4326,0xc270b80304c5f0bc2f22c4305c2f04c270b7ff0bc2f07c8b07c1709c2704c275c7e310c4704c130bc2f0bc1f04c1707c1305c2f0bc1f07c1f0bc170b,0x309c1b0980709c2709c25f5c1b05d4709c5705c2309c1705c2f10c2f0fc3f1ec2f26c2f19c2db0c2f10,0xc1b0980b15c3309c3309c2705c3309c3306c1b11c4705c1305c2709c2f10c2f42c3b1ec2f19c2dffc2f10c2f26] = true := by decide +kernel
theorem c515 : R 515 8 [0x309c2708c2709c270ac1b0980b09c2708c1b517e70ac2709c2601c2709c2f19c2f0fc3f1ec2e00c2db1c2f10c2f26,0x309c2708c2709c2b06c2721c2709c2709c1b09c270ac2b09c25ecc2709c2f18c2f25c3f1ec2f18c2db5c2f10c2f6c,0x309c2706c2709c5706c2721c2709c2709c1b09c2715c5709c25e0c2709c2f18c2f0fc3f1ec2f18c2db6c2f10c2f26,0x306c8706c4706c5706c2706c4706c8715c1b0980b11c5721c47097eb06c5715c27097b70970f09c2b18c2b42c3f1ec2b18c2b104b726,0x309c2706c2709c2709c1b09c2709c5709c25e1c2709c2f18c2f42c3f1ec2f18c2dc1c2f10c2f26,0x309c2708c2709c2b06c2721c2709c2709c2708c1b097ef0ac2b09c25e2c2709c2f18c2f0fc3f0fc2f18c2db8c2f10c2f26,0x304c1304c1309c19e3c1704c1704c1304c7305c1305c131cc1704c720480f05c1305c7304c1704c1704c1710c170fc3f1ec6319c1723c1710,0x309c2705c1b0978f09c1704c2709cd7057f709c1705c1704c1704c2f10c2f0fc3f1ec2f18c2f18c2f23c2f10] = true := by decide +kernel
theorem c523 : R 523 8 [0xc2709c2709c2709c2709c270978f09c2f18c2f0fc3f1ec2f18c2f23c2f10c2f10,0x309c2309c2709c2709c2309c270ac270978f09c2f18c2f0fc3f1ec2f18c2f26c2f10c2f26,0x309c2709c270ac1b09c8709c2709c2b11c2709c2b0ac1b09c3715c2704c2709c2f18c2f0fc3b1ec2f18c2e05c2f10c2f26,0x309c4708c2709c2b06c25e4c630fc7a06c61bac4326,0xc2708c2607c2b06c2721c2709c2708c1b09c270ac2b09c25e5c2709c2f18c2f0fc3f1ec2f18c2dbbc2f10c2f26,0x309c1b09c1709c2709c25fec2709c5705c2309c1705c2f10c2f0fc3f1ec2f26c2f19c2fa3c2f10,0xc1b0ec3b47c3b0ec2b1cc1705c1b06c3b30c1310c130fc1318c130fc1318ccf1bc1312,0x306c7f06c3b06c2b1fc1b09c7f06c1306c2b06d0f0ac1b04c1b43c1306c7f0ed0f0ec2747c1306c270ac130ac7f09c274bc5b18c5b0fc3f1ec5b18cd71bc5b12] = true := by decide +kernel
theorem c531 : R 531 8 [0x209c2608c430fc6f0fc6319c4b10,0x20ac3b05c430fc630fc631bc4b10,0xc160dc27058330e8230ec1704c170ac430fc3e0bc671bc4b10,0x309c1306c260ec2704c13098330482b09c1305c2f10c2f1bc3f1ec2f18c2f19c2f12c2f10,0x309c2709c1704c1b09c1b0983b09c1306c271f83609c270ec2709c2f19c2f0fc3f1ec2f18c2f1bc2f12c2f10,0x20fc1304c7304c1304c1304c1b10c1b25c1b1bc1b0fc6319c1b2ec1b10,0x330c1b35c1b30d2f3083f30cc306cc30682730c6318cfb0fcfb1bcfb0fcfb184bb12cfb10,0xc1304c1306c6310c3f1bc3f18c4b10] = true := by decide +kernel
theorem c539 : R 539 8 [0x1c2c1705c230ec4325c630fc631bcbb10,0xc1306cc330c1304cd73070b05c1330c171cc1306c1b3082b30c4310cfb1bcfb18cfb0fcfb184bf12cfb10,0xc2709c1308c2706c25c3c260fc2709c2309c5f0ac271fc2709c2f18c2f25c3f1ec2f18c2f1bc2f2ec2f10,0x306d2f0684306c2706c2706cd706d2f09c1b09c19c3c274bcc309c1b09d2f30c270983b09c274bc6318d3b1bc3f1ed3b184c312d3b10,0xc1b04c7304c1306c1704c1704c1b06c2706c1b09c2706c2706c1b06c1b06c1b06c2718c2710c271bc3f1ec2718c2712c2710,0xc2610c2335c2309c1b04c230ec630fc7a11c631bc4b10,0x84f09c1212c430fc3f0fc6319c4312,0x214c3b05c1311c430fc630fc6310c4312] = true := by decide +kernel
theorem c547 : R 547 8 [0xc1617c270585b0e84b0ec1704c170a71311c430fc3e15c6710c4312,0x309c1306c2618c2704c130985b0485309c1305c2709c2f10c2f0fc3f1ec2f18c2f19c2f10c2f12,0xc2709c2704c1b05c2706c2618c1306c271fc261784f09c3b0ac2709c271cc2709c2b21c2f19c2f0fc3f1ec2f18c2f10c2f10c2f12,0x219c1306c430fc630fc3f18c4312,0xc1a2488e22887068821f87a1d87304c1a1bc1b05821c5c4310c3f0fc3f0f86b27c6319c43104f712,0x89706c1212c430fc3f18c9f19c4312,0xc32298a227c3306c1304c430fc3f0f89b19c4312,0x22d8b30c8af04c430fc3f0f8ab19c4312] = true := by decide +kernel
theorem c555 : R 555 8 [0x22ec270ac230a87304c4325c3f0fc6319c413e,0x8bf09c270c87704c430fc3f0fc6319c4312,0x8c309c3b0889f04c430fc3f0fc6319c4312,0xc270cc1b098c709c33098a30687f0c86709c2705c730cc1305c2709c2f10c2f0fc3f0fc2f18c2f19c2f10c2f12,0x2328b30c88304c430fc3f0fc6319c4312,0x235c1b068d233c1306c1a328c6308be2e8b70ac7f06c13068a62588706c1213825c6c6319c3f0fc3f0fc3f0fc6318c43104ff12,0x309c2b08c2b0e88b47c630fc3f0fc6318c4312,0xc1306c1b06c1a23c6710c3f0fc3f18c4312] = true := by decide +kernel
theorem c563 : R 563 8 [0xc270ac2304c430fc3f0fc4319c4312,0x236c3b0571f11c430fc630fc631bc4312,0xc1639c27058e30ec1b05c3305c230a72311c430fc3e37c671bc4312,0x309c3306c263ac2704c33098e30c8db09c171cc3309c1705c2709c2f10c2f1bc3f1ec2f18c2f19c2f10c2f12,0x309c2709c1306c1709c1b098eb04c1b09c7f098e706c1309c2b09c25c9c2709c2b21c2f19c2f0fc3f1ec2f18c2f1bc2f10c2f12,0x23bc3b0572b11c430fc630fc6310c4312,0x304c1304c130ac1b1fc1704c1704c2b048f305c1305c131cc1704c730ec3b05c1305c1305c2b05c2b05c171cc1710c170fc3f0fc5b18c171bc1712,0x304c1b0ec3b04c130e8f70ec1704c1704c1b06c39cbc1310c130fc1318c130fc1318c431bc1312] = true := by decide +kernel
theorem c571 : R 571 8 [0xc1b0ec130e79f0ec2b1cc3b05c1b06c39e6c1310c1325c1318c130fc1318c431bc1140,0x3068fb51865e78f709c723bc1305c1b068da14829ccc4310c3f0fc6318c3f0fc6318c431050712,0xc3b04c430fc3f18c3f18c4312,0x30ec3b0e8670ec3b0e8f30ac130ec39cec1310c130fc1318c130fc1318c431bc1312,0x306c230e8fb0ec3b0ec2b06c39cfc1310c130fc1318c130fc1310c431bc1312,0x23fc270cc2704c1347c430fc630fc6318c4312,0x30ec1b06c3b0ec1306c1b0e8ff0ec3b0ac7f06c270ec1304c1b0ec39d0c1318c130fc1318c130fc1318c431bc1312,0xc1304c130cc1304c124b92a49c1b04c1b04c1b1692310c1308c1304c3247cef04c130691a45c1b0491306c4e43c4f04c2304c131cc723789b27c1b04c3306c5b1fc1b04c1b04c1b1790b04c2a0b7a1d19070590305c1b05c1b0c] = true := by decide +kernel
theorem c579 : R 579 8 [0x304c1304c1254c130494f04c1b10c3b04c1252c1304c125194304c1306c3f0ec130486b04c1306c5b04c130493e4e93706c1304c1b0fc39d2c424cc1304,0xc325895e56c322bc1304c430fc3e5593719c4312,0x30596b0ec27059670ec1b05c130e74f11c430fc3e4ec671bc4312,0xc3b0ec3a5dc2b04c3b1cc3b0e97305c130ec725bc3b06c1a1bc3b05c1305c29d4c1310c130fc130fc1318c124fc431bc1312,0x306c2b08c3b08c3b0e97b06c3b1fc2b08c3b087ab06c121cc3b06c2b0ec2b1cc1704c3b05c230ac11e9c1310c1325c130fc1244c1319c431bc1142,0x306c270c98b0c9866097f068a21fc130c95b0c7ab06c123887706c565bc271c96705c730cc1709831d5c4310c3f0fc3f0f94245c6319c431050f12,0xc3263c1b04c3306c330cc1304c430fc3f0f91b19c4312,0xc1b0ac230ec230ec3a64c1b0ec7e56c3b06c121ec1b0ac3b0ac7305c3305c29d7c1310c1325c130fc1251c1319c431bc1312] = true := by decide +kernel
theorem c587 : R 587 8 [0xc1b06c2b0e99b0ac1b14c7e65c1306c1306c2b06c270687f04c1b1fc2b0e9730995f04c1b04c1b04c1b09c25d8c5b10c5b0f94b3bc5b19c431bc5b12,0x306c3b0ac230ec230ec3a678a30ec2b0ec3b0989f04c1b0ac3b0e8f305c3304c29d9c1310c130fc130fc1247c1319c431bc1312,0x30e9ab0ec3a69c3b0ed0f0e97668c3b04c830ec3b0ec52679970ec3a64c126397f04c3a5e8e62988704c3b1496a58c130ec7e0d7addac6319c3f0fc3f0f94e49c431b51312,0xc3b0ec3b08c3b08c3b06c3b1fc2b08c3b08c3b0e9830ec3b0ec3a22c1b0ec2b08c3b0ac7f09c5704c2b04c3b04c39dbc1318c130fc130fc124ac1318c431bc1312,0x30ec1306c3b0ec130ec3b04c3b14c3b06c3b0ec130ec130ec130ec530e9870e88f04c19dcc1319c1310c130fc130fc124bc431bc1312,0xc3b0ec3a5dc3b0e99b0ac230ec2262c3b06c1224c3b0ac3b0ac7305c3305c29ddc1328c130fc130fc1254c1319c431bc1312,0xc3304c1304c126cc1306c830ac3304c3304c126bc1304c1b20c2b04c130cc3304c131cc9f0cc130685704c1306c5304c1304c1b16c75dec2f0bc1304,0x3099b706c2704c1a16c2709c430fc3f189af19c4312] = true := by decide +kernel
theorem c595 : R 595 8 [0x30ec3b0ec3b0ec1b0ec7f0ec130ec530ec3b0ac1b0ec7e6dc3b0ec1225c1217c3b09c2704c29dfc1319c130fc130fc1318c126cc431bc1312,0xc1b1fc1b0ec1b0ac7f06c2706c130dc1b0ac1b1fc2b06c27067b70e97b06c262ec131fc1b09c2b09c25ecc5b19c5b25c3f1ec5b18c431bc5945,0xc1a70c1a6fc1b099bb06c2706c270dc1b51c1a31c2706c27067b66d97f06c263a8bf09c1b0986309c260ec25e0c6319c3f0fc3f1ec6318c431051b12,0x309c2706c2709c2706c2706c2660c1b098ff09c2709d0f15c2709c1709c2709c2f18c2f0fc3f1ec2f18c2f18c2f10c2f12,0x306c1b06c271cc1305c1b06c2706c1b09c1b09c1b09c1b06c1a61c1b06c1b06c2719c2710c270fc3f1ec2718c2710c2712,0x306c2715c2704c3309c270c8fb09c5709c271cc170cc1709c2709c2f10c2f0fc3f1ec2f10c2f19c2f10c2f12,0x306c1b06c1b06c130ec1b0ac1b04c1b09c1b09c1b0dc2709c1a63c1b06c1b06c2719c270fc270fc3f1ec2718c2710c2712,0xc1b1fc1b0ec3b0ac7f06c2706c130dc1b0ac7f06c27068c704c1b1fc3a67c5265c1b098c304c1b09c2b09c25e2c5b19c5b0fc3f0fc5b18c431bc5b12] = true := by decide +kernel
theorem c603 : R 603 8 [0x309c2706c2705c2709c1306c2673c2668c27049cb09c130ac2709c1309c2671c2f19c2f0fc3f1ec2f18c2f10c2f10c2f12,0xc1b1fc1b0ec1b09c1b04c1b08c2b06c7f0ac1b04c1a6ec1306c7f0ed0f0ec2633c1306c130ac130ac7f09c25e3c5b18c5b0fc3f1ec5b18c431bc5b12,0xc3b06c3b0ec130ec2b06c3b1f9bf0ec3b0e9a634c130ec3b43c1b04c1b04c19e4c1319c130fc131ec1274c1318c431bc1312,0x30ec1b0ac7f06c2706c130dc1b0ac3a76c2b06c13069d704c1b1fc3a6ac1b098d704c1b09c2b09c25e5c5b19c5b0fc3f1ec5b18c431bc5b12,0xc1304c2b04c2b06c7f05c1305c1308c2b04c7305c1305c131cc1704c730ec3b05c1305c1305c2b05c2b05c171cc1710c170fc3f1ec5b19c171bc1712,0x304c1304c1304c1314c2b04c1b04c1313c1308c1304c530ac130ac1b1fc1304c5304c4f04c2314c6b04c2304c2b0ac1b06c5704c1b04c1304c1317c1308c2709c1313c2b21c1b05c1308,0x305c5f0ec1b04c7f0cc5f05c1b05c1b06c1b06c131fc3304c1307c1706c131fc3317c2305c1706c3304c1b0ec1306c1b06c1b06,0xc1705c1305c1304c5b07c1707c1707c5f07c5f05c230dc1705c1f05c1f05c1707c1707c3f04c1307c1b07c1704c1314c1708c1f0dc1f04c2b05c3716c1707c1f07c4f07c1707c1705] = true := by decide +kernel
theorem c611 : R 611 8 [0x305c1706c171dc2b0ac1f05c1f05c1f13c1f13c170cc1b05c171dc1707c1705c1f13c1f13c170cc770ec1f05c1b07c1b04c7f05c3307c3707c2f05c1704c2b16c1f05c1f07c4f07c1707c1705,0x305c1704c1304c1316c1f05c1f05c1f13c1f13c1708c1305c1f05c1707c1705c1f05c1e77c1708c1304c1f06c1b04c1314c1708c1f0dc1f04c5f17c3716c1707c1f07c4f07c1707c1705,0x305c1706c171dc2b0ac1f05c1f05c1f13c1708c3705c1707c1707c1705c1f05c1707c4f07c4f05c331dc3b07c1706c1f06c131fc170cc1f05c3707c2f05c1f17c370ac1f05c1f07c1705c1f13c1f05,0x305c1704c1704c1316c1f05c1f05c1f05c1708c3705c1707c1707c1705c1f05c1707c4f07c4f05c2304c1307c1b07c13069e305c2307c3707c130ac3717c370ac1f07c1707c1707c1707c4f13,0x304c1304c1304c1314c2b04c1b04c1313c1308c1304c530ac130ac1b1fc13049e704c4f16c4f04c2304c1314c2b06c7f06c1304c5316c3b04c1304c1317c130ac2709c1313c2b05c1305c1b05,0xc2b08c3b04c2b08c1308c1304c1304c2b0ac1704c170ac1310c1325c131ec1279c1319c1b1bc132e,0x305c170dc171dc2b0ac1f05c1708c1f05c1f05c1708c3705c1707c1707c1705c2305c6b07c1705c1f17c1f17c1708c770ec1f05c1708c1f06c1f05c1708c1f05c770ac1f0bc1317c3716c1f05c1f05c1f05c1f05,0xc1705c3705c1304c5b07c1707c1705c2307c1705c230dc1705c1f05c1f05c1707c1705c2305c6b07c4f07c4f05c2304c1307c1b07c1705c2307c1705c2307c2f07c1704c2b0dc5f0dc2b07c1707c1707c1707c1707c1705] = true := by decide +kernel
theorem c619 : R 619 8 [0xc2308c2308c2308c2308c2304c23049f308c2308c23089ef08c2308c2308c330cc3304c5308c2308c1b0cc3304c227ac6b08c2308c1b0cc1308c530cc1304c5304c1b06,0xc1304c2304c2304c1b10c2304c127fc1306c3308c1308c1306c5308c1b04c1a7ec1304c1b14c330ec127dc1306c5304c1b06c1b06,0x30ec1304c1280c1304c1304c3b04c1310c130fc1312c130fc1318c1b1bc127d,0x308c2308c2308c2308c1308c1308c2308c2306c330cc2308c2306c330cc1304c3a80c1b06c5310c5312c530fc5319c7f1b9fe7b,0x304c170cc1704c1308c1706c1708c1704c1282c330cc130cc1b0cc2304c2305c1b05c2304c1307c1b04c1a81c3304c1f06c1307c170ac330ec1306c5304c1b06c1b06c1304,0xc1304c3b04c1304a0f04c1304c2b04c1704c3b05c1305c1304c1310c130fc130fc130fc1318c1b1bc115f,0x304c1308c1708c1308c1b0cc230cc130ec170ec1283c1b06c1706c1b10c1b0fc1b0fc1b19c271bc1960c1a82,0x306c1b06c1b06c1b21c1b06c1b15c8706c1b15c8706c1b11c4709c1b06c2718c270fc270fc3b1ec2718c2710c2726] = true := by decide +kernel
theorem c627 : R 627 8 [0xc1705c1305c1304c5b0ac1707c1f05c1f05c3704c530ac170ac1705c1f07c1707c1708c1685c1304c2b06c1b05c2b04c2305c1f0dc3705c3707c1307c1f07c2b05c1684,0xc2308c2308c4f08c1714c1714ce717c2287c4f08c6b05c5286c5f14c2b08c1714c1714c5715c170ac1716,0x305c1706c1709c1707c1707c1707a2b05c2307c1705c3706a2707c5715c1f05c5305a2307c1707cb705c2307c170bc4707c1b14c1709c170ac2706c2f0bc571dc2b0bc2b09c2f07c1705c1f0d,0x30ac2b06c1b21c2b0ac2b0ac1316c1b04c2b06c2b0ac2b0ac2b0ac330aa2f04c5b0ac2b0ac2b0ac1b0ac1b0ac2b06c1306c771dc2b1dc2f04c770ac2b0ac2b0ac1714,0xc2b06c1b07c2707c1306c170ac2b06c2b09c1306a3b07c2707c1707c1306a3706c1b0bc2715c130ac530dc2705c1306c1309c2709c1f09c1a8cc1b06c1704c1308,0xc1305a4706c2710c3305c1b06a4306c1b0cc1b0cc1b09c7f0cc1304c1f0cc1b0cc1b09c168fc1b07c3306c1b09c3b11c2304c1b06c1b06c1b0cc1b06,0xc1304c1304c1306c4308c1704c1292c2304c2304c1b14c2307c1307c1304c1b16c1304c2304c1306c1304c1b14c39eeccf11c1304,0xc1304c1295c1305c1305c1306e170ac3304c3307c1704c1694c2304c2304c1b14c2b04c128fc230cc2304c1b04c1b17c3b07c3707c3b04a4f04c1b17c3b0dc29efccf0bc1304] = true := by decide +kernel
theorem c635 : R 635 8 [0x306c1f06c370dc2707c2707c2707cbe97c1f13c2707c1b06c2f09c2706c530ac2707c5b09c181fc2706c2706c270dc1f2dc1b0dc2706c2f0bc1f0bc1f0bc2b09c2f07c1e96c2707c1f09c1f05c141e,0x308c2308c230ac229ac1708c1699c230ac227bc1708c170c7c305c3e98c2308c170ca3b2ea2f05c5b16a230ac1705,0xc1705c1305c1304c5b07c1707c1705c2307c1707c4305c230dc1282c1f05c1f05c1707c1707c3f04c1307c1b07c1704c2305c1b05c2b07c3707c1704c2b0dc5b05a1b0dc2b07c1707c1707c1707c1707c1705,0x308c2308c2308c2308c230ac2308c1708c1705c230ac2308c1708c170cc3305c2305c2b0ac2308c1705c2308c1705c330cc1708c1713c2308c2308c170cc1308c3305c1304c530ac1705,0xc1705c1b05c2f09a6f07c1707c1707c1707c4305c3306c1a90c2705c1f05c33057c307c1707d7f05c3294a4b07c1706c1f06c3305c2705c2b07c3707c2f0bc2b15c6b0dc5b07c1707c1707c1707c1705ca707c1705,0x304c1304c1304c12a0c1b04c1b04c1b05a7f10c1308c1304c2706a4306c1308a0a7bc1a9ea769cc130cc1309c1b06c1308c3306c170ac1b04c1b04c1b16a2687c1310c27097c709c1709c8706c5314,0xc1305c1304c1305c1b05c2304c1307c1b07c2304c2304c1b05c1304c1304c1b06c1b08c1308c1306c5308c1308c3308c3305c2b04c1b08c1306c1706c1304,0x306c1a9fc1b07c2707c1f09c1f05c1e99c2707cbe97c1f05c2707c1b06c2f09c27069f30ac2707c5b09c1f09c1b09c1b09c3707a2b06c3709c1b20c2f0bc1f0bc1f0bc1f09c2f09c1f07c2707] = true := by decide +kernel
theorem c643 : R 643 8 [0x304c5b04c1316c130bc130dc5b04c3716c36a1c1308c1304a8304c130dc269bc3704c2316a6b0dc5f0dc5f04c2304a5704c2e91c3704c230cc1b16c8706c130dc1316c3717c1739c130ac2f0b7cb0bcd70bc570dc5b16,0xc1704c130dc1b0dc2304c3704c12a2c1b08c1308c3706c370ac1308c330dc2b04c1307c1b07c2304c230dc1b05c2305c2304c1b08c1306c3706c1304,0xc1705c1b05c2705c1f05c1f05c1708c171ac1f05c170dc1aa4c1f15c5707c1714c16a3c1f05c1708c171ac1f05c2f11c1b14c1709c1b0bc2f15c2f15c2f0ac270bc1f0dc3705c5b10,0x305c1704c1704c1316c1f05c1f05c1f05c1f10c171cc3704a9b07c1707c1705c1f05c7305a9707c1707c3f05c7304c1307c1b07c127dc170654f15c1f0dc1f04c3716c171ac1f07c1707c1707c1707c1705,0x305c1704c1704c1316c1f05c1f05c1f05c1f10c1708c370407f07c1707c1705c1f05c230507b07c1707c4f04c1307c1b07c1308c1706c170ac1f0dc1f04c3717c171ac370ac1f07c1707c1707c1707c1705,0x305c1704c1704c1316c1f05c1f05c1708c16a7c1f05c1f10c1708c37049ff07c1707c1705c1f05c1f0fc1304c1f06c1954c5552c1f0dc1f05c130ac16a5c3716c16a3c370ac1f05c1f05c1f05c1f05,0xc1b06c1306aa706c2710c1309c13069ff06c26a8c1b04c1b06c270ac1b04c1aa6c1b09a9304c2709c2709c2706c1b14,0x305c1704c1704c1316c1f05c1f05c1f05c1f10c3704aa707c1707c1705c1f05c2305a9f07c4f07c4f05c2304c1307c1b07c1308c170655715c1f0dc1f04c3717c171ac370ac1f07c1707c1707c1707c1705] = true := by decide +kernel
theorem c651 : R 651 8 [0xc1304aaf04c1304aab04c1304c2b04c170486f04c1704c1304c1b10c1b0fc1b0fc1b0fc6318c1b10c1b12,0xc1304c1304c2b06c7f05c1305c130ac1283c1704c1704c730ec3b05c1305c7304c170ac171cc2b05c171cc1710c1725c3f0fc5b18c171bc1561,0x304c1304c1309c1aacc1704c1704c1304aab06c1305c131c96e3dc171cc1305c1305c7304c1709c171cc171cc1710c170fc3f0fc6318c1710c1712,0x304c1304c130ec3aadc1304c1304c3b04c1b04aab04c1283c3a5cc3b06c1304c1306c1304c3b06c19f3c4310c3f0fc3f0fc6318c431b58b12,0x304c1304c130ec2b04c1704c1704c1304c1b04c1304c1304c3b04c1310c130fc130fc130fc1318c1b1bc1312,0xc1b1fc1b0ec7f06c271fc1b04c7f06c2b0eab70ac1b04c1aacc1306c7f0e9770ec26abc130ec270ac130ac7f09c25f4c5b18c5b0fc3f0fc5b18c431bc5b12,0xc1304c3b04c2b04c12aec1304c3b0ac3b05c1305c1304c1310c130fc130fc1310c1318c1b1bc1312,0x304c1304c130ac1b1fc1704c1704c2b048f305c1305c131cc1704c730ec3b05c1305c1305c2b05c2b05c171cc1710c1725c3f0fc5b18c171bc1712] = true := by decide +kernel
theorem c659 : R 659 8 [0x304c1304c130ac1b1fc1704c1704c730ac1280c1704c1704c730ec3b05c1305c1305c171cc1710c1712c3f0fc5b18c171bc16a5,0x304c1304c12afc1b04c1280c1304c1306c1b06c1b10c1b0fc1b0fc1b18c271bc1b12c1aa6,0x304c1304c130ac1b1fc1704c1704c2b04abf05c1305c131cc1704c730ec3b05c1305c1305c2b05c2b05c171cc1728c170fc3f0fc5b18c171bc1712,0x311ac6b0c2b08c2b048af04c430fc3f0fc6318c4312,0xc1b0ac230ec230ec3ab3c1b0ec7f0ac230ec22b2c3b06c122bc1b0ac3b0ac7305c3305c29f5c1310c130fc130fc109bc1319c431bc1312,0x309c1b09c8709c1b09ad2b0c130cc1b04c26b2c47098f709c2705c7304c1709c1704c1709c2709c2f10c2f0fc3f0fc2f18c2f18c2f10c2f12,0xc2b08c3b08c3b0ec3ab5c3b08c3b04ac30ec3b0ec7f08c3b0ac3b05c2304c2b04c1304c39f6c1310c130fc130fc1318c1318c431bc1312,0x306c7f06c3b1cc1b0ac7f06c7f09c1b04c7306c2b0ead70ac1b04c1ab4c1306c7f0eacf0ec26b1c130ec270ac130ac7f09c25f7c5b18c5b0fc3f0fc5b18c431bc5b12] = true := by decide +kernel
theorem c667 : R 667 8 [0x2b7c4711c462bc430fc3f19adb10c4a8f,0xae305c3306c330cc1b0cc4706c3306c16b0c1aaac1b06c1706c7306c2710c270fc270fc6319c2710c2712c2690,0x311ae311c4704c46b7ac706c630fc3f0fc6310c4a91,0xc4711c47058f730c430fc630fc6310c4a92,0xc1b06c1abac1b17c1b17c3709c3705c1b06c7eb9c1306c530dc5f06c5f07c2707c1705c16b6c1306c5306c270dc1306c5b06c25f8da71dc1f07c1f06c1706c1f06c1706c370c,0xc1309c7309c3b08c2708c2709c2304c1313c2705c1310c130fc130fc1312c1319c2f1bc1293,0x2bbc1715c4705c4715c4709c2713acb35c430fc3f19ae710c4a94,0x304c1304c1308c1308c3304c3304aef08c1308c5f08c1308adf08c3308c3b04c7317c3b04acdf9cd715c1b19c1b0fc1b0fc1abac431bc1b12c1a95] = true := by decide +kernel
theorem c675 : R 675 8 [0x308c2308c230ac2308c1708c1708c230ac2308c1708c170cc3308c2305c3305c1305c2b1cc1705c1710c1712c530fc5b19c171bc141e,0x304c1708c1308c1b08c1308c3308c3305c3b048f306c1706c1b10c1b0fc1b0fc1b19c271bc1b12c181f,0xc2308c2308c2b08c2305c230ac2308c1708c170cc3308c2305c3305c1305c2b1cc1705c1728c1712c530fc5b19c171bc16a7,0x308c2308c2308c2309c2304c2308c2b08c230ac2309c19fac2308c2309c470cc2704c2b1fc2709c5b18c5b12c530fc5b18c431bc5a9a,0xc2709c2709c1b09c86b8c1b097eb09c1b09c86bbc2711c2709c2b09c26b4c2709c2709d2f15c2f18c2f0fc3f0fc2f18c2f10c2f12c2e9b,0x308c2308c2308c2308c1b08c1308c2308c1b0cc3304c2308c2308c1b0cc1308c3308c130ec1b06c5328c530fc530fc5319c7f1b59312,0x304c1b08c1308c1308c1304c3b04abf06c1b06c1b28c1b0fc1b0fc1b19c271bc1b12c1aa9,0x304c1304c1308c1308c12b8c2304c2304c330cc230cc1304c3b04ad5fbc2711c1b18c1b0fc1b0fc1b18c431bc1b12c1aa0] = true := by decide +kernel
theorem c683 : R 683 8 [0xc1305c2304c2304c1b08c1308c1708c1308c3308c3305c3b04abb06c1706c1b10c1b25c1b0fc1b19c271bc1b12c1aa2,0x30cc4711c470cc3311c4711c170cc3306c3311c271186730c3b10c3b0fc3b18c3b0fc3b18c3b1059b12,0xc1317c3b0ec3abdc3b04c430cc5f09c3abcc3b0ec3b06c131fc3304c130dc270ec1310c3b0ec3b0eadb0ec130ec133ec1b06c1b11,0xaff09c330ac330a8af04c430fc3f0fafb19c4167,0x306c26c0c570cc270cc2711c2711c4705c3305c2709c2f10c2f0fc3b0fc2f19c2ebcc2f10c2f12,0x311c1b08c4708c1b11b0311c4711c4704c1b11c46b7aff30c3b19c3b0fc3b0fc3b0fc3abdc3b105a312,0x305c1704c1704c1316c1f05c1f05c1f05c1708c3704b0707c1707c1705c1f05c2305c6b07c4f07c4f05c2304c1307c1b07c1308c1b05c1708c1f0dc1f04c3717c370ac1f07c1707c1707c1707c4f13,0x304c1708c1b08c1308c1308c1308c2304c2305c3b06c1706c1b10c1b0fc1b0fc1b19c271bc1b12c1ac1] = true := by decide +kernel
theorem c691 : R 691 8 [0xc1305b0f06c3305c1b06b0b06c1b0cc1b0cc1b09c7f0cc1304c1f0cc1b0cc1b09c1705c170cc1b0cc3b04c1b06c1b06c1b0cc1b06,0x2c5b130ac230a8af04c430fc3f0fc6318c4312,0xb1b05c330cc1b0cc170cc1b0cc16c4c1b06c1706c7306c2710c270fc270fc6319c2710c2712c26c2,0x2c6c4711c1311b1730c630fc3f0fc6310c4ac3,0xc2717c3b0eb230ec1310c3317c270eb1f0ec3b0ec1b04c7f0cc1308c3b08c3709c3b04c530ec2b06c3b0cc3b06c133ec1b06c1b11,0xb2b09c330ac330a8af04c430fc3f0fb2719c416b,0xc1b09b2f15c3309c3309c4709c3315c1305c3305c2709c2f10c2f0fc3b0fc2f19c2ec7c2f10c2f12,0x311c1b08c4708c1b11b2f11c4711c4704c1b11c1b0cb2b30c3b19c3b0fc3b0fc3b0fc3ac8c3b105b312] = true := by decide +kernel
theorem c699 : R 699 8 [0x311c1b08c4708c1b11c8711c4711c470ac2308c4704c2306c4706c33118ba0fc3b18c3b25c3b0fc3b0fc3b18c3b105c32e,0xc4706c1b11c1b06c4721c4711c4711c5721c4709c1b11c1b0c8bf30c3b18c3b0fc3b0fc3b0fc3b18c3b105c712,0x311c1b08c4708c1b11c8711c4711c4711c2b08c2304c1b11c1b0c8c330c3b18c3b0fc3b0fc3b0fc3b18c3b105cf12,0x306c8706c4711c5706c2706c5721c1b09c1b21c26c0c4715c8711ae306c5715c27098c709d2f09c2b18c2b0fc3f0fc2b18c2b105d712,0x311c1b11c4711c4711c26cbc46c6c1b11c1b0c8cb30c3b18c3b0fc3b0fc3b0fc3b18c3b105df12,0xc13048cf0cc1304c131cc1304c130ac1305c12ccc1305c1304c1b10c1b0fc1b0fc1b0fc6319c1b10c1b12,0xc4633c270ac230ac1346c430fc3f0fc6318c4312,0xc2711c1304c4633c630fc3f0fc6310c4b10] = true := by decide +kernel
theorem c707 : R 707 8 [0xc2711c1304c1311c1233c630fc3f0fc6310c9acd,0x311c2311c4711c4711c2304c470c8d335c3b18c3b0fc3b1ec3b27c3b18c3b10e4b12,0xc1b11c1b08c1b06c8706c1b06c2311c1b0ac2308c5706c1306c1b06c1b06c2718c270fc26cec3b1ec2718c2710c2712,0x306c2311c2311c46cfc4711c4711c2b08c2304c1b11c1b0c8d730c3b18c3b0fc3b0fc3b0fc3b18c3b105e712,0xc270ac2304c430fc3f0fe5319c4371,0x305c170dc1704c1316c1f05c1f05c1707c4f05c230dc1705c1f05c1f05c1707c1705c1f13c1f13c1708c1304c1f06c1f05c1707c1705c2307c1307c130ac1f17c370ac1f05c1f07c4f07c1707c1705,0xc3306c4711c330cc4711c4705c3306c1b118db30c3b10c3b1bc3b18c3b0fc3b18c3b105f712,0xc1b21c1b11c1b15c1b09c1b11c1b21c5706c2706c8711d0f11c2711c5715c2b098eb09d2f09c2b18c2b1bc3f1ec2b18c2b105fb12] = true := by decide +kernel
theorem c715 : R 715 8 [0x305c1704c1704c1316c1f05c1f05c1707c1707c4305c230dc12d1c1f05c1f05c1707c1708c16d0c1f13c1f13c1708c1304c1f06c1f04c2306c1705c2307c3707c130ac170dc5f05c370ac1f07c1707c1707c1707c1705,0xc2308c2308c2b08c2305c2305c2308c2b08c2305c2305c330cc2308c170cc1708c2305c2b05c2b1cc1705c1710c1736c530fc5b18c171bc16d0,0x304c1305c2304c2306c2304c2304c2304c230cc2304c2304c1305c3b048f306c1706c1b10c1b0fc1b0fc1b18c271bc1b36c1ad1,0xc1304c1304c1304c1b10c2305c1304b4b08c1308c1306c5308c1f04c1f08c1308c1306c1704c1308c1308c3b04c2b04c1b14c39fcccf11c1304,0xc4711c4705c33048f730c430fc630fc6310cdad2,0xc3306c4711c330cc4711c4705c3306c1b118ef30c3b10c3b0fc3b18c3b0fc3b18c3b1060712,0xc4705c1705c46d3c430fc630fc6310c4b10,0xc4706c1b11c1b06c4711c4711c5721c4709c1b06c1b118ff30c3b18c3b0fc3b18c3b0fc3b18c3b1061712] = true := by decide +kernel
theorem c723 : R 723 8 [0x306c4711c4711c1b11b5330c3b10c3b0fc3b18c3b0fc3b10c3b10dab12,0x304c1b0ec3b08c1304c3ad3c3b0ec2b1cc3b05c1304c1704c1b06c39fdc1310c130fc1318c130fc1318c431bc1312,0xc1b0ec130eb530ec3b0ac19fec1310c130fc1318c130fc1331c431bc136a,0xc1304c1304c1304c5316b5706c130dc130dc5f0dc5f04c2304c1316c1304c2f097ff0dc170dc3f04c2304c1314c5b0ec3b06c5304c1314c730dc130dc130dc5b05c2f0bc1305c1305c3705c370c,0x30ac2b0ec2b1dc2b1fc2ad6c770ac2f0ac130ac8310c2b0cc3b09af31dc2b0bc25ffc1313c8313c2b0cc770ec7f0ac3b35c3ab9c2704c430cc771dc130bc130ac5b0bd3b0bc1313c7705c2f05c7715,0xc1304c1304c1304c5316b6306c130dc130dc5f0dc5f04c2304c130bc26bcc3704c5b0dc5b0db5f04c1314c5b0ec3b06c7f04c1314c730dc130dc130dc5b05c2f0bc1313c1305c3705c370c,0x314ce714c5314c2b14c1714c1739d06d9c5f14b6313c7ed6c1714b5705d0714cd6bdaeb14c7310ca74e80316c5f05c4f29,0x304c1304c1304c131cc5adbc3704c3704c3716c1308c1304c5b04c130dc26dac3704c5b0dc4f0dc4f04c2304c131cd72bec1b12c130dc5b04c230dc130dc3304c3713c130ac2f0bc9b0bc170bc170dc330c] = true := by decide +kernel
theorem c731 : R 731 8 [0x309c3306c26dcc2704c3309c3309acb0cc1b51c2715c2709c171cc1305c2709c2f10c2f0fc3f1ec2edac2f19c2f10c2d87,0xc1b1fc1b0ec1b0ac7f06c2706c130dc1b0ac1b1fc2b06c7f04c1adcc1306c7f0eacf06d46bfc131cc1b09c2709c2601c5b19c5b0fc3f1ec5adbc431bc5988,0xc2308c2308c2309c2304c2308c2308c2b08c2309c1a02c4711c1308c230cc2704c2b1fc2709c5b19c5b25c531ec5ad5c431bc5b2e,0x306c8706c4706c5706c2706c4706b0315c1b21c270680b11d0f11aef06c5715c2b09b7309d2f09c2b19c2b0fc3f1ec2ad6c2b1062712,0x308c2308c2308c2708c1308c2706b0304c2308c4711c130cc230cc2704c2b1fc2709c5b19c5b0fc530fc5ad8c431bc5b12,0xc1304c2b04c2b06c7f05c1305c1308c2b04c7305c1305c131cc3b0ec1704c171cc1305c2b05c2b05c171cc1710c1725c3f1ec5b19c171bc172e,0x304c1304c1309c1a6ec1704c1704c3304c131cc1704c1704c72deb7705c7304c1704c1704c1709c171cc171cc1710c170fc3f1ec6319c1710c1712,0xc2706c2721c2706c266ec5709c130cc1704c2746c4709b4f09c1704c1709c1704c1709c2709c2f10c2f0fc3f1ec2f18c2f18c2f10c2f12] = true := by decide +kernel
theorem c739 : R 739 8 [0x309c4f09c2709c1b09c8709c2709c4709c2b09c266ec2709c2715c2f18c2f0fc3f1ec2f18c2f10c2f12c2f10,0x309c1b09c2709c2706c2721c2709c2709c4709c270dc2b09c266ec2709c2709c2f18c2f0fc3f1ec2f18c2f10c2f26c2edf,0xc4706c4711c4706c4721c4711c4711c4709c4715c8706c5706c27069be10c3b18c3b0fc3b1ec3ae0c3b18c3b1065312,0xc4706c5706c8709c1b11c46e1c5706c5706c8709c1b21c5721c4715c8711c2706c5715c2b099c309d2f09c2b18c2b0fc3f1ec2b18c2b1065712,0xc270cc1b09c2709c130cc2709c32d4c2715c2709c171cc1305c2709c2f10c2f0fc3f1ec2f94c2f19c2f10c2f71,0xc1705c3705c1304c5b07c1707c1705c1f13c1708c3705c1707c1707c1705c1f05c1705c1f13c1f13c1708c1304c1f06c1f05c1707c1705c2307c3707c130ac1f17c370ac1f05c1f07c4f07c1707c1705,0xc1705c170dc1704c1316c1f05c1f05c1f05c1708c3705c1707c1305c1f05c1707c1705c1707c4f07c1708c1304c1f06c1f05c1707c1705c2307c3707c1704c3713c370ac1f07c1707c1707c1707c1705,0xc1705c3704c1304c5b07c1707c1707c1705c2304c1707c1705c1f05c2305c6b07c170702b04c1307c1b06c1708c1f05c1308c1f0dc1f04c3716c370ac1f07c1707c1707c1707c4f13] = true := by decide +kernel
theorem c747 : R 747 8 [0x304c130ac130ac1b1fc1704c1704c230ac1305c131cc1704c730ec3b05c1304c1305c1305c2b05c171cc1710c170fc3f0fc5b19c171bc1712,0xc1308c1305c2304c2306c2304c2304c2304c2308c1308c1305c3b04b8f06c1706c1b10c1b0fc1b0fc1b19c271bc1b12c1ae2,0x305c170dc1704c1316c1f05c1f05c1f05c1708c3705c1707c1707c1705c1f05c2305c6b07c4f07c4f05c2304c1307c1b07c1708c1f05c1708c1f0dc1f04c3717c370ac1f07c1707c1707c1707c4f13,0xc1304c1304c2314c1304c530ac1306c1304c4f16c1308c1304c530ac130ac1b1fc1304c5304c4f16c4f04c2304c2304c2b06c1b04c2304c4f17c2b04c1304c1317c1308c2709c1313c2b21c1305c1b05,0xc1306c3b0ec2304c130eb770ec1704c3b05c7304c1b06c3a03c1310c130fc1318c130fc1318c431bc1312,0x30ec3b43c2b04c3b1cc230ec1704c3b1cb7b0ec1b06b3305c1305c2a04c1310c130fc131ec1319c12e4c431bc1312,0xc1304c2b0ec2304c1304c7304c1304c2b0ec1704c1704c3b05c1704c1310c130fc130fc130fc1319c1b1bc1312,0xc1304c2b04c2b06c7f05c1305c1308c2b04c7305c1305c131cc1704c730ec3b05c1305c1305c2b05c2b05c171cc1710c1725c3f1ec5b19c171bc1712] = true := by decide +kernel
theorem c755 : R 755 8 [0x305c170dc1704c1316c1f05c1f05c1707c4f05c230dc1705c1f05c1f05c1707c1705c1f13c1f13c1708c1304c1f06c1f05c1707c1705c2307c3707c130ac1f17c370ac1f05c1f07c4f07c1707c1705,0xc1316c1304c130bc130dc1308c5b0dc5b0dc1304c5b04c130dc26dfc3704c5b0dc5f0dc5f04c2304c5b04c2ecdc3716c1306b9704c230dc130dc130ac5b34c3717c1739c130ac2f0bc9b0bcd704c2b0dc5f17,0xc2709c2309c270ac1b09c8709c2709c2311c2709c2b0ac1b09c3704c2709c2f18c2f0fc3b1ec2f18c2ee6c2f10c2f26,0x309c2708c2709c2b06c2721c2709c2708c1b09c270ac2b09c2671c2715c2309c2709c2f18c2f0fc3f1ec2f18c2ee7c2f10c2f26,0xc4706c2311c2306c4721c4711c4711c2b08c2311c5708c4704c1b11c47159cb30c3b18c3b0fc3b0fc3b0fc3b18c3b1068312,0xc1b21c1b11c1b15c1b09c1b11c1b21c5706c5706c8709c1b21c5721c4715c8711c2706c5715c2b099cf09d2f09c2b18c2b0fc3f1ec2b18c2b1068712,0x304c5304c1304c2314c3b04c1b04c1314c7304c1314c1304c1b0eb8304c1314c1317c7317c1308c1314c1314c3b0ec9f06c8704c1317c5306c1304c1274c1317c130ac531a84606c130ac130ac1316c1b16,0x306c1b08c1b08c1b06c8706c1b06c2311c1b0ac2308c1306c1b06c1b06c2718c270fc26e8c3b1ec2718c2710c2712] = true := by decide +kernel
theorem c763 : R 763 8 [0xc1b21c1b11c1b15c1706c2706c4711b3f15c1b09c1b21c5721c4715c8711c2706c5715c2b099d709d2f09c2b18c2b0fc3f1ec2b18c2b1068b12,0x308c2308c2308c2311c2304c2308c2308c4711b3f04c2308c2308c2311c4704c230cc2304c3a76cc207c5318c530fc530fc5318c431b68f12,0x305c1704c1704c1316c1f05c1f05c2305c1f05c1f05c230dc1705c1f05c1f05c1707c1705c1f13c1f13c1708c1304c1f06c1f05c1306ba705c2307c3707c1317c5f0dc5f05c370ac1f07c1707c1707c1707c4f13,0x304c1304c1308c5304c1314c2b04c1b04c1313c5b04c2304c1314c2b04c2b06c7f04c1314c1313c5b13c1308c1304c530ac1b1fc1b15c1304c4f17c2b04c1304c1317c130ac2709c1313c2b05c1305c1b05,0x308c2308c2308c2308c3308c1308c2308c1b0cc3304c2308c2308c1b0cc1308c3308c130ec1b06c5310c530fc530fc5319c7f1b69312,0x305c1704c1704c1316c1f05c1f05c2305c1f05c1f05c230dc12e2c1f05c1f05c1707c1708c171ac1f13c1f13c1708c1304c1f06c1f04c2306c1705c2307c3707c1704c3717c171ac370ac1f07c1707c1707c1707c4f13,0x304c1304c130ac1b1fc1704c1704c230ac12e3c1704c1704c7305c131cc3b0ec1704c1704c170ac171cc2b05c171cc1710c170fc3f0fc5b18c171bc1712,0xc1705c3704c5304c1316c2b05c1f05c1707c4f05c230dc1705c2b05c2b05c1707c1705c1f13c1f13c1708c1304c2b06c1b14c1707c4f04c2307c130dc1307c4f04c2b07c1f07c4f0ac1707c1705] = true := by decide +kernel
theorem c771 : R 771 1 [0xc1705c3705c1304c5b07c1707c1708c1f05c1708c3705c1707c1707c1705c1f05c2305c1f13c1f13c1708c1304c1f06c1f05c1f05c1708c1f0dc1f04c3717c370ac1f07c1707c1707c1707c4f13] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, pd3 i = some t → ¬Possible full target t := by
  apply treeAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (appendSafe (cs c8) (cs c16))) (appendSafe (cs c24) (appendSafe (cs c32) (cs c40)))) (appendSafe (appendSafe (cs c48) (appendSafe (cs c56) (cs c64))) (appendSafe (cs c72) (appendSafe (cs c80) (cs c88))))) (appendSafe (appendSafe (appendSafe (cs c96) (appendSafe (cs c104) (cs c112))) (appendSafe (cs c120) (appendSafe (cs c128) (cs c136)))) (appendSafe (appendSafe (cs c144) (appendSafe (cs c152) (cs c160))) (appendSafe (cs c168) (appendSafe (cs c176) (cs c184)))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c192) (appendSafe (cs c200) (cs c208))) (appendSafe (cs c216) (appendSafe (cs c224) (cs c232)))) (appendSafe (appendSafe (cs c240) (appendSafe (cs c248) (cs c256))) (appendSafe (cs c264) (appendSafe (cs c272) (cs c280))))) (appendSafe (appendSafe (appendSafe (cs c288) (appendSafe (cs c296) (cs c304))) (appendSafe (cs c312) (appendSafe (cs c320) (cs c328)))) (appendSafe (appendSafe (cs c336) (appendSafe (cs c344) (cs c352))) (appendSafe (appendSafe (cs c360) (cs c368)) (appendSafe (cs c376) (cs c384))))))) (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c392) (appendSafe (cs c400) (cs c407))) (appendSafe (cs c414) (appendSafe (cs c421) (cs c429)))) (appendSafe (appendSafe (cs c436) (appendSafe (cs c443) (cs c451))) (appendSafe (cs c459) (appendSafe (cs c467) (cs c475))))) (appendSafe (appendSafe (appendSafe (cs c483) (appendSafe (cs c491) (cs c499))) (appendSafe (cs c507) (appendSafe (cs c515) (cs c523)))) (appendSafe (appendSafe (cs c531) (appendSafe (cs c539) (cs c547))) (appendSafe (cs c555) (appendSafe (cs c563) (cs c571)))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c579) (appendSafe (cs c587) (cs c595))) (appendSafe (cs c603) (appendSafe (cs c611) (cs c619)))) (appendSafe (appendSafe (cs c627) (appendSafe (cs c635) (cs c643))) (appendSafe (cs c651) (appendSafe (cs c659) (cs c667))))) (appendSafe (appendSafe (appendSafe (cs c675) (appendSafe (cs c683) (cs c691))) (appendSafe (cs c699) (appendSafe (cs c707) (cs c715)))) (appendSafe (appendSafe (cs c723) (appendSafe (cs c731) (cs c739))) (appendSafe (appendSafe (cs c747) (cs c755)) (appendSafe (cs c763) (cs c771))))))))
end Cpd3
namespace Cpd2
def R := chunk book pd2 pd3
theorem cs {i n : Nat} {rs : List Nat} (ok : R i n rs = true) : SafeN pd2 i n := chunkSafe Cpd3.safe ok
theorem c0 : R 0 8 [0xc2308c2b08c2b08c6b05c2305c230ac231ac1708c170cca713c231ac2b08c170cc1708c170ac5f0ac1705c4f10c4f0fc3f1ec5f19c4f1b00312,0x305c170dc1704c1316c1f05c1f05c1708c1f05c1708c3705c1707c1707c1705c1f05c1708c171ac1f13c1f13c1708c1304c1f06c1f05c1708c1f05c1708c1f0dc1f05c130ac3717c370ac1f05c1f05c1f05c1f05c1f28c1f250072cc3724c1f2a,0xc2308c5f08c2b08c6b05c2317c2317c231ac4f08c172dc2317c5f14c2b08c1708c7314c3316c5f17c1705c5f2ac5f2ac8f23c5f2ecab1bc4f12,0xc2308c5f08c4f08c1708c1741c5317c231ac4f08c6b05cb708c5f08c2b08c1708c7314c5715c5f17c1713c5f31c5f24c9324cb72ec9319c5f12,0xc2308c2308d5b0ac2315c2317c230ac230ac231ac3329c2317c5f08c2b08c330cc5314c5715c5f0ac2b15c5f12c5f12ca724cb723cb31ec4b12,0x304c1304c2304c2304c1314c2b04c1b04c1313c1308c1308c1308c531ac2b04c2b06c7f04c5b04c1313c5b13c1308c1308c1314c2b0ac1b1fc1b15c130cc2b04c1304c1317c1308c2709c1313c2b21c1305c1b05c5b12c5b12c7324c5b230070f,0xc3713c5317c5f0ac4f07c4f07c4f14c530ac7f07c1707c4f1ac2b0dc370dc1f0dc1f07c1f0acaf07c4f0accb12c4b12cd324ccb2ac970fc4f12,0xc3713c4f0ac4f0ac4f13c1f32c4f07c4f14c530ac7f07c1707c4f0ac370dc370dc532bc1f07c1f0ac1f07ccb12c4b12cd331ccb2aca310c4f12] = true := by decide +kernel
theorem c8 : R 8 6 [0x305c170dc170bc5715c1f05c1708c1f05c1708c1f05c3705c1707c1707c4f05c2305c6b07c1707cb705c2307c1f05c2f11c1f05c1708c1f05c1708c2705c1f05c2f15c2f0cc3716c1f0dc1f05c1f05c1f05c1f05c1f2ac1f2ad8f90c773fc1c00,0x305c170dc1707c1707c1705c2307c1705c2307c1f05c3705c1707c5715c1f13c1708c171ac1f05c1f2dc1708c1f05c2f11c1f05c1708c1f05c1708c2705c2f15c2f15c2f15c2f15c1f0dc1f05c1f13c1f05c1f05c1f31c1f24c9324d433fc3400,0x306c1b06c1b21c5706c5715c1b08c5715c1b08c2b06c1b06c5715c5715c2b06c2315c6b15c3315ca706c230ac2b06c5706c5708c1b0cc570cc1b0cc2b06c2f15c2f15c2f15c2f15c770bc2b0ac5715c2b0ac5715c2b28c2b2cc5724d439000400,0xc1b06c1b06c1306c1307c1706c1b06c5709c2b04c1b14c1309c5b04c1f09c1f05c1b06c2f09c1b15c5704c1b0cc1b15c5704c1b0cc1b04c1304c3704c2709c2709c1f09c1f04c1707c1b05c1f04c1707c1b05c2728c2725c2724c2f63,0x306c1f06c370dc2707c2707c1f13c2707c1f13c2707c1b06c2f09c2707c1f05c2707c1f05c2707c1709c1b09c1f06c8309c3706c3709c1b0bc1f0bc1f0bc1f0bc1f0bc1b07c2707c2707c2b2dc2707c1f13c2707cbf25c972cd4b24cbf2ac1c00,0x306c1f07c1b07c2707c1f09c2b07c4f07c4f09c1f2fccb07c4f09c1f06c1b0bc2709c1f07c1709c1f07c1709c1f09c1b09c1f06c8309c3706c3709c1b20c2f07c2f07c2f07c2f07c2706c2707c2707c2707c2707cbf25ca328d4b31cbf2ac1c00] = true := by decide +kernel
theorem c14 : R 14 8 [0xc330cc5f0cc2b0cc170cc1741c5317c3329c4f0cca705cdf0cc4f0cc2b0cc870cc7314c5715c2b17c1713c4f19c4f19d3791cff2ecb719c5f1b,0xc2308c2308d5b08c2305c2313c2308c2305c2329c1729c3313c4f08c2308c3308c5314c5715c1708c1705c4f1bc4f1bca791e4323cb71ec6f1b,0x304c1304c2304c2304c1314c2704c1704c1717c1308c1308c1308c5329c1304c1704c5305c1704c1717c1717c1308c1308c1314c2708c1308c1705c130cc1b0ec1304c1317c1308c2709c1705c2705c171cc1705c171bc171bc734dd8f23c5b0f,0xc3717c5317c5f07c5f05c5f05c5f14c5307c1705c1705c5f1ac1f1dc1f0dc170dc1f07c1707c4f05d0705cd31bc6f1bcd319cab2accb0fc5f1b,0xc3717c5f07c5f05c5f17c1734c1705c5f14c5307c1705c1705c5f07c7707c370dc532bc1f07c1707c1705cd31bc6f1bcd319cab2accb10c5f1b,0xc2308c2308c2308c1737c3313c2308c2356c1708ca705c2313c4f08c2308c1708c5314c330cc1708c1705c4f80c4f24c6b91c9324ca71ec9319,0x304c1304c2304c2304c1309c1305c1704c1717c1308c1308c1308c5329c1304c5305c1314c1704c1717c1717c1308c1308c1314c2708c1308c1705c130cc3b0ec1704c1317c1308c1304c1705c2705c171cc1705c1780c1724c7f4dc9324c730f,0xc3717c1f17c1f17c1798c1705c5f14c5307c1705c1705c5f1ac771dc170dc370dc5f07c1f05c1f13c1705cd319c9324ce319c9324cd30fc5f19] = true := by decide +kernel
theorem c22 : R 22 8 [0xc3717c5f07c5f17c1717c5f05c5f05c5f14c5307c1705c1705c5f1dc7705c3705c3707c1f05c1f05d0705cd319e0380ce319cc731cd310c5f19,0x304c1304c2304c2304c1314c2b04c1b04c1313c1308c1308c1308c531ac2b04c2b06c7f04c1314c1313c5b13c1308c1308c1314c2b0ac1b1fc1b15c130cc2b04c1304c1317c1308c2709c1313c2b21c1305c1b05c5b28c5b0fc7324c5b1b00712,0xc5314ce717c5f0ac5f05c5f05c5f17c2b13c7f05c7305c5f1dc770dc830dc532bc170ac1717c6b05c5f13d071ec4f24ce31bcb312c3f0fc5f1e,0xc5317c5f17c5f13c5f17c1741c5f05c5f17c2b13c7f05c7305c5356c771dc3720c1714c170ac170ac1713d071ec4f80ce31bca312ca310c5f1e,0x304c5f04c5f04c131cc1304c2704c1707c1313c1704c1314c131cc1314c1316c270ac130ac1705c1314c5f1ac1304c1706c170dc1314c1704c2f0bc3707c130ac3704c2b05c1f09c1f05c130ac1716c1f13c1707c1725c1724c371bc9712c5b0f,0x304c5f04c5f16c5f04c1304c1316c1704c5b05c1f05ccb04c4f05c1304c5304c7304c5304c5b09c2b04c2b05c1704c5f04c1305c1b05c3704c5305c1314c2f0bc3707c130ac1704c1707c2707c1709c1707c1707c1725c1780c371bca312c5b0f,0xc731cc8316cbf07c1707c4f05c1f16c7305d6305c5b05c733ccbf2fc371ccf305c7305c5b38c172fc1705c971eeb319d0b1bc9712ccb10ccb0f,0x305c170dc1720c580ac1f05c1f12c171ac1f10c171ac370502707c1707c1408c1f2dc171a01f2ec1f1301b0fc171ac8005c1c04c1f12c1726c1c03c1710c1f0dc1f2dc8312c3717c3710c1f5bc1f26c1f48c1c02] = true := by decide +kernel
theorem c30 : R 30 7 [0x305c170dc170bc240ec1f05c1708c1f05c1f05c170dc1705c1f05c1f05c1f2bc1708c1f05c730503707c1f05c2c0cc2721c1708c1f0602f07c1705c2f0ac370ac1f0dc2f0dc5b07c4f13c1f12c1f12c4b12cdb24c1f4ac1f23c1c02,0xc2b0ac130ac130ac2b08c770ac2b0dc2b0dc2b04c2b0ac130ac832bc2b08c370ac3704c5b0dc370ac130ac2b08c770ec3704c130ac3705c130ac3704c1313c5f0dc3716c3712c3712c4b12c340fc8324c372ac3710,0x308c2308c2308c2308c230ac2308c1708c1708c2308c231ac2308c2b08c2305c2305c330cc1705c230ac2b08c2305c2305c6b08c2308c2305c3304c2305c1704c130ac1705c1712c1712c1410c5312c5b24c172ac1710,0x305c170dc1304c1316c1f05c1f05c1f05c1708c3705c1707c1707c1705c1f07c1708c1f13c1708c171ac1304c2706c1308c170dc130dc130dc5f04c2b07c1f05c1f05c1f05c1411c1f12c1f12c4b12c3724c1f2ac1c03c1f12,0xc330cc3308c3308c330cc471104b06c3306c330cc230cc330cca70cc330cc1b0cc1b0cc3306c7f0cc470ac3308c1b05c3308c4711c1b0cc1706c3306c130ec1306c180bc7f12c7f12c7f23c7f12cdb24c7f2a01310,0x308c2308c2308c2308c2308c2308c230cc2304c2308c2308c2308c2308c2308c331104f04c5308c4705c2308c1305c2308c2308c2b11c4704c230cc2304c530eccc0cc5312c5312c5336c5312c5336c8f2a01710,0x30dc4f14c5f17c2b13c1f13c1f13c5314c2b1fc1f05c1f140570ac370dc3707c3707c1f07c2b37c4c14ccb12c4b12cd324ccb2a01b0fce312] = true := by decide +kernel
theorem c37 : R 37 6 [0x30cc330cc3315c8416c170cc170cc330cca705c3305d7f0cc5413c1729c3305c3305c5b0ac5b05c140dc4f12c4f4ac4b12cdb24c4f2302310,0x308c230ac230ac231ac1708c1708c2b08c170cca70505f08c2b08c170cc1708c1708c5b0ac1705c4f12c4f12c4b12c5f24c4f2a02710,0x305c170dc1705c1304c5b07c1705c2305c3705c1707c1707c1705c1f07c1707c4f05c2304c1307c1b07c1707c1705c2307c370dc370dc5f04c2b07c1f05c1f05c1f05c1f12c1f12c4b12c3724c1f2ac1f10c1f12,0xc231ac2308c2315c2316c230ac231ac2b08c332105b17c5f08c2b1ac231504b16c230cc2b17ce70acd40ec5c18c5f12c4b12c5f36c8f2a02b10,0xc1f07c2707c8b0b0770bc1f07c170bc1f07c4f0bc1f07c4f0bc1f07c1709c1f07c2f07c2f07c1f05c1f65c2f0ac1f13c1f13c2f07cbf32c1f13c2f07cbc1cc1f05c881bc2f07c272ac2f07c1f05c2f07c1f05c2c1ac1f05c2f07c270dc2f07c8b23c8b20c270dc2f07c270dc2f07c1f48c2f07c1f2ac2f07c1f6ec2f07c1f3fc2f07c1f4ac2f07c1f5bc2f07c1c19c2f07c1f48,0xc370dc1b0dc1b0dc3705c3731c270dc270dc3717c270dc3717c270dd4823c3716c1b0dc3706c370dc1709c2c22c270dc3717c3717c270dd4b34c3717c2707c3705c1b0dc1b31c8821c270dc3716c270dc3716c2420c3716c2707c1b0dc270dc1f13c1b20c341fc270dc1f41c1b20c3718c8b6bc8b26c8b69c881ec2707c1b07c2707c340fc270dc372dc270dc3718c2707c3717] = true := by decide +kernel
theorem c43 : R 43 5 [0xc1b06c1b15c1b15c1b060d709c1b09c4b06c53090d306c5309c1f06c1706c5706c5433d5f06c1b09c2432c270ac1b140c430c27160bf0fc1b14c27070b82dc1b05c1b21c1b4fc2f50c274fc2712c5712c1b14c542cc242bc542ac1b14c570fc2706c271fc1b12c271cc1b0fc270dc1829c2f12c2c28c2f9dc2c27c2f07c2c26c2707c5810c2707c4b12c2707c5b0fc270709424,0x307c1f07c1f06c1f06c370dc2707c2707c1f13c2707c1f13c2707c1f05c1b52c1f07c1b2fc1f07c272fc1f07c270acbf38c1f13c1f13c2707cbf32c1f13c1f13c1b06c2f09c2707c1f05c2707c1f05c2707c1f05c2706c2707c1b20c270dc1b0dc2707c1b0dc2f07c2f07c2f07c2f07c2f07c1b07c2707c1f13c2707c2b2dc2707c1f13c2707c1f13,0xc1f07c1f07c1b52c1f07c1b58c370dc272fc1f07c2707cbf12c1f13c1f13c2707cbf10c1f13c1f13c1b07c1f06c1f09c1f07c270ac1f13c1f13c2707cbf32c1f13c2707c1f05c1b06c2f09c2707c1f05c2707c1f05c2707c1f05c2706c2707c1b20c270dc1b0dc270dc1b20c2f07c2f07c2f07c2f07c2707c1b07c2707c1f13c2707c1f12c2707c1f13c2707c1f10,0x305c170dc170bc243ac1f05c1708c1f05c1f05c170dc1705c1f05c1f05c1f2bc1708c1f05c73050e707c1705c2c38c2721c1708c1f060df07c1705c2f0ac370ac1f0dc1f0b0db07c1705c1f05c1f05c1f28c1f2509f2c07b24c1f10c1f3fc1f12,0x305c170dc170bc243cc1f05c1708c1f05c1f05c170dc1705c1f05c1f05c170cc1729c1f05c1707c1f05c2c3bc1f05c170cc1f05c1b07c1705c1f05c370ac1f0dc2f0dc5b07c1705c1f05c1f05c1f28c1f250a32cc9b24c1f23c1f2ac1f10] = true := by decide +kernel
theorem c48 : R 48 6 [0xc2b0ac130ac130ac2b08c770ac2b0dc2b0dc2b04c2b0ac130ac832bc2b08c370ac3704c5b0dc2b0ac130ac2b08c770ec3704c370ac3705c130ac3713c5f0dc130dc4f1dc170dc3716c3710c370fc3f0fc3710c8318c371bc3712,0x30ac2b1dc2b1dc2b0ac231dc2b1fc2841c130ac130ac770ac2b1dc2b0ac231dc2b04c2440c1320c2b0e0ff0ac231dc383ec2c3dc130ac2f05c770ac1313c5f04c7704c4f1dc170bc2c36c8312c8312c4b12c8312c801fc8f2ac8310,0x308c2308c2308c2308c230ac2308c1708c1708c2308c231ac2308c2b08c2305c2305c330cc1708c230ac2b08c2305c2305c6b08c2305c2305c2308c170cc1708c230ac1704c170ac1705c1710c170fc1710c530fc5b18c1710c1712,0xc1705c3704c1304c5b07c1707c1707c1705c230dc1705c1f05c1f05c1707c1708c1443c1f13c1708c171ac1304c2706c1b0ac1708c3704c3704c3717c130ac1f07c1707c1707c170510b05c2308c1f28c1f250ac2ac3719c1f1bc1f12c1f0f,0x308c2308c2308c230ac230ac2308c1708c1708c2308c2308c231ac2b08c2305c2305c330cc1705c230ac2b08c2305c170cc3305c2305c2b08c1b0cc1708c230ac3304c130ac1705c1728c1725c1712c502cc5b24c172ac1710,0x305c1704c1704c1316c1f05c1f05c1708c171ac1f05c370411707c1707c1705c1f05c1708c171ac1f07c1708c1304c1f06c1b16c1708c1f0dc1f05c130ac1444c370dc1f05c1f05c1f07c1705c2308c1f12c1f12c4b12c3724c1f2ac1f12c1f10] = true := by decide +kernel
theorem c54 : R 54 7 [0x305c1447c1b0cc1b0cc1705c1b05c1b06c1b0cc1b0cc1b09c7f0cc1304c1b07c170cc170cc1b07c170cc1708c1705c1b0cc1b0cc183dc3b04c1b06db706c1b06c1837c2728c2725c2446c274f08724c272a,0xc1704c1304c1308c1308c1705c1049c3308c1308c1306c5308c1f04c1307c1708c1708c1307c1708c1708c1304c1308c1308c330ec103ec1306c530ed503bccc38c1b28c1b25c1848c1b4fc1b3106f2a,0xc3713c5317c5f0ac4f07c4f07c4f14c530ac7f07c1707c504bc2b0dc1f20c1f0dc1f07c1f0acdf1312b05c6b13ccb28c3f1ecd319ccb1b01b12ce30f,0x306c1f06c370dc2707c2707c1f13c2707c1f13c2707c1b06c2f09c2707c1f05c2707c1f05c270613709c1b09c1f06c8309c3706c3709c1b0bc1f0bc1f0bc1f0bc1f09c2f07c1c4cc1f05c171acbf280bf2cd4b24cbf2acbf25,0x308c230ac230ac231ac1708c1708c2b08c6b05c2305c3329c1713c4f0ac2305c330510f08c170ac5b0ac1705c4f28c4f120c32cc5f24c4f2a01f10,0x305c170dc1704c1316c1f05c1f05c1708c1f05c1708c3705c1707c1707c1705c1f05c1f13c1304c1f06c1f05c1708c1f05c1708c1f0dc1f05c130ac3716c370ac1f05c1f05c1f05c1f05c1f28c1f250c72cc3724c1f2a,0x305c170dc170bc244ec1f05c1f05c170cc1f05c170cc1b05c1707c1707c1705c3305ca707c1707d7f05c330b12707c1706c1f05c170cc1f05c170cc1f0dc1f05c2c40c2f0ac3716c1f05c1767c1f05c1f05c1f05c1439c1f28c1f3d0cb2c08b24c1f65] = true := by decide +kernel
theorem c61 : R 61 6 [0xc1705c3704c1304c5b07c1707c1705c2307c1705c2304c1707c1705c1f05c1708c171ac1f05c1c4fc1708c1304c1f06c1845c1708c1f05c1308c1f0dc1f05c130ac3716c370ac1f05c1f05c1f05c1f05c1f28c1f250cf57c3724c1f2a,0x305c170dc1705c1304c5b07c1707c1f05c230dc1705c1f05c1f05c1707c1705c1f13c1708c1304c1f06c1f05c1f05c1708c1f0dc1f04c3717c130ac1f07c1707c1707c1705c2308c1f10c1f250d31ec3719c1f1bc1f12c1f10,0xc1705c3705c1304c5b07c1707c1f05c230dc1705c1f05c1f05c1707c1705c2305c6b07c1f05c1304c1f06c1f05c1308c1f05c1f0dc1f05c130ac1450c370dc1f05c1f05c1f07c1705c2308c1f12c1f12c4b12c3724c1f2ac1f12c1f10,0xc1316c1304c130bc130dc5b04c230dc5b04c2304c1316c1304c370913b0dc3304c2316c6b0dc5f0dc5f04c2304c5b04c2c47c3716c1308c3716c1308c3704c370cc130ac5841c3717c1739c130ac2f46c2c3cc2f35c2c3ac3451c37250d72cc37310772a,0xc1705c3705c2f0915307c1705c1f05c1f17c1708c3705c1707c1707c1705c1f07c171cc1f17c1708c171ac2c53c1f05c1709c171cc1f05c1b08c1f0b14b07c3707c5f0bc2b07c4f13c1f1bc1f1bc6f1bc6319c1f2ac1f10c1f3f,0x315c570bc570bc5715c230bc5721c5458c2f15c7715c2f15c570bc5f15c230bc570bc5715c771dc271115f15c230bc4456c2f1515709c2f05c2f16c2f05c171dc2f0b14b0bc771bc771bc6f1bc7718c7719d432ac4310] = true := by decide +kernel
theorem c67 : R 67 8 [0x304c1304c1304c1059c2704c1704c1717c1308c1304c7304c1305c131cc1705c1314c1717c1308c731ac1304c2704c1314c330615706c1305c5f04c2309c2770c1705c2705c171bc171bc171bc6319cab2ac5b10c5b1b,0x308c2308c2308c2308c2308c2308c1708c1708c2308c2308c231ac2308c2305c2305c2308c1705c1308c2b08c2305c1704c5308c2306c2305c1304c3315c2b04c1705c171bc171bc170fc531bc2b19c172ac1710,0xc1705c1b05c2f15c5707c1707c1705c2305c6b07c170dc185cc1f05c1f05c230516f07c1705c2305c6b07c1f05c4711c1b08c1709c1707c2f07c170bc570516b07c3707c1707c1f05c1f05c1f1bc1f1bc6f1bc7719c1f2ac1f1bc1f10,0x308c2308c2308c2308c2308c2308c2311c2304c2308c2308c2308c2308c2308c3308c2304c530ec4705c2308c131cc2308c2308c2b11c2304c3b0cc4456c130814f33c531bc531bc5318c531bc5318cab2ac4310,0x30dc5f14c5f17c1f17c1717c1717c5314c1f05c1705c1705ce707c7707c3705c3707c1f05c1c5dcd31bc6f1bcd319cab2accb10ccb1b,0xc2308c5f08c2b08c6b05c2305c2308c231ac1708c1741c5308c230516f08c7314c1715c5f0ac1705c5f1bc5f2ac6f1bc5f19cab2ac4f10,0x308c2317c230ac231ac1708c5f08c2b08c1708c6b05d0714c230817308c7314c1715c5f17c1705c5f1bc5f1bc6f1bc5f19cab2ac4f10,0xc1705c3705c2f15c5705c2305c1f05c3705c1707c1707c1705c1f05c1708c171ac1f07c170bc4707c1707c1706c2309c1707c2f07c170bc570517b07c3707c1707c1f17c1f05c1f1bc1f1bc6f1bc7719c1f2ac1f1bc1f10] = true := by decide +kernel
theorem c75 : R 75 7 [0xc231ac2308c2315c2316c230ac231ac2b08c3308c6b17c5f1fc2b1ac2315c2059c7f0cc5458c5f0a15335c5f18c5f1bc6f1bc5f18cab2ac4310,0x305c170dc170bc2463c1f05c1f05c1707c4f05c230dc1705c1f05c1f05c730518b07c1705c1f13c1708c171ac2c61c1f0618307c1705c1f13c1b08c1f0dc1f0b17f07c5f0bc2b07c1707c1707c1705c1f10c1f0fc3f1ec6319c1f1bc1f4ac1c02,0x305c170dc170bc2467c1f13c1708c1f05c1707c170dc1705c1f05c1f13c1714c1739c1f05c1707c1f05c2c66c1f05c1714c1f05c170919705c1f05c3717c1f0b19307c3707c1705c1f05c1f05c1f10c1f0fc3f1ec6319c1f2ac1f2ac1f10,0xc2f13c270b1b70bc5704c2b0bc3713c2f09c2c6cc2f04c8b20c246bc4c6ac2c691a309c2f07c170bc3717c2f07c4f1dc370ac2f0bc1f07c131dc2f0bc2c64c2f0b17f0bc8b10c8b0fc3f1ec8b18c8b19c8b23,0xc1b06c1b06c3b0e1bf0ac1b09c1b04c4f06c2306c1b1fc2b06c2b06c531f1bb04c1b1fc1313c1b08c7f1ac3b0ec2b0ac1b14c2706c2b06c1068c1313c3b08c270919706c3314c1313c2705c5b10c5b0fc5b0fc6319c5b1b06b12c2b0f,0xc1304c1308c1308c1304c3b0e1c306c1304c1304c2304c5314ce704c1314c1b04c1304c5304c7304c3b0ac1308c1b05c1314c1314c730ec3b06c1304c5304c5f041a704c130618306c7310c730fc731bc730fc6319cab2ac7f10,0x313c2b0ec3b08c2304c2313c4f0ec230ec3871c3b04c1314c470ec2b13c2306c2307c4f0ec131fc2313c230ac2b0ec3b0ec4708c206ac1308cf86618754c1310c130fc1318c130fc131806f23] = true := by decide +kernel
theorem c82 : R 82 7 [0xc3713c5317c5f0ac4f07c4f07c4f14c530ac7f07c1707c4f29c2b0dc1f20c1f0dc1f07c4f29c4f07c1c72ccb10c3f1ecd319ccb1b07312cf30f,0xc5314c5f14c2b1f1cf05c5305c5314c5339c4f14c1714ce705c4f17c2871c1714c706ec53051b305c5f0518b05d0710d071bc3f1ec6319d9723c4f10,0x30ac2b0ac3b0ac770ac2b08c2f0ac130ac2b08c770ac2b1dc2b1dc2b0ac7f0a1cf04c2b0ac1317c8317c2b21c770ac3b1dc2b0e1c30bc27041bf0ac871dc2b1dc2b04c2c6dc1317c770ac2f4ec2c67c2c63c2f46c8318c830fc3f1ec831807723,0xc1705c3705c1f05c1f05c1f07c1707c1705c230dc1705c1f0ac2b07c1705c1f05c1f17c1708c171ac770ec1f05c2705c1f05c1708c771dc2b07c3707c171dc2b07c4f13c1f19c1f19c9324c7719c1f24c3710c3718,0x315c570bc570bc5f15c230bc570bc5715c2c75c270bc5715c2f17c5708c571ac2f15c570bc5715c7715c2f08c5708c2f15c470bc57151d309c7705c2f17c2f15c571dc2f1dc2b0bc7719c7719c9324d437bd4319d4324c6310,0xc1304c1304c1304c2704c1705c1314c1705c1308c1304c7304c1076c1704c7305c1305c5f04c231cc6b04c1309c1304c530ce2874c1704c1717c1308c2704c2705c1305c1719c1719c1724c6719c9324c7310c7318,0x308c2308c2308c2308c2305c2305c2305c1704c2308c2308c231ac2308c2305c2308c1708c2305c2308c2b08c2305c1708c2308c2306c2305c1304c5715c1304c1705c1719c1719c1724c5324c3319c1724c5b10] = true := by decide +kernel
theorem c89 : R 89 7 [0xc1705c1b05c2705c1f05c1f05c1708c171ac1f07c170dc1878c1f15c5707c1708c1477c1f05c1708c171ac1f05c2f11c1b08c1709c1b0bc2f15c2f15c2f0ac2706c1f07c1f05c1f05c4f1ac1f19c1f19c9324d4319c1f24c1f24c3710,0xc2308c2308c2308c2308c2308c4708c1079c3b08c2308c2308c6b08c2308c2308c230cc2308c1308c4705c2308c131cc2308c2308c2b11c2304c3b11db711c130ec3b0ec5319c5319c534dc5324c3319c9324c6310,0xc2308c5f08c1708c1708c1741c5308c231ac2b08c6b05c230ac23051df08c7314c5715c1717c1705c5f19c5f24c9324cb719c9324c5f10,0x308c230ac230ac2315c23161eb1fc2308c6b15c231ac5f08c2b1ac2315c2076c7f15d9f15c5f0ac2b0ac5f19c5f19c9324cb719c9324c6310,0x308c2317c2313c2305c2305d0714c2b08c6b05c231ac1708c2b081e308c7314c5715c5f17c1705c5f19c5f24c9324cb719c9324c5f10,0xc3705d0707c587ac1705d0705c1705c17201e707c1705c1739c1705d0c75c170dc170dc1f07c1f07e6319c9324c6719c9324cd310cd319,0xc1705c3705c1f05c1708c1707c1f05c3705c1707c5715c1f05c1707c1705c2305c6b07c170bc4707c1707c1706c2309c170bc2f15c1f05c2f0ac1f0dc1f07c1f05c1f05c4f1ac1f19c1f19c9324d4319c1f24c1f19c3710] = true := by decide +kernel
theorem c96 : R 96 6 [0xc1304c130cc130cc131cc131cc707fc1304c2704c171cc147ec1314c170dc1317c130cc130cc7329c1314c1314c13041f705c131cc1716c1314c170dc1734c1317c131cc3329c131cc7327c130cc1327c2715c131cc171cc1727c1314c3356c1316c131cc1705c1b4dc170dc1741c1314c7318eb47cc1716c1314c1b20c107bc270fc131fc170dc270dc171cc7318c170dc7317,0xc1705c1305c1304c5b07c1707c1707c1705c230dc1705c1f05c1f05c1707c1705c1f13c1708c171ac1304c1f06c1f04c1f05c1308c1f0dc1f05c1305c130ac1707c1f05c1f05c1f05c1f10c1f0fc3f0fc3719c1f1bc1c0fc3710,0xc2f09c2c85c1317c2f0bc8884c270bc2f15c130ac2f0ac2f0bc1f05c2c83c1309c2f0b20b09c130bc5f04c2f17c2f0bc2f0bc2c81c1f0dc5f07c1305c2f0bc1f07c1f0bc170bc8b18c8b491f32cc8880c8b18c8b26,0xc1304c1304c1316c1308c3704c3704c370dc131fc1304c5b04c5f04c230dc2488c3704c5b0dc130421f04c230b21b0dc1306c131fc2f15c1317c3705c170bc2c81c3704c3705c3705c3719c3719d372cc3719c6719c341fc8310,0x304c1304c1304c1314c508ac1b04c1b04c1317c1308c1304c5304c1306c3889c1304c5304c4f04c2314c6b04c2304c530ec3b06c1306c1304c1304c2314cf882c1313c3b21c1b05c1b0cc7310c7325c7327c7319c431b08312c5310,0xc5f17c3b0ec388dc3b0423311c5f0ac3b0ac3b08c230ec3b06c330ec1317c2304c230dc270ec1314c3317c230ec3b0ac1b0ec4708c3b0421b3ec1b06c1b11c1318c1349c108bc1327c131808736] = true := by decide +kernel
theorem c102 : R 102 7 [0xc1304c1308c1314c1304c1b04c1b04c1314c708fc1304c2304c2304c1314c1b0e23b04c1314c1304c3b0ac1308c1b05c1308c1314c730ec3b06c1304c5304c5f3e20f04c1306c1b0cc7318c7349c7318c7327c6318cc736c5310,0xc2b0ac770ac770ac2b1fc2891c770ac2f0ac130ac8090c2b21c3b0ac2b1dc2b0ac230bc2b0ac1313c2b0cc770ac388ec770ac3b0bc27042270ac871dc2b1dc2b04c5b0b2230bd3b0bc1313c7705c2f05c7715c8318c83491f72cc831808b36,0x314c5f17c5317c370a2430dc5f17c3717c531423f1d2330dc5b0dc5f0dc530dc8317c6b39d7884c3714c370dcd3251fb1ecd319c431b08f12cf310,0x314ce714c5314c2b14c1714c1739d0717c5339c4f1f24705c5339c1714c288dc1714c708ac534e21705c5f05c4f29d0719d07491ff2cc6318cc736c5f10,0xc1b06c1b06c8715c1b15c5706c2315c1b0ac1b06c1b15c5715c570ac571ac1b08c5706c331524b0ac2b06c5706c570cc1b0cc5706c2b06c2f15c2367c1b0ac2f0bc570bc2f09c2b0ac2b1ec2b1ec5724d431bc542ac5712c3f0f,0x30ac2b04c131cc130ac2b0ac170ac1717c2b08c130ac2b0ac2b05c2b0ac1705c1305c5f0ac230ac6b04c2b05c1b05c1305c5f04c331dc770dc1305c5f04c2b0ac6b09c2b0ac171ec171ec1724c371bc2b2cc5b10c2b0f,0xc2b0ac3b0e25b1dc2b0ac231dc2b0bc2b04c2b1dc2b1dc2b1dcaf0ac231dc2b1fc2895c130ac2b04c830ac3b08c2b14c7709c1094c130ec2f15c770ac2f0b24f04c4f17c130bc831ec831ecb324c830fc831bcb312c2b0f] = true := by decide +kernel
theorem c109 : R 109 8 [0x315c5711c4499c2f0ac5708c2f15c2f15c571dc570bc570bc2b15c2315c6b0bc5715c2f15c571dc7715c2f08c5708c2f15c2f112630e25f1dc2b0bc2b0bc5715c770b24f1dc2f15c771ec771ecb324d4357d431ed432cc3f10,0x304c1304c2304c2304c1314c509bc1b04c1b04c1304c1308c531ac1308c1304c1b0e26b04c1314c131cc130ec2b04c5304c5704c3306c1304c1304c5f14cf897c130ec1306c731ec731ec7327c7324c7b1bcb312c5310,0x30cc330cc330cc230cc330cc309dc1b0cc1b0cc1b0cc3308c3308c330cc1b1127306c330cc1b1fc3311c570cc2306c5b0cc3306c3306c330cc1b1fc1311c4498c3894c1b06c7f1ec7f1ec872cc872cc7b1bc8712c3f10,0x314c5339c5f17c2b17c1717c1717c5f0ac4f1fc171cc1714c771dc3720c1714caf1728305c2b05c289fc5c9ed071ec4f24ce31bcb312c3f0fc5f1e,0xc2308c2308d5b0ac2315c2317c2308c230ac231ac28a1c2308c2315c331cc5315c5717c2b0ac5492c5f1ec5f2cca724cb71bcb32cc3f10,0x308c2308c20a2c2b08c5708c5f08c2b08c5708c6b16eab08c2b08c309cc509ac5767c5717c2895c2b15c5f1ec5f1ecb324cb71ecb312c3f10,0xc1b06c1b06c8715c1b06c230cc2b06c1b06c5715c5715c1b15c570cc1b08c571ac2b0ac1b15c1b15c1b15c3306c33152930ac1b0bc2f15c5715c2f0ac770bc2b15c2b17c24a3c2b1ec2b1ec5724d431bc5712c571ec3f10,0xc2356c2308c2321c231cc2308c2308c20a2c3308d5b14ce708c2308c330c27714c509bdb499c5096c7321ce727ce71eca72cc7b1bcb312c3f10] = true := by decide +kernel
theorem c117 : R 117 6 [0xc1316c1316c1317c5b17c1317c5b17c131cc131cc1316c1316c2728c1316c1707c1732c1313c5b13c1317c1317c5b17c1304c1304c5b05c1316c1707c1732c1313c1716c1314c1314c131cc1314c1316c270ac130ac1716c1717c1314c5f1ac1304c1706c170dc1314c171cc1314c2f0bc3707c130ac1716c130ac1707c2707c1716c24a5c1716c1f13c1716c1f13,0xc1705c3704c1304c5b07c1707c1705c2307c170dc1705c1f05c1f05c1707c1707cb705c2307c1708c14a6c1304c2706c1b05c5b06c5b05c230dc130dc5f04c2b0dc1307c1705da307c1707c1f05c1f28c1f0fc3f1ec3719c1f1bc1c03c1f12,0xc1b06c1b06c1307c1306c1b06c5709c2b09c2b04c1306c5307c2707c1706c1b0bc2706c2715c2704c1b0cc1304c3704c2709de70ac2709c2706c1305c2728c270fc2724c2f1bc242bc2712,0x305c1704c1704c1316c2b05c1f05c1f13c1708c3704c530ac170ac1705c1f05c1707c4f05c2305c6b04c130ac1b07c1704c1704c2305c1f0dc1f04c1f13c130ac1f07c1f13c2b05c171ac1f10c1f0fc5b1ec3718c1f1bc1c10c1710,0xc1b06c1b06c47112ab15c1706c2315c1b09c1b06c1b21c5706c5705c572bc1b08c5706c33212a70ac1b21c4711c5705c1715c1706c3309c1b11c3306c2315c1b092a309c1715c1709c24a7c2b28c2b0fc2b1e1ef24c2b10c2b1b09b12,0x315c54afc2b04c2707c1715c5709c570ac1b09c7f09c2707c2f07c17112bb0ac2f0ac1b15c8709c2f15c2709c2f15c5704c10adc2cacc1f04c1707c2b05c2709c1f09c24a7c1f07c2705c2f28c2f0f1f324c2cabc2f0fc2c28] = true := by decide +kernel
theorem c123 : R 123 7 [0x308c2308c2308c2b08c2308c2308c20b1c3308c1308c2308c2308c2b08caf08c2308c230cc44b0c1308c2308c2b0ac230ac2308c4711c1308c4705c2308c1305c3b0ac3308c130ecccacc5310c530fc531ec5310c5318c431b0a712,0xc330cc1304c13042df04c2b0cc3304c3304c10b6c1304c1b20c2b04c10b5c130cc230cc13042d3112cf06c3309c1304c1314c7704c2b04c1304c1b16c38adc2ca8c1304c1b28c1b0fc18b2c1b4dc3f1bc1b12,0x30cc330cc230cc230cc330cc2b04c1b0cc2b04c3308c3308c331ac2b0cc2b06c8704c330cc2b0ac330cc230cc230ac2b06c8704c170ac1b04c130cc1304c5715c130ac1305c1b0cc2b1ec2b1ec2b1ec7324c5b1bc542cc5310,0xc1b06c1b06c8709c1b15c1b15c5706c2315c6b09c1b06c1b15c5715c5706c33152e715c3306c2315c6b0ac2b06c2706c5706c570cc1b0cc54b8c2706c2f0bc570bc570bc2b1dc2f0ac2b09c5b09c5b15c2b28c2b0fc5724d431bc5712c572cc3f10,0xc1b06c1b06c1306c5306c1706c1b062ef09c1306c5304c1306c5307c2707c1306c1b0bc2704c1b14c1304c18bac1b04c2709c2b07c2707c1305c1b06c1b05c2728c270fc2724c2f1bc2712c2425,0xc1b06c1b08c1b08c3b0e2f30ac1b09c1b04c1b06c2306c231fc6b0ac1b0ac1b1fc1306c7f04c5b06c3b08c1b14c2715c1b21c1313c5f0ac1b042cf04c3b09de709c1313c2b1fc1309c5b28c5b0fc5b1ec9f24c5b0fd3f12c7f10,0x304c1304c2304c2304c5304c5306c1306c1304c1304c2304c2304c1306c38bdc1304c5304c7304c3b0ac1314c1b15c1308c1317c5306c1304c10b4c1317c1314cf8aec130ec1306c7328c730fc730fc7327c3f1bd3f12c5310] = true := by decide +kernel
theorem c130 : R 130 7 [0xc3713c5317c5f0ac4f07c4f07c4f14c530ac7f07c1714c6b13c2b0dc1f20c1f14c1f07c1f0acdf1330307c1cbfc4cbeccb28c3f1ecd319ccb1b0b712c4f0f,0x304c2b04c5f04c131cc1304c2704c1707c1313c1704c1314c131cc1320c1316c270ac130ac1314c5b1ac1304c1706c170dc1314c1704c2f0bc3716c130ac1704c2b1630f05c1f09c1f05c24c2c58c1c1728c1724c371b0bb12c5b0f,0xc1304c1308c1308c1304c530ac1306c1304c4f04c2304c3304c2314c6b04c130ac1b1fc1305c58c4c1308c130cc1314c2b0ac1b1fc1b14c54b9c130cc1b04c1304c1316c1308c2709c1313c2b21c1305c1b05c50a6c5b28c5b25c7324c5b1b0c430,0x306c1b06c2306c230ec38c5c2b06c2706c1313c1b0cc1b1fc1b08c7f1ac2b06c2706c7f04c7f16d7f06c330ec230e2f70ac7f0ac6b06c7f09c5706c870ac1b042db04c2b0e2c309de709c1313c2b21c7ca9c1305c2705c5b28c5b0f1f724c5b0f0cb12,0xc2308c2308d5b0ac2315c2317c5308c230ac231ac5708c6b16c4f17c2b08c570cc7314c5715c5f0ac5b15c5f28c5f1eca724cb71bd5f12c3f10,0x304c1304c2304c5304c1314c2b04c1b04c1313c1308c1304c2b06c7f06c1314c1314c5b13c130cc1314c2b0ac1b1fc18bbc130cc2b04c1304c1316c1308c2709c1313c2b21c1314c1b05c5b28c5b0fc7324c5b1b0cf12,0xc1b06c1b04c1307c1706c1b06c5709c1b04c1306c5307c2707c1706c1b0bc2715c1b06c5715c1306c5304c13063230dc1309c1b0ac1f09c1f07c1f04c4f06c18c7c2728c270fc2724c2f1bc2712c24c6] = true := by decide +kernel
theorem c137 : R 137 8 [0xc1314c1304c5304c230ec1306c1304c5304c2304c2304c2314d5b04c1306c38c5c1304c5304c5f1cc5f04c2304c5308d5b04c530ec230e2f306c8704c3306c1304c10b7c1317c1308c50b1cf8afc130ac38aac1316c1b16c70c9c730fc707fc3f1b0d712,0xc3305c330ccb707c1707c1707c170cc3307c870ac171ac1f05c1f0cc1f0cc1f20c2b13c332bc1f07ce325c3f1ece319d871bce30fc9712,0x308c1708c2b2bc2305c3305c1f05c2308c3305c6b07c8707c170cc230cc2307c7707c232bc1f07cf325c3f1ecf319cf310d871bc9712,0x309c1f22c2cccc2f0ac1f13c2f07c2f07c1f0bc1f2232f0bc2b07c170bc1f09c2f07c1f0bc1f05c2f07c270dc2f09c2f2232b0bc270bc1f0bc1f0acaf0bc1f07c2f0bc1f0bc2f07cbf25c3f1ed2719cbf3dcbf0fcbf25c1f10,0x304c1304c8304c4f04c1316c80d0c1b04c1b04c1b04c10cfc1313c130433b2233706c1306c130ac8b07c130dc1b07c130dc1b04c1b07c1f06c1322c88cac8b04c7706c1b20d6325c3f1ed633dd6319c3f1bd6312c8310,0x308c230ac230ac231ac1708c1708c2b08c171ac231ac171ac231ac2b08c870cc1708c170ac5f0ac1705c4f25c4f0fc3f1ec5f19c4f1bc9712,0x305c4f05c4f0dc1304c1316c2b05c1f05c1f05c1314c1713c2b0ac1705c1f07c1708c4f1ac1304c2b06c1b14c2b07c1708c3704c3704c1f0dc1f07c1f0ac1707c2b05c1f25c1f0fc5b1ec3719c1f1bc1f25c1710,0x306c1f06c370dc2707c2707c2707c1f13c1f13c2707c1b06c2f09c1b14c2b09c1f05c2706c2706c2707c1b20c1cd1c2706c2f0bc1f0bc1f0bc2b0bc1b07c2707c2707c2707c2707c1f13cbf25c3f0fd4b19cbf1bcbf12cbf25c1f10] = true := by decide +kernel
theorem c145 : R 145 7 [0xc1b13c1b13c1b06c3b0e34b0ac1b09c1b04c1b0ec5306c5309c1f06c1704c1f06c3313c6b0ec3b0ac4f13c2706c1306c330ac1b0433704c1b09de709c130ac8704c2b21c5b25c5b0fc5b0fd2719c5b0fc9712c7f10,0x304c4f04c5f04c1304c5304c5306c1306c1304c130ec2b04c5306c1f04c4f04c1f04c4f04c5f17c3b0ec1b04c1304c2306c1304c10cec1304cf8cbc1304c2304c1b0cc7325c730fc730fc7349c3f1bc9712c5310,0xc1b07c1b0dc3709c1f07c4f07c2707c1b06c2f09c2707c2707c1b14c2707c1709c1b09c1b09c1f06c830734f09c1b0bc2f07c2707c2f0ac2f06c1f09c2707c2707c2707c2b2dcbf25c3f1ed4b19cbf1bcbf12cbf25c1f10,0xc5317c7717c3717c3717c5f14c5f14c74d2c3716c3717c6b0dc530dc80d0c3714dd4ccc8314caf0dc372dcd373c3f1ecd349c3f1bc9712c5f10,0x306c1f07c1b07c2707c1f09c1f07c4f09c1f07c2707c1b06c2f09c2707c1f13c2707c2707c1709c1b09c3706c8309c1b09c1b20c2f07c1b0ac2f0bc1f09c1b09c1f07cbf25ca31ed4b19cbf1bcbf10cbf12c1f10,0x309c1f07c2f07c2f0ac1f13c1f13c2f07c1f0bc1f07c2f07c88d6c2f0ac1f05c2f07c270bc1f07c2f07c2f07c270dc2f09c2f2235722c88d4c2f07c2f0ac2f07c1f0bc2f0bc2f07cbf25ca31ec6319cbf64cbf10cbf28c1f10,0xc230acaf08c2b08c2b0cc54d9c530acaf08c2b08c20d8d40d7c830ac3308c531dc3308c531dd4cd4cf325ca31ecf310cf319c431bca312] = true := by decide +kernel
theorem c152 : R 152 8 [0xc1304c8304c3704c4f04c1306c2cddc1b04c8306c130437304c4f04c10dbc88dac1b04c1b04c8b07c130dc1b07c1320c1b04c1b07c1f06c3704c7722c88d5c1b04c1b06d6325ca31ed6318d6319c431bd6312c8310,0x305c4f05c4f05c4f0dc1705c2b05c2b05c1707c1705c1f05c1314c1713c2b0ac1705c1f07c1713c1304c2b06c1b14c2b04c170dc130dc130dc130ac1f07c1f0ac1f07c1f25c1f28c5b1ec3719c1f1bc1f28c1710,0xc1b0638706c1f09c1f07c2707c170738309c1f07c4f07c4f09c1f06c1b0bc2706c530ac2706c2706c2706c2707c1b20c1cdfc2706c830bc2f07c2f07c2f0ac2706c2709c2707c2707c1cdecbf25ca328d4b19cbf1bcbf12cbf28c1f10,0xc1b13c1b13c7f13c1b06c7f0ac1b0ac1b1fc1306c7f04c1b0ec5306c5309c1f06c1704c1f06c4f0ec3b0ac4f13c2706c1306c2b06c10dac130e35f09d5709c130ac1309c5b25c5b64c5b28c6319c5b10ca312c7f10,0xc1313c1313c1304c5304c1306c38e2c1304c5304c130ec2b04c5306c1f04c4f04c3704c4f04c5f17c3b0ec1b04c1304c1b04c130436f04c1308c50d8d10d6c1304c1306c7325c7318c7328c7318c431bca312c5310,0xc3713c4f07c4f0ac4f13c1f13c5314c2b1fc1ce0c1707c4f07c3707c830dc532bc1f07c1f0ac1f07ccb25ca31ecd319ccb1bca328c4f10,0x31fc4f13c2b13c1f13c4f07c4f1d38b0ac4f1fc1f05c1f13c2b0dc1cddc831d36707ea307c1f0ac1f07ccb42ca31ec6319ccb10ca312c4f10,0x314c4f0ac4f13c1f13c4f07c4f14c530ac7ce1c1716c4f0ac3707c830dc532bc1f07c1f0ac1f07ccb25ca328cd319ccb1bca312c4f10] = true := by decide +kernel
theorem c160 : R 160 8 [0x305c170dc1705c1304c5b07c1707c1707c1f07c1708c3705c1707c1707c1705c1f13c1708c1f05c1704c1307c1b07c1705c2307c1707c370dc5f04c2b07c1307c1707c1707c1f05c1f10c1f252971ec3719c1f1bc1f10c1f12,0xc1b07c1f06c1f09c1f07c2707c1f09c1f07c4f07c4f09c1f06c1b0bc2709c1f09c1f06c5309c1f09c1b09c1b09c1f06c830738f09c1b20c2f0bc1f09c1f0bc2b09c1b09c1f09c1f09c1f07cbf25ca31ed4b19cbf1bcbf12cbf10c1f10,0xc1705c3705c2f0939b07c1707c1705c1f13c1708c3705c1707c1707c1705c1f05c1707c4f07c4f05c330b39707c1706c1f05c1707c1705c3307c3707c2ce4c1f17c370ac1f05c1707c1f05c1707c1705c1f64c1f3d2af572037bc1f2ac1f23c1f10,0x309c1b093ab09c27093a4e8c2715c1708c2705c1705c2cd5c2cca2b498c2ce7c2c81c2ce4c2c64,0xc4705c2305c14e8358cb3acae20ce51983b,0x309c2708c2709c2b06c2721c2709c2708c1b09c270ac2b09c24eac2709c2cecc2ccc2bc99c2c85c2ce6c2c67c2c3c,0xc1304c1304c1304c73163c30dc130dc130dc5b04c2304c1316c1304c37093bf0dc1316c3713c1308c13043bb0b3b70dc130dc5b04c230dc130dc1705c1304c2b16c2f0b39f0dc170bc170dc330cc3718c373d2cb2cc3719c6318c3712c8310,0x3cf09c2b083cb04368cd3c4b33b4861a43d] = true := by decide +kernel
theorem c168 : R 168 8 [0x306c3b0e3d70ec3b0ac730ac1706c18e8c10dbc10cec10f4c10b4c10ee1a856c103e,0xc1b0ac230ec230ec38f8c1b0ec7f0ac230ec20f7c3b06c10f2c1b0ac3b0ac7305c3305c28e9c10dcc10cfc10b5c10f6c10871ac57c103f,0x309c3306c24fac2704c33093df0c3d709c2705c730cc1705c2709c2cddc2cf92d89cc2cefc2c88c2c6cc2c40,0xc1b1fc1b0ec1b0ac7f06c2706c130dc1b0ac1b1fc2b06c13063eb04c1b1fc38f8c1b093cf04c1b09c2b09c24eac58fbc58d02dc9dc58f01b458c5841,0xc1705c3704c1304c5b0ac1707c1707c4f05c230dc1705c2b05c2b05c1707c1705c1f13c1f13c1708c1304c2b06c1b14c2b05c1308c170dc130dc1307c4f04c2b07c1f07c4f0ac1707c1705c1f28c1f0fc5b1ec3724c1f0fc1f12c1710,0x305c1704c1704c1316c1f05c1f05c1f05c1cfec1708c37043f707c1707c1705c1f05c23053f307c4f07c4f05c2304c1307c1b07c1308c1706c170ac1f0dc1f04c3717c171ac370ac1f07c1707c1707c1707c1705c1f28c1f250972cc3724c1f1bc1f12c1f10,0x304c1304c130ac1b1fc1704c1704c2b0440305c1305c131cc1704c730ec3b05c1305c1305c2b05c2b05c171cc14dfc14d12e8b8c58ffc145ac1444,0x308c2308c230ac2308c1708c1708c230ac2308c1708c170cc3308c2305c3305c1305c2b1cc1705c14e0c1501c50b9c5877c145bc14fc] = true := by decide +kernel
theorem c176 : R 176 8 [0x304c1708c1308c1b08c1308c3308c3305c3b0440306c1706c18e1c1902c18bbc1878c245cc1845c18fd,0x306c1b06c1b0ec3903c2b06c2706c1313c1b08c1b06c7f0ac1b0ac1b1fc1306c7f04c4f16c4f06c330ec3b0ac4f13c1b09c1b06c3308c2b06c10f1c1313c3b08c2779c270ac871fc1313c2705c5b64c5b0fc5b1e22f4dc5b1b11b23c7f10,0xc4706c2311c2306c4721c4711c4711c2b08c2304c1b11c1b0c3cf30c3904c38d2c3903c38bcc388dc387011c12,0xc1304c1304c1314c1314c1b04c1b04c1313c1308c1304c5304c1306c3905c1304c5304c4f04c2304c5f17c130ec3b06c1304c2308c1b04c13043d304c2314cf8ebc1313c3b21c1305c1b05c7318c730fc730fc7318c631812336c5310,0xc3306c4711c330cc4711c4711c170cc3305c3306c1b113d730c38e2c3906c3905c38bdc388ec387112413,0x30dc4f14c5f17c2b13c1f13c1f13c5314c2b1fc1d01c1707c1507c1f0dc1f20c1f0dc1f07c1f0acdf07cb713ccb25c972ccd324ccb2ac9712c4f10,0xc3713c770a4230ac4f07c4f07c4f1d41b0ac4f1fc1f05c1f1fd9f0ac37073e707c3707e6707c2b2bc4f07c1f8eccb42c3f1ed2719ccb1bcf74ac4f10,0x306c8706c4706c5706c2706c4706c8715c1b09c1b21c5721c4715c8711c2706c5715c2b093eb09d2f09c2909c2908314a2c2891c287313816] = true := by decide +kernel
theorem c184 : R 184 7 [0xc3714c5317c5f0ac4f07c4f07c4f14c530ac7d02c1714c6b13c2b0dc1f20c1f14c1f07c1f0acdf07c1d0accb25c3f1ecd324ccb1bc9712c4f10,0x305c170dc1704c1316c1f05c1f05c2313c1f05c1f0dc1705c1f05c1f05c1707c1705c1f13c1f13c1708c1304c1f06c1f05c190bc1708c1f0dc1f04c3717c171ac370ac1f07c1707c1707c1707c4f13c1f10c1f2531b1ec3719c1f1bc1f12c1f10,0xc1304c2b04c2b06c7f05c1305c1308c2b04c7305c1305c131cc1704c730ec3b05c1305c1305c2b05c2b05c171cc14e3c14d3320a4c590cc145ec1450,0x314c5f17c5317c370a4270dc5f17c3717c5f14c5f14c7504c3716c3714c3714c37203ef14caf17d78ecc371dc370dcd37332727cd319c631814418c5f10,0x305c170dc151e4751cc1f2bc171ac1f05c1f12c170dc151bc1f05c1f2b46b0fc171ac1f054651845f07c15164551444d12c171ac1d1144307c4b0543f2bc372bc1f0dc1d0ec4b07dbb48c1f6ec1d0d,0xc1f07c2707c8b0b49b0bc1f07c170bc1f0bc1f07c170bc1f07c1709c1f07c2f07c2f07cbd25c1f05c2f07c17074930bc1f07c1707cbb0bc1f2f48f07c172248b0b48707c170bc2520c2f07c1f05c2f07c1f05c8b20c270dc2f09c2f07c8b12c891fc270dc2f07c1f5bc2f07c2f07c1f26c2f07c1f13,0xc1f07c2707c8b0b4ab0bc1f0bc1f07c170bc1f07c170bc1f07c1709c1f07c2f07c2f07c1f0bc1f07c1707cbb0bc1f2fe2707c170bc1f07c17074a7224a30bc1f09c2f07c1f05c2f07c1f05c2f07c2527c2f09c2f07c8b12c8b69c270dc2f07c270dc2f07c1f48c2f07c2f07c1f13c2f07c1f26] = true := by decide +kernel
theorem c191 : R 191 5 [0xc1f07c2707c8b0b4bf0bc1f07c170bc1f0bc1f07c170bc1f07c1709c1f07c2f07c2f07c1f05c1d2ec2f07c1f0bc1f07c1707db30bc1f2fc3f07c17224b70bc1f07c170bc1f09c2f07c1f05c2f07c1f05c2f07c270dc2f09c2f07c892cc892bc270dc2f07c1f48c2f07c1f72c2f07c2f07c1d0d,0xc1f07c2707c8b0b4d70bc1f0bc1f07c170bc1f07c170bc1f07c1709c1f07c2f07c2f07c17074d30bc1f07c1707cbb0bc1f07c17074cf0bc1f2fe2707c17224cb0bc2531c2f07c1f05c2f07c2530c2f07c1f05c2f09c2f07c8b12c2f07c8b20c8b69c270dc2f07c1f72c2f07c1f6ec2f07c2f07c1c02,0x30dc3704c3704c370dc1704c1320c1b0dc1b0dc370ac1b0dc370ac130dc3704c37584db0dc1704c3706c370dc1b0dc370ac372ec1b0dd4b0fc370ac1320c3705c1304c2706c1b0dc130ac1b20c370ac2707c130dc1b0dc1f2dc1b04c1b0dc131dc1f12c1b20c3717c270dc270dc270dc270d,0xc5f17c5317c5317ce7174f70dc5f0dc5f0dc5f17c6b17c3f14c593cc5317c370a4ef0dc593ac3713c5f1ac53144e71d4e30dc5b0dc5f14c430dc830dd0720c4f694af0dc4f1d4df20c4313,0xc370dc1b0dc1b0dc170d50f09c3709c370dc5f09c370dc5f09c370dc170d50b06c370dc1b0dc270b50709c370dc5b0dcbb09c3752cd30dc5b09c1f0dc1706c1940c893fc270dc3716c270dc3716c270dc193ec2706c270dc1f13c1b20c1b20c3717c8b6bc8b26c8b69c891fc2707c8b07c1b20c8312] = true := by decide +kernel
theorem c196 : R 196 5 [0xc1304c1304c1320c1305c1304c5b2052706c1306c8304c2b06c8304c2b04c1320c130dc1305c1304c1b0b52306c8304c2b2051f06c8358c3f04c2b0451b04c1704c1145c8944c1b20c130ac1b20c130ac8b07c130dc1b20c3717c1b04c1b20c1f2dc1b20c131dc1f10c8b12c892cc8b10c890e,0x307c1f06c1f06c370dc2707c2707c1f05c2707c1f05c1d4cc2707c1f17c1b07c1f06c1f09c1f07c2707c1f05c1f2ec2707c1f05c1d4bc2707cbf34c1f05c1b06c2f09c2707c370cc2707c194ac270dc1f05c2706c1b20c1f2dc270dc1f41c1b0dc2f07c2f07c2707c2f07c2f07c2f07c1b0dc3710,0xc370dc1304c130dc3705c1304c8306c3706c370dc2b06c370dc2b04c370dc130dc3705c130dc1b0dc3706c330dc2b0dcbb06c3752cf30dc2b045430453f04c1309c1b06c3704c9b0653b0dc5b06c3707cdb04c230dcaf06c370753704c230dcaf22c1f07c1b0dc131dc1b20c1320c270dc270dc270dc270d,0xc1f07c1b07c1b0dc370bc1f09c1f07c170755709c1f07c1709c1f07c1706c1f07c1b07c2707c1f09c1f07c170755309c1f07c1707cb709c2b2fce307c1706c1b0bc2709c1f0654f09c1f0dc3309c3707c1722c1f07c2707c1b20c270dc1b0dc2f07c2f07c2f07c2f07c2707c1f2dc1b07c1d52c270ac1f13c1b07c1d51,0x305c1705c1705c1704c1704c1316c1f05c1f05c1708c1f05c1708c1705c155ac1705c370456707c1707c1705c1f05c1708c172ec1f05c1f0fc1708c1320c1705c1f05c1d58c1705c1f05c1f12c1304c1f06c1f05c1308c1726c1957c1d56c1f0dc1f05c130ac3716c370ac1f05c1f05c1f05c1f05] = true := by decide +kernel
theorem c201 : R 201 5 [0xc1705c3568c831659f07c1707c1707c4305c6b0dc1566c1f05c1f0559707c172e5932ec1f13c171a58f10c81625856057d5ec1726c354ec3720c3717c8310c1f07c9b07d23075755c56f05c4326,0x307c1f06c1b06c370dc2707c2707c1f05c2707c1f05c2707c1f05c1b07c1f06c1f09c1f07c2707c1f05c1f2ec2707cbd6bc1f05c2707c1f05c1d6ac1b06c2f09c2712c5b12c1f05c1957c1d56c2706c270dc1b20c270dc1b20c270dc1b20c2f07c2f07c2f07c2f07c2707c2f07c1d69c1f05c1726,0x305c1705c1705c170dc1304c1316c1f05c1f05c1708c1f05c1708c1705c1705c156ec3705c1707c1707c1705c1f05c1708c172ec1f05c1f0fc1708c1320c1705c1f07c1705c1f05c1c03c1304c2706c196dc296cc1f05c1308c1710c3704c370cc130ac3716c130ac1f05c1f05c1f05c1f05,0x307c1f06c1f06c370dc2707c2707c1f05c2707c1f05c1d73c2707c1f05c1b065cb06c1f09c1f07c2707c1f05c1d71c2707c1f05c1d70c2707cbf0fc1f05c1b06c2f09c196dc296cc255fc595ec1f05c2706c2707c1b20c2707c1b20c1d6fc270dc1b0dc2f07c2f07c2f07c2f07c2f07c2f07c1f05c1710,0xc1b06c1b05c1b05c1b06605805ff09c1b09c4b06c3309c4306c3306c1706c157e5f706c197cc2706c27065ef09c8706c317acbb09c7d79c3f06c3178c830653f09c4b07c4b06c3305c9b095df075db06c3305c69755d309c1705c2712c1b0cc2560c1b0cc2706c2736513124fd38c1b10c27124c712c2726c278bc251148110] = true := by decide +kernel
theorem c206 : R 206 5 [0xc1f07c2707c8b0b61b0bc1f0bc1f07c170bc1f07c170bc1f07c1709c1f07c2f07c2f07c17076170bc1f07c17076130bc1f07c1707cdf0bc2b2fd8707c179f60f09c1705c2f07c2721c2d61c1f05c2f09c2f07c8b20c2f07c8b12c8b1dc270dc2f07c2f07c1f26c2f07c1f48c2f07c2f07c1f5bc2f07c1f26c2f07c1f48c2f07c1d82,0x304c1304c1704c5b04c1304dab0463f06c1306c4b04c2306c4304c2304c1704c1704c118ec1304c198d63306c3304c218bcbb06c518ac3f04c2189c1f0453f06cdb07cdb04c2305c6b066230761f04c2305c4304c5b1660d74c1b12c1308c1962c1308c1b04c1b0cc131251712c1b1450139c13104cb124b7264a31048914,0xc1304c1304c1304c5b2065304c8304c172064f06c1306c8304c2b06c8304c2b04c1320c1304c1307c1305c8192c1b0b64706c3304c2b20cbb06c5358cf304c2b04c5b16e7d75c1b12c130ac1b20c1308c1b04c1b0cc131dc1b14c131dc1b07c8b0dc1b0cc1f2dc131dc8190c1b14c3717c131dc3710c8b8cc8b26c8b6bc8915,0x305c1705c1705c170dc1704c1316c1f05c1f05c1708c1f05c1708c370dc1705c1320c1705c1f07c1705c1f05c1f2dc3705c1707c1707c1705c1f05c1708c171ac1f05c1f13c1304c1f06c1f05c1708c1f05c1708c1f0dc1f05c130ac3716c370ac1f05c1f05c1f05c1f05,0x352c1f58c359bcbf07cbf12c1f13cbd9ac1f13cbf07d618acbd79cbf12c1f26cbd6bc1f0fcbd996632fd4b2fce358c4b52cd352c3f2fd4b2fc4b2fc9b2fe272f48f2fcbd9765995c1c07cbb2e] = true := by decide +kernel
theorem c211 : R 211 5 [0x307c1f07c1f06c1f06c370dc2707c2707c1f13c2707c1f13c2707c1f05c1b52c1f07c1b2fc1f07c272fc1f07c270acbf38c1f05c1f2ec1f05c1f13c1b06c2f09c2707c1f05c2707c1f05c2707c199dc2706c2707c1b20c270dc1b0dc2707c1b0dc2f07c2f07c2f07c2f07c2707c2f07c1d9cc1f05c171a,0x305c170dc1720c599ec1f05c1f2ec171ac1f10c171ac37055bb07c1707c152ec1f0f01b0fc818bc1d7ac1d71c172ec1d64c1710c1f0dc1f2ec8147c353ac3710c1f2ec1f6cc1f10c1d16,0x305c1705c1705c1705c170dc1704c1316c1f05c1f05c1708c1f05c1708c370dc1705c1f07c1705c1f07c1705c1f05c1f13c370dc1705c1f07c1705c1f07c1705c1f05c1f2dc1f05c1f0fc1708c171ac1304c1f06c1f05c1708c1f05c1708c1f0dc1f05c130ac3716c370ac1f05c1f05c1f05c1f05,0x307c1f06c1f06c370dc2707c2707c1f05c2707c1f05c2707c1f13c1b07c1f06c1f09c1f07c1f05c1f2dc2707cbf32c1f05c1b06c2f09c2707c1f05c2707c1f05c2707c1f05c2706c2707c1b20c2707c1b20c270dc1b0dc2f07c2f07c2707c2f07c2f07c2f07c1f05c171a,0x305c170dc15a2685a0c1f05c1f12c1729c1f10c1729e7b055f707c1707d6f05ca52ec9b07d219fc3f05ca591633076157bc1f12c1726c1d65c1710c1f0dc1f36523125053bc3710c1f5b4d312c1f26c1f48c1d1849117] = true := by decide +kernel
theorem c216 : R 216 5 [0x305c1705c1705c1705c170dc170bc25a3c1f05c1f05c170cc1f05c170cc1b9ec1705c1f07c1705c1f05c1f5bc170cc1729c1f05c1f48c170cc171ac370dc1705c1f07c1705c1f05c1f07c1707cdf05c3305ca707c4f07c4f05c3305ca70b63707c1706c1f05c170cc1f05c170cc1f0dc1f05c2f12c2f0ac3716c1f05c1712c1f05c1f05c1f05c1519,0x307c1f06c1f06c370dc2707c2707c1f05c2707c1f05c2707c1f05c1b07c1f06c1f07c1707c2707c1f05c1f37c270acbf38c1f05c1b06c2f09c2707c19a5c2707c1f05c2707c1f05c2706c2707c1b0dc2707c1b20c270dc1b0dc2f07c2f07c2f07c2f07c2707c1f2dc1b07c1f6cc270ac1f13c1b07c1da4,0xc1705c1705c1705c3704c1304c5b07c1707c1705c2307c1705c2304c8305c1707c1f05c1707c1707cb705c2305c6b07c5f07c5f05c2305c6b04c1705c1305c1f07c1705c1f05c1708c171ac1f17c1f17c1708c1304c1f06c1f05c1708c1f05c1708c1f0dc1f05c130ac3717c370ac1f05c1f05c1f05c1f05,0x307c1f07c1307c1304c8304c1f07c17076a306c1f06c1f07c1706c1f07c1704c1320c1305c1f06c1f07c1b0cc1f05c1f2bc1b0acbf3cc1f05c1304c1307c11a7c2f09c1b07c1f05c1b07c1f05c1b04c1b0cc131dc1b14c130dc1b07c270dc1b0cc1f2dc130dc35a6c1b0ac1f13c130dc3710c2f07c2f07c2f07c2f07,0xc1705c35adc83166b307c1707c4b05c6b07c4305c6b20c1707c157dc1f12c171a5bb26c1dab6a9a9c171ac818ec1d7c5cb12c1726c1d6656710c1f0dc1f36c8312c353cc3710c1f5bc1f26c1f48c1d1b] = true := by decide +kernel
theorem c221 : R 221 5 [0xc1705c1705c1705c1705c3704c1304c5b07c1707c1705c2307c1705c2304c8305c1707c1f05c1707c1707c4b05c2305c6b07c17076bb05c2305c6b04c170dc1320c1705c1f07c1705c1f05c1f12c1708c171ac1f05c1f0fc1708c171ac1304c1f06c1b12c1708c1f05c1308c1f0dc1f05c130ac3716c370ac1f05c1f05c1f05c1f05,0x30dc3704c3704c370dc1704c1320c1b0dc1b0dc370ac1b0dc370ac1305c3704c1306c370dc1b0cc370ac372ec1b0dd4b38c370ac1304c2706c1b0dc370ac1b0dc370ac1307c1316c1b07c3705c1b0cc1f2dc370ac172ec1b0dc1f13c370ac1710c1b04c1b0cc131dc1b14c1320c270dc270dc270dc270d,0x305c17056bf05c170dc3705c1704c8305c1707c1f05c1707c1707c4b05c170dc1704c1316c1f05c1f05c1708c171ac1f05c1fa4c3705c1707c1707c1705c1f05c1708c171ac1f13c1f13c1708c1304c1f06c1f05c1708c1f05c1708c1f0dc1f05c130ac3717c370ac1f05c1f05c1f05c1f05,0xc1f07c1b07c1f06c370dc2707c2707cbf12c1f05c1f05c1fa4c1b07c1f06c1f09c1f07c2707c1f05c1f2ec2707cbd9ac1f05c2707c1f05c1b06c2f09c2707c1f05c2707c1f05c2707c1f05c2706c2707c1b20c270dc1b0dc270dc1b20c2f07c2f07c2f07c2f07c2707c2f07c1f05c171a,0xc1705c1705c11b0c1705c1320c1705c1f07c1705c1f05c1f10c1705c3705c1704c1316c1f05c1f05c1f2dc1f05c1708c171ac3705c1707c1707c1705c1f05c1708c171ac1f13c1f13c1708c1304c1f06c1f05c1708c1f05c1708c1f0dc1f05c130ac3717c370ac1f05c1f05c1f05c1f05] = true := by decide +kernel
theorem c226 : R 226 5 [0x307c1f06c1f06c370dc2707c1f05c1f2dc2707cbf10c1f05c1b07c1f06c1f09c1f07c2707c1f05c1f2ec2707c1f05c1db3c2707cbf0fc1f05c1b06c2f09c2707c1f05c2707c19b2c2707c1f05c2706c2707c1b20c2707c1b20c1db1c270dc1b0dc2f07c2f07c2707c2f07c2f07c2f07c1f05c171a,0xc1705c1705c370dc1705c1320c1705c1f05c1f12c1708c171ac1f05c1f10c1708c171ac1705c3705c1304c5b07c1705c1f05c1708c1f05c1708c3705c1707c1707c1705c1f05c1708c171ac1f13c1f13c1708c1304c1f06c1f05c1708c1f05c1708c1f0dc1f05c130ac3717c370ac1f05c1f05c1f05c1f05,0xc1f07c1b07c1b0dc3707c1705c2707c1f05c2707c1f05c1b07c1f06c1f09c1f07c2707c1f05c1db6c2707c1f05c1f37c270acbf38c1f05c1b06c2f09c2707c19b5c2707c1f05c2707c1f05c2f06c2707c1b20c2707c1b20c270dc1b0dc2f07c2f07c2f07c2f07c2707c1f5bc1b07c1f26c2707c1f48c1b07c1db4,0xc59bac59b9c59b8c5b0dc9b16c6b0d6df16c6b20c59acc8316c35a36830dcb716c699ecbb0dc5d9bc3f16c6b206518f6197fc3712c5b26c3567c5b10c3720c372dc831252712c371750d3dc83104d7124bf264ab104991c,0xc1316c15bdc1305c11bcc1316c2f07c1305c3716c1f26c1308c171ac3716c1dbbc1308c171ac1316c1316c1320c1316c1316c830dc3704c5b0dc5b0dc4b04c2316c6b0dc5b0dc4304c2316c6b04c1316c1304c37096870dc3304c2316c6b0dc5f0dc5f04c2304c5b04c2d80c3716c1308c3716c1308c3704c370cc130ac5b12c3717c1739c130ac2f12c2f26c2f10c2d1d] = true := by decide +kernel
theorem c231 : R 231 5 [0xc1304c1304c1316c8306c1306c8304c2b06c8304c2b04c1320c1304c1307c1305c1b0b68b06c3304c2b20caf06c5358cf304c2b04c136ac1320c11bec8981c1b20c130ac1b20c130ac1b04c1b0cc131dc1b14c131dc1b07c130dc1b0cc1f2dc131dc8371c1b14c3717c131dc370fc8b8cc8b26c8b6bc891e,0xc1705c1705c1320c1316c1f07c1705c1f05c1f12c1708c171ac1f05c1dbfc1708c171ac1705c1305e4f04c1316c1f05c1f05c1708c171ac1f05c1f10c1708c37046b707c1307c1705c1f05c1708c171ac1f13c1f13c1708c1304c1f06c1f05c1308c1968c1708c1f04c1f05c130ac3717c370ac1f05c1f05c1f05c1f05,0xc370dc1305e4f04c1320c1b0dc1b0dc370ac1b0dc370ac130dc3704c370dc170d70304c3706c370dc1b0cc370ac372bc1b0dd4b0fc370ac1304c2706c1b12c370ac1b0dc1308c1320c1316c1b07c3705c1b0dc1f12c370ac1726c1b0dc1f10c370ac170fc1b04c1b0cc131dc1b14c131dc270dc270dc270dc270d,0xc370dc1705c1320c1705c1f07c1705c1f05c1f12c1708c171ac1f05c1dc1c1708c171ac1705c170dc1704c1316c1f05c1f05c1708c1f05c1708c3705c1707c1707c1705c1f05c1708c171ac1f13c1f13c1708c1304c1f06c1f05c1708c1f05c1708c1f0dc1f05c130ac3717c370ac1f05c1f05c1f05c1f05,0x305c1705c3705c1304c5b07c1707c1705c2307c1705c230dc1705c1f07c1707c1705c1f05c1708c171ac1f13c1f13c1708c370dc11c2c1f07c1316c1f07c1705c1f05c1f2dc1708c171ac1f13c1f13c1708c171ac1304c1f06c1f05c1708c1f05c1708c1f0dc1f05c130ac3717c370ac1f05c1f05c1f05c1f05] = true := by decide +kernel
theorem c236 : R 236 7 [0xc1705c3705739cd73307c1707c8f05c1f13c171ac370572f07c1707c15cac1f0572707c4dc8c3f05ca5c771b07cfdc5c1f23c170771305c4307c370770f23c1f17c372bc1f5bcff07c1c02cff07d6f5b,0x307c1f09c1f22c2dd2c2f07c1f05c2f07c2f07c1f0bc1f07c1709c1f07c2f07c2f07c1f05c1dd1c2f07c1f0bc1f07c2f07cbf0fc1f05c89d0c2f07c1f05c2f07c270bc1f07c2f07c1f05c2f07c270dc2f09c2f2273f0bc1f09c370bc1f07c2f07c1d0dc2f07c1f6e,0xc1705c3705c2f0975707c1707c1707c170dc1705c1f05c1f05c730575307c1705c1f05c170b74f07c171cc1f05c1707c1706c1f0dc1f0bc1f0bc1f10c1f0fc3f1ec6319c1f3fc1f72c1f10,0x309c270bc270b78f09c2f09789e17830bc270bc270bc25dfc2f09c2f09c2f0977b0bc25dd771dbc270b769d9c2f09c2dd875f0bc5705c6b0bc2dd6c170bc2f05c170bc2f0bc4310c3f0fc3f1ec6318c631973f23c4310,0x30bc1709c2de8c770ac2f09c2f0dc171dc270b79f0bc2f09c2de6797057930bc270bc2f09c7707c171dc370ac2f07c170dc7707c171dc2f07c2f0bc8b10c8b0fc3f1ec8b18c8b19c89c3c8b10c892c,0xc1705c1b05c2f097c307c1707c1707c1705c170dc19efc1f05c1f05c33057bb07c1705c1f05c15ed7b307c1b0cc1f05c1b07c3707c3707c2debc15eac1f05c1707c1f10c1f0fc3f0fc6319c1f23c1f10c1de9,0x305c15f1c1b0cc1b05c1706c1706c1b0cc1b0cc1b06c2f06c1b07c170cc170cc1b07c1705c1b07c170cc1b07c1b06c31d7c1b06c2710c270fc270fc270fc6319c25c5c2710c2726] = true := by decide +kernel
theorem c243 : R 243 8 [0x305c170dc170bc25f3c1f05c1f05c1f05c1706c1705c1f05c1f05c3305ca707c1705c1f05c175c7cb07c1b0cc1f05c1b07c1b07c2f07c2dd8c1f05c1707c1f10c1f0fc3f1ec6319c1f3fc1f10c1f26,0x30cc330cc230cc230cc3309c19f4c170cc170cc3308c330cc3329c330cc3305c3305c330cc170cc3309c2b0cc2309c4706c330cc1b0cc3306c1305c2705c7305c1710c170fc170fc7f1ec6319c1710c1726,0xc1705c2305c2308c2308c1705c2307c1707c1708c2308c2305c2305c1708c171ac3305c170ac1705c2308c1f06c1707c1b05c2305c230ac3306c1f0bc1f05c1f05c1f05c1f05c1f07c2b10c2b0fc2b0fc5319c29f5c2b1bc1f12,0x305c25ff7fb08c21fdc17057f308c45fb7e9f97e308c1f05c2305c21f7c1f05c19f6c1f05c1709c2708c45f27b308c21da791d9cf9d3c4310c3f0fc6318c3f0fc6318741c6c43104b726,0xc270b80f0bc170bc1708c2b0bc2f07c170bc1708c270b80b0bc2f09c2708c275c7b708c230bc2307c170bc3716c1f0dc1f0bc2e01c2f0bc8b10c8b0fc3f1ec8b19c8a00c89c7c8b10c8b26,0x305c170dc170bc2604c1f05c1708c1f05c1f05c170dc1705c1f05c1f05c170cc1729c1f05c1705c2df8c1f05c170cc1f05c1b07c1705c1f05c370ac1f0dc1f0b79b07c1705c1f10c1f25c3f1ec6319c1dc9c1f10c1f6c,0x305c170dc170bc2605c1f05c170cc1f05c1f05c1706c1705c1f05c1f05c170cc1729c1f05c1705c2df9c1f05c170cc1f05c1b07c1705c1f05c370cc1f0dc1f0b77707c1705c1f10c1f0fc3f1ec6319c1dcac1f10c1f26,0x30cc330cc3315c8606c170cc170cc330cca715c32027eb05ca70cc15eec3305c5b0579f0575305c4f10c4f42c3f1ec6319c4f104bb26] = true := by decide +kernel
theorem c251 : R 251 7 [0x305c170dc170bc2607c1f05c170cc1f05c1f05c1706c1705c2f05c2dfbc1f05c170cc1f05c1b07c1705c1f05c3716c1f0dc1f0b77b07c1705c1f10c1f42c3f1ec6319c1dd1c1f10c1f26,0xc1705c3706c2f0982307c1705c2307c1707c1705c2f05c1f05c170cc1729c1f05c1705c1f05c1705c2dfcc2708c170cc1f05c1b097bf05c1f05c370ac1f0dc1f0b77f07c1705c1f10c1f0fc3f0fc6319c1dcbc1f10c1f26,0xc1705c3705c2f0982f07c1708c1f05c3705c1707c1707c1705c1f05c1707c1705c2dfdc1f05c1f05c1b07c1706c1f0dc1f0dc1f0b82b0582707c1707c1f10c1f0fc3f1ec6319c1f23c1f10c1f10,0xc260fc260ec270b83709c230bc270b83309c2f098230bc270bc2b09c860781b0bc2605c2f098130b80dfec2f08c25f4c2df37c70b7c309c2f0ac2f0ac2f0bc2f0b785e87830bd39d5c6318c3f0fc3f1ec6318749ccc43104bf26,0x309c1705c1706c2709c1f05c2305c2307c1709c1f05c1709c270bc2709c2f0ac2f0ac2309c230bc2709c2e0bc2709c2b06c2721c2709c2708c1b09c270ac2b09c25e2c2709c2f18c2f10c2f0fc3f1ec2f18c2dcdc2f10c2f26,0xc270bc230ac2f0bc1f05c2315c2f15c2f0b7ff0bc1b08c270bc2f08c230bc2307c1708c370ac1f0dc1f0bc2e10c2f0bc8b10c8b0fc3f1ec8b19c8b10c89cec8b10c8b26,0xc2b0ac770ac770ac2b08c770ac7f0a84b04c2b04c2b1dc2746c770ac2b08c770ac1309d1b04c2b0ac3b46c3b08c2f0e8470bd5304c270bc171dc2b04c171dc2b0bc171dc1317c770bc2f35c8310c830fc3f1ec8318c8318daf1bc8312] = true := by decide +kernel
theorem c258 : R 258 8 [0xc2f05c270b85f04c2b0bc3705c270b85b0bc130ac2f0a8570585213c2f0ec1f0dc3707c131dc2f0bc8b10c8b0fc3f1ec8b18c8b19c8b1bc8b12c8b10,0xc2308c2308c2308c2308c2308c230cc2304c2308c2308c2308c6b08c2308c2308c330cc3304c2308c230ac2308c1b05c330cc1305c2308c2308c1b05c3304c1708c3308c130ec1b06c5310c530fc530fc530fc5319c7f1b4c312,0x304c1304c1304c133386a19c1b04c1b04c1304c7362da304c1362c1b04c1b0486306c1362ccf04c1b04c7333ccf06c1306c7304c1a13c1b33c4310c3f0fc3f1bc3f0fc63194c712c4310,0x305c2733ccf04c2305c1733ccf338721bc1308ccf08c1f06c1f05ccf07c1708c1b08c2709ccf33c2214c130ecce11cf9d3c4310c3f0fc6318c3f0fc6318c431b4cb12c4310,0xc2308c2b08c2b08c6b05c2305c230ac231ac1708c170cca705c231ac2b08c170cc1708c170ac5f0ac1705c4f10c4f0fc3f1ec5f19c4f1b4cf12,0xc1705c3705c2f0987707c1707c1707c1705c230dc1705c1f05c1f05c73057530b86f07c1a18c1f05c1707c1706c2307c3707c2f07c4f0bc2b07c1705c1f10c1f25c3f1ec6319c1f1bc1f2ec1f10,0xc731cc5b1ccd61f87b05c7305c7362c7368c171cc171c7533587305c7305da362c1616c1735c4310dbb1bc3f1ec63194d312dbb10,0x309cd70988309c2f35c270bc270bc5b09c230bc2735c2f09c2f09dc33587b0bc261dc2f17c2708cd71ac2f35ccf0bcce19c2f09c2f35ccf08c2f0bc2f0b85f0bc5f0bc2b3584b0bd39d5c6318da70fc3f1eda718da71b4d712da710] = true := by decide +kernel
theorem c266 : R 266 7 [0xc2705c1705c1b09c2707c1705c1f05c1307c1708c1708c2709c2f09c270bc2f09c2f09c130bc5b08c2708c2706c261fc2717c2309c230986b09c2309c5f0ac271fc2709c2f18c2f10c2f0fc3f1ec2f18c2f1bc2f12c2f10,0xc2f05c270b8971dc130ac2f0dc1709c2e24c130ac2f0ac2e23c16228870bc3b1dc2f0ac7704c770dc1f0bc2dd6c2f0bc7715c8b10c8b0fc3f1ec8b18c8b19c8b10c8b10c8b12,0x30ac2a33c32328c630c2b098be2e8b70cc322c8ae2ac770ac330ac231dc3b04c26298a227c3226c270488706db70cc130684dd7c4310c3f0fc3f0fc3f0fc6318c6319c431051312,0xc2f05c270b8df04c2b0bc3705c270b8db04c2b0bc2b0b8d7058d309c1307c1b0bc1f05c7706c2b04c770bc2b07c1f0bc2dd8c2f0bc7715c8b10c8b0fc3f1ec8b18c8b19c8b1bc8b10c8b12,0x30ec3b0ec3b1fc3b0ec3a3fc3b04c3b04c3b0ec3b0ec3a3ec3b0ec123d8f304c3a3bc3a3ac2a39c3a38c3b04c2b05c3b0ec7f1fc3a3489b04c3a22c3a14791d9c4310c3f0fc6318c3f0fc6318c431b51712,0xc2b0ac3b08c3b0ec3a41c2b0ac3b08c230ec3a40c3b0ec770ac230ac230bc3b0ec130ac2b0ec3b14c230ec7754c2304c3b06c11dac1310c130fc1318c130fc1318c1318c431bc1312,0xc3b0ec3b1fc3b0ec2b0ec2250c6b0ec3a4f93a4dc130ec130ec3b0ec7e4c92f0ec2b0ec224ac6b0ec3b0492648c130e91f0ec3b1fc52358a627c130ec7f0ec2b0e91b0a8e645c1644c3304c170ec2b04c3b04c3a15795dbc4310c3f0fc3f0f90e42c6319c431b51b12] = true := by decide +kernel
theorem c273 : R 273 7 [0xc1b0ec3b1dc2b0ec2b0ec3a53c1b0ec7f0ec3b1dc2b0ec2a52c3b0ec1b14c3b0ec7e28c1a23c3b1dc3b1dc2b0bc2f04c7704c11dcc1310c130fc130fc1318c1251c1319c431bc1312,0xc2b0ac770ac770ac2b08c770ac7f0a95304c2b04c2b1dc2b0ac770ac2b08c7705c2b0bc25e7c3a47c2b08c770e8ef0b8af04c2b0ac2f05c770ac131dc130ac170bc2de6c8310c8325c3f1ec8318c8319c431bc8147,0xc2709c2f09c2e58c270cc2f0995e569570bc270bc275cc262ec2f16c270cc2f09c2f0979e5292309c330b9023cc2e368b30bc270b89305d9f0bc330bc2f0bc1705c2e16c2dddc4310c3f0fc3f1ec6318c6319c431052312,0x30ac2b09c2709c3306c2659c3b09c131dc2b0cc2b08c770ac1309c2f09c330bc330cc270cc2f09c270bc2f099270c8f709c2705c730cc1705c2709c2f10c2f0fc2f0fc3f1ec2f18c2f19c2f10c2f12,0xc2b0ac770ec770ac2b08c770ac7f0a96b04c2704c2b1dc2b0ac231dc2b0bc262ec130ac2b0e9331f92f0ac231dc3a3ec2e2dc130ac2f05c770ac130bc1317c5f0bc2ddfc8310c830fc3f0fc8318c8319c431bc8312,0xc7e5ec7e5dc7f0a9731f96f1fc5b34c7f0ac7e5ac2b1fc5a5995716c7e5494e4dc7e378c316c7e25c2a177a1e0c6319c3f0fc3f1ec6318c431b52712,0x30ac2b0ac3b0ac770ac2b08c2f0ac130ac2b1dc2b0ac770ac2b08c770ac2b1fc130995b04c2b0ac3a4ec2b08c770ac3a41c2e31c130ac2f46c770ac1316c770ac1313c5b0bc2de1c8318c830fc3f1ec8318c8318c431bc8312] = true := by decide +kernel
theorem c280 : R 280 7 [0x306c7f06c3b06c7f0ac7f0a97f06c2706c131cc5f06c1b1fc1b1fc2b0ac1b1fc2b1fc2b06c7f04c5b06c7f04c5b06c7f0ac1b1fc2b06c130695f04c1b1fc3a4fc1b098cb04c1b09c2b09c25e2c5b19c5b10c5b0fc3f1ec5b18c431bc5b12,0xc2b0ac770ac770ac7f0ac130ac130ac2b1dc2b0ac770ac2b08c770ac130996304c2b0ac770ac3b08c770e8ff0b8cf04c2b1dc2b1dc2b0a97f04c171dc2b04c171dc2b04c7704c770bc2de3c8310c830fc3f1ec8310c8319c431bc8312,0xc5f17c5317c5317c5f07c5f07c5f07c4f34c4317c6b0dc1664c1f17c1f0598f07c1662c1f13cd30fc5f1ac5314c1e61c1f16c7260c5f1ac1f0dc1f20c4f17c3717d0707c1f07c4f07caf07c432d,0xc1705c1b05c2f15c5707c1705c2307c1707c170dc1705c1f05c1f05c170cc1729c1f05c1707c1705c2f11c1f05c1b0cc1f05c1b07c1b07c170dc2b07c170dc1f0bc1707c1707c1707c1707c1f10c1f0fc3f1ec7718c1e65c1f10c1f36,0xc2308c2308c2308c2308c2308c2304c2304c2308c2308c2308c6b08c2308c2308c330cc3304c2308c230ac2308c1b05c330cc1305c2308c230ac2306c170cc1305c230cc1304c3b08c1b06c5310c530fc530fc530fc5318c7f1b52b36,0x305c5f0ec1b0cc1b0cc5f05c1b05c1b06c1b06c3306c3304c1307c1706c1f13c3306c3305c1706c3304c1b06c1b06c1310c130fc130fc130fc1318c1310c2736c1261,0xc2308c2b08c2b08c6b05c2305c230ac231ac1708c170cca717c231ac2b08c170cc1708c170ac5f0ac1705c4f10c4f25c3f1ec5f18c4f1b52f36] = true := by decide +kernel
theorem c287 : R 287 8 [0x305c1704c1704c1316c1f05c1f05c1f17c1708c171ac3705c1707c1707c1705c1304c1f06c1f05c1307c1704c2307c3704c2b05c1f07c1f13c1f05c1f10c1f25c731ec3718c1f1bc1f2ec1e62,0xc1705c1b05c770ac2b07c1707c1707c4f05c3305ca706c1705c7705c1f05c1707c4f05c3305ca71dc3b07c1706c1f06c1f13c1b0cc1f0dc2f05c1707c1707c1f13c1f05c1f10c1f0fc3f1ec8318c1f10c1f36c1e63,0xc1705c1304c1304c5b07c1707c1707c4f05c2305c6b04c1707c1705c1f05c1707c1705c2305c6b04c1307c1b06c1307c1704c2307c3704c5f17c1f07c1f13c1f05c1f10c1f0fc730fc3718c1f1bc1f36c1e64,0x308c230ac230ac231ac1708c1708c2b08c6b05c2305c3329c4f08c6b0ac2305c3305c2305c2b17c2b1ac1705c4f28c4f0fc3f1ec5f18c4f1b53336,0xc1705c1305c1304c5b07c1707c1707c1705c230dc1705c1f05c1f05c1707c1705c1f13c1708c171ac1304c1f06c1f04c1f05c1308c1f0dc1f04c2b07c5f04c2b07c1f05c1f05c1f05c1f10c1f0fc3f1ec3718c1f1bc1f36c1e66,0xc2b0ac2b08c270ac1304c5b04c2b08c1304c1304c2b08c2b08c2f0ac1b04c1308c130dc130ac170cc1310c130fc130fc131ec1318c1318c1b1bc1326,0x30ac2b0cc3311c2b04c1316c130cc3304c130cc130cc3308c2304c2f08c230dc130cc130cc3304c1b06c330cc3304c1b10c1b0fc1b0fc1b0fc1b18c3b18c1b10c1b12,0xc2308c2308c2308c2308c2308c230cc2304c2308c2308c2308c2308c2308c330cc3304c2308c1305c2308c2308c1b0cc1308c4708c130ec1b06c5310c530fc5318c530fc5318c7f1b53f12] = true := by decide +kernel
theorem c295 : R 295 7 [0xc2308c2308c230ac2308c2308c230cc2304c2308c2308c230ac2308c231ac2308c330cc3304c1268c2308c2306c330cc1304c230ac230ac1b05c330cc1305c130ac4708c130ec1b06c5310c530fc531ec5267c5319c7f1b54312,0x30ac2b04c2b04c2b0ac231dc2b0ac370ac370ac1304c5b04c2b0ac230dc2b0dc1316c1268c1308c2f0ec1b04c3716c130dc1704c2b0bc1705c371dc370dc3710c3725c3f1ec3718c8318c371bc372e,0x304c1304c1304c3304c330bc5715c3704c3704c1304c5b04c3304c330bc1704c3704c5b04c3304c330bc4706c5704c3704c3705c130cc2f0cc170dc2f0dc5b0dc3710c370fc3f1ec3718c7718c3710c3712,0xc2308c2308c230ac2308c2308c230cc230dc2308c2308c2308c230dc1316c3704c5b08c2308c2308c2306c1304c130dc1708c2b0bc1705c370bc370dc3710c370fc530fc3718c5318c371bc3712,0xc2308c5f08c2b08c6b05c2305c2317c231ac4f08c1708c6b17c5339c2b08c1708c1714c1715c5f0ac1705c5f10c5f0fc3f1ec5f199a723d0710,0x305c170dc171dc2b0ac1f05c1708c1f05c1f05c1708c3705c1707c1707c1705c2305c6b07c1705c1f17c1708c171ac770ec1f05c1708c1f06c1f05c1708c1f05c770ac1f0bc1f17c7715c1f05c1f05c1f05c1f05c1f10c1f0fc3f1ec8319c1e6ac1f10c1d52,0xc2308c2308c2308c2308c2308c2306c2304c2308c2308c2308c6b08c2308c2308c330cc3304c2308c230ac2308c1b05c330cc1305c2308c230ac2306c170cc1308c3311c130ec1b06c5310c530fc530fc530fc5319c7f1054f12] = true := by decide +kernel
theorem c302 : R 302 8 [0xc2308c2b08c2b08c6b05c2305c230ac231ac1708c170cca713c231ac2b08c170cc1708c1716c5f0ac1705c4f10c4f0fc3f1ec5f19c4f1055312,0xc2308c2308c2b08c6b05c2305c230ac231ac1708c170cca713c231ac2b08c170cc1708c170ac5f0ac1705c4f10c4f0fc3f1ec5f19c4f1055712,0xc1705c3305c330cc3307c1707c170ac1705c330cc330cc1707c1705c1f05c170ac1705c330cc1f06c1f0dc1f05c3307c1305c2b07c1f07c2b10c2b0fc2b0fc3719c2b1bc296cc1fa0,0x308c2308c2308c2308c2308c1308c1308c2308c2308c226ec2308c2308c230cc330cc1308c2308c2306c330cc2308c2306c330cc1304c3a6dc1b06c5310c530fc5312c530fc5319c7f1b9b26b,0xc1305c3305c1304c2305c2304c2305c13049c70cc3304c3306c3308c1308c1708c1308c1304c1f06c3304c1f06c130ec130ec1270c1b06c1b06c1b10c1b0fc1b0fc1b0fc1b19c271bc196dc1a6f,0x308c2308c2308c230ac230ac2308c1708c1708c2308c2308c231ac230ac2308c2b08c170cc330ac2b08c2305c170cc330ac2306c3304c2305c3304c130ac1705c1710c1725c170fc531ec5b19c171bc172e,0xc330cc330cc330cc330cc27069cb05c3305c330cc330cc330cca70cc330cc1b0cc170cc3309c570cc3305c3305ca70cc3309c4706c330cc1b0cc1706c1306c2705c7305c1710c170fc170fc7f1ec6319c1710c1726,0x308c2308c2308c230ac230ac2308c1708c1708c2308c2308c231ac2b08c170cc3305c2308c230ac2b08c2305c170cc330ac2306c3304c230cc3304c130ac1705c1710c170fc170fc530fc5b19c171bc1726] = true := by decide +kernel
theorem c310 : R 310 7 [0x308c230ac230ac231ac1708c1708c2b08c170cca70ac2305c32719bb08c1716c170ac1705c4f10c4f0fc3f1ec5f19c4f1b5bb26,0x308c2308c2308c230ac230ac2308c1708c1708c2b08c170cc330ac2b08c2305c170cc330ac2306c3304c230cc3304c130ac1705c1710c170fc170fc531ec5b19c171bc1726,0x308c2308c2308c2308c2308c2708c1308c2308c2308c231ac2b08c230ac230cc1a72c1308c230ac230ac6b08c2309c57067d30ac2308c4711c1308c330cc2704c2b1fc2709c5b18c5b0fc5b0fc531ec5b18c431bc5b26,0x305c1684c1720c5a83c1f05c1f05c1f10a0b10c171ac3681a0307c1707c167fc1f059fa7d9f307c4e7bc3f05c6a7a9e7079e3079be6be827700e76c1f0dc1f20c37179d674c3710c1f077a707d2307cdf07c4273,0xc1f07c1b07c1b0dc3709c1f09c1f09c1f07c1707a2b09c1f2fc4307c1706c1a89c1b07c2707c1f09c1f05c1e88c2707c1f05c1e87c2707cbf0fc1f05c1b06c2f09c1a6cc1f0957f1557b09c1b09c1b09c1f06c8307a1b09c3707a1706c370bc2f07c2f07c2f07c2f07c2f07c2707c1f10,0x31cc7291c730ac7e90c171cc171cc2a8fa3b05c7305c728dc171ca32468eb05a2f059c305c2b05c2b05c15eac4310c3f0fc3f0fc6318c431b5bf12,0xc1705c1305c1304c5b07c1707c1707c1705c7305a570dc1294c1f05c1f05c1707c171cc1693c1f05c171cc1692c1304c1f06c126dc1707c3707c1307c1f05c1f05c1f05c1f10c1f0fc3f0fc3718c1f1bc1f12c1e86] = true := by decide +kernel
theorem c317 : R 317 8 [0xc2b0ac3b0ac770ac2b08c2b1ac770ac2b1fc2a9ac130ac130ac770ea671dc2b0ac231dc170ac7304c2698c130ac2b0ea5f0ec230ec2b0e8eb0ba5b04c3b0bc171dc2b04c171dc2b04c171dc2b04c171dc2b0bc2debc8310c830fc3f0fc8318c8318c431bc8312,0x304c169dc1b0cc1b0cc1706c1a9cc1b06c3306c3306c3306c3304c1307c3306c329bc1b07c3306c1a96c1a8bc1b06c1b06c7306c2710c270fc270fc270fc6319c2710c2712c2678,0x304c1304c1304c2304c2305c1304a7b08c1308c1308c1308c1f04c1f04c1304c2304c1304c3b048e9ecccf11c1b10c1b0fc1b18c1b0fc1b18c431bc1b12c1a79,0xc1304c12a2c1305c1305c130ac130ac3304c3307c1704c16a1c2304c2304c2b04c2b04c129bc230cc2304c3b04c2b07c3707c3b04a8304c1f13c3b04a5dedccf0bc1b10c1b0fc1b0fc1b19c1a9fc431bc1b12c1a7a,0xc2308c2b08c2b08c6b05c2305c230ac231ac1708c170cca705c231ac2b08c170cc1708c170ac5f0ac1705c4f10c4f25c3f0fc5f19c4f1b5c312,0xc1705c1305c1304c5b07c1707c1707c1705c2305c6b0dc12a4c1f05c1f05c1707c1708c16a3c1304c1f06c1308c1707c3707c1307c4f04c2b05a4b07c1f05c1f05c1f05c1f10c1f25c3f0fc3719c1f1bc1f12c1e87,0x308c2308c230ac22a6c1708c1708a970ac226ec1708c170c7bb08c2305c3305c5b05c2a93c1705c4310d0b12c3f0fc6319c431ba227c,0xc1705c1305c1304c5b07c1707c1705c2307c1705c2305c6b0dc1271c1f05c1f05c1704c1307c1b04c2305c1f0dc1f05c130ac1f05c130ac168cc1f05c1f05c1f05c1f05c1f10c1f25c3f0fc3719c1f1bc1d71c1e7d] = true := by decide +kernel
theorem c325 : R 325 7 [0xc2308c2308c2308c2308c2b08c2305c2305c2308c2b08c2305c2305c330cc2b0ac2308c1705c2308c1705c330cc1713c1708c2308c2305c3305c1305c2b1cc1705c1710c1712c170fc530fc5b19c171bc167e,0x305c1706c170bc26a7c1f05c1f05c1f05c170cc1729c1b06a7309c1707c170cc15eec1f05c170cc1729a869ec1f05c1b06c3305c1f0dc1f0bc1f13c2e98c168dc1f05c1f05c1f05c1768c1f05c1f10c1f0fc3f0fc6319c1f10c1f12c1e7f,0xc1304c1304c1304aab06c1306c1306c1704c22a9aa304c1309c1a9cc1b04c22719bb04c3304c2706c1308c3306c1306c1306c1704a6694a3b09c25efc2705c2721c4310c3f0fc3f0fc6319c431b5cb12a2680,0x304c1704c1304c1708c1308c1304c1f06c1f08c1308c1304c1304c1b06c1b08c1308c1306c4f08c1308c3308c3305c3b04a3f06c1706c1b10c1b0fc1b0fc1b0fc1b19c271bc1b12c1a81,0xc2308c2308c2b08c6b05c2305c230ac22a8c1708c170cca713c231ac2b08c170cc1708c170ac5f0ac1705c4f28c4f0fc3f0fc5f19c4f1b5cf12,0xc1705c1305c1304c5b07c1707c170dc12a9c1f05c1f05c1707c1708c16a5c1f13c1708c171ac1304c1f06c1308c1707c3707c1307c4f04c2b05a5707c1f05c1f05c1f05c1f28c1f0fc3f0fc3719c1f1bc1f12c1e8a,0x305c170dc1704c1316c1f05c1f05c3705c1707c1707c1705c1f05c1707c4f05c2305c6b04c1307c1b07c1707c3707c1307c4f04c2b05d9f07c1f05c1f05c1f05c1f10c1f0fc3f1ec3719c1f1bc1f12c1f10] = true := by decide +kernel
theorem c332 : R 332 8 [0xc1316c1304c5b04c2f04c3716c130dc5b04c2316c6b04c12aac1304c3709a9f0dc1308c5aa6c3717c1308c5b1ac12a2c130ba7704c230cc1b04c3704c5b0dc5f04c2b16a6b0bc2df0c2f35c2f15c3718c370fc3f0fc3718c431bc3712c3683,0xc1704c130dc2304c2304c3704c12abc1b08c1308c370ac130ac1308c3304c1307c1b07c2304c230dc1f05c2304c230dc3b04a4706c3706c1b10c1b0fc1b0fc1b10c1b19c271bc1b12c1a84,0x30cc4708c2311c470cc3308c4711ab311c4711c230cc2308c3308c4706c330cc1b0cc4708c2308c1311c4711c471189b33c3b10c3b0fc3b18c3b0fc3b0fc3b18c3b105d312,0x30ac2b11c4711ac311c3311c330ac2711abf11c1b0cc470cc4711c2308c1309c4711c4711a6f06c3306abb33c3b10c3b0fc3b0fc3b0fc3b19c3aadc3b105d712,0xc1705c1305c1304c5b07c1707c1707c1705c230dc12b2c1f05c1f05c1707c1708c171ac1f13c1708c171ac1304c1f06c1f04c2307c1704c2307c3707c1307c4f04c2b07c1f05c1f05c1f05c1f10c1f0fc3f0fc3719c1f1bc1f12c1eb1,0xc1305adb06c3305c1b06ad706c1b0cc1b0cc1b0cc1b0cc1304c3306c3305c170cc1b0cc1ab4c1b06c1b06d8b06c2710c270fc270fc270fc6319c2710c2712c26b3,0xc270ac4711aeb11c3311c330ac2711ae711c1b0cc470cc4711c3311c2304c2711c470cc570cc1306c3306ae333c3b10c3b0fc3b0fc3b0fc3b19c3ab7c3b105e312,0x30cc330cc230cc230cc3311c46bbc1b0cc1b0cc3308c330cc3329c330cc3306c3306c330cc3311c2b0cc2306c3305c6b0cc3311c4706c3305c1b0cc3306c13068af0686306c7f10c7f25c7f0fc7f0fc6319c7f105eb2e] = true := by decide +kernel
theorem c340 : R 340 8 [0xc330cc330cc330cc330cc4711af306c3306c330cc330cc330cca70cc330cc3306c3306c330cc4715c330cc1b05c330cc4711c1b0cc1706c3306c13068b306d8b06c7f10c7f0fc7f0fc7f0fc6319c7f105ef12,0xc330cc3308c3308c330cc4711af706c3306c330cc230cc330cca711c3306c330cc3306c330cc470ac3308c1ab2c330cc4711c1b0cc1706c3306c13068b706d8b06c7f10c7f0fc7f0fc7f0fc6319c7f105f312,0xc330cc330cc5721afb05c3305c3315c3305c3329abeacc1729c329cc3305c5b058bb05da305c4f10c4f0fc3f0fc6319c4f105f712,0xc330cc330cc330cc330cc4711aff06c3306c3311c3306c330cc46b9c330cc1ab5c330cc4711c1b0cc1706c3306c13068bf06d8b06c7f10c7f0fc7f0fc7f0fc6319c7f105fb12,0xc1705b0b0cc1b05c1706c1706c1b06c1b0cc1b0cc1304c1f05c1b07c170cc1b0cc1705c1b0cc1ac1c1ac0c1b06c1b06c2710c270fc270fc270fc6319c2710c2712c2710,0x311b1b11c46c5c4708c46c4c4711c46c3c4711c2311c86bfafb11c46bdc4711c4711af30ec46bbc46bac2b1ac4708adb16c45f4c46b0c4711c870ca7711c4711c3a318c333865f1c6318c3f0fc3f0fc3f0fc6318c43105ff12,0xc470cc330cc1b0cc3308c3308c470cc3311c1b0cc1b0cc4711c2311c2308c4708c4711c4711c4711b0b11c2306c4721c4711c4711c2b08c2304c1b11c1b0c8ca1ac3b18c3b10c3b0fc3b0fc3b0fc3b18c3b1060312,0x30ac2b11c470ac5711c5711c1b0cc4711c2308c4708c2b0cc2308c1309c4711c3315c3306c3306b1f33c3b10c3b0fc3b0fc3b0fc3b19c3b10c3b1060712] = true := by decide +kernel
theorem c348 : R 348 8 [0xc1705c3705c770ac2b07c1705c2307c1707c1705c3705c1707c1707c1705c2305c6b07c1705c1f05c171dc3b07c1705c2307c1b07c1705c1f05c370ac1f06c1f1dc5707c1707c1707c1707c1f10c1f0fc3f1ec8319c1ec8c1f1bc1f26,0x305c5711c470cc2305c1711c4711c46c9c3308c4708c4707c1b07c1715c5711c4711c33088d1f2ccf0ec3b10c3b0fc3b18c3b0fc3b18c3b1bc3b1060f12,0xc2308c2b08c2b08c6b05c2305c2308c231ac1708c170cca705c231ac2b08c170cc1708c1708c5f0ac1705c4f10c4f0fc3f1ec5f19c4f1b61312,0xc330cc330cc5721b2b05c3305c330cc3329c170cc170cca746b2705c3305c57058db05da305c4f10c4f1bc3f1ec6319c4f1061712,0x315c5715c4715c2f15c570bc3315c230bc5711c5715c2f15c2f15c8715b2b0bc3315c2315c6b1dc5715c4746c4711c870cc2f11c2f0bc2f0cc2f0ac770b8df0bc2df3c2f35c2f0ac7718c770fc3f1ec7718c771bc771061b12,0x305c1704c1704c1316c1f05c1f05c1707c1705c2305c6b0dc12cdc1f05c1f05c1707c1708c16ccc1f13c1708c171ac1304c1f06c1f04c2307c1704c2307c3707c130ac1707c5f04c2b058e707c1f05c1f05c1f05c1f10c1f0fc3f0fc3718c1f1bc1f36c1ecb,0xc1304c1304c1304c2304c2305c1304b3f08c1308c1308c1308c1f04c2304c2304c1308c1308c3b04c2b04c3b048e9f6ccf11c1b10c1b0fc1b18c1b0fc1b18c431bc1b36c1ace,0x305c5711c4708c3308c1705c4711c46d0c3308c4708c4708c4708c1f05c5715c4711c2308c33088e1f7ccf0ec3b10c3b0fc3b18c3b0fc3b18c3b10c3b1062712] = true := by decide +kernel
theorem c356 : R 356 7 [0x308c2308c2308c2308c2308c2308c2304c2304c2308c2308c2308c2308c2308c47117eb11c1708c2304c2305b3308c2308c230ac4711c1308c230cc3b04c3a3b86df8c5310c5325c5318c530fc5318c431b62f2e,0x311c4711c3311c8711c4711b4f11b4b11c46d1c4711c3311c3311d1b11ab311c4733c45fac46d0c1729c470cb3f05c470cc4721c5711b2711a7b11c4711c3a408f333871f9c4310c3f0fc6318c3f0fc6318c431063312,0x308c2311c470cc1b11c470cc2308c3308c2311c2308c4708c2304c470cc470cc3311c3311c4711c4711c470ec4711c170cc3305c3306c1b118f733c3b10c3b0fc3b0fc3b18c3b0fc3b18c3b1063712,0x308c2308c2308c2308c2308c2308c230cc2304c2308c2308c2308c2308c4711ab304c2308c4705c2308c12cdc2308c2308c2b11c4704c230cc2304c3a3eccdfcc5310c530fc5318c530fc5318c431b63b12,0x305c1304c1308c1305c1704b4704c1308c1308c1f04c1307c1705c1307c1708c1308c1304c1308c1304c3b04b51fdc1311c1b10c1b0fc1b18c1b0fc1b18c431bc1b12c1b10,0x308c2308c2308c2308c2308c2311c2304c2308c2308c2308c2308c2308c3311b4b04c2308c4715c2308c1316c2308c2308c2b11c4704c230cc2304c3a41ccdfec5318c530fc5318c530fc5318c431b63f12,0xc2308c2308c2308c230cc2304c2308c2308c2308c2308c3311b4f04c2308c4708c1308c2308c2311c4704c230cc2304c3ad5ccdffc5310c530fc5318c530fc5310c431bdab12] = true := by decide +kernel
theorem c363 : R 363 8 [0xc5f17c5317c5317ce717b671fc5f0dc5f0dc5f34c4317c6b14c5ad8c5317c370ab5f0dc5ad6c3713cd30fc5f1ac5314ce717daeada7f16c7310ca70dc530dc830dc5f41da600c8313c532bc3710c372d,0xc2b0ac770ac770ac2b08c770ac7f0ab7304c2b04c2b1dc2b0ac770ac2b08c2b1ac770ac1309b6f04c2b0ac3a97c2b08c770ec7f5cabb04a830ac770ac770ac2f05c2f16c130bc1313c770bc2e01c8310c830fc3f1ec82dac8319c431bc8190,0x30ac2b08c2b08c2b08c2addc230ac2b08c2b1ac130ac130ac230ac2b08c2b08c170ac230ac6b0bc2602c2308c2b11c4704c230ac330bc131dc3305c2f16c1305c770ac2f0bc5310c5325c531ec5319c52d6c431bc832e,0xc5715c4715c2f15c8715b7b0bc5715c3315ca70bc570bc5711c26afc2f15c2f05c570cc5729c2f0980b11c8715c4746c46a1c270bc2f1dc2f0bc170bc331dc4f0bb6f0bcd70bc7710c770fc3f1ec7719c76d7c771064712,0xc2308c2b08c2b08c6b05c2305c230ac231ac2b08c170cca717c231ac2b08c170cc1708c1708c5f0ac1705c4f10c4f25c3f1ec5f19c4f1b64b12,0x30ac2b08c2308c2b08c2adfc230ac2b08c2b1ac3308c130ac230ac2f09abf04c2b0ac2308c2b11c4704c330ac3308c131dc3305c2f0cc1305c770ac2f0bc5310c530fc530fc5319c52d8c431bc8312,0xc2308c2308c2b08c6b05c2305c230ac231ac1708c170cca713c231ac2b08c170cc1708c170ac5f0ac1705c4f28c4f0fc3f1ec5f19c4f1b64f12,0xc231ac2308c2315c2316c230ac22dfc2b08c6b0cc86dec5f08b7746ac2a2c230cc5717c2adccd603c5f19c5f0fc3f1ec5ed9c431b65312] = true := by decide +kernel
theorem c371 : R 371 7 [0x30ac2b08c2b08c2b0ac2308c2b0ac370ac370ac2308c2308c2b0dc330cc2308c1b0cc370ac230ac2305c2b08c3705c330cc370ac16a3c2b08c3304c371dc370dc3710c3725c530fc37aec5319c371bc372e,0xc1705c3705c1304c5b07c1705c2313c3705c1707c1707c1705c1304c1f06c1f05c1707c1704c2307c3707c1307c5f04c2b05b8307c1f05c1f05c1f05c1f10c1f25c3f1ec3719c1f1bc1f2ec1f10,0xc231ac2308c2315c2316c230ac231ac2b08c572181b0ab7708c56bbc5aa6c230cc2b16c2a5487604c5f18c5f25c3f1ec5f18c431b67b2e,0x30ac2b08c2b08c2b0ac2308c2b0ac370ac370ac230ac2b08c2b0dc330cc2308c1b0cc370ac2b08c170ac230dc170cc330dc2b13c2b08c3304c371dc370dc3710c3725c531ec370fc5319c371bc372e,0xc2b0ac230ac230ac2b08c230ac2b0cc2b0dc2b08c2308c2308c2b0ac230ac6b08c2b0dc330cc370ac2b08c2306c330dc230ac2305c2b08c3705c330cc3705c2b08c3308c371dc370dc3710c370fc530fc3795c5319c371bc3712,0xc2308c2308c2308c2b08c2b08c2305c2305c2308c2308c2308c6b08c2b08c230ac2305c330cc1708c230ac2b08c2305c170cc3305c1708c230ac2306c3304c1708c3308c130ac1705c1710c170fc170fc530fc5b19c171bc1712,0x305c170dc1304c1316c2b05c1f05c1f13c1708c1305c2b05c4f07c1713c1304c2b06c1b05c1313c1708c2b0dc1f04c1f13c130ac1f07c1f13c2b05c1f10c1f0fc5b0fc3719c1f1bc1f12c1f0f] = true := by decide +kernel
theorem c378 : R 378 7 [0x305c170dc170bc26e3c1f05c170cc4f06c1705c1f05c1f05c1707c1705c3305ca70bb4707c1706c1f05c1f05c1b0cc1f0dc1f0bc1f13c2ee2c16e1c1f05c1f05c1f05c1f05c1f10c1f0fc3f1ec6319c1f10c1f12c1f10,0x321b9b21b9721c5721b9321d1b21afb15c8735c8606c56deb4b15b2abca9e72c5715c2a569573587a05c6318c3f0fc3f1ec6318c431068312,0x306c870cca706c3311c3306c8715c1706c3309c1706c3306c8706c8715c5706c8715c8715c5715c1b21c26e3c1b21c4706c8715c1b09c1b21c5721c4715c8711c2706c5715c2b0995f0987f09c2b18c2b10c2b0fc3f1ec2b18c2b1068712,0xc5715c2f15c5721c570bc570bc5711c5715c2f15c2f05c570cc2f15c570bc46d3c2f15c470cc2f15c470bc270bc2f1dc2f0bc170bc331dc4f0bb9f0bcd70bc7710c770fc3f1ec7719c7710c771068b12,0x306c8706c2306c8706c8711c1b15c1b09c1b11c2306c8715c2b06c2309c5b06c8715c5706c8715c5706c8715c3715c2b0ac1b21c5721c4715c8711c2706c5715c2b0996709dc309c2b18c2b0fc2b0fc3f1ec2b18c2b1068f12,0x305c170dc171dc2b0ac1f05c1708c1f05c1f05c170dc1705c1f05c1f05c1708c171ac1f05c1707c5f05c171dc3b07c1705c2307c1b07c1705c1f05c370ac1f0dc1f1dc5707c1707c1707c1707c1f10c1f0fc3f1ec8319c1ee8c1f1bc1f6c,0xc2308c2308c2308c2308c2308c230cc2304c2308c2308c2308c6b08c2b08c2308c230cc330cc1308c2308c2b08c2306c170cc3304c1708c2308c2306c170cc1308c3308c130ec1b06c5310c530fc530fc530fc5319c7f1b69712] = true := by decide +kernel
theorem c385 : R 385 7 [0xc2b0ac2b04c2b04c2b0ac231dc2b0ac370ac370ac130ac2b04c2b0ac230ac6b0dc2b17c3704c5b0dc4f0ac2b04c2b0ac231dc3b0dc130dc2b0ac3705c770ac3705c1316c3704c3713c770dc3716c3710c370fc3f1ec36e9c8319c371bc35a6,0xc2308c2308c2308c2308c2308c2308c3308c1308c2308c2308c231ac230ac2308c2308c230cc330cc1308c2308c2b08c2306c170cc3304c1708c2308c2b08c1b0cc1308c3308c130ec1b06c5310c530fc530fc530fc5319c7f1b69f12,0x308c6b08c2b08c2b08c6b05c2305c230ac231ac1708c170cca713c231ac2b08c170cc1708c170ac5f0ac1705c4f28c4f0fc3f1ec5f19c4f1b6a312,0xc1705c3704c1304c5b07c1707c1707c1705c2304c1707c1705c1708c171ac1304c1f06c1b05c2306a9305c2307c3707c1307c1704c2b07c1f05c1f05c1f05c1f10c1f0fc3f0fc3719c1f1bc1f12c1eea,0x305c170dc1304c1316c1f05c1708c4f04c1707c1705c1f05c1707c1705c2305c6b04c1307c1b06c1707c1704c2307c3707c1307c4f04c2b05baf07c1f05c1f05c1f05c1f10c1f0fc3f0fc3719c1f1bc1f12c1f10,0xc231ac2308c2315c2316c230ac6b08c5721afb16c231ac2adfc2315af6aac230cc2316c2a5acd608c5f18c5f0fc3f0fc5f18c431b6b312,0xc2308c2308c230ac2308c1b05c2308c12ecc2308c2308c2308c2308c2308c230cc2304c2308c2308c1b0cc3304c2308c2308c1b0cc1308c3308c130ec1b06c530fc5310c530fc530fc5319c7f1b6b712] = true := by decide +kernel
theorem c392 : R 392 7 [0xc1705c3705c1304c5b07c1707c1707c1705c230dc1705c1f05c1f05c1707c1708c171ac1f13c1708c171ac1304c1f06c1f05c2307c1705c2307c3707c1307c4f04c2b07c1f05c1f05c1f05c1f10c1f0fc3f0fc3719c1f1bc1f12c1eed,0xc2308c2308c2308c2b08c2b08c2305c2305c2308c2308c2308c6b0ac2308c1708c170cc3305c4f08c230ac2b08c2305c1708c2305c170cc330ac2306c3305c2308c170ac170ac1705c1710c170fc1795c531ec5b19c171bc172e,0xc2308c2308c2308c230ac2308c231ac2308c2304c2304c2308c2308c230ac2308c231ac2308c330cc3304c2308c230ac2306c3304c2308c230ac2308c1b05c330cc1305c2308c3308c130ec1b06c5310c530fc530fc52eec5319c7f1b6c312,0xc731cc2b1cc2b1f97305c7305c731ac2b1cbaf05c7305c72e1c171cb82f0bbf05b0305c7305c2b05c2b05c1609c4310c3f0fc3f1ec6319c431b6c712,0xc1705c3705c1304c5b07c1705c3713c3705c1707c1707c1705c1f05c1707c1705c7305bcb04c1307c1b07c1707c1704bc707c3707c1307c1f05c1f05c1f05c1f10c1f0fc3f1ec3719c1f1bc1f12c1f10,0x30ac2b1dc2b1dc2b0ac230ac6b1dc2b0ac7f0a97304c2b04c2b0ac770ac2b1dc2b0ac231dc170ac7304c26e2c130ac2b0ed1b0ec231dc2b0eb530bb0704c2b04c171dc2b04c171dc2b04c171dc2b04c171dc2b0bc2e0ac8310c830fc3f1ec8318c8318c431bc8312,0xc2308c2308c2308c230ac2308c2308c3308c1308c2308c2308c2308c6b08c2308c2308c330cc3304c2308c230ac2308c1b05c330cc1305c2308c2308c1b05c3304c1708c3308c130ec1b06c5310c530fc530fc530fc5319c7f1b6cb12] = true := by decide +kernel
theorem c399 : R 399 8 [0x305c170dc1308c1305c1704c1704c1b04c1308c1308c1304c1f06c1f05c1f07c1307c1704c3b04bc706c1306c1b10c1b0fc1b0fc1b0fc1b19c271bc1b12c1b10,0xc2308c2b08c2b08c6b05c2305c230ac231ac1708c170cca705c231ac2b08c170cc1708c170ac170ac1705c4f10c4f25c3f1ec5f19c4f1b6cf12,0xc1705c3705c1304c5b07c1705c2313c3705c1707c1707c1705c1f05c1704c1307c1b07c1707c1704c2307c3707c1307c4f04c2b05bcb07c1f05c1f05c1f05c1f10c1f25c3f1ec3719c1f1bc1f12c1f10,0xc1316c1304c130bc130dc1313c1304c5b04c130dc26e3c3704c5b0dc5f04c2316c6b04c5b04c2ec2c3704c3716c1308c3704c3704c5b0dc5f04c2b169730bc2e0bc3716c2f15c3718c370fc3f1ec3718c431bc3712c3710,0xc1705c3705c1304c5b07c1707c1708c1f05c1708c3705c1707c1707c1705c1f05c1707c4f05c2305c6b04c1307c1b07c1707c1704c2307c3707c1307c4f04c2b07c1f05c1f05c1f05c1f10c1f0fc3f1ec3719c1f1bc1f12c1f10,0xc1705c3705c770ac2b07c1705c2307c1707c1705c3705c1707c1707c1705c2305c6b07c1705c1f05c171dc3b07c1705c2307c1b07c1705c1f05c370ac1f0dc1f1dc5707c1707c1707c1707c1f10c1f0fc3f1ec8319c1ef3c1f1bc1f26,0xc2308c2308c2308c230ac2308c2308c330cc1308c2308c2308c231ac2308c2308c230cc330cc1308c2308c2b08c2306c170cc3304c1708c2308c2306c170cc1308c1b08c130ec1b06c5310c530fc530fc530fc5319c7f1b6d712,0xc2308c2b08c2b08c6b05c3305c230ac231ac1708c170cca705c231ac2b08c170cc1708c170ac5f0ac1705c4f10c4f0fc3f1ec5f19c4f1b6db12] = true := by decide +kernel
theorem c407 : R 407 7 [0x304c5b04c1304c2f04c1308c5b04c1316c1304c3709b930dc1316c3717c1308c5b1ac1316c130bb0f0dc5b04c3716c1308c3704c3704c2b16cd30dc5f04c2b169730bc2e0cc3716c2ef5c3718c370fc3f1ec3718c431bc3726c36f4,0xc5715c5711c5715c2315c2f15c2f15c570bc570bc5715c2f0cc5721c56f8c7715c570bc5711c2f15c470bc3311bdf0bc270bc2f0ac2f0cc2f0ac770b96f0bcd70bc2f16c2ef6c7718c770fc3f1ec7718c7710c77106e312,0xc2308c2308c2308c4708c1308c2308c2308c2b08c2308c6b08c230cc46e5c1308c2308c2308c2311c46c4c1316c2308c230ac6b08c230cc3311beb04c5b08c230cc2304c3a5d8820ec5318c530fc531ec52f9c5318c431b6e712,0x308c2315c2316c230ac22fcc2b08c3321bef17c231ac2b1ac2315b1b16c230cc2b17c2a5ecd60fc5f18c5f0fc3f1ec5f18c431b6eb12,0xc1705c1305c1304c5b07c1707c1708c1707c1705c2305c6b0dc1705c1f05c1f05c1707c1705c1f13c1708c171ac1304c1f06c1f05c1307c1704c2307c3707c1317c5f07c5f04c2b0597f07c1f05c1f05c1f05c1f10c1f0fc3f1ec3718c1f1bc1f26c1efd,0x308c2308c2308c2308c2b08c2308c6b08c2308c3308c1308c2308c2308c2b08c2308c6b08c230cc330cc1308c2308c2308c1b0cc3304c1708c230ac2308c3305c330cc1305c2308c3308c130ec1b06c5310c530fc531ec52fec5319c7f1b6f312,0x308c231ac2b08c2b08c6b05c2305c230ac22ffc1708c170cca713c231ac2b08c170cc1708c170ac5f0ac1705c4f10c4f0fc3f1ec5f19c4f1b6f712] = true := by decide +kernel
theorem c414 : R 414 7 [0x30ac2b1dc2b1dc2b0ac231dc2b1fc2b04c2b04c2b0ac770ac2b1dc2b0ac231dc2b04c26e7c130ac2b1dc2b0ac231dc3ad5c2ec7c130ac770ac770ac2f05c770ac131dc1313c770bc2e10c8310c830fc3f1ec8394c8319c431bc8371,0xc2308c2308c2308c230ac2308c2308c3308c1308c2308c2308c2308c2308c230cc330cc1308c2308c2b08c2306c1708c2304c1708c2308c4f08c1b0cc1308c3308c130ec1b06c5310c530fc530fc530fc5319c7f1b6fb12,0x308c2308c2308c1b08c1308c2308c2308c2308c2308c330cc3304c2308c2308c1b0cc1308c2308c230cc3304c2308c3308c130ec1b06c530fc530fc530fc5310c5319c7f1be4f12,0x305c1704c1704c1316c1f05c1f05c2305c1f05c1708c171ac3704bb307c1707c1705c1f05c2305c6b07c4f05c2305c6b04c1307c1b07c1308c1f05c1308c1f0dc1f17c1307c4f04c2b05c0707c1f05c1f05c1f05c1f10c1f0fc3f0fc3719c1f1bc1f12c1f00,0x308c2308c2308c230ac2308c2b08c2305c2305c2308c2308c2308c231ac2b08c2305c2305c330cc1708c2308c2308c230ac2b08c2305c170cc330ac2305c3304c2308c170ac130ac1705c1710c170fc1702c531ec5b19c171bc1726,0xc2308c2b08c2b08c6b05c2305c230ac231ac2b08c170cca705c231ac2b08c170caaf08c170ac170ac1705c4f10c4f25c3f1ec5f19c4f1b70312,0x305c170dc1704c1316c1f05c1f05c2307c1705c230dc1705c1f05c1f05c1707c1708c1707c4f05c2305c6b04c1307c1b07c1707c1705c2307c3707c1307c4f04c2b07c1f05c1f05c1f05c1f10c1f0fc3f1ec3719c1f1bc1f12c1f03] = true := by decide +kernel
theorem c421 : R 421 2 [0xc2b0ac2308c2308c2b0ac2308c2b0ac3308c370ac2308c2b0ac230ac2b08c2b1ac230ac330cc330dc2b0ac2308c1b0cc130ac230ac2b08c3305c330cc3705c2b08c3308c131dc370dc3710c370fc531ec3795c5319c371bc3712,0xc2308c2308c2308c2308c2308c2308c230cc2304c2308c2308c2308c6b08c2b08c2306c170cc3304c1708c2308c2308c2308c2308c330cc3304c2308c2308c1b0cc1308c3308c130ec1b06c5310c530fc530fc530fc5319c7f1b70b12] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, pd2 i = some t → ¬Possible full target t := by
  apply treeAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (appendSafe (cs c8) (cs c14))) (appendSafe (appendSafe (cs c22) (cs c30)) (appendSafe (cs c37) (cs c43)))) (appendSafe (appendSafe (appendSafe (cs c48) (cs c54)) (appendSafe (cs c61) (cs c67))) (appendSafe (appendSafe (cs c75) (cs c82)) (appendSafe (cs c89) (cs c96))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c102) (cs c109)) (appendSafe (cs c117) (cs c123))) (appendSafe (appendSafe (cs c130) (cs c137)) (appendSafe (cs c145) (cs c152)))) (appendSafe (appendSafe (appendSafe (cs c160) (cs c168)) (appendSafe (cs c176) (cs c184))) (appendSafe (appendSafe (cs c191) (cs c196)) (appendSafe (cs c201) (cs c206)))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c211) (appendSafe (cs c216) (cs c221))) (appendSafe (appendSafe (cs c226) (cs c231)) (appendSafe (cs c236) (cs c243)))) (appendSafe (appendSafe (appendSafe (cs c251) (cs c258)) (appendSafe (cs c266) (cs c273))) (appendSafe (appendSafe (cs c280) (cs c287)) (appendSafe (cs c295) (cs c302))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c310) (cs c317)) (appendSafe (cs c325) (cs c332))) (appendSafe (appendSafe (cs c340) (cs c348)) (appendSafe (cs c356) (cs c363)))) (appendSafe (appendSafe (appendSafe (cs c371) (cs c378)) (appendSafe (cs c385) (cs c392))) (appendSafe (appendSafe (cs c399) (cs c407)) (appendSafe (cs c414) (cs c421)))))))
end Cpd2
namespace Cpd1
def R := chunk book pd1 pd2
theorem cs {i n : Nat} {rs : List Nat} (ok : R i n rs = true) : SafeN pd1 i n := chunkSafe Cpd2.safe ok
theorem c0 : R 0 8 [0xc2308c2b08c2b08c6b05c2305c230ac231ac1708c170cca713c4f08c2b08c170cc1708c170ac5f0ac1705c4c07c4c0601404c5c03c4c0200400,0x305c170dc1704c1316c1f05c1f05c1708c1f05c1708c3705c1707c1707c1705c1f05c1708c171ac1f13c1f13c1708c1304c1f06c1f05c1708c1f05c1708c1f0dc1f05c130ac3717c370ac1f05c1f05c1f05c1f05c1c0dc1c0c02c0ac3409c1c08,0xc2308c5f08c2b08c6b05c2317c2317c231ac4f08c1708c6b17c5f14c2b08c1708c7314c1715c5f17c1705c5c12c5c110400fc5c0e02002c4c00,0xc2308c5f08c4f08c1708c1741c5317c231ac4f08c6b05c231ac5f08c2b08c1708c7314c5715c5f17c1713c5c16c5c1505013cb40e02403c5c00,0xc2308c2308d5b0ac2315c2317c230ac230ac231ac3308c6b17c5f08c2b08c330cc5314c5715c5f0ac2b15c5c19c5c18ca413cb40f0280405c00,0x304c1304c2304c2304c1314c2b04c1b04c1313c1308c1308c1308c531ac2b04c2b06c7f04c1314c1313c5b13c1308c1308c1314c2b0ac1b1fc1b15c130cc2b04c1304c1317c1308c2709c1313c2b21c1305c1b05c581bc581ac7014c581002c05,0xc3713c5317c5f0ac4f07c4f07c4f14c530ac7f07c1707c4f1ac2b0dc1f20c1f0dc1f07c1f0acaf07c2b2dcc81c06818cd015cc81103006c4c00,0xc3713c4f0ac4f0ac4f13c1f13c4f07c4f14c530ac7f07c1707c4f0ac3707c830dc532bc1f07c1f0ac1f07cc81c06c19cd016cc81203407c4c00] = true := by decide +kernel
theorem c8 : R 8 8 [0xc6b1acaf1acaf1a0a32dc6827c6b2bc6826caf1acb729097130931acac23cdc2208420cb72bc5c1fd201ec4b12c4b12c4b12cdb24c8f2a07710,0x305c170dc1720c5840c1f05c1c3fc171ac1c3ec171ac37050f707c1707c143cc1f2dc171a0ec3ac1f130e438c171ac8037c1c36c1c35c1434c1c33c1432c1f0dc1f2dc8031c3717c3430c1f5bc1c2fc1f48c1c2e0b7280b3250af2c0ab240a72a,0xc6b1ac5f1acaf1a12c4ac6b17c6b17c6849c4f1acb71a1231711f39cac461144410f39cb442c5f1710748c6f1bc6f1bc6f1bc6319cab2ac4310,0x313c4f0dc4f1dc2854c2b13c4f1ac1f13c1f13c4f1ac3713c4f0ac4f0ac4f13ce71314f07c4f13c1f13cc852c4f29c7451c2b13c7c50c1f05c584fc4f29c2b13c372bc1c4ec1f17c372bc1f6ec1c4dc1c4cc1f5bccb10ccb0fc3f1ec63190a723,0xc6b1ac5f1ac4f1a17f1ad045ece717c685dc4f1a1732dc685bc5f1acac5a1645815f39e2056c5f1715713c6719c6719c9324c6719c9324c6310,0x317c5f14c5f14c5f17ce7171a70dc5f0dc5f0dc5f341a317c6b14c5f17c5317c5f1ac370a19f0dc5f17c3713c5f1ac5317c5066c7465c3716c7064c5f1ac3713c5317c3741c8063da462c3713c532bc3461c372dcd318cd3491832cc63180ab36,0xc6b1ad5b561d31ac6873c6b17c6b2bc6b1ac6872ca71a1c7171c31ac6b56ca46fce46ee206dc5c6c1ac6ac7b1ec7b1ecb324c7b1bcb312c3f10,0x314c5314c6b14c6b14c5089c2b1422314c5b13c531ac531ac531a21c86c2b14c2b1f21716c5084c5b1320c82c531ac5356c5081c2b2bc7c801fc7ec507dc2b14c707cc7317c507be747ac5b13c2879c58781dc761d728c3f0f18324c3f1b0af12] = true := by decide +kernel
theorem c16 : R 16 7 [0xce313cf31725338c4c93c4f32c4f3c24b612449023f32c4c8ece33ccd08dccb38e248cccb3c22f32ce08ac9725c3f1ed2719c3f1bc9712c3f10,0x313c4f13c4f0dc4f14c5f17c2b13c1f13c1f13c4f1ac3738c4f13c2b3cc4f13c2b38c4f13c1f32c4f13c5314c2b1fc1f05c1f13c4f1ac2b0dc1f20c1f13c372bc1f07c1f13c2b2bc1f13c2b2dccb28c3f1ecd319ccb1b0b312,0xce31327f3cc4f38c4c9eccb1327732c4f3c2736126c9a26732c4f38cf33426334cf097ea496ccb3ccc895ca325ca31ec6319c431bca312c4310,0x313c4f13c4f0dce313c4f14cf317c5f0ace313c4f0728713c4f0dc4f13c2b13c2b13c4f07c4f13c1f13c4f1ac5314c2b1fc1f05c1f13c4f1ac2b0dc1f20c3717c532bc1f07c1f13c2b2bc1f13c1ca0ccb251d71ecd319ccb1b0b712,0x305c170dc170bc24a5c1f05c1708c1f05c1f05c170dc1705c1f05c1f05c170cc1729c1f05c1707c1705c2ca4c1f05c170cc1f05c1b07c1705c1f05c370ac1f0dc1f0b28f07c1705c1c96c1c8c1e86d18856c1ca2c1c4dc1c2f,0x30ac2b1dc2b1dc2b0ac231dc2b1fc28abc130ac130ac770ac2b1dc2b0ac231dc2b04c24aac130ac2b0e2a70ac231dc38a8c2ca7c130ac2f05c770ac131dc1313c5f0bc2ca3c8098c808d1f06fc80a6c806313842c8031,0x308c2308c2308c230ac230ac2308c1708c1708c2308c2308c231ac2b08c2305c2305c330cc1708c230ac2b08c2305c170cc330ac2306c3304c2305c3304c130ac1705c1499c148fc14acc507dc5858c1444c1434] = true := by decide +kernel
theorem c23 : R 23 8 [0xc1705c1305c1304c5b07c1707c1707c1705c2305c6b0dc10b0c1f05c1f05c1707c1708c14afc1f13c1708c171ac1304c1f06c1308c1707c3707c1307c4f04c2b052bb07c1f05c1f05c1f05c1c9ac1c901fc7ec3459c1c45c1c35c1cad,0xc330cc3308c3308c330cc47112cb06c3306c330cc230cc330cca70cc330cc1b0cc1b0cc3306c330cc470ac3308c1b05c330cc4711c1b0cc1706c3306c130629f06d8b06c7c9bc7c91c7cb1c7c801945ac7c500d822,0x308c2308c2308c2308c2308c2308c230cc2304c2308c2308c2308c2308c2308c33112d304c2308c4705c2308c1305c2308c2308c2b11c4704c230cc2304c38a8ccca4c509cc5092c50b3c5081c5066144460dc23,0xc2308c2b08c2b08c6b05c2305c230ac231ac1708c170cca70ac2305c33052bf08c170ac170ac1705c4c9dc4cb521071c5c5bc4c480ec3a,0x30cc330cc3315c84b7c170cc170cc330cca705c3305c3329c54b4c1729c3305c3305c5b052ab05da305c4c9ec4cb62147219c5cc4c530f025,0x308c230ac230ac231ac1708c1708c2b08c170cca705c231ac2b08c170c2c308c1708c170ac1705c4c9fc4cb821c86c5c5dc4c490f426,0xc1705c3705c1304c5b07c1705c2313c3705c1707c1707c1705c1f05c1707c4f05c2305c6b04c1307c1b07c1707c1704c2307c3707c1307c4f04c2b052eb07c1f05c1f05c1f05c1ca1c1c9322073c345fc1c4ac1c3fc1cb9,0xc231ac2308c2315c2316c230ac231ac2b08c33212df17c231ac2b1ac23152cb16c230cc2b17c28abcd4a5c5cbbc5c9422474c5c691504b10028] = true := by decide +kernel
theorem c31 : R 31 7 [0xeb3a8e93a0e7398e5390e338b12387363831037f0f378dd370db368d9360d735b123572e3532e34f0f34b0f34710340cf338cd3331232f26328c93231031cc6317363131230cc230710303122ff262fb102f4bc,0x305c170dc15003fcfec1f2bc171ac1f05c1cfdc170dc14fcc1f05c1f2bc17293ecfac1f053e707c14f83dcf6c1cf5c14f4c1cf33cb073c705c1f2bc372bc1f0dc1cf03bf07db8eec4310c3f0fc3f1ec63193b4ecc43102ff26,0xc1705c3705dad0a42707c1707c1707d2305c6b0dc1748c1f05c1f05e6b4842307c1507c1f13c171ad2106dad05c1f8b41307c1707d238b40f07c370740b07c4f6b40707db8eec4310c3f0fc3f1ec6319c431b30312c4310,0x30ac2b1dc2b1d4670ac6b1dc291845d16c830ac830ac770a4571dcaf0ac6b1dc2b2045113c830a449114430ac6b1d43d0e4350cc830a42f5bc772bc831dc8313c5d023c0efc4310c3f0fc3f1ec6318c6319c431b31312,0x317c5f14c5f14c5f17c1f17c1f17c1f13c5f1ac5d22c370548707c5f07c1520c1f0547f07c4f17c6b1747b14c530747707c5b07c4f1447307c3720c4f17c1f07c1f13c1d1bcd310cd30fc3f1ecd318c431b31736cd11a,0x30ac2b08c2b08caf0ac6b08c2b2bc330ac370ac23084ab08caf0ac6b08c2b0cc5929c370a4a30849f0849b08c23504970d4930d48f08caf50caf2dc371dc370dcf310cf30fc3f1ecf318cf318c431b31b12,0x305c170cc170cc332dc1f05c1f2dc171acb52fc1f05c3305cb70cc1707c1737c1f2dc171acb52ec2b05cb70cc3307c8707cb70c4b707c3350caf2dc1f20c1f07c2b13c1f174b12bce310ce30fc3f1ece319d8710ce31031f12] = true := by decide +kernel
theorem c38 : R 38 7 [0x308c2308c6b08c6b0ac230ac2138c1708c1708c231ac231a4dd36c2b084d705c2305c3134c17084cf0acaf08c6b05cdf0c3d30ac2321c31324c530c3124c5b0ac1705c4310c3f0fc3f0fc3f1ec6319c431b32f26,0xc170553705c831653307c1707c170752f05c694a5270d52147c1f05c1f0551b07c154551143c1f13c171a509415013fc1d3e4c9314c307c3707c8307c4f204f53c4ef07c1cf1c1f48c1f37c4310c3f0fc3f0fc6319c431b333124e939,0xc330cc331ac331ac330c56d5a56721c3158c330cc6b0cca55755b0cc3155c870cc870c5531fc315354b2bc312654550c30f453d4ec8729ca53ec33214951d4338b410f2c4310c3f0fc3f0fc3f0fc6319c431033712,0xc1705c3705d431558307c1707cb705c6b07c1721c1737c1f05c1f05ca73757f07cb705c6b3757b0ac1737e315dc8729ca707c8707d4307cb750caf0743707c1cf3c1f48c1d5cd8710d870fc3f1ec6319d871bd871033b12,0x308c2308c6b08c6b08c23085ab085a70cc2168c2308c6b08c6b08c2167c2308c316659714c216458f37c212658961c231ac231ac695d5393fc230cc231443d0e414f6c4310c3f0fc6318c3f0fc6318c431b33f12,0x30ac2b08c2b08c2b1acad72c232bc2b1acad71c330ac830ac230a5c308c2b08caf0ac6b2b5bf0cc556ec530a5b708c6b1ae314f5030ac3308c531dc332dd432dc5313c756cdacf7cf310cf30fc3f1ecf319cf16bc431b34312,0xc6b1acaf1acaf1a5d737c6974c6973c6936caf1acdf293e96d5933754d4450d33cb52847d1241cf8c4310d0b25c3f1ec6319c431b3532e] = true := by decide +kernel
theorem c45 : R 45 8 [0x308c6b08c6b08c6b08c6b0ac230ac231ac1708c1708c2977c231ac172bc231ac1737c3329c2976c231ac172bc231ac1737c3329c1713c4f0ac2305c330551708c170ac170ac1705c4f10c4fa1c4f0fc3f1ec5f19c4f1b3572e,0xc4f13c3713c5317c5f0ac4f07c4f07c4f13c6b0dc1579c2b17c2b13c4f05c4f13c5314c2b1fc1f05c1f13c1578c2b0dc1f20c1f13c532bc1f07c1f13c2b37ccb10ccb0fc3f1ecd319ccb1b35b12ccb0f,0x329ca72dca57d5f17bcdf295eb29e232955b37ca748ca4fa5b965cdd5f551464d3374a52044f48420f9c4310c3f0fc3f1ec6319c431035f12,0xc331ac331ac3329c3329c330cc57215fb05c3305c330ce230cca705caf0cc6b05d230cca70ccb70cca705cdf0cca705ca737c4f13c3329c5566c1729c3305c3305c5b0545305e6b05c4f10c4f0fc4f0fc3f1ec6319c4f1036312,0xc1705c3305c330ccb707c1707cb705c6b07c170cc1737c3305c1729cdf0ac1737c330cc1f21c1f2dc3180c1f05c1f0cc1f2dc332bc1f20c1f07c2b13c1d7fce310ce30fc3f1ece319d871bce31036712,0x308c6b08c6b08c230ac230ac231ac1708c1708c2b2bc231ac172dc231ac5f17c231ac2b08c6b0ac4f13c170cca717c231ac2b08c170cc1708c170ac5f0ac1705c4f10c4f18c4f0fc3f1ec5f18c4f1b36b12,0xc172bc1708c1708c2b2bc232bc171acad83c3305c1f05c230acaf0ac4f13c3305cdf0ac172bc2308c232bc2182c1f21c1f05c3308c1f1dc332dc372dc2b13c3581c1f07cf310cf30fc3f1ecf319cf30fd871b36f12,0x31ac6b2b61f2bc6986cb7296171acaf1acdf2955984c69365c167cdd5551d35cb52a48515d20fcc4310c3f0fc3f0fc6319c431b37312] = true := by decide +kernel
theorem c53 : R 53 7 [0xc231ac231ac231ac231ac2b08c2b08c6b05c2305c230acaf08c6b05cdf0cca70562308c6b08c6b2bc2b2bc231ac1737c3329c1579c231ac2b08c170c52308c1708c170ac1705c4f10c4f0fc4f0fc3f0fc5f19c4f1b37712,0xc2b0ac230ac232bc2b1ac230acaf0cc2b0dc2b08c6b2bc230ac330ccb70dc2976c2308c870cc370ac232bc2b1ac332dc3329c3713c2989c3308c371dc370dce310ce30fc3f1ece30fcf319ce31b37b12,0xc231ac231ac218ac231ac2b2bc231ac1737c231ac2308c2b08c6b0ac231ac1708c171ac4f0ac231ac1708c170cca713c231ac2b08c170cc1708c170ac5f0ac1705c4f73c4f10c4f0fc3f1ec5f19c4f1b38736,0xc1705c3705c831664b07c1705c6b13c370561707c1707c157ac1f055d307c4f05c6991643205a30756307c170752d8f63b07c3707c8307c4f206358c62f07c1cfdc1f48c1f37c4310c3f0fc3f1ec6319c431b38b12c4310,0x308c6b08c6b08cb708c6b0acaf08c6b0564f08c6b08c2308c230ac231ac171aca705c230ac2329c1708c170cca713c231ac2b08c170cc1708c170ac5f0ac1705c4f10c4f10c4f0fc3f1ec5f19c4f1038f12,0x305c170cc170cc332dc171aca707c170cc172dc3305c1f05cdf07cb705c6b2d65b0ac1737c330cc1f21c1f2dc3195c1f05c1f0cc1f2dc332bc1f20c1f07c1f48c1d94ce310ce30fc3f1ece319d871bce31039312,0xc699ac6999c6998c6997c6b2bc6986caf1acb57e5ef17c6975cad725a5605654c4e32dcaf1745d16424fec6318c3f0fc3f1ec6318c431b39712] = true := by decide +kernel
theorem c60 : R 60 6 [0xc231ac699dc231ac219cc231ac5737c231ac599bc231ac231ac231ac2b2bc231ac2b1acaf0ccb708c6b1664b08c6b0ac231ac2b08c33215f317c231ac2b1ac231556b16c230cc2b17c2918428ffc5f18c5f10c5f0fc3f1ec5f18c431b39b12,0x30ac2b08c2b0ac6b2bc330ac830ac230acaf08c2b08caf0ac6b0cc557dc530acaf08c216ac232bc219fd415bc830ac3308c531dc332dc232bc5313c759edad00cf310cf30fc3f1ecf319cf310c431b39f12,0xc231ac231ac2b2bc231ac1737c231ac15a1c231ac2308c231a6830ac231ac1708c1708c6b0ac2187c1708c170cca713c231ac2b08c170cc1708c170ac5f0ac1705c4f0fc4f10c4f0fc3f0fc5f19c4f1b3a312,0x30ac2b08c69a0c230acaf0cc230dc2b08c2b2bc232bc2b1acada3c230ac330ccb70dc2b2bc2308c370c5370ac232bc2b1ac332dc3329c354bc29a2c3308c531dc370dce310ce30fc3f1ece310cf319ce31b3a712,0x30a69708c6b0acaf08c6b05cb708c6b0569308c6b08c6b1ac2b08c2b08c6b05c2305c230ac231ac1708c170cca713c231ac2b08c170cc1708c170ac5f0ac1705c4fa1c4f10c4f0fc3f1ec5f19c4f1b3ab12,0xc231ac6b0ac230ac231ac1708c1708c2b08c6b05caf08c170cca713c231ac2b2bc21a6c172bc231ac172dc3329c4f13c231ac2b08c170cc1708c170ac5f0ac1705c4f10c4f0fc4f10c3f1ec5f19c4f1b3af12] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, pd1 i = some t → ¬Possible full target t := by
  apply treeAfter
  exact (appendSafe (appendSafe (appendSafe (cs c0) (cs c8)) (appendSafe (cs c16) (cs c23))) (appendSafe (appendSafe (cs c31) (cs c38)) (appendSafe (cs c45) (appendSafe (cs c53) (cs c60)))))
end Cpd1
namespace Cpd0
def R := chunk book pd0 pd1
theorem cs {i n : Nat} {rs : List Nat} (ok : R i n rs = true) : SafeN pd0 i n := chunkSafe Cpd1.safe ok
theorem c0 : R 0 3 [0xc2308c2b08c2b08c6b05c2305c230ac231ac1708c170cca713c231ac2b08c170cc1708c170ac5f0ac1705c4c07c4c0601404c5c03c4c0200400,0xc6b1acaf1acaf1a07b2dc681dc6b2bc681ccaf1acb72906f13c681acac19cdc1805c16cb72bc5c15d201404c120441003c0e0340c02c0a02408,0x104400fc3e0f43c0ec3a0e4380dc360d4340cc320c4300bc2e0b42c0ac2a0a42809c260942408c2208420c4310c3f0fc3f1ec6319c431b07f12] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, pd0 i = some t → ¬Possible full target t := by
  apply treeAfter
  exact (cs c0)
end Cpd0
theorem close8u4 : ¬Possible full target (MorningSuffix.rootState 8 4) := Cpd0.safe 0 _ (by decide +kernel)
theorem close9u3 : ¬Possible full target (MorningSuffix.rootState 9 3) := Cpd0.safe 1 _ (by decide +kernel)
theorem close10u2 : ¬Possible full target (MorningSuffix.rootState 10 2) := Cpd0.safe 2 _ (by decide +kernel)
end ExactFront

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness13 : Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [3, 7]⟩, ⟨.and, [1, 9]⟩, ⟨.not, [9]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [11, 12]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [8, 13]⟩, ⟨.and, [14, 15]⟩, ⟨.not, [16]⟩, ⟨.or, [10, 17]⟩], 18⟩
theorem upper13 : HasCircuitSize 6 (fun x : Fin 6 → Bool => (15564677883427282207 : ℕ).testBit (tableIndex x)) 13 :=
  ⟨witness13, by simp [witness13, FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_127195__k13

open PEqualNP.Outside.V_meta_127195__k13 in
theorem PEqualNP.Outside.V_meta_127195__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15564677883427282207 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15564677883427282207 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t := by
  refine ⟨upper13, ?_⟩
  intro s ok
  obtain ⟨b,u,total,bm,um,run⟩ := Core.MorningSuffix.counts ok
  by_contra! short
  by_cases h8 : b ≤ 8
  · apply ExactFront.close8u4
    exact ⟨b,u,by change b ≤ 8; omega,by change u ≤ 4; omega,run⟩
  · by_cases h9 : b ≤ 9
    · apply ExactFront.close9u3
      exact ⟨b,u,by change b ≤ 9; omega,by change u ≤ 3; omega,run⟩
    · apply ExactFront.close10u2
      exact ⟨b,u,by change b ≤ 10; omega,by change u ≤ 2; omega,run⟩

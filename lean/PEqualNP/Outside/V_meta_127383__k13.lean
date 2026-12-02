import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127383__k13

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
def target : Nat := 14870867277012913216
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
def rootClique : List Nat := [12297829382473034410,17361641481138401520,18374966859414961920,18446462603027742720]
theorem rootLimits {b u : Nat} (run : TwoRun full target b u roots.toFinset) : 9 ≤ b ∧ 2 ≤ u := by
  constructor
  · by_contra! small
    have cert : Matrix.binateClique (rootState 8 u).words rootClique (rootState 8 u).bin = true := by
      change Matrix.binateClique roots rootClique 8 = true
      decide +kernel
    exact Matrix.binateClique_sound cert ⟨b,u,by change b ≤ 8; omega,by rfl,run⟩
  · have bound := checked_chain_bound (r := 0) (xs := [2, 6, 7, 39, 55, 63]) run (by decide +kernel)
    have two : successiveDrops target 0 [2, 6, 7, 39, 55, 63] = 2 := by decide +kernel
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

theorem lower11 (s : Nat) (ok : HasCircuitSize 6 (fun x : Fin 6 → Bool => target.testBit (tableIndex x)) s) : 11 ≤ s := by
  obtain ⟨b,u,total,binMin,notMin,_⟩ := counts ok
  omega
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
def edges (book : Codebook) (next : Nat → Option State) (width : Nat) : List State → Nat → Bool
  | [], _ => true
  | t :: ts, s =>
    let code := s % 1024
    let tail := s >>> 10
    if code < 512 then
      decide (next code = some t) && edges book next width ts tail
    else packedHint t (book.symbols[code-512]?.getD 0) && edges book next width ts tail
theorem edges_sound {book next width ts s} (later : ∀ i t, next i = some t → ¬Possible full target t)
    (ok : edges book next width ts s = true) : ∀ t ∈ ts, ¬Possible full target t := by
  induction ts generalizing s with
  | nil => simp
  | cons t ts ih =>
    simp only [edges] at ok
    split at ok
    · obtain ⟨found,rest⟩ := Bool.and_eq_true_iff.mp ok
      intro z hz
      rcases List.mem_cons.mp hz with rfl|tail
      · exact later _ _ (of_decide_eq_true found)
      · exact ih rest _ tail
    · obtain ⟨cut,rest⟩ := Bool.and_eq_true_iff.mp ok
      intro z hz
      rcases List.mem_cons.mp hz with rfl|tail
      · exact packedHint_sound cut
      · exact ih rest _ tail
def rowOK (book : Codebook) (next : Nat → Option State) (width : Nat) (s : State) (data : Nat) :=
  !doneAt target s && edges book next width (Fused.children s) data
theorem rowOK_sound {book next width s data} (past : ∀ i t, next i = some t → ¬Possible full target t) (ok : rowOK book next width s data = true) : ¬Possible full target s := by
  obtain ⟨fresh,steps⟩ := Bool.and_eq_true_iff.mp ok
  intro run
  rcases Fused.complete run with terminal | ⟨t,mem,r⟩
  · simp [terminal] at fresh
  · exact edges_sound past steps t mem r
end SixInputCompact
namespace SixInputCompact
open SixInputPrefix
def extras (dictionary : Array Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, v => if v == 0 then [] else dictionary[v % 512-1]?.getD 0 :: extras dictionary k (v/512)
def decodeState (dict : Array Nat) (total code : Nat) : State :=
  let u := code % 4
  let xs := wordsFor roots ((code/4) % 64) ++ extras dict 6 (code/256)
  ⟨xs.foldr insertWord [],total-u,u⟩
def SafeN (bank : Nat → Option State) (first len : Nat) :=
  ∀ i, first ≤ i → i < first+len → ∀ t, bank i = some t → ¬Possible full target t
theorem appendSafe {bank start a b} (x : SafeN bank start a) (y : SafeN bank (start+a) b) : SafeN bank start (a+b) := by
  intro i lo hi
  by_cases cut : i < start+a
  · exact x i lo cut
  · exact y i (by omega) (by omega)
theorem noNext (i : Nat) (t : State) (h : (none : Option State) = some t) : ¬Possible full target t := by contradiction
end SixInputCompact
namespace SixInputCompact
open SixInputPrefix
def fieldsAt (pages : Array Nat) (width i : Nat) :=
  let word := pages[i / 16]?.getD 0
  (word >>> (width * (i % 16))) % (2^width)
def pageBank (dict : Array Nat) (total n width : Nat) (pages : Array Nat) (i : Nat) : Option State :=
  if i < n then some (decodeState dict total (fieldsAt pages width i)) else none
def chunk (book : Codebook) (bank next : Nat → Option State) (width : Nat) : Nat → Nat → Nat → Bool
  | _, 0, _ => true
  | start, len+1, code =>
    match bank start with
    | none => false
    | some s =>
      let n := code % 2048
      let bits := code / 2048
      rowOK book next width s (bits % (2^n)) && chunk book bank next width (start+1) len (bits >>> n)
theorem chunkSafe {book bank next width len start code}
    (later : ∀ i t, next i = some t → ¬Possible full target t)
    (pass : chunk book bank next width start len code = true) : SafeN bank start len := by
  induction len generalizing start code with
  | zero => intro i lo hi; omega
  | succ n ih =>
    cases e : bank start with
    | none => simp [chunk,e] at pass
    | some t =>
       obtain ⟨ok,tail⟩ := Bool.and_eq_true_iff.mp (by simpa only [chunk,e] using pass)
       intro i lo hi z get
       by_cases eq : i=start
       · subst i
         rw [e] at get
         exact Option.some.inj get ▸ rowOK_sound later ok
       · exact ih tail _ (by omega) (by omega) _ get
theorem pageAfter {dict total n width pages} (safe : SafeN (pageBank dict total n width pages) 0 n) :
    ∀ i t, pageBank dict total n width pages i = some t → ¬Possible full target t := by
  intro i t get
  by_cases h : i<n
  · exact safe i (by omega) (by omega) _ get
  · simp [pageBank,h] at get
end SixInputCompact

end Core

open Core Core.SixInputPrefix Core.SixInputCompact
namespace ExactFront
def book : Codebook := ⟨[], #[0x7,0xb,0x43,0x23,0x83,0x13,0x103,0x27,0x4b,0x17,0x2b,0x47,0x35c5140,0x93,0x8b,0xa3,0xf,0x63,0x87,0x53,0xc3,0x143,0x379c718,0x123,0x183,0x2880040,0x203,0x1348218,0x1b,0x3cd3584,0xd3c718,0x37,0x9a6880,0x718228,0x3da6880,0x33,0x1140080,0xc7,0x6b,0x107,0x113,0x10b,0x57,0xab,0xe3,0xa7,0x1840080,0x718040,0x1c50418,0x378c32c,0x2f,0x67,0xcb,0x1550418,0x196d348,0x97,0x3cd3594,0x15,0x1840184,0x28a492c,0x19e78c0,0x718080,0x1348228,0x218490,0x418248,0x418288,0x218450,0xd3,0x1c3,0x32c9a4,0x3db6c90,0x718450,0x3cd35c4,0x4f,0x2c90418,0x828218,0x718490,0x18b,0x418228,0x1348238,0x8f,0x12b,0xd,0x29,0x379c72c,0x5b,0xb3,0x14b,0x37cd32c,0x3594518,0x15c5140,0x37cd348,0xc50418,0x89,0x25,0xeb,0x9b,0x3b,0x38c7594,0x1850418,0x840080,0x77,0x49,0x19,0x73,0x2c90440,0x92c718,0x3584140,0x718440,0x359c718,0x1140828,0x19a6880,0x92c318,0x186880,0x91,0x3de5840,0x1f,0x379c738,0x718480,0x378c318,0x3585140,0x179c718,0x109,0x51,0x111,0x31,0xd7,0x3da4828,0x1550828,0x2880050,0x378c328,0x243,0x283,0x3de78c0,0x1c50440,0xd38718,0x318228,0x3596c90,0xc38718,0x348218,0x140080,0x92d348,0x1140018,0x3584828,0xa1,0xdb,0x193,0x153,0x379c73c,0x37cd36c,0x3db6880,0x38c2880,0x79,0x35c5840,0x92c348,0x1c51584,0x1388218,0x35c5180,0x69,0x45,0x1348288,0x828288,0x2c90450,0x5975c0,0x9a78c0,0x303,0x38d3594,0x2cb75c4,0x840184,0x1d7d758,0x9a68c0,0xe7,0x37cd340,0x1148218,0x3586880,0xd2c718,0x348228,0x173c718,0xc90418,0x3da4840,0x75,0x193c718,0x318040,0x318080,0x1349840,0x55,0x3584118,0x1840018,0x2880018,0xf3,0x1d3,0x2c975c4,0x1c50490,0x718268,0x828248,0x213,0x3788228,0x1718228,0x1540080,0x1a3,0x35c5150,0x1140418,0x1c50480,0x35cd348,0x550418,0x440080,0x880040,0x38d3584,0x2cd3584,0x38c3584,0x39,0x1c53584,0x35c5148,0x2890418,0x1759c50,0x99,0x585140,0x3da5840,0x118040,0x118080,0x121]⟩
def extraWords : Array Nat := #[0x5555555555555555,0xffaaffaaffaaffaa,0x55005500550055,0xf0f00000f0f00000,0xf0fffff00000000,0xf0fffff0f0fffff,0xa0aaaaa0a0aaaaa,0xcc00cc00cc00cc00,0xa0a0a0a0a0a0a0a0,0xaaaa0000aaaa0000,0xf5f55555f5f55555,0xfff0fff0fff0fff0,0xffffff00ffffff00,0xccc0ccc0ccc0ccc0,0xffffffffffff0000,0xf0f0f0f0f0f0f0f,0xfffff0f0fffff0f0,0xc0c0c0c0c0c0c0c0,0xff00ff00ff00ff,0xffffc0c0ffffc0c0,0xffff0000ffff,0xaa00aa00aa00aa00,0xaaaaaaaa00000000,0xfffffffff0f0f0f0,0x5f5f5f5f5f5f5f5f,0x5555ffff5555ffff,0xeeeeeeeeeeeeeeee,0xffffaaaaffffaaaa,0xfafafafafafafafa,0xf0f00000f0f0,0xffffffff,0xfffafffafffafffa,0xffffffaaffffffaa,0xccc8ccc8ccc8ccc8,0x5500550055005500,0xaaffaaffaaffaaff,0xffccffccffccffcc,0xeaeaeaeaeaeaeaea,0x55555555ffffffff,0xff50ff50ff50ff50,0xcc40cc40cc40cc40,0x5050505050505050,0x5555000055550000,0xfffffffff0f00000,0xf5f50000f5f50000,0x3333333333333333,0xf0f0f0f000000000,0xffffffffff00ff00,0xffc0ffc0ffc0ffc0,0xff55ff00ff55ff00,0xffffcc00ffffcc00,0xa0aaaaa00000000,0xffff0f0fffff0f0f,0xfafaaaaafafaaaaa,0xffffffff55550000,0xff55ff55ff55ff55,0xffff000000000000,0xf5f5f5f5f5f5f5f5,0xffffffffffffff00,0xf0f05050f0f05050,0x5550555055505550,0x5555550055555500,0xa0a00000a0a00000,0xf0f50000f0f50000,0xcccc0000cccc0000,0xff000000ff000000,0xffff5555ffff5555,0xfcf0fcf0fcf0fcf0,0xaaa0aaa0aaa0aaa0,0xff000000ff,0x5555505055555050,0xf000f000f000f000,0xff00ff0000000000,0xffa0ffa0ffa0ffa0,0xffffffffcc00cc00,0xfffffffffff0fff0,0xffaaff00ffaaff00,0xf0f0000000000000,0xf5f5f0f0f5f5f0f0,0x50005000500050,0x55000000550000,0xf0f00050f0f00050,0xff0fffffff00ff00,0xf0f00000f0f0000,0xff000000ff0000,0xf000f000f000f,0xee00ee00ee00ee00,0xeeaaeeaaeeaaeeaa,0xeeeeaaaaeeeeaaaa,0xcccccc00cccccc00,0xcc44cc44cc44cc44,0xeeeaeeeaeeeaeeea,0xfffffffff5f50000,0xe0eeeee0e0eeeee,0xffffffff00550000,0xf5f55555ffffffff,0xf0affff0f0affff,0xcf0fffffcc00cc00,0xceceeeeecccccccc,0xafafafafafafafaf,0xaa00aa00aa00aa,0xaaaaffffaaaaffff,0xf0f0fffff0f0ffff,0xff00ffffff00ffff,0xcc00cccccc00cccc,0xf0f00000ffffffff,0xf0a0f0a0f0a0f0a0,0xffaa0000ffaa0000,0xffccff00ffccff00,0xf5f0f5f0f5f0f5f0,0xffff5500ffff5500,0xdd55dd55dd55dd55,0x5f5fffff5f5fffff,0xf0a00000f0a00000,0x555f555f555f555f,0xf0fffffffffffff,0x5f5fffff00000000,0xaaffaaff00000000,0xa0aaaaaaaaaaaaa,0xfffffffff0f50000,0xf0fffaf0f0fffaf,0xa5faaff0a5faaff,0xf0f00000f0f,0xaaafaaafaaafaaaf,0xaaaaafafaaaaafaf,0xaaaaaaffaaaaaaff,0xfffffafafffffafa,0xa0a0a0a000000000,0xfffffff0fffffff0,0xfff00000fff00000,0xaaaa000000000000,0xfcfcf0f0fcfcf0f0,0xaaaaa0a0aaaaa0a0,0xccccc0c0ccccc0c0,0xfffffffffffff0f0,0xaaaaaa00aaaaaa00,0xffff5050ffff5050,0xeee0eee0eee0eee0,0xeeeeee00eeeeee00,0x5f005f005f005f,0x1155115511551155,0xeeaacc00eeaacc00,0xaaaa8800aaaa8800,0xccccccc0ccccccc0,0xccccccccccc0ccc0,0x5500ff005500ff,0xeeeeeaeaeeeeeaea,0x505555505055555,0xeeeeeeaaeeeeeeaa,0xf5f5555555555555,0xa0afafa0a0afafa,0xf0f50055f0f50055,0xf5fffff0f5fffff,0xf0affaa0f0affaa,0xf0fffff0000f0f0,0xf5a05500f5a05500,0xfaffaaaafaffaaaa,0xfafaaafafafaaafa,0xf5fffff00000000,0xf0affff00000000,0x55ff55ff55ff55ff,0x333f333f333f333f,0xffffaa00ffffaa00,0xaa00aa0000000000,0xff550000ff550000,0xffffffff55005500,0x5f005f005f005f00,0x5f5f5f5fffffffff,0xf0f5f0f5f0f5f0f5,0xffff0055ffff0055,0xf5f0f5f0f5f0f5f,0x55ffff0055ffff,0xfffff000fffff,0x5500ff005500ff00,0x5555ffffffffffff,0x55555f5f55555f5f,0x555555ff555555ff,0x5555555055555550,0x5555555555555050,0xf5005500f5005500,0xf5f5f5f0f5f5f5f0,0xffffffff55555500,0x5f505f505f505f50,0x5f5f5f5f50505050,0xaafaaafaaafaaafa,0xffff0050ffff0050,0xaaffaaaaaaffaaaa,0xf0f5f0f0f0f5f0f0,0x115533ff115533ff,0x555577ff555577ff,0x5555ff005555ff00,0x5555ffff55550000,0xff0affaaff0affaa,0xafafffffaaaaaaaa,0xa0aeaea0a0aeaea,0xa0faaff0a0faaff,0xa0faaff00000000,0xf5fffff00550000,0xa5faaff00000000]
def p9u3d0 := pageBank extraWords 12 1 8 #[0xff]
def p9u3d1 := pageBank extraWords 11 18 14 #[0x47fcaff33fd6ff0bfc9ff7df95fe56f93fe4f790fe43baef607f81fa,0x37fc4ff]
def p9u3d2 := pageBank extraWords 10 106 24 #[0x1201fa002afe0215fd0213fd0210fd0210ed1a01fa0801fa2201fa022bfa1801fa0223fa7001fa022afa0213f90001fd,0x222ef6142ef6182ef62c2ef6042ef6122ef61a01fe0801fe2201fe1401fa002bfe1801fe2c01fa0401fa0023fe0038fe,0x35fe1810ee0410fe1210ee0064fe2015fd1a10ee1410ee2054ee6a10ee2c10ee0410eec810ee2015ed1a2ef6082ef6,0x1813de2c13de0413de1213fe0065fe0024fe0813de2213de1413de2655de1213de2665de4813de0810ee2210ee0054fe,0x68fe001efe0067fe0066fe1815be2c15be0415bed015be1215be2a1ebece15becc15be1a13de0813fe1413fe0055fe,0x1809ef0019fe1a1f7e081f7e221f7e141f7e181f7e2c1f7e041f7e121f7e1a15be0815be2215be1415be2c15fe0415fe,0x46fe0006fe007bfe1a0abf001afe000ef70056fe00a1fe0404ff0003fe]
def p9u3d3 := pageBank extraWords 9 118 32 #[0x4801f9000265f900c801f9100213f9045613f9000255f9e00213d9045413f9000203f9001a01fd000801fd002201fd001401f9001801fd000401f9001201f9,0x80210f9240210e9005410ed000019fd340210ed280210e9042054edd40210ed00023efa001601fa000206f9000247fa00cc01f9001c01f200023dfa100223fa,0xd001fd00021efd00ce01fd00001afd100213fd280213f9000255fd580213d9007013dd240213f9000003fd100210ed440210ed000254fd006a01fd300210ed,0x3efe000246fd00000bfe000206fd000047fe00027bfd341401ba001c01f600003dfe000256fd080801fa000823fe301201ea340215bd005615bd080215f9,0x6a02fe002003fd082015fd000006fd002046ed341410ae003410ed00201eedd40410ee002003ed342015ad582015ed082015ed34142eb608082ef630122ee6,0x1c15b6000615bd00d215b6301215ae082a1ebe000c13fd3414139e003413fd001c13d6080813de301213ce003213fd000824fe104813de001c10e6080810ee,0xa2f600007cfe000406fe000803fe001256ee001819ee00006a7e34141f3e001c1f7608081f7e00061f7d30121f6e080815be000615fd000069f600041efe,0x7efe0000057e000007fe00007dfe001446be001a1abe]
def p9u3d4 := pageBank extraWords 8 56 39 #[0x3033dba0a00842a40007e00fc80000207f90000040af20003e807e40007c00fc80044606f900209003f200b0084fe40080101fc8000000bfd006828037200007007d40040400fc80301201e9,0x10040df20001181bf4012012b7480007c15bd0001a403ea0020087be40000d0d5e80001613fd00081827f80000200ff40000b087680008e10ed00700421ca0001e843b480801087480d40401f9,0x1426fa0000384ff40040609ee80004806fd00204007da0001a80ff4020030afe000000057d0000080dfa00d0d042b4004100f7680d42003ed0000000ffa00000815f401401235c8000040bfa,0x80afc0000101fe80000601fe8000046a7e00200c3efa00401856f4000030f7e800c2a1ebd]
def p9u3d5 := pageBank extraWords 7 19 32 #[0x80a135d080e13d90048057d0004057d40061eec000407f9080205790046057d040a137c000c03fc081610e904460579900206f8040e13f8001603f900040bf9,0xa037d000e03f900d4037d]
def p9u3d6 := pageBank extraWords 6 3 32 #[0xa037c90020578000e03f8]
def p10u2d0 := pageBank extraWords 12 1 8 #[0xfe]
def p10u2d1 := pageBank extraWords 11 25 15 #[0x9fc47fa0ff0afe39fd23f867f08fe4bfc5bf817f12fe13fc77f8dff01fd,0x39fe1ffd27f987f2ffe31fc5ffa17f0dfe]
def p10u2d2 := pageBank extraWords 10 164 25 #[0x4800fe86007f42003fa4a01fd1600fe81007f40803f20223fd3800fe89007f42403fa1201f91d00fe808abf4e803fa3601f9,0xf00fea4807f4c003fa5e01fd1800fe8b807e50803fa1a01fd0400fe88807f50403fa1401fd0a00fc8e007f40457fa8601fd,0x90cfe80067f400fffc3a04ee1c0eff00083f8083bfc3a09ee0d0dff0206ff84437fc181bfe002bff0d823d80837f47201fd,0x137f18027f86013dc0080fe4204ff08827b82813fc003ffe0c04ff06027b82013fc4a09fe0204ff25027f80095fc2409ee,0x2027f0880bf80883fc040afe1c017f011aff88005fc1802fe02046f0100ff40007fa0812ee000a7f0404bd80063fc0412fe,0x40b7f0885bf9042dfc1416fe1c0b7f5185bf8302dfc7202fe0f017f010bff86005fc0417fa02367f1080bf80043fc1a02fe,0x22ff0012df81011fc0033fe0019df0402bf80089fc0044ee002c7f00163e89409fc4a0afe390b7f0785bf80149fc1a16fe,0x26ff0506bf40035fa3804be1c055f2402bf80099fc182fee0c0bff0020bf80103fc1804ee0c077b0003bf8001dec1845fe,0x1117f70885ff8010dfc2285fe11027708812f800dbfc0084fe002cff0782af92415fc600afe0041ff0682bf834157c9a0afe,0x1dff068e6f8342ffc005afe0d447f0690b783c097c3004ee00277f16011f8102ffc1a04be36027f0201bf4000dfa0087fe,0xf0c3f0785df8c02efc0027fd]
def p10u2d3 := pageBank extraWords 9 337 33 #[0x8900fe82008abe400a003fa24022ae9002d00fe8016806f488e803da00863afd183a00f6821d007e4002403f2343601f9081b00fc910d807e4606c03f26c1001f1,0x120115fc8c04807e4602403d2201201f94a0900fcca04807e4012803f2240223f9240900f4803f807f4e81003da004001fd041d00fc9d04807a4200455da28022af9,0x1400fe8809007d400c403fa082401f9002600fc9104807b4502403f2007e01fd180900f68204807e5802403f2601201e9008000fcc204807e4882403d2007e01f9,0x400200fc8c01007e4102003b2014c017d080111fe8a0088fe401bc03fa00de01bd006e00fe8037007b4000803f2014a01fd700a00fc802d807d410e003b2102401ed,0x40400fe8205007e4e00803f2e40401f91e0200fc8217807e4c00803f208d801f9420200fc8d01007e4101003f2440401f9044100fc82008afe6180803f208d601f9,0x184500fc8022807e400047bfa0096017d080800fe8019807f400cc037a201401f9004400fe8022007b4016003f2000070fd4a0400fea505007e4505803f2004201fd,0x4f00fe8027807b400f003fa007801ed000a00fc8d21806f6402803f2009801fd182f00f68c0b807e4020803fa010201fd180400f68c07007d4003803fa001c01f5,0x5900fc8d05006f478280373241401f9600a00fc8041807e4682803f2341401b99a0a00fc8026807e4e010037a701401b9003700be84008aef450045772006401fd,0x4e00feac02005f4205c03f2340801bd000b027e8005807f4000017fa010e01fd222f00f6910b807e4021803fa450a01f9000123fe9102007b401b403fa010801fd,0x1b077b000215ff8206c11ec08081bfa001b01fc8f0c005f4785c02f2c02e0179003b00fe8d1c806f4685c03f200b401fd1a8800fc80008fbf47810037a600801ed,0x250cfe8001067f400654ffa002419ed00191576800e81bb4e074095c000022f6041d02771c01077e8007407fa003a19ed000045ff000d96bd8006c0dfa00008afe,0x901fe8006027b8002519fa00008cfd101204f30018827b8602433da009419fd00300cfe800c067b4010833fa002219ed000a0cfe8006067f4003033da001019fd,0x310277000003bd8101025dc002802fe0408096b000900ff400104ddc004c08f60002137d00002a3f4002435fa000071fd004c04f70c0702798003813cc00043ffe,0x1101fe802080ff4002807fa003803fd000328fe805500ff4003007fa001003dd003801ee8001943f402a407fa004803f900120376800a012b8202025cc002808f6,0x2117b0c01013b800081dec080808de006c01fe801080ff4101007fa00d603fd002001fe801c80ff4003c07fa005e03fd001801fe800b80fe4003407fa000803fd,0x30020277000113bf9600808fc080817fa4202025f0d01012f810d809f4080806fd0002037e9101013b80008b3f400041afd3802025f00011cbf8000957fa800404ee,0x4407730000237f401611bf2004a06fd00250d7e8d0205af800580dfa00da16de00160d7e8c0205bb800382dec3c30027e1e020bbd000109fe4000959fa3c0404be,0x487b000601bb40000b9fc005e0ee6000e0bfb000203b9801701dec001c45f6000c39fe80001cff400200dfa00668fbe004b053f001982af800011dfc00101afd,0x497e8d0506af4013435fa001e1abd00490d7e801806bf4003435fa001a1abd001a15de800d2bbf400700d7a00381abd00480d7e8000247d800304ffa0000adfd,0x17037e8000017f400180afa0000057d000d035e800307bb400180ffa000007fd001113fe800024ff8004561fa002206ed000057fe801d82af80034157c001492fd,0x3013be801d85df800344ffa000095fe000d58fe8f0c010b80000e9fa3c08173e000413fe8002253f400b00cfa0008057d0036037e800201ff4003c0d7a003006ed,0x1e277d]
def p10u2d4 := pageBank extraWords 8 293 41 #[0xb16de801116806b400000017fa00305a01ad00740e00f280001d0f7b40010b403f200085a01b90086021d7c800c04807a400022c03f2006cb401f100008a00fc801b07007c440d82003e200003670f1,0xdc0900f49012048078401882403d200003a0bed00002200fa841d02007a400002c55da1010022ae901120200fc802802007b401402803f200005201f500042800ec802804807a402e8b4027a013c5a01ad,0x8081200f4801401007e420404803a200104c01e9004c0800f8800e04807940010fc03f200240247e9006e0900bc803204807e402782403d201301201e9301c0900f0800e04807840048047bd200fc0223f9,0x80040400f4800211007c4c0101003d200081c01f108080800ec80000588ff4037828037200080801f900b60a00f880022d8074400002c25da00500801ad10101200f2801404007d401881003da00001c01f5,0x60040400f4800227007e6c0101002f308080801b934040400dc800205813e400102c03f20000040bf944040400f4803701005e4202004577200086401d900044f00f480021e007e40010f003d20008e401f9,0x1c1700f88004070079402e03803e200388a01f100000b047e803347806e402582802f200cc1401b900008e00fc804407007940001c015f200004a0bfd00000205feb80202006e4f0c00802f278080801b9,0x1c05de803702004f400002c577a00dc14013900640400de803205006e400002c79da0000863ebd001a3c00d6800d05006e400024403ea00012001f5000000597e80000602fb400017003f200bc1c01e5,0x9500fc80005b005f40002d403da786008012d0000004b7e9e040b804e40000b016fa00001e0bbd00001805f680000682ef400002d69fa000000b3fd00009300fc80000882fb401d82803720028023eb9,0x310cf6800014067b40000740ada00000097ed00001d03f6801c0e81ab40010740dda00740803ed00381d01fc80000d815f4000000bdfa0000ae06fd003608037a80020d81be400206c07f200ec2e0179,0x1401fe80080900f540000980dda00104c08e600002601fc8000001d5f40000000ffa00000471fd00003f01fe8000002e3b400013033da00301c19e500000e0cf280000cadfb400003033da00202419e5,0xb901fc80002000ff4000100077a0000ec037900082401fc800009015b40000480fda00002806ad0010120372801402022980000c40dda00082406ed002802025704040404b1800a00811ac00102403ed,0x5901fc801c0200ef400017c06fa00100651bd00003201ee80005e00fb40002ec07f20000a403fd00005201f6800c0200fb400003807ea00101003dd00005b01ea800401943b40002e807fa00005003dd,0x7201fe80200200fb400008807ea003c30037d001e1701bc800f0200ef400c01007da00009c03fd00580401be80040b80fe4006810077a00d80803f900009801fe80040300ff000001807f800440803ed,0x24d7e80020307bb40000080ffa00080c07f900000203fc80110101bb400e0080d7a00000499fd004002037680020208b980060080dda0008080ee6000408036e80210200ef400000931fa00080c03fc,0x23a7e9e020205ce80010104ff200080894f9005802033e800202015f40010d80df200080807f9001e02035e80180101bb400105c0df200000405fd00040602be800001015f40108080d7a00340406bd,0xe13fa80000701b94000038e7ea000010057d00000803fe800019afaf40000017bfa0000961a7d0000330d5e800012815f40000940ffa00002c057d001a16035e800c0b01bb40020382dcc003c042779,0x1803f68000000d3f40000340f7a00018207fd00001102b680000881fb4000001817a0000761abd00001a5fde80001b868f40000c8357a00001a1abd00001c029e80000e01ef40000300ada00001807ed,0x3602be80001601df400000137da003c30062d001e17031e80000b815f400003c0a7a0000a6057d00001802b68000028d1f40003080afa00001a053d0000050f3680000281df400001c3dda00001e07bd,0x76277d0000003bfe800f0209cf4000000c1fa000000057d]
def p10u2d5 := pageBank extraWords 7 172 46 #[0x8260400784000013801f9000020e82fa400008162ae9000001402fb4000105201e50002905007c4010a00801c9000021480744000a41201e1000002e82cf4000b41c01a500000168f6b42e8085a013900002058b6e400000040bf9,0x2058aee4010c808019900002058f3a400080040be900404110078400030040be9004040700784000081608d9000000a02eb40002c1012e502804040069400000620bed000020584ba40a0080801a98080809007040a0081001d1,0x1b0300fe00003c300b2d000001b82cf400000640bbd000001e0fab400000160ee50001c0102ee4000000496f90002c0102de40003c040bb9000180102fa400084040bb90000d0102ee400000169cf9000110102fa41b808080139,0x30fb4000981006e500000011d5f4000000407f9000003880ff0000005219e50001c0e814b4000003897ad000020e815b4000083a07e90001d0300fb000000ae057d0001b04015d400000105ef5000020d815e400000045ef9,0xa01eb400020240565000080901f94000501006a50000018815b4000006207ed0000209015b4000082407e9000140101ab4010202406c5028020202218000480c03ec000140200eb4020202403c5000140400f54000004c056d,0x3c80ff000278a403e9000523c80fb0000300c03ec000040700f94000200c03dc0000601943b0000a00803cd000001480f5400000c203fc000782000cf4002748003b9000403080ef000010ec0379000240300fe00000028052d,0x180300fb00005c0c03f8000000280ff0000180a037c000000280df0000340c03bc000060187bb0000000e03fc000060380fe0000000e03f8000004c80ff0000440c03ec0001c0300ef00017c08033d0000601946f0000c808039d,0x20701b940000810055d000020401f64000080a037c000210300ef0000080e03f8000200300fb0000104403e5000003a00ff0078102e0339000004d00ff0000b00c037c000040280df0000d80c03f8000040380fe00003c0c03bc,0x20387ba40003c0407b9000180101fa4000000434f9000210101ee4000340407b90001101015b4000440407e90001c01014f4000700407b9000000127df40008004056d000200101fa4000084406e50000c01015b4000300407e9,0x11dfe4078080827390000001183e40000004057d000021b015e4000b004077901e020b818e4000082e05790000f01014f400008a6055d0001801015b4000080a34790002101014f40003404053d0000202879b4000080a0779,0x7980f4000001e9b2d00000298d1f400000c605750000f0c01cb4000001e343d000000701594000001c07e50000000189f4000342c053d0000c0b015b4000382c06e5]
def p10u2d6 := pageBank extraWords 6 95 49 #[0x1b313a80001b0280de00000017807f0000000167af800006e02059c8000020588b840000102c1dc20000501608a50000280205d480040b0404b06802020200302000000027af80000000b14f28000021402f24002020a40382000174040b39,0x280803d280001401014b40000a0080f520010202405450008101203e08028020401a140000901406d80000480e03e80000280601d60010120300f1001402020070a0000981005650000007501be0000000380fe00000e81406d80000740e03e8,0x1c0601f20000080280d700000401c07b000001406506c00000e0328740000280300f30000020a4078a00000140037c0000f061019e0000405000cf00004e98407700001000e03b80000ec0601bc0000240280de00000031007f0000050100525,0x3401fc00000d0380ee0000001e807f00000013e037c0000220501b60000110380fa00000e01406780000700e03b800000a03289e00005f0300cf00000380ca3700000c80c039c00013c7901f40000520380fa00000601406d80000300e03e8,0x7701fc0000000280df00001b01406f00000b00e0378003c2e06019c0000170280de000007814067800014c0a035c0000300501b60000051a00de0000068140678000014061e6c00000a0701bc0000070187ba00000781c07700000600e03e8,0x2998dd4000070580aca00003c0460390000046302b880000f010d0e4000010880aca0000084407e10000040e02b28000020701f8400000008c4ba0000840a033c0000420701dc0000200280db00001001c07d00000880c03e4]
def p10u2d7 := pageBank extraWords 5 24 40 #[0x380e03e00000c4035c00a00a034c00a00e03c800a40c03c401e00e033800018a0378a008100505a00810078100500a032c00500e03a840480a034440480e03c0a0200c0384a00816088100081629c1,0x880a036400880e03e0018c0a0370003c68033800018e037800018c033c017c0e033800380a0364]
def p10u2d8 := pageBank extraWords 4 4 40 #[0xa40a034400a40e03c0a0200a0304a0200e0380]
namespace Cp9u3d6
def R := chunk book p9u3d6 (fun _ => none) 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d6 i n := chunkSafe noNext ok
theorem c0 : R 0 3 0x0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d6 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (cs c0)
end Cp9u3d6
namespace Cp9u3d5
def R := chunk book p9u3d5 p9u3d6 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d5 i n := chunkSafe Cp9u3d6.safe ok
theorem c0 : R 0 4 0x10140000a00005000 = true := by decide +kernel
theorem c4 : R 4 4 0x402028010000500040300c0000828 = true := by decide +kernel
theorem c8 : R 8 4 0xa8060102900c030081e = true := by decide +kernel
theorem c12 : R 12 4 0x2008000a000806058080105100c020101e = true := by decide +kernel
theorem c16 : R 16 3 0x40b0281400100c020101e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (cs c0) (cs c4)) (appendSafe (cs c8) (appendSafe (cs c12) (cs c16))))
end Cp9u3d5
namespace Cp9u3d4
def R := chunk book p9u3d4 p9u3d5 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d4 i n := chunkSafe Cp9u3d5.safe ok
theorem c0 : R 0 4 0x20080202802008020080028405014010140101401004030040902409024050040503c0100c010140f0040500c0443a0580200802000001e40100401004010040f014010040100078 = true := by decide +kernel
theorem c4 : R 4 4 0x20381200802008140308d0040302407004010040300c0b010020108280e0180401806000790140500407014010240f0040701c0502c01018010140104c010040b01c03014070110e = true := by decide +kernel
theorem c8 : R 8 4 0x201806088060182a01806058360181601822018060a806010120281601806088060584e018160182a058120580604810be405004010140501c0100401004070240101401004050040101403008dc80a038020080a008020180e0080e0080a008020280203806011910080900c0301c0001846 = true := by decide +kernel
theorem c12 : R 12 4 0x20180601806018060a806018160180201800464010040100401004010085080e0380a11802008120080a008020380e0081600806108020180203806018047d40501c050040501c01024030040501c0701c0101401014030040500c070040001104 = true := by decide +kernel
theorem c16 : R 16 4 0x2028060280602806018160180a04812048120180a0580a0580a0582a01816028160a21d00c0100c0500c0100c050240100c0b0040300c0502c030140a3220080601802000141e4010040100028 = true := by decide +kernel
theorem c20 : R 20 4 0x7008030181440700c0302c030000c11a0280a0080e028060482a0080e0280e008000580e0080203816028160080a0280c8240500403014030040301405014010240502c0100c030140b00c05028dc = true := by decide +kernel
theorem c24 : R 24 4 0x2038020380205802008060080e0580e05802008060080203806031a500c0300c000a201806018060580601802018003240100c0901c010046300c0302c0501078 = true := by decide +kernel
theorem c28 : R 28 4 0x260180601802050790081100c0301c020f2018020180200802008020180601806008060112d00c0100c050540501c0100c030040101421024030040100c030140b00c05028fa = true := by decide +kernel
theorem c32 : R 32 4 0x20280e028020280e0080a018020280c0a80e0080a0080a0180202806031cd0240500c030241102c0d06c030240502012044050240300c090440b0242700c0500c0902c0902409024080395e8060080200802018020180600806010f16343200c620500b1a846 = true := by decide +kernel
theorem c36 : R 36 4 0xc80601806000280608d004010040100401004030040a19205816018040b06502c0102c0205832 = true := by decide +kernel
theorem c40 : R 40 4 0x80605806018060107900c0100c000a00b0180a40300c1100c030540300c0b00c1102c030440300c1500c030201902c0300c1100c0b00c1102c030540b0240b00c090217c = true := by decide +kernel
theorem c44 : R 44 4 0x20080205826058160581603836018020580209816058000f80205816058160580e13806058060403605814072bd004090001d004030140500c060106e03e00802008000e0790201b00c0b0140001846 = true := by decide +kernel
theorem c48 : R 48 4 0x20581603816010401e40102c01004030083c816018060102c1940b02c0302828 = true := by decide +kernel
theorem c52 : R 52 4 0x201806190480f86e1e026200b5104320881d0dc6a0004604a058141180601079004011e02122c7e064831705a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (cs c0) (appendSafe (cs c4) (cs c8))) (appendSafe (appendSafe (cs c12) (cs c16)) (appendSafe (cs c20) (cs c24)))) (appendSafe (appendSafe (cs c28) (appendSafe (cs c32) (cs c36))) (appendSafe (appendSafe (cs c40) (cs c44)) (appendSafe (cs c48) (cs c52)))))
end Cp9u3d4
namespace Cp9u3d3
def R := chunk book p9u3d3 p9u3d4 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d3 i n := chunkSafe Cp9u3d4.safe ok
theorem c0 : R 0 4 0x2008020b8020080200802008020b8020980a038020000e00802008020183a0382600802008020081e008260280e008020082e0082e048020081e0081e0280a038260942501c05014050040500407014050040100c0101408014070140507c010140f014090640101c13014070340d0340d0140101001004030040503c0101403011ea8160581609816098160581a0480e0580e0d8160582605826058140181203816038160682e0681e0381e05826038360f80e0680e0f8160383605836068160681a0380e0d43900401004010040103c010040105c0104c0901401004010040f0040100417004130240100400004010040103c010940d0140105c0100c11024170040f0040f00c090241705a26 = true := by decide +kernel
theorem c4 : R 4 4 0x20380e0380e068120280e0283e0380a0a80e0980e030160480a0380a0380a0a80e0980a0680a1480e0283e0384a038361281a0381a0681a0881a0b80a0283e0282a0281d0e40701c0701c0101c01024050140701c0508c0101c1301c050b40101c1301c07024070040401c0100c0101c1301c0b01c0b0040100c010040700c0675a0480a0480e0484604802048020480a03802008120b8060683a0080a0280e040060c80a04802008120b806048220080a038020482e0480e138060282a0481004802048060444d01c050140500405004070140901c05014230040503c05024450040704c0501c0100403004050240901c010140f004030040503c0101403011c2 = true := by decide +kernel
theorem c8 : R 8 4 0x81600802058060582a058060080205806058160180200816058120081600826018160a816018160a81601816018160180a028160582a018060739900c1500c0300c0300c0300c0500c0b0540304c0308403084030740300c030840b00c1500c0300c030140700c130840300c0b00c0b0540305c0b0140b0540303c150fc0b0540507a3a8020080210802108020080200802128020180e00842008420080200802008020180e00842008420084a10926008420284a148020080200806038020084a0280a0284a00849134010040b02c0302c030040102c0b00c0b00c010040b02c0d0040b0041300c0b0740302c0b00c0b00c0b00c0d0240b02c1102c0b051a4 = true := by decide +kernel
theorem c12 : R 12 4 0x80e0380e0381a0480a0380a118562c80e0980a0380e0301e0480a0380a078223280e0980a0380a0680a1480e0283e0d80a0388e0781a0381a0b83a3280e0981a0680a0780a0f80a0280a0f83d3140701c0701c090140501c0507c070141501c1301c070240501407014070141501c130140d01407014230740701c1b07c0901c09024050440905c050141f014150140f07c3f0141f07a4480200802008020b802008020081e0081e0480a008020082e00802008020780207812008020080200802078020781a02802008020b82e018120b82e0082e0081e018120482e0846100c010040300c0300c1500c010040100c2100c0302c0302c1d0040100c01084030042100c010840300c630040302c0302c110040300c0a0340302c150040304c030000b02226 = true := by decide +kernel
theorem c16 : R 16 4 0x20082e008020080200802008020b84a258020980a038020080212802008020082e1280603826078020080200802078020980a03802008020b82e328020981200802078020780a0280a0b8292c401004010040103c010040101401004010040f0040100403004010040100409024010040f00c0103c03014111d4110cc1d2a4111c4111d805061cc80a0080e0080a008060080e038020080a01802028260180e048ea04866068c6048e2048ee0483204024a54070040100403014750cc631c0111dc180388c = true := by decide +kernel
theorem c20 : R 20 4 0x203802038020382604802038060080e0981603802018060080e098060180e028ea02922028c6048e2028ee0285a02034be4050140101c050040903c0101c070240b0040701c05004130040102c0501c050247502432034630201902471024770200861a0180608806018060182a0180604806058220d02e0182601806088060182a10806018160d806058221c8060182a018040880a0582a018260182201816138060582213816048160a80607812118060b4ed0140500c0101407004030040900c090040500c010141301403004091d4092440d18c091c4091dc09114080515e = true := by decide +kernel
theorem c24 : R 24 4 0x80200802008020080200802008020b802008420080216802008420480a00802008020003a00802008021080a008020080200802008020580605814eb40100417004010040100417004210040102c03004000740100401094010840b00c010040108401084010040300c0108401084010040b004010842102c2700c1102c0884a048160481602812008160580e0580a018120681a0280a018020581203812048060080e04816088120384e008160b8120384e03806038720480e133ad004050140500c0500c05004050240100c0105c030141502c0909c03004210140300c050540b0242700c0500c053143701c030140b0140502c1500c0b0140b051fe = true := by decide +kernel
theorem c28 : R 28 4 0x201806068120681a0480601046048181081a01822068060a8060181a0681a0582206806078020681a068120381a068020681a0681a0381a0638500c0300c0300c0300c1100c210240502c0303c0300c0300c03044030840900c0b00c0f00c0300c2100c250340502c0303c03084030840b0240b04403024110440305c110241105c029120581605816058160480a038260582a0384e0581605816058120580e098160a80e13816058160481a038260583a03816038120384e058420381604822088121382e0580e1384d1840300c0300c0300c1500c030240502c1100c1300c0300c030540300c0900c0b0440304c030081f00c030240d02c1500c0f00c1100c0b024170440b0442702c0902c1500c0f0241105a44 = true := by decide +kernel
theorem c32 : R 32 4 0x8020280a0180a0180a0080a04802028020b8060282a0281014806008420281201806058060280a028120480e0180a0580a028160a8060580a05828eb4050240302403024070140500c0302c03014090340d0140501c0900c030241102c0909c030140500c0902c09014050240b0440500c170140b0540902c107aa0380a0280a02802028020380a028120480e0080a0b8020281e0181208802038260280a028020080a07806048220080810832038020281e008060080a078020280602425004050140301403014010140300c0b00c050140809c01014010940301415014080940300421014030340d0340d0140500c0502c050140502c1500c0b0140a079fe = true := by decide +kernel
theorem c36 : R 36 4 0x200802008420084200802008020084a008060380210802108020080200802008060380210802108021284249802108021284a0284a148020080200806038020084a0280a0180a0781d224010040300c0300c010040100c0300c030040100c012a40300c030042100c030740d0040302c0300c0b0440100c0300c0100c0300c0b0440100c0f034087aa0380e0380e068120280e0283e0380a0a80e0980e0305a0480a0380a0380a0a80e0980a0680a1480e028461280e038361281a0381a0681a0881a0b80a0283e0282a0281e0283e0f475024090040905c0900c0900c050240300c090440b0341b00c09014010040808c37014050040100c09044090041702c0104c090202b0140500c0902c090240b0240305c0902c1102a3a = true := by decide +kernel
theorem c40 : R 40 4 0x80a008060581a00802008023183200806058120180e050620280e0401c168101720900c010040300c0300401004032c40b00c0302c1d004010040300c030042100c03054090040300c030040300c030040300c0302c150040303c05011d680a02806028060280e0080206802018120e806058060282a0280e0280e038020180605806028120180a0580a0280a02846028160a80a02846028160a80a0283cff4010040100401004010940108401004030140100401004010840108401004030140100401084010840100403014010840105c010040902401094250241b0a409094110021c = true := by decide +kernel
theorem c44 : R 44 4 0x20380e0380e0080e0080e0380e03812038020282e008060080e098120380e0206e0380e0283e0080e0980e028460080e0980e0580e05802008060080203806033fd02409024030240301405024090040300c090440b0341b00c05004080d41901405014030241100c0b00c09044030240b024090140502c150240305c0902c110140b042128120380a04802048020480e0380a00802018020280e028120681a0280a038020482e0080e0980602822008120b812008020482e01812088020081201810f540300c1100c0300c0300c030140702c1100c1300c020cc0300c0300c0b01c130440b0441b00c0300c030140702c1500c1300c030240302c1100c170140502c1500c0f0141505a30 = true := by decide +kernel
theorem c48 : R 48 4 0x80200802008020081e0280200802008063a806198041d8065480663802a680a0c2090040501403014030140100401004050041700c05054050203900c010840500c0501c0501c050140300c0b00c0900c0502c050140502c1500c0b0140a0c9ea8160581605816058120280e098160a8362680e0d81605816058160480a038260582a03816058160681603826058420d89a03836058120480e098161080e0580a0a82a0484e12816038360d4b101c0700c0301c0702c0301c1500c070540101c33004010040501c0300c0300c070140702c1502c0304c0501c0701c0a0d40d01c0701c07019c2 = true := by decide +kernel
theorem c52 : R 52 4 0x80a0080e0080a0080600812038020280201802028260180e008020489204832068320404a048da0487604830af4090240302403014050240300c0b00c05014010040d0340d034050040100c080ec0302c030241101c0100c0902c0902405024230140b05409020130240b044050241e84a0580200802000822e864058c41107e3b8304640700401004030144917c190d83d0f43b0608c = true := by decide +kernel
theorem c56 : R 56 4 0x20280a018020280e008060080a01812028020180202826028060080200812208126981ac481014812308121d8120c2e50240900c0900c05014090140300c0b00c05024090340d01405014030241100c0b00c0904409024030240b024090140502c15024080540902c1101409089ea8020080a008020080200806a880421806588040e8065c802a780a0c1b90140500405004050040100c010240902409014010140f004030040503c010140301409174090cc0d2a40809c0918172 = true := by decide +kernel
theorem c60 : R 60 4 0x80e0080e0080e098120280201802038260580e00802018020382600806038020080a3d8081c80a318121680a1e80a1d80a0c3210140500c0500c0501c010040d004030204300c0b00c05054070040501c0501c070040300c0b00c09024030140b014050140502c150140406c0502c1501405089fe80a028020380a00812078020380e028160080c2080a00826008020580e0180a0380a048ba0486418b160408e04056048d604874cd4090140900c0900c090304501c090140100c030241102c0d06c0302403014080f83d0140501c0900c030241102c0909c030240900c0902c0901405024080640500c0f0140908c0902c100ba58 = true := by decide +kernel
theorem c64 : R 64 4 0x806018060180601802018061c8060187200806008020180600a060180603816018161c8020184201806018060080601802018020686cd740b02c0b02c0b02c0720c0720407374072e4052e4072e40b060c8816018060180601906409fe3592e1e8ee0c11902c0b02c0b02c0b02c0b02c0720c07204070dc074040531c0731c0b060e6 = true := by decide +kernel
theorem c68 : R 68 4 0x80201806018fc25a042486e1e98a0c0f100c0300c0300c0300c1d00c0d0240b0e4030840300c0300c0300c0c1240b0e403084030740300c110940302c0d00c250940300c1d0340302c3900c210340d00c250740d09c0d09a3a806108061c80601806018060180e058161c806018260184201842018720381e05826058721c8060180601816058161c8061c8060180e018160184203816058720180e0384d1340300c0300c030040100c010040300c030042100c030e4010240300c030040300c03004030040b02c0302c390040304c0902190 = true := by decide +kernel
theorem c72 : R 72 4 0x2018720180601806018060180e058161c806108060984201806018420190a0180e0584e0184210806018060181605806108260180603806058720184203816058720185a0384e0384d22401004010040100c031fc03214030dc012e400074001340b060c88020082e0080200802008020082e0084203816008002680200802008420b8020b84a03816008020080200826008420181600802008260084203802018720b80e0480e1380e1346102c0b09c0b02c0b02c0902c0709c0b01c3902c1502c0b09c0b02c0702c2701c2703c0b02c1504c0b02c0812c0702c070e40b054070240702c0709c0b0840709c0b01c3902c1101c2709a4e = true := by decide +kernel
theorem c76 : R 76 4 0x80200802009320c8642a8321b878100f1034090340d0240b008570240c1540b00c030340d024010140d01401034030340d02c0d09c03034110340d0140b00c0d0340d0340b0341102c0d040527820581619802008660581605806058042581a0609c2915500c030440300c0300c1500c030240302c110685100c1300c030440300c150840300c0b00c1102c110e40300c1500c030204f02c1500c1300c1100c0b00c1102c1109c0b0240b0540303c0811c0303a76 = true := by decide +kernel
theorem c80 : R 80 4 0x80e0480201806058922f8861b0b21e8300711901401004010040122c5f27c432741918c18232018060180601806028060582a018060180601816018160a8060180604812058060580a05806108160a806139321391e0d9d613878138e208830e640100c03004010047f0c8570dc37258230608c = true := by decide +kernel
theorem c84 : R 84 4 0x200802008420080200802008060080210802008020080201802008021080209802058020080205806048121c8921c832099d6099ba549520e830e6407004010040102c8b17d050d85b1ac630608c802008020080200826008020180205806248060c8063e8028080254802948160c2090040102c0b00c0b00c010040b02c0302c030040b0052902c0b0040d02c0709c030042102c0302c0b01c0b01c2700c0b00c0b00c0b00c090340b02c1d02c0b051fe = true := by decide +kernel
theorem c88 : R 88 4 0x205806058023c0c20c91e408660c8643c40b0040102c0b0185f00c0b00c010040b04c0b00c0b02c0b02c0706c030040b0041302c0b0005b02c0104c030042102c0b02c0702c0709c0302c0302c02174030205902c0b0540b02c140ba58802008020080600802018063d8062f8021b8026e80258802958160c1b902c010040b00c0b00c010040b4ac0302c0b01c0b01c1b00c010040b02c010140b01c2700c010840b00c0b00c0b00c0b00c0b004050140b02c1502c0b051ea = true := by decide +kernel
theorem c92 : R 92 4 0x80200802108020080200802058060080200802008020180600802108021380205802108020080601816018723c8260c82647826a9866198220c399004010040100401004170040104c010840901401004010940100417084010040f0840301401004010040104c01080610040100417004130042100c010041705c090240909c0909a3a8020080200802008020081601802008020080200806018020080200816008020080601826058061c8f2098320990a09866198660a830d74010040100427004070040102c031e4012140106401204010cc010cc0b060f0 = true := by decide +kernel
theorem c96 : R 96 4 0x20080601802008023c0ca2f8661990219830464050140502c03014070040419401004010240502c0909c03014150240500c0700c0501c0b008630340502c030140501405014050140b0540502c14149e08020080200802008020080e008020080200802008420180200802008020381600802018020180e0a8820a8660a8860891a0a8781b874d740300c03004410c8630604b1b03506078 = true := by decide +kernel
theorem c100 : R 100 4 0x2018060182201806018160181601806018060181a0681601806018220584e01816018220581205806058120d8f2288920d9320d8822e8ea08830e640300c0300c0a1a47819c8b1fc4120c5d0608c80a020ce0681202812028121380a0a812028121a8121880a048522980a0285e298120286a0286a1a86a0d86a0e86a1a812048560484e04822048120485615812048560484e0484d1d40b02c0b02c2702c0702c0302c071e4071fc071240720c091d4071240b060f0 = true := by decide +kernel
theorem c104 : R 104 4 0x20580605806008060080205816028160580e3f80e4280e3e80e1b8101d80e1b8160c21d00c0300c0300c030540300c0b00c0100c0102c4902c3302c3702d2902cc70154d02c18462008020b8020081e0084a00802008060082e00802078020080200810348020b8020082e008060082e0080204812018120e8f2249160e8fe0e0a20e9062e8e8fa40b01c0b02c0302c07554071ec071fc0720c09544073240b060c8 = true := by decide +kernel
theorem c108 : R 108 4 0x80601806018060a8060280605806018060182a01816018160180601812048160181623806058720180a0184e2084ea98366e84e1e8c23b8220c3990140700401014010040301c0102403014010140100c0702449025450347d024370246102419020125003780601806000da20864350b61b8781f8304640700c0302c0300066195041586b3f80b0608c = true := by decide +kernel
theorem c112 : R 112 4 0x20280e028020280e0080a018020280c3680e0080a0080a0180202806038122e812190ba218121b812358100c810042e501401004050140700c010040301c0500c050040500403004050244102433034190242d0246102445020145520580600806008160080a0581603aaa038be0390a0390204086038be058307840300c0300c0b00c03004030040b3240b17c0b4ac0a1340b2e40553c0b060f0 = true := by decide +kernel
theorem c116 : R 116 2 0x80e0380a11802008120180a0080a0080e0081601802108020180603806028f602832028860485a0287a0285a02034b940300c1100c030540300c0b00c1102c030440300c1500c030206f02c0300c1100c0b00c1102c030540b0240b00c090241b0c85f10c1b0dc1b0f04405c1d101f4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (appendSafe (cs c4) (cs c8))) (appendSafe (appendSafe (cs c12) (cs c16)) (appendSafe (cs c20) (cs c24)))) (appendSafe (appendSafe (appendSafe (cs c28) (cs c32)) (appendSafe (cs c36) (cs c40))) (appendSafe (appendSafe (cs c44) (cs c48)) (appendSafe (cs c52) (cs c56))))) (appendSafe (appendSafe (appendSafe (cs c60) (appendSafe (cs c64) (cs c68))) (appendSafe (appendSafe (cs c72) (cs c76)) (appendSafe (cs c80) (cs c84)))) (appendSafe (appendSafe (appendSafe (cs c88) (cs c92)) (appendSafe (cs c96) (cs c100))) (appendSafe (appendSafe (cs c104) (cs c108)) (appendSafe (cs c112) (cs c116))))))
end Cp9u3d3
namespace Cp9u3d2
def R := chunk book p9u3d2 p9u3d3 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d2 i n := chunkSafe Cp9u3d3.safe ok
theorem c0 : R 0 4 0x8160581609816098160580a0380e0580e0d8160582605826058160280e03816038160282e0582603836078aa058260381a038160388e1280a0580a0280e03836178ea488661703a17026158e2178ee178894540300c0300c030440300c030240502c1500c0f00c0300c1100c0300c0900c0b0540303c0300c0300c0d0140b054030940300c0905c1102c0902c1100c0f06c7506c320446306cc506c770c4190701a9da0a82a0a9420a89a2983a0882a1582a138ae0a8aa0a8ae0a9600c83a088280b82a1302a0a8aa0894229952088d20a8ae158c61702629828088a6288d20a8de13856138ae088b61501e158752c42308c2f07c310a42908c29164230fc29164230fc2e0300a0242908c2801c230fc290b4230fc2a0142b0bc2b0ec2e00c2b0642f1143107c300043112c310643112c2919c29164291342916258 = true := by decide +kernel
theorem c4 : R 4 4 0x2008260081e00802008020081e008020080a0080209802078020b8020980814802098020080207826008020180200802008020480e008020180207806028223a822388224883a31822388223b0120c4ed00c1100c0300c0300c0300c0501c0b0440304c110fc0300c030740300c0301c130540300c0300c0501c0b0540304c0300c0900c0b0540305c110fc050140b0540303c1b1d41b5f81718c1b1c41b1dc290b41c09a9e80200802098020780200802078020080202802008260081e008020081e0080200806008020782c1280209808118020980207826008020681a00802078060081e0180a088ea08866088e229952088e2088ec028314f40701c0701c0d0240501c0501c0508c0704c1f15407018210240501c0501c050540704c1f15405034050a40701c470940d01c0d034050540d05c1f15405014050540507c2b1d4910cc2b18c711c42b1dc2b0642a07aa8 = true := by decide +kernel
theorem c8 : R 8 4 0x2048120681206862048520681206862048220686204822068620485206812060920408e068120683a0482206836048220608a040860689e040821a86a068621a07e1a85a048560685604856068620684a0683a1807a0683a188d206836180760683a188d20683a0686206836068620686206852068620d8d2068620e036068620d8d2068620d0721c41705c4f0942505c2512c171942512c17194310a44e0dc2505c240d417194250b417190320c44f13c4f1c44f3144f0dc4f234530ac2524c2512c251542512c310943121c313143121c310da58802098020980209802008020080200802038020082e0081e0081e008260305e0082600826098020b80200802098060082600802008020381600802018020180e0a8ea0a9220a9220a962088e20a8ec068314540100417004010040103c0105c0104c170fc010040900401004170040f04c0100403074010040103c0103c0104c01000210140105c0100c110040103c0104c03054080b4030241d1d41d0c81918c1d1c41c0ac1d1d80b062bc = true := by decide +kernel
theorem c12 : R 12 4 0x80200802008020081e008020082e008260480a008020080207802008020b8020981200802000ce008020081e0084a0680a0082e00806088120b8020780207806048120b82e0e8ea0e864268c60e07a0e8ee128e2188315940300c0300c030440300c030240502c1500c0f00c0300c1100c0300c0900c0b0540303c0300c0300c090340b054030940300c0b09c0905c0b0240b0440303c0905c1706c4106c330647d0683b06c6d0c43b07418a7a02852028520280a068120480a048520282a048520282a04852028460282e020ca06866049a6048620282e0483a188660282a1489a04836180c60282a1489a048120480a04922020c204832029ce04856020be0680a0683a0683a068360683a060ba060b604822048520484e048520485204852048521389a048520e04e048521389a048520d0b21c4050140513c050a43503409014090ac05054090ac05054090ac0507c050ac052c057034090140815405054090b4050540814c0507c0913c352a4090c4050ac090ac4e144050bc2b18c090ac31064050bc4e13c35014341343514c350643514c350c4050bc09044090ac0909c090ac090ac090ac090ac2a074090ac2a07c090ac2a12c090ac2b06438 = true := by decide +kernel
theorem c16 : R 16 4 0x80e0380e038120280a0380a0f80e0980a0380e038120280a0380a0780e0980a0380a0680a0380a1280e0d8120380a078120b8120480a0780a1180a0280e0d836158ea48866150a2188e2158c215876158314540b02c0b04c0b04c0b02c0d0240702c0706c0b02c1302c1302c0a1ac0901c0b01c0b034170340f01c0f02c1301c1b07c070340707c0b01c1b02c1b0340b0340d01c0706c2f170610cc2e03c2f1883f3142f1dc2f062a880e0380e0381a0480a0380a0380a1180e0983e2a80e030d20480a0380a0380a0a80e0983e2a80a0680a1480e0284a038360680e0681a0282a0682e0f8aa0280a0282a0283e038360d856248320c8560c85a1b8561e8561d8560c5a102c0b02c1302c1302c0b0140701c0b01c1b02c0b04c0b04c0b02c0501c0702c0702c0505c0b04c0706c0f1540b04c0706c1f01c0d01c0b01c1b02c1b0140b0140501c0706c2f104e70cc2f0642e13c2b2342f1842f0eab2 = true := by decide +kernel
theorem c20 : R 20 4 0x80e0280a02802028020380a0480e0280a118020281e028103b802038260280e0080201802028120480e0080a07802018020281e0080a0180a048ba040ea049a6068c60408e048c11d40100417004010040100401004170041301407004001cc0100401004030740704c01004010040103c0104c0501c010040105c0105c090040103c0103c050140704c130747507432154630703507477094910a418a7a018220180601806018060180a0381608806098221f806018060e80601806058360382601806018060280e0582a0182601806048060582a0182e0887e0280a0582a0181e0382609836208343185a21836168361e8521d83a0c58d01c05014050040500407014050040100c01014081c4070140507c010140f014081bc0101c13014070340d0340d0140101067004030040503c010140301409174090cc081b4352a4081040918262 = true := by decide +kernel
theorem c24 : R 24 4 0x20581605872058720581606812038360580e058161c8161c816051060480e0580e0581a0881a0a80e238161c80e0680e2388e038160d81a0680e0680e0d80e1790636902179fe178d61e92e178ee178314040b02c0b02c0b02c470240501c2702c3901c0b02c0b02c0b11c0902c0709c0b0e40702c0b028810240d01c4702c1d01c0b0241109c0702c270240b01c4702c1507c8307c811ac9d07c970c47707c6d06c18a2a0380e0380e0080e008120280a0380e028460080e0980e020fe0080e0980e0381203802020e6008060080e0980e0580e058020080600802038060380a2e8083e8083280a588101b80a3049d02405024070242302401024010240501c010040905c030341d00405014070206a1a405024010040905c03024110040501c01024170240709c0301415024081ec01024030240d1740d0c85718c0c1240c1e40d2529e = true := by decide +kernel
theorem c28 : R 28 4 0x8061c8060a80601806018060a8060280605806018720182a028460182a0588e0182a018060182a1c81601816018060180a048160181623806058060280613a861387a138da0d93a1387a308ee088313b40b02c2702c0b02c0b0140701c2702c3901c0b02c0a2140b02c070e42701c0b02c0b0140701c4702c3901c0b0240b01c2702c1101c0b0140501c4702c1507c8307c811ac9d07c970a47707c3d06c189da01806018720182a018060182a0180a01816018061c8060a806018060a80605806058060283e0182a0582a239860182a0182a1c81a0681601814408060588e0180a0184ea084e4084e1e8a28084e1e8c23b8220c53d01c0701c0702405014070141f01c390140701c0702405014070144701c39014070140d01c4711c0501c090240511c0904405024050140508c050542b20cb72042b2743125c2b1842b1ac2b06262 = true := by decide +kernel
theorem c32 : R 32 4 0x806018060180601806108060a81202816088060180601806018420182a04806058220180601806108060a8120681601816138061081604816018120882e0db020da8a1b93e0d8c20d0761898a0e8313b4392ac392ac390e4390e41d0e41f09c472ac39194393a43822c39304393a41d214392ac1f2142740c390e08821c4709c4730439234150741f0e4472ac3924c1f06c472ac1d0b41f0b41f0da588061c8061c8061c80601806018060380605806018220182a03846018720588e01872018721c806088060510a018162380601806038160580605806058060380623906238da238da239ba1392e308ee0a8314540300c1100c0300c0305403044030e41130c0900c0b00c0300c1100c150e40b00c1102c0300c0305403054030e40820c0b00c0b00c1102c030440b09c0909c0b11c030e40900c1b20c1b2046b2741b25c1b0f4951dc1d062bc = true := by decide +kernel
theorem c36 : R 36 4 0x8160581605816058120580e0582a0384e058420581605816038160582a1c816058120680e0582a0387205842038120384e0580e1c8161080e058220384e0582e0f8fe0f90a179d60f92c198e20d85a0d85945403084030540300c1500c0300c030140302c1500c030840305403044030840b05c030540300c1500c0302c030540b0543900c030108f02c0302c0502c0302c1500c27264262442740c3727c270f0311c411062948020080200802008020080212802108120280200802008020080209802108120280200802078260180a00802008260082e04802048120187204822298fc4490a2993e2792e278e22786e18831314010040108401084010040100401094010340900421004210040100401004010308f00421004210342703415004250040103c1300c0d004010940d0040d034531f88721452234530dc4f25c4f3142d06280 = true := by decide +kernel
theorem c40 : R 40 4 0x200802008020082e0080200802078020781202802008020b802008020081e0081e0480200802008020081e0081e0481a008020182208806088120b80608802078060483a2083a198323e83a1b83a3083a0c8600d53d02c1b02c1b02c0b02c1b02c2702c0b0340b01c1b02c1101c1b02c1102c1302c1b02c1b1443302c2704c8f02c1302c1301c2f02c1b01c1b03c8f02c1106c3302c3902c2702c0b0309b01c2702c1101c1b02c1102c1b02c3901c1f02c1b01c1b0789102c1d06c2d01c0d01c1b02c1101c1b02c1d01c1b02c1d01c1b02c1d01c1b06c1901c1b068990e2008420084200842008020080200802008160180210802108020b80210816138060a8021084200802108004a802058060a8020080200806018020081600816018723f8704b870458721b8264b06e388220c5150040105c0100401004010040105c010840702c0100095004010042105c0702c01004010040104c010840302c010040104c0108407004070240709c0b0441d1fc1d2143727c2525c240d42424c1b06276 = true := by decide +kernel
theorem c44 : R 44 4 0x2008260081e008020780200802078020080202802008260081e0081e0b8020b8020980608802078020081e0081e0081e00802018020780200802008084f802008060a8020180a0893208832088660c8fa0886e08878218755e40300c03084030540300c0300c0500c0b0540300c2100c1500c0300c0302c0302c1500c030541028c0308405094030540b0543900c030340d02c1500c1502c0502c0303c0b0540309c9909c8f09c2d144eb09c3c1047104418b1a01806068120681a0480601142048184f81a01822068060a8060181a0582206806078020681a028160381a068020681a0681a0381a0686a4c136478684e86a1686a1e8681f44d02c0b02c0b02c0b0240501c2702c2101c0b0540b02c0b02c0902c0709c0b0840702c1502c0b0240d01c1302c2501c0b054070240704c0b0840709c0b0241702c1102c110441f1fc1f2143727c1f25c300f41f0dc1b062b2 = true := by decide +kernel
theorem c48 : R 48 4 0x80a0281a04812028120b8622580a10812028120214a0481202812108367480a10812028120281a0281a0983a7480a1081a0681a02812098121481204812148120482208862458860c8fa4f8624e8620c862318560c55100c030440300c0304403084111940300c0900c0b00c0f00c030440300c0b00c1102c2700c0f00c2100c2100c03020a102c0303c03084030840b09c0905c0303c1502c0902c1100c0b00c1706c7f06c330dc9f06c3706c961247107418b92018420182a018060180601806028060582a01806108060a806088061080a0b8060a8160a84e0180601806058060582a0182a0180602812058060580a058060582a0184e4c84e1684e478363e84e1e08e388220c53d00c0300c0300c030540300c0900c0b0440304c0300c03054030540300c0b00c0300c1500c030240d02c1500c1300c1100c0b00c1100c0f0540b0240b0540303c0b0440305c1b1041b23c5110c1b0b41b0f0450ec1d062b2 = true := by decide +kernel
theorem c52 : R 52 4 0x80200826008020080200802008260084201802008020080200842098060a8020080200802008260084201802008020082600842038160181201872058220a9160a8be0793e0793a128c6078860c8313b4030e40300c0300c0300c0301c0b02c3900c2100c3900c0300c1300c1500c0b0841300c0300c0302c0302c3900c2100c0301c0b02c3900c210e46502c0902c3900c1711c8b11d830549f0549d18c6309c190e442a7a00802008020980200802008020980210806008020082600802008020082600842018020082600802108260182a0080200802098021080e05806068061c80e1382a4582a0c81e4f81e4e89e3181e3e8320c51500c0300c0300c0300c1d00c0b0140b0e4030840300c0300c0300c0b0140b0e4030840300c0300c0b0140b0e4030840300c1d0240902c3900c2107465024110445122c430645327c532745318c2b0645213a8a = true := by decide +kernel
theorem c56 : R 56 4 0x80e0380e038120280a0380a0f80e0282a038260380e0480a0280e0280e0282a038260281a0280e0283e0383e038360f812038120480a088120b80a0283e0282a0281e0f87e158820c866158861891a158c21503a178895940701c0701c0d0240501c0508c2b1640704c0501c07018a70240501c0503c111940704c0501c05034050a4070141f06c0506c0706c0d01c0d044251940704c0d034050540507c050142b124190642b10c2d0dc2b0f42b0642a07ad0802008420080210802108021084232802008020080600802108420080200802108061c8020084200802008420187200802108021080209802078061c80210802008160180452872458722f8264f826218264e8c6318320c5790042100421004010042100401004010040300401084010840105c010840306c010840108421004010040100c01004010041300403004010040b00c030243922c3906439064131f4132746318c1d06276 = true := by decide +kernel
theorem c60 : R 60 4 0x20080200842008420084200802008020080600802108021080210802008020080201802008421015e008420084a00842058421c8020084200156008161080210802008160181a06872248720c8723e8267582680952548a60c58d00401004010040100401004250042100c05004010040100401004130042100c050040100401004130042100c050040100413004170240900c1d0241b0241b0a453124430644f27c4f2744e1444f10c2b0628a80e0380e1080e1081a0480a0380a0f80e0280e0384203840568120280e0280e0280e0684206842028420382a0283e0e81a0381a0681a0380a0283e0283e0280a0f80a0f856458320c8568285a1b856358563185e0c5510040102c0b00c0b00c010040b02c0302c030040b000ab02c0b0040d02c0104c0302c1d02c0302c0b01c2700c0b00c0b00c090340b02c1102c0b0540712407064070dc071ac34134062a24e = true := by decide +kernel
theorem c64 : R 64 4 0x80210802108021080200802008020080201802008420084200842008420082e00842058421c80210802008021080059802058420084200802008020180200802058060280a1c8f61c8861c8320986e099ba589620a831594030040100c0300c030540300401004030840300c0300c0b07401004030042100c01084030042100c03000ad00c0300c0b0440100c0302c0700c0b0540100c1300c01020a702c4902c5f02c37028b502c6a15818a7a05802008160181601802008145980605816038360180200816058020281600826018160a8160181601816018160180a028160582a018060780e3d80e2f80e1b80e358102a80c5847500c1500c0300c0300c0300c0500c0b0540304c0308403084030740300c030840b06c0300c0300c030140700c130840300c0b00c0b0540305c0b0140b0540303c150fc0b0540508c27104270642710c1b234270f05205415062c6 = true := by decide +kernel
theorem c68 : R 68 4 0x200802008020b8020080200802128021080e058020017200802008020082600842018160084a008021084a0383e008020080209802108060080e0680e1380e0d8a63c8320c89e4289e4089e1989e198360c51502c0b02c1b02c0b02c0d02c0702c1101c2702c2102c0b02c0b030b701c0b044070e40b0840b02c0707c0b02c210e4070340702c070e40b0840702c1d01c2702c250bc79064190bc8f0bd850cc3306c1906c32a52008020084200842008021080200802008160180210802108020084200802008020180600842008420084a00842008420080200842058421c8020080601816018723c8260c8264782642826368661983a0c51500c0300c0300c0300c2114ca100c150240502c1d00c0300c0300c0b04c03054090140b00c0300c0b04c1d3a4030840d00c0b0740302c1300c210240902c0302411094511e41906451214512045018c310cc1d0629e = true := by decide +kernel
theorem c72 : R 72 4 0x20084200842008020084200802008020081601802108405f802108020b802108160d802108021084200802008020180600802108005c80205802108020080600816018723c826478260c8264782640866198220c53d0040100401004010040100417004210240500401004010040f04c0301401004010040104c010840d004010040104c0105c0300409024030e40909c1d51c250644f21425204250cc250cc19062628021080210802008020080200802078020280e008420084200842008420284e0382a008020082e00802078260180e00802008005b80200802078060080a028223c82c5e82e0c91e4282e4082e198320c50100c2100c1500c0300c0300c030140302c1500c030840308403054202ec030840505c030540300c0300c0501c0b0541300c0302c0302c1100c0b0140b00c0f02c1500c271e427064270641b214272dc330cc150629e = true := by decide +kernel
theorem c76 : R 76 4 0x20082600802098020980200802008020080e008020982600826008260082e008020082601822008020b802098020981c618020980e0f80209802008020080e0580200806008060382a2082a0c82a0c82a218224682a5b0be4858d00c030440300c030440300c030240302c1500c0f00c0304403044030840300c0b00c1100c0f0840300c0300c083040b0540303c0300c0b09c0302c0902c1100c0f02c1500c1706c4106c330647d0689106c6c1743b04418af200802008020082e0082600802078020081200802008020b826008260081e00802018020081e0082600802078020081206802078020980608802098020b802018020b8060483a2083a198a62183a1683a1683a360b61d565004170040100401004010040105c2512c0104c0501c0100401094010040100c11074030740704c0100401004030540104c0501c0100403044171940104c09004030540103c050141d1041d0cc1910c1d0b41d0f41d0b42809ac6 = true := by decide +kernel
theorem c80 : R 80 4 0x20084200842008020084200802008020081601802108021080210802108020b802108161083600802008020080201806008020084e008161080210802008060181601872208720c8260c82647826369a6488220c53d02c0b02c0b02c0b0240501c1b02c2101c0b0440b02c0b02c090140704c0b03c0702c1102c0b0340b01c1b02c2101c0b0240901c1302c2101c0b0242502c1d02c1d0742f5245f17c2f2142f204310cc2f0cc1b0629e80a0280a0180a038020281a008020081202816008260180a0a80e0580a0381601812048160280a0280a0280a0582a028160a8123d81221818448125b812488120c41101c0700c0301c0702c0301c1500c0705401018c7004010040501c0300c0300c0702c1502c0304c0501c0b01c0a3040d01c0701c0701c0510404314050609a21c051b40418226 = true := by decide +kernel
theorem c84 : R 84 4 0x80e0a80e0a80e0319a0680a0380a0380a0386a0e86a0880a0880e0a80a1380e0a80a1a80a1580e028461380a0386a0386a1a86a1a80a0285e0280a0280a178823ca0c65a0e459323fa0e41a0e2e85e0c50102c0b02c0b09c0b02c0d02c0706c0b0540702c0b028c902c0b0343501c2702c5301c0b02c1b02c0d0741b01c1f02c070340709c0b0440702c0d0340709c0706c2f1e44922c2f1fc2f20d4b1d42f1041b0628a806108060a80601806018060180a018160a806018420184201842018420282e0182a0582a1c806018060180a038160a8060a8060181601816088060580a05806078160a806138f213832138320d116138d8329220a8315940300c0300c1100c1d00c210746500c030340302c0305c0300c1100c2100c2100c03030c702c0305c030740302c030740b06c0304c03084030840b06c0d03c0304c2102c0d02c0302c03094511e45f17c510cc510cc51204330cc1d062e4 = true := by decide +kernel
theorem c88 : R 88 4 0x8060a806088060e8060a81214806088160d8060a806018060882a01806058060580601806018060481a05806018060584e01816018220581205806058120d9320d882289160d9320da862e8ea088313b40b028d102c0b02c0b0141506c070bc0b02c0b02c0b0240501c2702c1501c0b02c0b0340b01c1b02c1d01c0b0240901c2702c1101c0b0240901c2701c1b0bd491ec8b0bc7f0bc830c4750bc4106c189da0182a0182201806018220180601816018160180608838678060a81215806088160d8060a8060882a018061a86a0580601806088146480605806088160481601816048363c8364cb0e248364c836a08ba3a8220c53d0140503409024050240502427014150240502435024050142309c090140d0140d0340909c0d0740d034090240909c090a409024090240909c090ac7b51d091254b1fd0920d091d5091242b06262 = true := by decide +kernel
theorem c92 : R 92 4 0x20180601806018060a806018020519205172051ae0515605102020ce051a87840300c0300c0300c1500c030240502c1100c1300c0300c030540300c0900c0b0440304c03008d500c030240d02c1500c0f00c1100c0b024170440b0442702c0902c1500c0f0241105c1b1041b0c8a91f41b0dc1b1b4311c41b062d08060e80608806088060a80a148060a816138060a8060a82a0183a018060182a051a2018160182a01806018060280e058060180605806058060580a058060580a138f2138f2138f60d8fe139062e8ea0a8314540300c1d00c110540300c0b00c1d02c5100c0300c1100c1100c1500c03030cd02c0300c1d00c0b00c1d02c1b00c03044030540b06c0d07c0b09c030941c34c0b0340b00c0b034511e44922c511fc511045120c5d1d41d062bc = true := by decide +kernel
theorem c96 : R 96 4 0x20180601806018220180601812018160a80607806018060880601806058060582a0181e0184210806018060681a0181e1080601842051ae018060984205812058220181e0887e0582a041ba0d9320d91e288fa0d85a0d878368e2088317240701c0701c090140501c0501c0507c0704c0701c090140501c0501c050540704c050340501c0501c470540507c2502407024090241101c130140501415014230141f07c2b124190cc2b10c310dc2b1ac2b0ec2b062a8816008020080201198631b0561406d1043511901c0701c0703409014070141f01c050540704c07018d90240501c0501c050540704c05034050a407014230940701c1b0940d01c0d0340d0440d05c050141f014150140f0141f07c2a328c42f42b4109c2342b3fc2a03c2f062c6 = true := by decide +kernel
theorem c100 : R 100 4 0x80601806018060880601806048060582a0181e01806018220a80601806058060181e088060180601812068160a8061280601816138060182e088160481608806078160a810728364c8360c8a20c836168361e0ea388220c57900c0300c0300c01028d1028e3028b3028950288501073028e0322018060880601806018060180a038160880609806011c201806018060580e09822058220d806018060180a038160a806098060181201816088060b80a028160a8060780a0a82e0d8820d864588860d1260d87a149220d8315e401004010040103c010040101401004010040f0040100403004010040100409024010040f00c15004030141033c102fc1c2bc1028c1037870091cc = true := by decide +kernel
theorem c104 : R 104 2 0x8060a806018060180601806028060582a0182601842108060183a0180601842051c6018060984201806018060280e01826108060181601816088060b816028160a806078160a8087584e3c84e0c84e218344b84e360fa4882a0c5a100c030440300c0300c1500c030240302c11068e900c1300c030440300c150840300c0b00c1102c110e40300c1500c03020db02c1500c1300c1100c0b00c1102c1109c0b0240b0540303c0839c0303c1b1041b0c8b510c1b0dc1b0f0780ac1d06302 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (appendSafe (cs c4) (cs c8))) (appendSafe (cs c12) (appendSafe (cs c16) (cs c20)))) (appendSafe (appendSafe (cs c24) (appendSafe (cs c28) (cs c32))) (appendSafe (appendSafe (cs c36) (cs c40)) (appendSafe (cs c44) (cs c48))))) (appendSafe (appendSafe (appendSafe (cs c52) (appendSafe (cs c56) (cs c60))) (appendSafe (appendSafe (cs c64) (cs c68)) (appendSafe (cs c72) (cs c76)))) (appendSafe (appendSafe (cs c80) (appendSafe (cs c84) (cs c88))) (appendSafe (appendSafe (cs c92) (cs c96)) (appendSafe (cs c100) (cs c104))))))
end Cp9u3d2
namespace Cp9u3d1
def R := chunk book p9u3d1 p9u3d2 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d1 i n := chunkSafe Cp9u3d2.safe ok
theorem c0 : R 0 4 0x8ca3294249926328963290e2694029926320a23209c2694250094249822b8aa2590e4990c23a463f08a4286e4f9fa4b02a3885a0c34930cc3304ab1a44d164c3344c3300421003e0f4c3344c31583a0e0372b4c00d469344691644d5ec831b4811ac9d0f497184772fc18692118461783e1885214846148b21187e148b21187e170641805e148461405a1187e140561187e150521585e1504e1704a15046170421883e1803e188961803a18896148ce148b21489a148b2448b80d8640c8c40b02a448c15e43f0fc6f1544b19c670fc590fc6e0481003c670f80d0fc5a02c5b1b80801c4b1500512c4d164bf1d4910c80318c711c4bf1d801061a4 = true := by decide +kernel
theorem c4 : R 4 4 0x8ca3294249926328963290e269244b9263212849954489423211e50118458aa2590e4990c44a463c8320c91e429fa40866198320c34905415054a10544d14c1d044150ac1509c570545505457050862141d0441420c150988105455044a11487f04469054570a87d0b87b14c141e453144690546f09c2b09c570445b0a8770a87549c49064190b43749c6a06002af2328ca50926498ca258ca60898390e2498c8378c83689a508c835942608ae2a896438d0340ce91916218323e93e7e93a318c60c830d24110441d0441d1a4111341d044310441b1a41119c1d0441c1941018c1d0441b0441a1841017c1d284101745314c3016c1b15c1116c1d1a41d24c1a1641d1a41b0c41b1a41d19c1b1a41c15d252605523c2d1f5250f0171c2bc = true := by decide +kernel
theorem c8 : R 8 4 0x205816058260582605816068120381603836058160981609816051860480e0580e0581a0b81a0780e078160980e0680e0f8160388e0a81a0581a0680e038361715c5012617182170f42d0921706e170494040300c0300c0300c1500c030240502c1100c1300c0300c030540300c0900c0b0440304c03008bf00c030240d02c1500c2500c1100c0905c1102c0902c1500c0f068ad0688e1e06b06859068350c01f068bca2a511745c16e348985a89a4389a57166579445815e939464d8ac569369293643912438d243912208f2249164c8febe9062e8ea5f830d241513415134150541d044110542905427134150fc15194142ac1c2a41029c111a4151941a294151341104411050a22842715c1427c1d0541b0741a2741c26c270a4271341119c271341c264871041910854114871b01b242bc = true := by decide +kernel
theorem c12 : R 12 4 0x80209802078020080200802078020080202802008260081e0082e00826028460081e008020081e098020080600802008020080a04802008060a8020180a0816e0819e0814e0e0e2080c60807c1701d3b40300c1100c0300c0300c030140702c1100c1300c023340300c0300c0704c1100c0300c030140702c1500c1300c030240302c1100c170140502c1500c0f068b5068a42086f068510683d0a02d068ca9da00802008260081e008020081e008020080a008020980207802008020780200802018020081e0b192008260283e0081e0081e098020081a068020081e0117e0080602820598204b820638a43f8202e8201d0500553d01c0701c070240501407014070141f01c1301c070240501407014070141501c130140d0140701c470540901c09024050540905c05014050540508c2a2c0a22542a1f43012c2a0e42a09c2a31262 = true := by decide +kernel
theorem c16 : R 16 2 0x802098020980209802008020080200802038020082e0081e0081e00826038460082600826098020b80200802098046680200802008020381600802018020180e0a1760a1a60a1560a10e080a60a084190254540100417004010040103c0105c0104c170fc010040900401004170040f04c0100403004170040103c0103c0104c010040830c0105c0100c0105c0103c0104c030440909c030241c2e41c2a0841cc1c1941c3441c10030042bc = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (cs c0) (cs c4)) (appendSafe (cs c8) (appendSafe (cs c12) (cs c16))))
end Cp9u3d1
namespace Cp9u3d0
def R := chunk book p9u3d0 p9u3d1 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d0 i n := chunkSafe Cp9u3d1.safe ok
theorem c0 : R 0 1 0x43f0fc6f1544b19c670fc590fc6e0882007c670f81d0fc5a06c5b1b81805c4b1501512c4d164be048100380c0280801cbe01002001a4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (cs c0)
end Cp9u3d0
theorem close9u3 : ¬Possible full target (MorningSuffix.rootState 9 3) := Cp9u3d0.safe 0 _ (by decide +kernel)
namespace Cp10u2d8
def R := chunk book p10u2d8 (fun _ => none) 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d8 i n := chunkSafe noNext ok
theorem c0 : R 0 4 0x0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d8 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (cs c0)
end Cp10u2d8
namespace Cp10u2d7
def R := chunk book p10u2d7 p10u2d8 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d7 i n := chunkSafe Cp10u2d8.safe ok
theorem c0 : R 0 4 0x140080005000000 = true := by decide +kernel
theorem c4 : R 4 4 0x140080a0000500329014 = true := by decide +kernel
theorem c8 : R 8 4 0x30080a0000000080a = true := by decide +kernel
theorem c12 : R 12 4 0x4a4028030140100a = true := by decide +kernel
theorem c16 : R 16 4 0x0 = true := by decide +kernel
theorem c20 : R 20 4 0x2520152900a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d7 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (cs c0) (appendSafe (cs c4) (cs c8))) (appendSafe (cs c12) (appendSafe (cs c16) (cs c20))))
end Cp10u2d7
namespace Cp10u2d6
def R := chunk book p10u2d6 p10u2d7 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d6 i n := chunkSafe Cp10u2d7.safe ok
theorem c0 : R 0 4 0x800000280000a00005000 = true := by decide +kernel
theorem c4 : R 4 4 0x10140080a00405000 = true := by decide +kernel
theorem c8 : R 8 4 0x40000814 = true := by decide +kernel
theorem c12 : R 12 4 0x2520152900a94805000 = true := by decide +kernel
theorem c16 : R 16 4 0x94c05000 = true := by decide +kernel
theorem c20 : R 20 4 0x18020140f008014bc01828008054031c814 = true := by decide +kernel
theorem c24 : R 24 4 0x1c030280400e0101e0180494c0f00a01814 = true := by decide +kernel
theorem c28 : R 28 4 0x1c05403008100302801c05028044720201e = true := by decide +kernel
theorem c32 : R 32 4 0x24050120280901500c0300c020440b00046 = true := by decide +kernel
theorem c36 : R 36 4 0x28054cc02a660140500a = true := by decide +kernel
theorem c40 : R 40 4 0x3252028068160601e02c05000 = true := by decide +kernel
theorem c44 : R 44 4 0x400f028024a40701e00c0501b33814 = true := by decide +kernel
theorem c48 : R 48 4 0x100140780a = true := by decide +kernel
theorem c52 : R 52 4 0x29099c1203c0880a046399480f5211c814 = true := by decide +kernel
theorem c56 : R 56 4 0x94c05000 = true := by decide +kernel
theorem c60 : R 60 4 0x149480a00004c05000 = true := by decide +kernel
theorem c64 : R 64 4 0x9ec140293d80a = true := by decide +kernel
theorem c68 : R 68 4 0xa4720ac720a000000 = true := by decide +kernel
theorem c72 : R 72 4 0x14014000140151c80a = true := by decide +kernel
theorem c76 : R 76 4 0x0 = true := by decide +kernel
theorem c80 : R 80 4 0xb80a0580502e0b014 = true := by decide +kernel
theorem c84 : R 84 4 0x2010400a01e02a520380a000 = true := by decide +kernel
theorem c88 : R 88 4 0x8e4150280a00a804170280b00a = true := by decide +kernel
theorem c92 : R 92 3 0x47202a010151c80a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d6 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (appendSafe (cs c4) (cs c8))) (appendSafe (cs c12) (appendSafe (cs c16) (cs c20)))) (appendSafe (appendSafe (cs c24) (appendSafe (cs c28) (cs c32))) (appendSafe (cs c36) (appendSafe (cs c40) (cs c44))))) (appendSafe (appendSafe (appendSafe (cs c48) (appendSafe (cs c52) (cs c56))) (appendSafe (cs c60) (appendSafe (cs c64) (cs c68)))) (appendSafe (appendSafe (cs c72) (appendSafe (cs c76) (cs c80))) (appendSafe (cs c84) (appendSafe (cs c88) (cs c92))))))
end Cp10u2d6
namespace Cp10u2d5
def R := chunk book p10u2d5 p10u2d6 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d5 i n := chunkSafe Cp10u2d6.safe ok
theorem c0 : R 0 4 0x202802008020080a01802000b5004000001e00005000 = true := by decide +kernel
theorem c4 : R 4 4 0x20280a020060280a0280a0280a028083c4010040100401004050040b004001ba0280e0380c0080a00826038060280a0210501407004070040702c0702c0101c030140101c03018aa = true := by decide +kernel
theorem c8 : R 8 4 0x800030080f40111003064000183c80a0c8000f00201014 = true := by decide +kernel
theorem c12 : R 12 4 0x8000540100400020280000100a = true := by decide +kernel
theorem c16 : R 16 4 0x1c06029004010000a03832016050180f40a02814 = true := by decide +kernel
theorem c20 : R 20 4 0x20380e03802028260380c0801e058043c4000400d01828802220166d8000807901c010181e = true := by decide +kernel
theorem c24 : R 24 4 0x2008000a03d00812052008000903c0300a = true := by decide +kernel
theorem c28 : R 28 4 0xb9780a4bc0280040205014 = true := by decide +kernel
theorem c32 : R 32 4 0x2050140600a001004000581e = true := by decide +kernel
theorem c36 : R 36 4 0x40b4f8148069f0290280a = true := by decide +kernel
theorem c40 : R 40 4 0x80203826008020080e008002d40701c070040504c0702c0604c0702c0220800000 = true := by decide +kernel
theorem c44 : R 44 4 0x3a5e0340f40702c0702d3f02c0211a0280e0302e028020980e0180a028083c4bd00014 = true := by decide +kernel
theorem c48 : R 48 4 0x2398040f03d2f00a816390380f4bc06814 = true := by decide +kernel
theorem c52 : R 52 4 0x80639804110500800a0467d94c1005100c030281e = true := by decide +kernel
theorem c56 : R 56 4 0x4c1202900c0300c0300c0502c0b004030006e80601806018e601806020a100c03004a501832 = true := by decide +kernel
theorem c60 : R 60 4 0x80e0380e0394a5e0780a4033eca40a2018041303c0900a = true := by decide +kernel
theorem c64 : R 64 4 0x808158020005c1902b01c720b02880c15029014030141501405008291cc0300c0701082 = true := by decide +kernel
theorem c68 : R 68 4 0x1e806018041a0741708c0e0353e8360b0329c6bc0541aa3c050780c82e0b5b80c032 = true := by decide +kernel
theorem c72 : R 72 4 0x2018060a80601806018060a806018060180a0112d01c060520107a018041c8e41908c0e8360c01e = true := by decide +kernel
theorem c76 : R 76 4 0x20380e0380e038060307c1d0b500c0300c021040300c030083900c030540700029008aa07c1b80c0f40300c030284100c0300c030083502c000f88c = true := by decide +kernel
theorem c80 : R 80 4 0x27098250901440a1181408c220840f40300c1500c03014030540b00c150084100c040f40b00c0b0140b00c05010f0 = true := by decide +kernel
theorem c84 : R 84 4 0x80a028082980a0280a0280a0280a020f014024052008042703c1280a = true := by decide +kernel
theorem c88 : R 88 4 0x2018002f03c1702d2f05a0a02c0a82b9f41405215014 = true := by decide +kernel
theorem c92 : R 92 4 0x120141980a0cc320281885e1801e = true := by decide +kernel
theorem c96 : R 96 4 0xe67d0e00f4050006c078370d8340d67c0641a00a = true := by decide +kernel
theorem c100 : R 100 4 0x431080a0822007e1f0741c06a1805a0c0201587a2083c0480a0761d014 = true := by decide +kernel
theorem c104 : R 104 4 0x450ec39124370c42e12019044470b00e1182212c2287c050441080a07008014 = true := by decide +kernel
theorem c108 : R 108 4 0x253a4047100140962507e0784911c4a0fc1408821814 = true := by decide +kernel
theorem c112 : R 112 4 0x1340509a09014130055202589220828 = true := by decide +kernel
theorem c116 : R 116 4 0x1384f0282580a0480509c26014 = true := by decide +kernel
theorem c120 : R 120 4 0x5414c0a0a6288141485094c5105100c002801e = true := by decide +kernel
theorem c124 : R 124 4 0x15e01804560bc190391c8aa1702806e050b40f0a829014 = true := by decide +kernel
theorem c128 : R 128 4 0x581440a0b300c022c0a00ca01804570c4140ac18014 = true := by decide +kernel
theorem c132 : R 132 4 0x201806390e41407002a018043c03d008b22901e = true := by decide +kernel
theorem c136 : R 136 4 0x14c0507c02a018043b03c1d00a = true := by decide +kernel
theorem c140 : R 140 4 0x80042029330b42081e998400282d4021f81e = true := by decide +kernel
theorem c144 : R 144 4 0x2011500a4030088a07a058044403c2180a = true := by decide +kernel
theorem c148 : R 148 4 0x201806011684906500ca62401e8060111c0f0b5298b623028 = true := by decide +kernel
theorem c152 : R 152 4 0x2031340a0980285a12c0a40a25014 = true := by decide +kernel
theorem c156 : R 156 4 0x13c050b80285c8e60103d00c022701e = true := by decide +kernel
theorem c160 : R 160 4 0x802008020080200156008020003c3740202a011740a0bb00814 = true := by decide +kernel
theorem c164 : R 164 4 0x20080e0080e6606501407014062d4050140501404192018060a8060182a058060a8160182a018045d15e058060580a05806028087840701c0701c0101c03018ad00864 = true := by decide +kernel
theorem c168 : R 168 4 0x80a028120380a0380c5c80a0280a0280a0211900c0300c030140302c0300c030147302c0302c0502c03014023220294c5e03d0140701405018b62f405014070106e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (cs c4)) (appendSafe (cs c8) (appendSafe (cs c12) (cs c16)))) (appendSafe (appendSafe (cs c20) (cs c24)) (appendSafe (cs c28) (appendSafe (cs c32) (cs c36))))) (appendSafe (appendSafe (appendSafe (cs c40) (cs c44)) (appendSafe (cs c48) (appendSafe (cs c52) (cs c56)))) (appendSafe (appendSafe (cs c60) (appendSafe (cs c64) (cs c68))) (appendSafe (cs c72) (appendSafe (cs c76) (cs c80)))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c84) (cs c88)) (appendSafe (cs c92) (appendSafe (cs c96) (cs c100)))) (appendSafe (appendSafe (cs c104) (appendSafe (cs c108) (cs c112))) (appendSafe (cs c116) (appendSafe (cs c120) (cs c124))))) (appendSafe (appendSafe (appendSafe (cs c128) (cs c132)) (appendSafe (cs c136) (appendSafe (cs c140) (cs c144)))) (appendSafe (appendSafe (cs c148) (appendSafe (cs c152) (cs c156))) (appendSafe (cs c160) (appendSafe (cs c164) (cs c168)))))))
end Cp10u2d5
namespace Cp10u2d4
def R := chunk book p10u2d4 p10u2d5 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d4 i n := chunkSafe Cp10u2d5.safe ok
theorem c0 : R 0 4 0x80a03802028020081603802048120080a098020580a028020780e01802021e10140500405004010240101c090040503c010140502c03018be80e008160205102c0b02c0b0140701c0b01c0b02c0b0140701c0b01c0b01c0901c0b01c1702c050440b0140501c390e14a = true := by decide +kernel
theorem c4 : R 4 4 0x540100401004010040f01401004010007880e008020080603802058020080203806008144b401004070040702c0102c1302c0301878 = true := by decide +kernel
theorem c8 : R 8 4 0x80a02802028020280c04802038060380e04812048120280a0281e0080a018087d405004050180700407004010140500c010008c816008020580200802050002d4010000502c07004010140b004130040101c0502c0501c070280301c07018f0 = true := by decide +kernel
theorem c12 : R 12 4 0x8120080a040160280a0080a02006048020b8020080e028060480a02812048107d407014070040700407014070040704c07014450040702c0702c0101c030140101c030191880a028020380a00812078020380e028160080c0080a00826008020580e0180a038088740701407004070040701c04024070040704c07010070040702c0702c0101c030140101c030192c = true := by decide +kernel
theorem c16 : R 16 4 0x20481008816008260480200812048120401e04816048105a40100401004010000d0040500401024010008c80a048020480202810029e602812048020482e028060481005812048020482e04812088020081201810a540702407004070040701c0b01c0b014070040704c070144500401014030240101c0301918 = true := by decide +kernel
theorem c20 : R 20 4 0x2008020580200065004440540101011064000585a02600802008120c80023409024090040900015020130044500409024090200f0240906409024010200d004030040905c010240302154 = true := by decide +kernel
theorem c24 : R 24 4 0x20280a0080a0080a008020180204812048120080a07802018020281e0080a0180882401004000682880a0280e028060482a0280a030300b80e0580a028085540300c00040190283c = true := by decide +kernel
theorem c28 : R 28 4 0x802028020080200816018020380205802028020080e008005f40100401004010040100401024010040f0040101c010041300c070040039a00802008020080207802048020080202802008005040501c05014070040904c0b0140606c05014130140b008b4 = true := by decide +kernel
theorem c32 : R 32 4 0x20080200802008020280e0080205802001050040100401004010040f0040501c01004010040103c01014010040100401024090040103c03014470140f0395e80a008020280200802008060280a0280a0911901c010040007032 = true := by decide +kernel
theorem c36 : R 36 4 0x80a038020080a0480e008120b8020280e008161680a028020080202802001e100407004010040a0f2038020080a03802008020580e0081604802028020080202802001a5004010040f01401004010005a = true := by decide +kernel
theorem c40 : R 40 4 0x2048020403e00812008120481200812098120581204816018106440501c0501407014010140500c0902409024010140502c0501405038dc81600800000510140501c05004010240901403014050140504896 = true := by decide +kernel
theorem c44 : R 44 4 0x20004a00802000460504c2840b0040b0002500400080508120480a04046040420481200812048120481204812041690140501401014010140f0240007c07014050140102c03028be = true := by decide +kernel
theorem c48 : R 48 4 0x56008041183203800168080f80437407004440ac010002136c010006480a00806028020c80a02800140c90140500405004050040100c010240902409014010140f004030040503c01014030110e = true := by decide +kernel
theorem c52 : R 52 4 0x2038020080e0380a008020580e1380e00802008020380e008006440b02c0b02c0501c0702c0709c0b02c0b0140701c0b01c0b0140901c0b01c4705c05014050140701c2652a0280a0380a008120780e0205e0380816050138060280a03806021a501405014050040500405014010140f01409114000ac040941901c010140f01403014040bc01014030114a = true := by decide +kernel
theorem c56 : R 56 4 0x20304605062010650140501407010000f20080e008020080a0080e008160080a0180203806008005a40b00401004000003c = true := by decide +kernel
theorem c60 : R 60 4 0x20006e008001c0650040102409004000dc090040f00401004090240902409024083220080019802000681e4010040902401000330240103c010040102409024090240902409020dc = true := by decide +kernel
theorem c64 : R 64 4 0x80200816008020580602802008020580e03816058145540100401004000003c816008020581600816098160380200802008160380e058141d8146940b0040000028 = true := by decide +kernel
theorem c68 : R 68 4 0x200802000841440b0040102c0102c130004102c05004010040b01c0702c0b028c808201806000781f80c2340b02c010283d02c0b004130040b01c0702c0b028a0 = true := by decide +kernel
theorem c72 : R 72 4 0x200802008002306413c060520280c1f03a0380a050302804d0604b028481180210c18114060e4020d0300ec02098b4 = true := by decide +kernel
theorem c76 : R 76 4 0x802009760080025079004010040014032802008020009c194010040012028 = true := by decide +kernel
theorem c80 : R 80 4 0x20280c29832038140d08d00401000520a205802009760006500401004bb0040013046 = true := by decide +kernel
theorem c84 : R 84 4 0x20080200802008020082601806008020080200802018060017d0140500405004050040100c0102409024090040503c0100c010140f0040500c0441205816018160380205816018161c8160180e058060081601806091a50040b0040500032 = true := by decide +kernel
theorem c88 : R 88 4 0x80a0080a0306200802008081680a020f1004010040100c010040100401004010040023200802008020180200802008020080200800464010040100403004010040100401004010008c = true := by decide +kernel
theorem c92 : R 92 4 0x80a0280a028120080a00802028020480a0080a078020280202802001b901405014050040500405014010040503c03024110043a0cc19114050040503c0500c05010550040500c045520280a0080a0080204802048120080a07802028160281601816021a5014050040101401004030140900409014010140f004010140f0040501401000fa = true := by decide +kernel
theorem c96 : R 96 4 0x20280a0080e0080a0380200806008120480e048020281e008060080a0980202806038020024501c0701c0701c010141302c0701c05064070105502c070103501c0b008e680a03802028020080e008120480202826008160280a0081e0381601816021e102c0500405004050040100c010240902409014010140f004030040503c01014030110e = true := by decide +kernel
theorem c100 : R 100 4 0x20380e0080e0080e0080e0980e020ae0080e0580e05802028060280203806031f5004010140100401004001420280a0080a0080a008020180204812048120080a07802018020281e0080a0180882405014010140101401004030040902409024010140f004030040503c010140301104 = true := by decide +kernel
theorem c104 : R 104 4 0x8020407a67802b38002c0a100401004050040101401004001920280a0080e028020482e0080e0280a058020307600816038060280e021cd01c0101c1301c0815c07014010040101c0100096 = true := by decide +kernel
theorem c108 : R 108 4 0x20280a0380a028120780e030a6028020980e0180a038085a405024090240102401014081042d014090240102417024096cc010040905c0900c090205b0040900c0852a0480a028102d8081f0b2048060a80a05812048120480a0217d004010040100401004170040501c0100401004010040501c010040105c0102401004010140501c130494a = true := by decide +kernel
theorem c112 : R 112 4 0x80a03802028020080e0081203802028260080a0080e058060519101c0701c070040503c0501c0701c010141301c0b0184302c023220280203802008001e405004010141700401024030140301c0701c07048a0 = true := by decide +kernel
theorem c116 : R 116 4 0x80e0380e0288e028160380e030ba0380e0080a0981603096058046940501407014090b40701c0502c0611c050041302c0700c0501c0434a0280a02802058080008d01405004070040501c01004030040502407024010140f004030040504c010140301c0100122 = true := by decide +kernel
theorem c120 : R 120 4 0x20280a0080e0280a00812078020380e028160080c2880a00826008020580e0180a038088c4090140d01405024010241702409024090040025a0280a0080e0280a00812078020380a0380a058020309e028020980200816038060280e02245014050242301c0701405014070105d02406134050041301c0301407010e6 = true := by decide +kernel
theorem c124 : R 124 4 0x80e008020081603802058020080203816018144b40701c0101c010240101417004030040704c0702c0702c05004050040101c030190480e0080e0080e0081601816038160381602802028020080e0180c69405004050040500405004052ecbb01c010140f01403014041740101403010f0 = true := by decide +kernel
theorem c128 : R 128 4 0xce7b8043205018c0b3d8601783280e398142f051014090140702c0100046 = true := by decide +kernel
theorem c132 : R 132 4 0x20594c0a4090140300c09024041a4021986300c0904403024090140900c0702409020f080a0380a0080a0380a01802030c83080e0080a02806028020180e0280c7306900c0302c070003c = true := by decide +kernel
theorem c136 : R 136 4 0x20280e0280a03802028060280c368083c40300c050207300c03004050240333c03014041c405018b40de0199e01806390d8350a129c0300c001a832 = true := by decide +kernel
theorem c140 : R 140 4 0x20180601806018060a806058060180a01802018005040300c0300c030087500c0b00c0902c030008c80601822018060a80601816020e605806088060182a01806040de0580601822018160182a058120580604810af40300c1500c0300c030140302c0300c030540300c0b0187102c030840300c051cc0b00c0b0140b00c0500954 = true := by decide +kernel
theorem c144 : R 144 4 0x20180601806018060280e0582a01806018060180a018160a8060180604812058060580a23816018420282a072bd02c0302c0300c0302c05004021920180601806018060a8060181601802018004640300c0300c0300c0300c0902c0300c1501c0b004070240b00403000dc = true := by decide +kernel
theorem c148 : R 148 4 0x203816058043b06500c030540300c0300c0501c0b00c0300c0300c0500c0b00c0300c050240b00c0b0140b00c0501936806018060a806018160a80601806000f100c0300c0300c030140300c0b00c0b0040300096 = true := by decide +kernel
theorem c152 : R 152 4 0x20480e7c80e0081204ae603802048160480e0580e058105a40300c1100c030540300c0b00c1102c030440300c1500c030207b02c0300c1100c0b00c1102c030540b0240b00c090117c80a0380a0080a03802028060080a030f20380202802028060080a0180c7307b00c03008781d83c = true := by decide +kernel
theorem c156 : R 156 4 0x20380a0010e0010600800284090240502085020830240902409024090240902573024010240834a02806028104080a0180a0a80a02806010fa7c806028083f80e021a5004a76ddb55d07d5dd740785a = true := by decide +kernel
theorem c160 : R 160 4 0x20080200116208644383047ad4120dc22c0b29ce30c8842351f5d822192051167192a9910689a3c100b421c0221407004013e4022205a = true := by decide +kernel
theorem c164 : R 164 4 0x80601806018144e806018060113201806018060111a018060a80e058003e816001348740100401004010040022c0100c0300c7b00d7900cdb0089900cda0ac3a39a01806018144b8060182a0180601806018060a806058060180a001286e0930088f00c030088d3e09022064 = true := by decide +kernel
theorem c168 : R 168 4 0x20314a051441440300c1100c0300c03054102840b00c1102c03044022740300c0225c0824c0b00c0b0240b00c0b0208102c03044090217c80a0380a0280e0213e0080a018084d128488060280a0216900c030540300c0300c0500c0b054262840300c030540300c0500c1502c150e402264030108f02c0302c0502c030109f00986 = true := by decide +kernel
theorem c172 : R 172 4 0x20480e678120380203802048060480e0180c4640701c030040702c03004022b0641560380a0180203812028020380203152018020280e0280a0a802028060080a0214c87407018a50240501c0501c0501c05034050a4070140701c4703c0d01c0d0340d03405014050140501140 = true := by decide +kernel
theorem c176 : R 176 4 0x20080200802008020082e0080603802008020080200806038020080200806048020082e0280a0281e07295020b100c07338b20f20380a0080600065024082c409020af0140100c01024030240900409020aa = true := by decide +kernel
theorem c180 : R 180 4 0x20380e018020380e0380a0a8020280e008160017a01802038060080e03174784022dc03000b80ca04812018005b806008120480a05812048120480600812078120180204810784042140701c722d03c = true := by decide +kernel
theorem c184 : R 184 4 0x80e03182028060380a0380201802038020380c4b40700c0101c030040501c0102c010140101c0300407018b480e039ea028060380a0380205802038060311900c030040900c002f846 = true := by decide +kernel
theorem c188 : R 188 4 0x20381603802028160080e0580e050dd00ca700c003183280e038060018a028060080e0980a038020580202802038060080e031b8310c102403014f430846 = true := by decide +kernel
theorem c192 : R 192 4 0x80a0180e05804750783a0e6390e20a0701bc6e1b46c1ac6a190631845c168440d4691642f1a067198511946e40500c0032028 = true := by decide +kernel
theorem c196 : R 196 4 0x20180605806001d01e0ed01c0a37028806018006a05102c0501c0a39032 = true := by decide +kernel
theorem c200 : R 200 4 0x80e021da0280e028160080e030c900ce43b40100c003804680672806001bc1940300c0b00c003b83c = true := by decide +kernel
theorem c204 : R 204 4 0x20380601816001941e4023c403000f20ca04812018007880600812028160481204806008120781201802048106e40701c01394010003c = true := by decide +kernel
theorem c208 : R 208 4 0x7e11a7b80c7d1681e40300c003d8288020380200816010783e0f63c8ea3d032 = true := by decide +kernel
theorem c212 : R 212 4 0x2120120a39804831e4234010056f5b0f1061053803616881806011fe012005c08d004011ec5e2dc183fcd40c85a = true := by decide +kernel
theorem c216 : R 216 4 0x2388d2320022c8a22086800832007d814480da051e86616844c0302403009103204621e018060199c8618c2310b00c03008783283c = true := by decide +kernel
theorem c220 : R 220 4 0x2018043c1d41412302c0b0091e3483c8088680c361a0191210011e33828 = true := by decide +kernel
theorem c224 : R 224 4 0x8160581601244901b02340300927041244490e4bc02424030540300c0b011023f4050292c2486e4a8624a0f83591824e018048b1ec1912500c03009143503c = true := by decide +kernel
theorem c228 : R 228 4 0x201806722649780601238700b500c733912b00c02468de140992608c1b81412f00c024a93100c0300c0b0291836878 = true := by decide +kernel
theorem c232 : R 232 4 0x9c80601806002687408d00c0300c024dc0a3984626e038043c1c8191350040238828 = true := by decide +kernel
theorem c236 : R 236 4 0x27201806018009f1dc2345e3b4f10d9334513c1189e8149d03d02c000001e = true := by decide +kernel
theorem c240 : R 240 4 0xa28060303c50c02504060a2008f62f830a0a3a1d8302840b02c0b01c0a4f40b02c0701864 = true := by decide +kernel
theorem c244 : R 244 4 0x201806008060080601816018020180201802018005040300c0300c0300c0300c1100c0900c0b00c0300c0300c0300c0234a0280e0003c514050240b00c090440850c0502c090240b00c090440502c0902409008e6 = true := by decide +kernel
theorem c248 : R 248 4 0x80a021f6001360280e02806020c900c03004030040300c0b00c0100c0100c0100c002820180600806008060181600806008060080600806008005a40300c0100c0100c0302c03004030040300403000a0 = true := by decide +kernel
theorem c252 : R 252 4 0x20280a0280a0080a028120280600812048020280a018020281e0180a018047840300c1500c0300c030140302c150994b00c0300c1500c030540b00c1502c150e403009403fc0b00c0b0140b00c21011490099080a0080a0080a008060080a038120080a02802018020280a0180a018047340300c0300c0300c1100c0300c03008fd00c022740300c03044030086700c0b01c0909c0b0040251940 = true := by decide +kernel
theorem c256 : R 256 4 0x201806088060182a0180605806088060182a018060421e058060182201816040e6058060a8160481601812042bd014070140501c06434050040500c041e2018060a8060182a01806058060a8160182a0182a082960180a0182a058060a806012848181601816028160180a022e501c0701c0701c0101c0301c07011490040701c0640407018be = true := by decide +kernel
theorem c260 : R 260 4 0x81601806018160580a008042d40300c0300c0300c0501c0b0440300c0300c030140702c0300c030240302c1100c050140b00c050541652a01806018160180e05806018003240300c0300c0b00c030040300064 = true := by decide +kernel
theorem c264 : R 264 4 0x2018060a80608806028060a8160182a018060a8060182a058060a8160182a0180602226058060580a0580602808b440701c0701c0501c0700c0701c070040700c06440a080601806018220180602852038160182201806018060280e058060180604806058060880a028160180a032a900c0302c110140300c030005a = true := by decide +kernel
theorem c268 : R 268 4 0x20380e028020380e0380e0329e0380e0080e0180c8d155014045340501c050140701403004050191901c01014130140500c010140301c051190e80a0380a038020280a0280c8a80e02802028060280c554050187900828 = true := by decide +kernel
theorem c272 : R 272 4 0x205816138160580e0584e03816138160a84e058160424603816038160a80e0480e0580e1381604812038160880e0384cbe409014010240902c03024110112102403024010240502c030241102c09024090290480a0280e02806028160280e0223e0380a028060780a058285f40501c0101405014070114f024050214d0191d0140101403010c8 = true := by decide +kernel
theorem c276 : R 276 4 0x8060182a018060a80608806028060a8060182a01806058060a8160182a0180602256058060580a0580602808af40901409014085340b00c09044044a1530240302411024090140b00c090440b02408544090212c8120280601812088120480a0180a04812058060282a0480a0580604812041e100c030540300c0900c1102c030440300c1500c025112502c0300c1100c0b00c1102c030540b0240b00c090215e = true := by decide +kernel
theorem c280 : R 280 4 0x20480a04812068089981204806048220481204812042985a4090140902c030241101c09011310240301c090240b00c090440502c09014090240500c0e48a01806088060182a0180604806088060182a018060425e05806018220181601822058060a8160481601810a6810b440300c030440300c0300c0300c030540300c09014030092d00c0b00c0300c0054904 = true := by decide +kernel
theorem c284 : R 284 4 0x204806018120880a0480a04812048060226e018120182201812048060480a0480a0421d01407014050040501c050040500c01014064d407004050040500c0101403018fa8060182a0a2aa0180601806028060584e018060182a01806058060a8160184201806028e6058060580a0580602804b940300c0300c0300c0500c0b0542700c0300c030140302c150995500c03014e502c0302c0502c030114f00954 = true := by decide +kernel
theorem c288 : R 288 4 0x80a0380a028020280e0080a018020280c9f80e0080a0080a0180202806031e10240502409034044f40902409004090240855c03008aa80a022ae0280a0480e0280a00812078020380a0580e2380203276028020980202802098160280a02808a540300c1100c030540300c0b00c1102c030440300c1500c030213902c0300c1100c0b00c1102c030540b0240b00c090217c = true := by decide +kernel
theorem c292 : R 292 1 0x101c07014090140702c030085a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (cs c4)) (appendSafe (cs c8) (cs c12))) (appendSafe (appendSafe (cs c16) (cs c20)) (appendSafe (cs c24) (appendSafe (cs c28) (cs c32))))) (appendSafe (appendSafe (appendSafe (cs c36) (cs c40)) (appendSafe (cs c44) (cs c48))) (appendSafe (appendSafe (cs c52) (cs c56)) (appendSafe (cs c60) (appendSafe (cs c64) (cs c68)))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c72) (cs c76)) (appendSafe (cs c80) (cs c84))) (appendSafe (appendSafe (cs c88) (cs c92)) (appendSafe (cs c96) (appendSafe (cs c100) (cs c104))))) (appendSafe (appendSafe (appendSafe (cs c108) (cs c112)) (appendSafe (cs c116) (appendSafe (cs c120) (cs c124)))) (appendSafe (appendSafe (cs c128) (cs c132)) (appendSafe (cs c136) (appendSafe (cs c140) (cs c144))))))) (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c148) (cs c152)) (appendSafe (cs c156) (cs c160))) (appendSafe (appendSafe (cs c164) (cs c168)) (appendSafe (cs c172) (appendSafe (cs c176) (cs c180))))) (appendSafe (appendSafe (appendSafe (cs c184) (cs c188)) (appendSafe (cs c192) (cs c196))) (appendSafe (appendSafe (cs c200) (cs c204)) (appendSafe (cs c208) (appendSafe (cs c212) (cs c216)))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c220) (cs c224)) (appendSafe (cs c228) (cs c232))) (appendSafe (appendSafe (cs c236) (cs c240)) (appendSafe (cs c244) (appendSafe (cs c248) (cs c252))))) (appendSafe (appendSafe (appendSafe (cs c256) (cs c260)) (appendSafe (cs c264) (appendSafe (cs c268) (cs c272)))) (appendSafe (appendSafe (cs c276) (cs c280)) (appendSafe (cs c284) (appendSafe (cs c288) (cs c292))))))))
end Cp10u2d4
namespace Cp10u2d3
def R := chunk book p10u2d3 p10u2d4 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d3 i n := chunkSafe Cp10u2d4.safe ok
theorem c0 : R 0 4 0x20480a0480e04846048020480a038020081a0280a0387600006028020482e00812048020482e0480e1380a0380a04816018160433501c05014050040701401024170040704c0901c050244501c0501c01004090040901c010140f0040502c0302c045a20380a0280a0080e0280a00802028100380203826028100280e0480e0280e068020681a0080a078020280a0580605808be40701c0701c0d0240501c130140707c0501c07018030240501c130140707c0501c050340501c1307c050a40706c0d0941b154070140d07c0d0340511c150140507c1e0021c = true := by decide +kernel
theorem c4 : R 4 4 0x80a0280a0080a0080a0280c0c802038060380a0483e028100b80a0080a0780a0402a008120381a0681a0680a02808068020280602349004010340b0240d0040004c060440b0200f0340d094090340103c010040d0340b02c0d0340d0240702c0d0340d0317280200802008020081e008020082e008260480a008020080207802008020b80209812008020001a008020081e0084a0680a0082e00806088120b8020780207806048120b82d1340701c0701c010240501c0402c0101c1301c04024070140701c07024010140f0040701c070040702c0102c130040b00c0b01990 = true := by decide +kernel
theorem c8 : R 8 4 0x81204812038121180a0480204802028120680a0203a0480a0081a1280a048760181a0e80a0482e0380e028100985a02812048121180a038020482e0280e0980602822048100d812048020482e04812088020081201811594050140d020230240508c09014090a40503c090a40503c0902409010190240502429010110242d0142303404084090140d094090ec0d0740c07c090a405024290140f07c55024290a44d0140f02417024290241102428aca0280a02802028020280a048460480a0080a0780a04a5a0080a0303a0080e0180e028120480e0280a0780202806022e5014010140500407034010140806c01004130140905c0100405014030140502417004070140502c010180f0040b01c03014070119a = true := by decide +kernel
theorem c12 : R 12 4 0x80e0280a0280a0080a0080e0280a04846028120380a0282e0080a0780a0488a0080e0980a028120280a0080a0780a048220080817832038020281e028060280a07802028060246100c050340d01c09014020c4060bc0d00c110140300c0d0340702c150340503c0d0340901c0d030270340d0340d0197280e0281a068120681203808160560088a008120281a060520381a0283e0680a0781a048320680e0d80a0681a068181381a06832068020604a068060681a12802068060643900c0300c0300c0300c1100c090140b00c0f00c0300c0300c1100c0900c0b00c0f00c0300c030340502c020940300c0b0240b04403024110440305c110f9ea = true := by decide +kernel
theorem c16 : R 16 4 0x200802058120681a00802058101a832058121381a0081e0681212802008020681a058120d81a0681a0481a0581a0681a06818c840100401004010040f00401004170040901401004010040f004010041700403004010040f004010040103405004170040905c110040100c0902417059e0812048120480a0480a0281204806048220481a228060280a040620c8081680604822048160481019812048460181205812048120482cd7409024030140900c05024090340300c0500c0d064020ac0302411024010240300c090240100c030240905954 = true := by decide +kernel
theorem c20 : R 20 4 0x200802008020080200802078020b8020480a008020080200802078020b802048020007a0080200076008020680a008021082e01812008020b82e1f80608812118120b82d0e40701405014010140101c0502407014091140501c0100403004050240901c010140f004030040503c010140301168812028120481200812008120280e0080a048760181a0e80a028101a8320281204812088020482e04806048101c802048060432101c05014050040500407014050040100c01014080dc07014090640d0340d034050140f004050040503c010140301172 = true := by decide +kernel
theorem c24 : R 24 4 0x20080200802008020080200802008020b802008020b8020082606802008020080200802018020080200800aa401004010040100401004010040100400034010040d01401004010040103c090040301c01004070314080200802098020980200802008020080e05802098020980200802008020080e008020b80207802078020980e0f816098020b8020084a0080e05836008020181a0180d0940903407024090040d05c08104070b4030040d05c0d0340501c050040d0340d00c090303f0140500c0d0340d0340d0917c = true := by decide +kernel
theorem c28 : R 28 4 0x20480a0180e04806028102781a028060683a038020480a0180e1680426812048060181204096028060480600806018120482cc84010040100401004010040100401004010041700409014010040100401004030040503c010040100140802008020009200802008020081e0080a038020081e00802008020081e0080a008002382c22802020860380200802078020681a00802078060280a0781cf5401004010040105c0100401004010040105c0100401004010040100425034010003d004010041700c01004010040f00c010040f0040105c0301c0909c01001f4 = true := by decide +kernel
theorem c32 : R 32 4 0x80200802008020081e008020480a008020080207802008020b80209806008020081e008020081e008260680a0082e00806088120081e0081e018120482e0b3e9004010040100401004010040100401004010040107c01004010040f0040106c030140100c0100401004005520080207802008020080200802078020280e00802078020b802020a2008020080200802078020280200802008020480e008020180a0281e073850040105c01004010040f00401004170041305c3f024050040105c010040f0040100c1d004010040f004010040f00412104050041700403044010040f0040f00c09024230ea26 = true := by decide +kernel
theorem c36 : R 36 4 0x20280a0380a0280e0280a0080a02806028102a80a0380a0780a048320381a0680a0681a0080a028160280a0281cb4401014090340b034050040814c0b0040d0140f004010340d0340d01c0b034090340d0340701c0d0340c52a00802008020009200802008020b802008260480a00802008020080202802008020080200802018020080200800b44010040f004001240105c010142901c010040f00401004010040f0040501c01004010040103c01014010040100401024070040100c050140f039cc = true := by decide +kernel
theorem c40 : R 40 4 0x80a02812028121480a048460281e0480a0480a0480a040b2028120780a078120281202812028120f81a128182b81a0680a0f8120b8521f8120b8120481213812148120b81211812138220484e044d90140501c050140701409014010140f0140911403014010140500c050240901c010140b014050140e5020480a0080a0080e0481202802038120b81a0180a0081a0080e0c812008120482e048020080202802048020082e0281211806008020035d024050240502407024230240502405004010241702c0d06c030140814c0501c1901409004010241702c0909c03004090140502c0902408069c2 = true := by decide +kernel
theorem c44 : R 44 4 0x20380a0280a02802028020380a028121180a0480e0280a118020281e0281222802038260280a040d2048020482e008060080a070ca020ba0c80e0080a07802018020281e0080a018092240d03409034010340019c0c19401004030040d0340d0340c16c0d0341903409034010303d004030040d0940d020610040d00c0d0040d0305700c0d0740c7aa0380a0681a0081a0080e020c600802018020480a068103080e0680a0f8020684a0681a0c802038260481a0681a048520681a0681214812008181d802018020684a0081a01819184010040d01c09034010005f0185d0340105c010340105c0101c0103c0d004250340d0340c16c070340d0240d00c0d0340d03407069a4 = true := by decide +kernel
theorem c48 : R 48 4 0x2038020380e0580e0080e0b80e0380a058120080e020de0080e0081e0580e0980e0580e0d80e0080a0280e0380e05814be40701c0701c090140501c0507c0704c0507c0704c0701c090140501c041bc0704c051140704c050340501c0507c0706c1e1b40507c251340706c090240905c0905c090440905c0503c0507c050540507a808160581605816058120280e0580e0d81605816058160480a0381603816058360d87e0481a038160384e128120580e0d83c3681604816048120380e0d3c1024090240502401024010240502069004010241700c0d07400198630205f064050240b0240908c010241702403024081ac010240302401024081640302411021fe = true := by decide +kernel
theorem c52 : R 52 4 0x20480a0480a04802048020480a0480a0080a0180a0380a0280a0681a0681a0480e048120b8020281e048120c8020482e0480e048101f8020482e048120e8020482e00812018111840701c0701c090140501c0507c0703c0507c0703c0701c090140501c0505c0767c0504407064050140501c0507c0706c0507c0706c0901c080fc0503c090640905c0505c0507c050440507a588160581609816098160581a0480e0580e0d8160582605826058143881203816038160682e0681e0381e05826038360f80e0680e0f8160383605836068160681a0380e0d43901c0701c0702c0702c07024010141702c0302c0704c0701c050140501c010140f02c0704c030141102c0706c0702c0702c05004050040701c07019d6 = true := by decide +kernel
theorem c56 : R 56 4 0x80a0487616812008021d83204082038083a80a040e0554050140701c050040505c050240700c07010730240501c07000410341900c010141701405014030140701c0701c125ca0380e0380e03802038020380e0480a0280e0380a0b802038260380a16802038260380e0480a0280e0380839802038260380a0a8020382603816038160080a0180a0080e0180d1840701c0701c090140501c0507c0704c0507c0704c0701c090140501c041cc0704c050b40704c050140501c0507c0706c0507c0706c0901c0905c0968409044090b40503c0507c050540507a58 = true := by decide +kernel
theorem c60 : R 60 4 0x816048020081a0681604802000fe068183e8160681a0c81a0681e008020681a0681a0681a0625902c09004010340d02c09004001ec0102c250040d03c0d0307902c0d0341902c0d00425004010040d034090340d0340d0240d0319a80e0380e0381a0480a0384e0280e0f80a0f80e0380c3b8120280e1380a0383e0280e0681a0280e0d81e0283e148182d80e0281a0f81a0680a0f80a0f80a0283e0f9550940701c0701c090140501c0507c0704c0507c0704c0701c090140501c0505c0704c050440704c050140501c0507c0706c0507c0706c0901c0905c0905c090440905c0503c0507c050540507a58 = true := by decide +kernel
theorem c64 : R 64 4 0x8020080e0580e008020580600802008020380207816008260380a0280e0580e0380e0680e0380e03834a540700c0701c0702c062340301c110188b02c07024030140301c0501c0b0540b01c130140701c0702c06224070340621c0701c0666a058160580200816058160981605814421060580e0581600816098160580e00802008020580e038160501e052bd004050240d02c0d014010208102c0d0340f004010340d0340702c0d034090340d01c0b01c0d03136 = true := by decide +kernel
theorem c68 : R 68 4 0x81605816008020581a0480e058160385a05816071320580200802008160380e058160523102c0b02c010040b0040b04c0102c130340901c0b02c070b40b0040b04c0102c0a25c0b02c01004010040b01c0702c0b02986142008004f13a051360d832008004c82c4b11e05116000fe0081c408020b81600826008020c8743d80e050ee0c8102f0620381603128491221639902c09004010240901c0b11c010240f02c090340b0340b0040023c0b0240103c01004010240902409014090215e = true := by decide +kernel
theorem c72 : R 72 4 0x20081609802058260581606812038160580e16816058160081609800518160580205826001420580200802008160380e0581605335004010240d03401004082740b0040d0040f0340105c0b00413004010340d0340702c0d034090340d01c0b01c0d03172816048020581e00812078160481a058120683205146008020481a048020013e048020780200802048120481202812042f902c0102c0b02c0b02c0b03c0b01c05004070040b01c0b028810340702c0702c0702c0b02922 = true := by decide +kernel
theorem c76 : R 76 4 0x80e0414a1680a0480e0c8020406a0c0a60580c5314101c0101c0702c070040701c1701c0502c0900405004070140501c0b01c0614c0d01c0701c0b029368160581600802058160588e0081609816058360581a0480e05816038160588e0014a0581600802008020580e038160585a0532102c0b0040102c010040b04c0b01c0102c130040b04c0b0289d0240702c0702c01004010040b01c0702c0b0295e = true := by decide +kernel
theorem c80 : R 80 4 0x80e008060480a0381200832008020180205804541410040100401004010040100c01004010040103c0100413004050640100401004010040100401004005020280a0380a0080e028020380a118120380a0380a078020381204802008120280a0080a028020281e0280a1180e0380e0330d01c0701c0700407004090140501c070142d0240701417004070040704c0702c0702c01004030040101c030195e = true := by decide +kernel
theorem c84 : R 84 4 0x812028120281200812008120281202802008060080e0280a0281a0681a06812040c2038020482e008120b80604822008120b8120480e008120b8020482e01812088020482e00812018112740701c0701c090140501c0507c0704c0507c0704c0701c090140501c0505c0704c050440704c050140501c0507c0706c0507c0706c082b407024170241702411024170140f0141f014150141e98a0380e0380e0480a02846038260280e0283e038720380e0480a0282e038260280e0284e038720280a0283e038360280e0283e038360482e0482e0480e0484e048220281e028460288e0a80a2380a0f4ed01c0701c07024050141f01c13014070141f01c3901c07024050141701c1301407010ab01c390140d0141f06cd101c1b014070141f01c1b07cab02417024170240702427024110141f03c5501423014470540511c0507c1e002c6 = true := by decide +kernel
theorem c88 : R 88 4 0x20281204802010ee0c0ce048020180e028120080e0116c0180600812018107840701c0701c07004070040701c090140501c01014230040704c03014110040704c0701c090140501c01010b10040704c030142d0040704c0702c0702c01004030040101c0301a3080e0380e038120280a0380a0f80e0980a0f80e0980e038120280a038085a80e0980a1680e0980a0280a0380a0f80e0d80a0f80e0d812038120b8120b812088120b80a0780a0f80a0a80a0f4b10040100401000b3004010040100401000b100c0100401004010040f02401004010041700401004010040f014010040f004002bc0301c042ac01001d6 = true := by decide +kernel
theorem c92 : R 92 4 0x20380a0280a008020380a0280200806028105c80e04802038260280e068020680a00808068020080a0780202802002e501c0701c0702405014070141f01c130140703c0701c090140501c0505c0704c050440702405014070141f01c250140706c090240905c0905c09024170140f014230140501c1304a3a8120480a0480a0280a04812028120280a0281a0681a0680a068120408604812048100a812048120f81204812048120280a0281ccd40701c0701c090140501c0507c0704c0507c0704c0701c090140501c042cc0704c050b40704c050140501c0507c0706c0507c0706c0901c0905c0905c090440905c0503c0507c050540507a58 = true := by decide +kernel
theorem c96 : R 96 4 0x20280a0280a02802028020280e028020080a07806048220080a0417a028020281e028120c802028743d8322280a0080a0780a0180a0218a0080a01808f040501405014010140101405014010040300405020b90040503c05024190040503c0501c0d0340d034050040411c0100c010140f0040500c0470a048120280a0281200812008120480a0280a00802018020680a0281a0681a0681a0481205812048120f8020482e00806008120b8020482e04810028060482204812ac8020281e0481061806048220480a0f5150140502405020c101409014082fc0503c090640503c09014082f40502405024170140f024110140f034050340d0343b030790341903445024082b409058541140905c0904409058170b40905c082ec09044090b29e = true := by decide +kernel
theorem c100 : R 100 4 0x20280a0080a0080a02802008060080a04182028020281e028120c8020281a0681a0680a0080a07802018020281e0080a01808c840501c05014050240101c050140100405020bf01c050141f0040503c0901c0501c050040d014010140f00405004050040061a0380e0380e0080e0080e028020080e07806028220080e038120280a038020282e0080e09806028220080e0780e0580e05802008060080203806033ad01c05014050040500405020c901c05014230040503c05020c70040704c0501c01004030040902409024010140f004030040503c0101403011c2 = true := by decide +kernel
theorem c104 : R 104 4 0x2008020b8020080200802008020b8020980a038020019a00802008020183a0382600802008020081e008260280e008020082e0082e048020081e0081e0280a038260942501c0701c0101c0101c0707c070040704c07010d10040701c07020cf01c07010cd01c0b01c0b0040500c050040700c065f20080200802008020080200846018020080200802008020080200802078020084e0180e0080200800a040701405020cb01c05014230040503c05024190040704c050140101401014010040300409024090240101049004030040503c0101403011b8 = true := by decide +kernel
theorem c108 : R 108 4 0x8120281202812008120081202852028120380a0080a0180a0380a0280a0481a0680a0480e048120b8020281e04812228020482e0480e04810258020482e04812088020482e00812018112740701c0701c090140501c0508c0703c0508c0703c0701c0808405014070141701c470141101c470140501407015a3018870142d01c45024070204b0140f02445024170141701423014110142298a04812028120281200812008120480a0480a048020482e0481a0e8020280a0280a0410a0c80a0480e008120b8120487601812088120482e0480e008120b8120482e01812088120403600812018113640701c2301c0702405014070142301c130142301c1301c0633c090140501c0508c0704c230fc0508c291340704c050140501c050ec0620c05064071140901c0905c090ec090440834c0503c0508c050540508a94 = true := by decide +kernel
theorem c112 : R 112 4 0x2038460380e038120280a0380a1180e0980a1180e0980e038106e80a0280e0282e141b20382602822038261187e0280a0280e02b4e0311a0285a0388a0480e0409e0482e0488a0482e0281e028460282a028454a4090340d03409034090240c374090308b0b40835c0d034030341d0340d1140301c0d00c0d0740d02c0d030db0340d0a40d0340d034090241670a0180601806018060183a01812028160182e0e1b20180601806018060480a058046a806018060e80606806058060e80601812048160180a0a82a0182e0887cfa40701c0701c0b01c0b01c07018d7004043540b00c0b01c13014050140701c0507c0b01c1301c050b40b01c1b01c0702c0622407015a50284d004450040701c0701a08 = true := by decide +kernel
theorem c116 : R 116 4 0x200802008020080200800668020080605802008020080a03802008020780e008020080205814964010040104c0104c0100401004010040702c0104c0104c0104c01004010040100c0b004170040f0040f0041301c1f02c13004010040f0040702c1b004010340101c0684a0480a0481204802048020480a038120683a02810529ae0281200812048760181208812008120b81201812041be0081201810c840100417004010040100401004170040501c01004170040100401014170740100401004010040501c010040105c0100c010040100c0501c13049cc = true := by decide +kernel
theorem c120 : R 120 4 0x802008007180200802008020082e008020980a0380200802008020080e0080600802008020080200802002a90040105c17004010040100401014070040105c0100401004030740700401004010040f004130140700401004170041700c010040f0040f00c0501c13049ea802008020080200802008020080a038020080200802008060080e09802008020080200802002590040038c0100401004010040105c01014070040100401010e101c01004010040103c0101407004010041700409004010040f0140501c13049c2 = true := by decide +kernel
theorem c124 : R 124 4 0x80e0380e038120280a1180e0980a0380a0380e038120280a0780e0980a0380a1380e0280a0283e038260280e0280e228120b8120b812038120480a0780a1180a2382a0288e024610140501c05014070140701417014090b407014070140501c09004090240301405014050140701c125020080071802008020080a1480e00802008020b802008020b84a0080a038460080200802008020280e008020082e00812008020080a0280e09824e64010040100401004010040105c03004010040100401004010040f0040104c0501c01004010040100140 = true := by decide +kernel
theorem c128 : R 128 4 0x204812028120280a0281202812028120280a028120681a0280a06812040a2048120481296812048121181204812048120280a0281cd240501405014050040500405024050040503c050244500405014010040503c03024110040423c1901c010140f01403014043940101403011b880e0380e0080e0080e0380e05802008060080a0280a0380e028460080e0980e028320080e0980a0380a1d816038160388a00802018020080e0180ceb40701409024010240101c05024010040300407014050240d03405024070040505c010241700c090440101c130240102417004030040905c0102403021e0 = true := by decide +kernel
theorem c132 : R 132 4 0x80a028020280202812028020281e028122280202802008060080a04812038020281e008060080a0780202806022d101c050140501409004070140901c01014170040503c050244501c0501c0100405004070040503c010140101401001728120280a04802048020480a0280a00802018020680a068120681a0281204812008120b802018020482e00812018120080a07812041ce018120881202844f54070140500401014070140901c090040704c0501c010040100409024010140f004010140f004010140100154 = true := by decide +kernel
theorem c136 : R 136 4 0x812048020281202810798120081a1280202812028120c802028120212a048020b80200812028060480a048120480a04846043210240901c050240502405024090342901c05024050243b0240c36c0501c07014082487501409024230240501c090241702409024090ec09020330240902409021fe80a021e20480a048320282604808778120281202812021da0482c0f8ce02826048087281202812118086f1d60d80a07812021885b1520414c488106982e1f8120b812078121381211822040d604812118101c8120455101c05024070140508c010140f014083a40101c1301405004050040501c0100403004050240901c010140f004030040503c0101403011ae = true := by decide +kernel
theorem c140 : R 140 4 0x81202812008120081202802008120b8060683a0080a0280e0413a0c80a04802008120b806048220080a038020482e0480e138060282a048107b80204806043e902405024010240102405024010040905c030341d00405014070209b2d405024010040905c03024110040501c01024170240709c0301415024083cc0102403021fe812041ea0480a0480e04846068020480a03802008120b81a0280a038120080a04802008120b8120280e008120b8120384e028120081200800e14090140902409004090040501c090040905c090342d004050143a25c1959c09004010241700c090440101c010241702403024083b40102403021cc = true := by decide +kernel
theorem c144 : R 144 4 0x20380e0380e008020480a0280e02802038260380e0480e00808668020080e0980e0081600802018020380600800b4405014070140701407010fd03405020e101c0501c043440501c0507c0501c0501c0501c090240902405024043ec0501405014050140701c1270a0480a03812008120b8120685a0080a041f204812048187a802048020482e02810509e202812008020482e0181208802008120b81201812041e20081201810fa40701405024050040503c050241900405010f9014050140101401014010040503c03024110040427c1901c010140f01403014043bc0101403011cc = true := by decide +kernel
theorem c148 : R 148 4 0x8120280a0380e028460080e0980e0285a0080e0980e0380880802038020382604802021c6008060080e0980e0580e058020080600802038060339901c0700407004070040704c070142d00407024070040505c0100c0101c1301c0b01c0b0040100c010040700c065a20380e032020380e0380a008120280a0380e028460080e0980a0380e03812038020282e0080e038020580200802038020030d01c0501c05004050040702c0501c0507c01004030040701407014070140702405024010040300401014040240301415014010140f014043fc030141501405089fe = true := by decide +kernel
theorem c152 : R 152 4 0x80e0380e0381a0480a0f80e0280e0280e0380c818120280e0280e0280e0281a0283e1480e0283e14ad20380e0d84a068360381a0381a0680a2380a0f80a2380a0f41101c0508c0502405004050040501c0501423004050040704c05020f90040905c0100c010140f010a32d4070040503c0100c010140f0040500c047320380c808120280a0380a1480e0380e041ea0280a0380a0b8520380a038460280a0280e0280e0280e22812038120482e048120280a0280a03826093ad01c06404090140501c050ac0704c0701c090140501c0501c0501c050140501c0508c070140706c0901c0902409024050141f0140501c13049c2 = true := by decide +kernel
theorem c156 : R 156 4 0x20280a0080a0080204802038120080a078020280a038122e8121981a0c81216812d48121e8100226d01c010040102c031243306436424192543a2320399a008162e86659ab48392a590043c40b00ccd00c410c903064364142d43878 = true := by decide +kernel
theorem c160 : R 160 4 0x80e00802008060380205802008020380e03816028ba02866028320486e0296e028c20201491401004070040702c0102c1301c05174050cc052cc092cc05184051b404020f081202812018120621a0381202802018060481201808848048320a0280e01812088060481204812048108580a0181e038120280a04808d740501c01014010040b01c01024070040504c0102c050140103c0701c0501409124090cc0d064090b4090b4090f4080197c = true := by decide +kernel
theorem c164 : R 164 4 0x2008e6008022e8648883277226700683c40700c7300c410641843c190b42d0f07880e0481a068060080e04220878060080e0084a0681a04802028020680e0481a08802038260681a048020682e068060081a0632100c0300c0300c030540300c090140b0440300c0300c030540300c0b00c0b0440300c030540300c090340b00c030440302c1109c4d02c0902c0302411059ea = true := by decide +kernel
theorem c168 : R 168 4 0x8160581605816058120280e13816038160a81605816058120580e13816038160a816058120680e0580e0523a03812038160384e058121382e048220b3c100c030440300c0300c1500c030240302c110691b00c0300c1100c030542100c0302c044540b0443900c030540300c0844c0b00c030440302c110991902c0902c030211700a268020080a0280200802008e600816018122e812199ae88812778108a8124a8121d20900401004010040f0040100405004010040103c010040100c010040100401024090040100c150040301411104110cc1d064110b4110f0370e9c2 = true := by decide +kernel
theorem c172 : R 172 4 0x20180601806008060180601802018060880604806018160e8020182601806018060080600806018160180201800b4403014090340d02c0500c090b40b00c0d0141500c030340d0740d0340502c0702c0d0340d0340d0340701c0d031688160580605806058160181601816088020581600806008420580e05816038160181491816018160181a00812062d100c0300c0300c0300c03054090140b0440300c0300c0300c030540900c0b044030092100c030091f0240d02c0302c0902c2700c2102c0908c2902c2700c210241105a12 = true := by decide +kernel
theorem c176 : R 176 4 0x20480a0481602816038120280605816068360380a04816068160381200816058120482204812048160180a018160181604822038060935d00c0300c0300c0100c0300c0300c0100c03044030240500c0b0640300c030040300c0b0040500c0b00c0100c005a2018060180495806018060180a038160a806018060a806018060180a018160a806012520824e0180a0382a05830928060181a06816088060580a058060780a0a8290440300c0300c03044030040300c0300c03044030040300c030340302c11004030092100c0300c110040300c0b0340302c150040b01c0909c0302c150040305c0300208 = true := by decide +kernel
theorem c180 : R 180 4 0x2018060180601256018060480a0181608802018260180601806048060080601802018060080600806018160180201800be40300c1500c024ac0304403014070540b054264b40300c1500c0300c030140702c1500c0300c0300c0500c0b0540300c030140902c0302c0502c0301415039f4806018060180201806018060080601802018060183e018060580a018160a8020181e01802018060580600806002d100c030540300c0300c0300c0501c0b0540300c030540304403014030540b054271140300c0300c0500c0b0540300c030140902c0302c0502c0301415039ea = true := by decide +kernel
theorem c184 : R 184 4 0x20180601806018060180604806018060a80e0080603812008060981620816198160c8160c8168e8181e814902bd00c0300c0300c030540300c0300c0502c0102c4902c1902c3702c1902c3d0303b0291e462058160181601816058060580605816138160580e0c8160181601816018160180a008288c40300c0300c0100c0300c030040300c0248c0300c090340302c1500c0300c0900c0100c1700c0b00c0302c030040d0017c = true := by decide +kernel
theorem c188 : R 188 4 0x8120681a03816028109780e048060681a048020280e028020681a068160684e0481a0280a058060681a0681a0e2d100c0300c0300c030540300c0102c4902c3302c3702c1902cc70100d029223c2058160181601816058060580600816058020580209806018020580e058160384e0181601816018120681605828b440300c0300c0300c0300c0501c0b0540304c0300c0300c0300c0500c0b0540304c030840300c1d00c0504c0700c0f0840300c0b0340b0440304c0b0140b0540303c050540507a30 = true := by decide +kernel
theorem c192 : R 192 4 0x2018060182a01806018161b81620816198160c8166380824814951a500c0300c0300c030140300c0b0040b1240b0cc0b0b40b0640b31c0411c0a4a0fa80601806018060180a038160a8060180601806028060582a018060181204816018160288e058060784e2084e198320c84e8e0a82284c9337102c0300c410c92f064370f0524c06e = true := by decide +kernel
theorem c196 : R 196 4 0x2048167a81201816028720481605816048129e8120581a20832198189b81a0c81a1681a1681a8726d00c0300c0300c030540300c090140b0441b00c0300c030540300c0b00c0b0440304c0300c1500c030240d02c1500c1300c1100c0b0241102c1109c0b0240b0540303c09044168c20480a048160381602812028020581603812088120680a0481603816028120181605812138120480a0181601816018160282a048060b35d00c030440300c0300c1500c030240502c110693500c1300c030440300c1500c0302c030440b0441b00c030540300c084c40b0540304c030440302c030440b0442702c0902c1500c0f0213305a62 = true := by decide +kernel
theorem c200 : R 200 4 0x20481202810a2810a1812048020481204812048129e81a71a66198189e81a8981a8f81a308182d26d034050240d00c00504044fc030040d0313d0140d02401014010340b034030040d05c0d00c01034250140d0313700c0d044010140f0340c6e20280a02802028020281e028009c9ea0280a02802058122e81219832888109d81277812708102c26d02401021390040900409024094f401024130240b024090240d174190cc0d2cc0d2cc0d1840d2cc0c1594a = true := by decide +kernel
theorem c204 : R 204 4 0x200802008020080207802008020080207802008020280201806248060c8061b8060c804a58066a0c61d29500401004010040f0040100405004010040103c010040100c010040100401024090040103c030540100c050444104433074190442d0443c1843a7320028e008020028a059ea20864a0830a48da1b0bc5040b0040b001470040050c41064184fc190b46c170a0 = true := by decide +kernel
theorem c208 : R 208 4 0x2018060880601806018060182a04806058220d2aa018060182201806018060a820a881601822058221c804a780601804a5810a481601816048161380610816042760584e01842042a60149d0040103c010040103c0103c0100405004010040f004010140103c010040053401011470040100c150140301411104110cc1910c10544115a8690e9d680200802008020080200800a680200800a28020080200826018020081e05272018f6018be018320129e0183201a3833874c340100401004010040104c01004010040053401009430040300c0310403254030640336c0336c03368650e954 = true := by decide +kernel
theorem c212 : R 212 4 0x80200802008020080200802128020180e008020080200802008020180e008020084a122ce008021284a00802008020181a008021280a0280a0781ceb40d0340b014050216502403011630340900c0500c0d031610340d034110340b00c0d0140d0340d0315e52a0680e0481a01800ae808ad80e048060080a0381a068120581a0680a0381a0381a0681a06822068060081a062bd01c0701c0703409014070141f0a95901c0501c07019570240501c0504407014070140d0142901c0508c2701c4703c0d01c0d074070340d0140507c05011ea = true := by decide +kernel
theorem c216 : R 216 4 0x20280a0580e0280e022f4bc8120380a0a812028060380603808bb8120180a06808ba80a028060280a0283e0280a02808b930d01c0701c0700c0101c07019705bc07014070140701c0701c050540501c0b02c0700c0101c03004070194a80e0481a068060080e042da0180206818b580e0680a0f81a0181a08802038260481a0680a0581a06812068060081a0781a0180206818d74050140d0240901423024050a4090a405024045a4090240508c090142902405024050313d01409034290340d0340d024090a4295a4090a40905c09094090a4090a429024290a230 = true := by decide +kernel
theorem c220 : R 220 4 0x80e04812048060080e0481a0380a0480a0688a0080e09302038060081202802038020480600812078120180204810b940501c0500c0101c0b00c010240501c050040700405034030040500c01014050117f00c05054010140f0140457a0280a0280e0580e0280e028160483603812028020280e038009781a048060280a0280a0180a0280a02830aa40701c0701c030040101c1f01c0d0240501c0701415004070497d01c0501c0101c13014070040b0010f00c0101c030040701990 = true := by decide +kernel
theorem c224 : R 224 4 0x80e0480e0481a038120283e04806068220080e093320481a0480600326018020480a0080e00812018020481e04806008120432101c0665c0701c1f03409014070142b01c1301c06634090140701407014070140d0142901c0508c0701c1b0940d01c0d0340d034050141f014050141f079ea80e0380e038060081a0480a0380e0283e038060282a0080e0980e033160380a01802038260280e05816038060080e018020380ccd194649910198f0798d00c00629810197d00979074005b405019690240101400501110096504401014064b98901c1b00c050540061c1640c030041855984609f4 = true := by decide +kernel
theorem c228 : R 228 4 0x2038120681a0180203810ce8060081a063360381a068220680a0581a0681a068020681e068060081a0629501c0701c030040701c030141500407019910240501c0501c03014150040704c0501c0102c0100c0101c03004070197280e0381a0480a0380e0283e038060282a0080e0980e0333203808cb8060080e0932a028060080e0980a038020580201802038060080e033710240d03403004086440700c010340501c0d02401014010340d00c0d04401014070340700c050540103417034030040d03186 = true := by decide +kernel
theorem c232 : R 232 4 0x80e0380e038060580e038060282a0580e0333e0680a0380a03816038260280e008160080a0080e038020380caf40701c0701c030040d0240501c07014146940501c0101c130140702c0b01c030040700c0101c064da0334a16338cf80e048320580cd1830d01050240d01c0d00c050219f01c090040d0140703409004050040d03403034110340501c0d01c0d03417034030040d03172 = true := by decide +kernel
theorem c236 : R 236 4 0x2008020481200800d68120081e00802008120380604812068820c86606336068320685a0687a060f8a0401001a90044917c365b4186acd41e8788020081204802003520480207802008020481203806048120481a2083219818b581a0c81a1681a1e8183c2a90194502c0b334e30c9690d9a72555c1d882 = true := by decide +kernel
theorem c240 : R 240 4 0x8020080239a32192fa6ba2cd9a68520f102c01004031043267c190d9b10f0801e20180a0481a06816028060485a058060681a0a8060181a068220681a02816038160681a0681a0680e0381a032bd001ad0056f5b4ee674186bce01f86e = true := by decide +kernel
theorem c244 : R 244 4 0xe780601398e5390e338a058060138608380da800d981a01804d78060a8060137e058220580609354d380a0580e0529089830de20a0380cdd370db80cd0304fa401004011041936181061b50f08e1ba058060580e1c81605816038160388203866032fe038320686e0396e038787840700c0701c0702c0301c070440702c0701c05024030140301c050640501c0b01c0b0640d01c0701c0701954 = true := by decide +kernel
theorem c248 : R 248 4 0x2008028c9acd29ae8b3869a13032401004013245e62c190d9c1468961ba0180e03882193120c3b21b3a61e0dc759d500c0700c0300c0300418749d061082 = true := by decide +kernel
theorem c252 : R 252 4 0x200976008021b9da2f3260c39a1e13c3c401004010040310432644190d9df0f09c20a0080200802018821931e5a86ceb8784d1047740b00c491798d0643672d147686e = true := by decide +kernel
theorem c256 : R 256 4 0x81605814ee80e0380e3d80e0c80ccb80e9d85a9c80e8a80cf019102c0a7840b02c1306c0b02c1b0340901c0b01c1b0bc0b02c0b029db0240702c0702c0d0340702c0706c1f01c0d01c1f02c0706c0b0340b0340d01c07069ea80e0180e0380e058060380e0880e0380e028120180a0180e0282a0280e0580e058320680e0380e0380ca5401004ba774010045f379953c43673c3c2808c = true := by decide +kernel
theorem c260 : R 260 4 0x20280e028060280e0280e028160380a1180a0480e0580a0084a038120580604812028160280a0280a0280a0282a038060930d001e300c4917c37061e56ac3b0606e81202800f1806008120380604812018020180a068920c866068320685a068d606876068309140b0040b004bb004b53ccb4664b53cc3c2888c = true := by decide +kernel
theorem c264 : R 264 4 0x2018060180600806018060080601816018060180a08806018160a802018260180601802018020180201800aa40100cc917c190d9e746c3b060648120281201812063d2033ce02802048160181208812013ca028160280e04812058060482204812058120280a0480a028121180a0181cd740b00c0300c05124055c40510c096b4051ac050ec055c0b4 = true := by decide +kernel
theorem c268 : R 268 4 0x200802008020081e008020080a00802008020780200802018020080200802048120182a0080602822208221983a0c82216822af15a1d35d01c0701c0702405014070141f01c130142301c1301c0702405014070141701c130141101c1301405014070141f01c1b0141f01c1b02407024170241702411024170140f0141f01415014230140f03a7680e0380e038120280a0f80e0980a0380a0f80e1c80e038120280a0b80e0980a0380a1380e1c80a0280a0f80e0d80a0380a0f80e0d8120b8120b81203812138120880a0780a0f80a2380a0f4b100c0300c0300c0a7b40100c0300c030040300c0300c03044030240300c0b0540100c1300c0300c030040300c0302c03001eb0019a = true := by decide +kernel
theorem c272 : R 272 4 0x20180600806008060180201802018020588205866058320586e058c202166053e08240300c0100c0100c0300403004030040b1040b0cc0b0640b0dc0b184042c40a7b90480200802008020080209806008020080200802008060580e1c80620806198060c8061b804f980630808572a900c0300c03009f100c0100c0300c03009ef0040300c0b00c030140302c110040300c0300c1100c010140302c150040b01c0509c0302c150040305c03001ea = true := by decide +kernel
theorem c276 : R 276 4 0x20380a02802028020380a028020180202810fd80e0280202826028120c80a0381a068020280a008060080a07806028060130d01c0701c0702405014070140703c0507c0704c0701c090140501c0505c070141101c1302405014070140706c0507c0703c0902409024170241102413014050141501423014150523a80601806018060182201814fc80201806008060180601822018060180601804d3806008060129e0180601822018060520e018160a8020580e0484e018160a8020182cfb8011340300c0100c0100c0300403004030040b1040b0cc0b0640b0dc0b184042d40a7d104 = true := by decide +kernel
theorem c280 : R 280 4 0x80a0280a028020280a018020480a0080a028060282a0080602812248121981a0c812168121e8105f810ff2a90040103c010040103c0103c0100405004010040f0040103c030040f0040100400789a90040103c030540500c050447b0445f06419041fd044d42f43a7820280a0080a0080204802048120080a07802028160288e0580a048ba04866068320485a0485a0487a04174aa4050040500405004030040501c09004050140100c05054010140301409124090cc0d064090b409184082e4087e968 = true := by decide +kernel
theorem c284 : R 284 4 0x200802008020081e008020080a0080200802078020080201802008020080204812008020182a0080602822208221983a0c822168221e1921d38500c030540300c1500c0300c030140302c1509a0300c0300c150840300c1500c0302c030540b0543900c15041fd00c0500c1502c1509c03009e46ac0b0540302c0502c0303c04804029120280e0080a0080203802048120080a098020580a028020780e0580a048ba04866068320485a0485a0487a04184b440100401004010042101401004010040f0040100403004010040100409024010040f00c1500403014111ec1117c1d0641123411350c10e9b8 = true := by decide +kernel
theorem c288 : R 288 4 0x201806018060080601806018460080601816018060180201802018060580e018160a8020182e0180201800aa401004010040103c010040101401004010040f004010040300401004010040902401004030540100c050444104433074190442d0443c32c3a70a0280e0280a028020280a0480e0280a0180202810ff80e0280a028120c802038260280e0681a0080a028060080a07806028060133500c030540300c0300c0300c0500c0b0540304c0300c1500c030840300c0b00c1102c150e40300c0300c0501c0b0540304c0300c0b00c0b0440304c0b0140b0540303c0b0440305a3a = true := by decide +kernel
theorem c292 : R 292 4 0x8160581605816058120280e0d81603816088350681605816058120280e0580e054160581606816038360580e058360481203816038160484e1280a0882cf540b02c0302c030040b01c0b02c0702c0302a0902c0100c010840b00c0b00c0b0440b00c0b00c0500405019548060182201806018060a8060181201816088350380601806088060182a108060181608836018060a80601810d98160180608806058108a8160884e05812058060440a0143900c030440300c0300c0300c0501c0b0440300c030440300c0300c0b0441b1340300c0300c0501c0b00c0300c0b00c0b0440302c0502c0301415059d6 = true := by decide +kernel
theorem c296 : R 296 4 0x8060180601802018060180608802018060580600806018060180a038060582a00806098060080600806002a900c0300a1100c0300c030140700c0b0440100c1300c0300c0301403004030040300c0b00c0100c0100c0100c005a201806018060180201806018060280e01816168060180601806018160080e0181601802018020180201800aa40300a1100c0300c0300c030140702c1100c0300c0300c0501c1102c2c83c0300c0300c0501c0b0540300c030240302c1100c050140b00c0f01415051e0 = true := by decide +kernel
theorem c300 : R 300 4 0x8060180601806018060180a038160a806098061080601806018060580e0582a0182601806018220180a1280e01826108060181a01816088060b80a028160a8060780a0a80a0f46102c0b00c0b00c0b02c070b40b00c0b00c0b00c0b00c0b00c0b00c05004143c20180601806008060180504806018160180605806018060180a038060582a0180a0180201826018020180203800b440300a1100c0300c03014070440b0441a84c0300c0300c1100c030142901c0b044030440300c0300c0501c0b00c0300c0900c0b044030140502c0301415059f4 = true := by decide +kernel
theorem c304 : R 304 4 0x201806088220180601806018060280e058220d8060182201806018060580e088160883601806018060280e0582a018260180605806058220182e0580a0582a0181e0282a0b44d00c0500c0302c5f02c4102c1902c3702cb9010e302a102d201806018060180205992058be058320586e059720219a054106440b02c0302c030040b01c0b02c0706c0302c0102c0104c0300c0102c0302c0302c0302c030140500c0303954 = true := by decide +kernel
theorem c308 : R 308 4 0x80e0280a0280a0080a028120380a0480e0280a1180a0181208802038260280e01802048120080a018020281e0180a01804c340501c010140100407004090240101413004050040702c09174090cc0d10c090b4090b4090f4083994080e0280a028060080e028120380a0080a0980a0488a0280e008060080a0180e02802018020281e0280600806012d100c030540300c1500c0300c030140302c1509a1700c0300c1500c1100c0500c1502c1509c4d00c030540300c1502c030540b0543900c03011b502c0302c0502c030121500a26 = true := by decide +kernel
theorem c312 : R 312 4 0x8060182201806018060a80601812018160883514806018060a84201806048060881608872018060a806013cce08160a8060182201816018220582213816048160181e044360146102c0b09c0b02c0b02c0902c0709c1e89c0b01c0b0540b02c2702c0b01c0b09c0709c4702c1509c0b02c086f40702c0702c1501c0901c0b01c2702c0888c0b01c0b04212812028120644a028120181202812008120481a0580604822023720480a048060480204812044460580604822048120581204802073490140488409014090121f02405024050221d014130240486c0901215024050241701205024110141281409012007d9eb021ba6dc0908a190940854c090241702117024150241645c09024090540908a76 = true := by decide +kernel
theorem c316 : R 316 4 0x2048111b81202806048120646a038120280204816018120881201808e58120180a03812048160181208812048160480a02812028120443a02806073ad00c1100c110423300c1d00c1100c1d00c150422f00c1d00c110223500c1100c030440300c1500c0302c030440b0440304c1100c030540300c087240b0540304c030440302c030440b0540303c1502c0902c1500c0f0221d02422b42058160d8160584e0d8160580e05836038361780e05836058161381605818e380e0d8160880e058160d816038160d80e0d83d1380e0584e0381a038360583a038160644a0583a068192241d042290741085c1d0441b0420706c108cc1d042027e1ec7a1c506a31071550741b0711b06c108bc1a4341b0722c8a97c = true := by decide +kernel
theorem c320 : R 320 4 0x81204806028120647e05812018060482202812028120481a04806023a603816018120182201812048109981202812048120380e0480e0288ce140901409014088f40900409014090040900c010241701409011d10240102401024030040905c090240102417024090242700c0866a01806088060182a108060181201822058220d806018060182a08472018060446e018160883519806018060a80601810e7816018060880605806088160884e0581205806044420147500c030841500c030540304403014030540b054268ec0300c150523900c0300c030140302c1509a2f00c0300c1500c0302c030540b0543900c03011cd02c0302c0502c030121f00a3a = true := by decide +kernel
theorem c324 : R 324 4 0x2048112281202812038121180204812068120280e048060683a0080a0280ced8320081204806048220080a03812038060282a048112180604806013ad0240502407024230240102405024010240303415004050140676409004090040900c0904401014070040903c070240806c0302401001ae8060182201806018060a8060181201816088352080601822018060a82201806058060881608836018060a80601810eb8160a806098060880605806088160884e058120582a0181e0447a0181d3140300c1d00c110740300c0b00c1d02c030740300c1100c1d00c1100c03031d502c0300c1d00c0b00c1d02c0304403074030740b06c0c8fc0305c110fc0b0340b00c0d0321c = true := by decide +kernel
theorem c328 : R 328 4 0x80e0380e0080e008120280a0380a0080e0980e0285a0380e0480e0280201802038260580e00802018020080603806012f9004010040100401014010040100401014010040100401014bb0040100c1501403014116c4110ddaf10c108e4110f0f94d9868060182201806018060a8060181201816088352080601822018060a8060181601822058220d8060182a01806043be0582a018260182201816018220582213816048160a8060781123806074b10240502404774090240102417024090240d17cf110c0d0dc0c8dc0d0f40c3d40c9110e = true := by decide +kernel
theorem c332 : R 332 4 0x20380d248120280a0380a038260f80a0f8560380e0480a0280e0280e0280e0280a0280e0280e0d80a0f80e0480e04812048120280a0280a0f80a0a828f0407024050140b0147b014190153b025390156501101012482fa0380e034920380e038020380e028120280a0380a0380e0285a0080e0980e038120380a01802038260580e0080600806038060133501c010040102c070040b004010040702c05174050cc05064090dc052dc05184043f90e = true := by decide +kernel
theorem c336 : R 336 1 0x40701a4902405014070140708c0508c2901c07022450140501c050a4070141101c230140501407014067840501c0901c090240902417014050140501415051f4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (cs c4)) (appendSafe (cs c8) (appendSafe (cs c12) (cs c16)))) (appendSafe (appendSafe (cs c20) (cs c24)) (appendSafe (cs c28) (appendSafe (cs c32) (cs c36))))) (appendSafe (appendSafe (appendSafe (cs c40) (cs c44)) (appendSafe (cs c48) (appendSafe (cs c52) (cs c56)))) (appendSafe (appendSafe (cs c60) (appendSafe (cs c64) (cs c68))) (appendSafe (cs c72) (appendSafe (cs c76) (cs c80)))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c84) (cs c88)) (appendSafe (cs c92) (appendSafe (cs c96) (cs c100)))) (appendSafe (appendSafe (cs c104) (cs c108)) (appendSafe (cs c112) (appendSafe (cs c116) (cs c120))))) (appendSafe (appendSafe (appendSafe (cs c124) (cs c128)) (appendSafe (cs c132) (appendSafe (cs c136) (cs c140)))) (appendSafe (appendSafe (cs c144) (appendSafe (cs c148) (cs c152))) (appendSafe (cs c156) (appendSafe (cs c160) (cs c164))))))) (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c168) (cs c172)) (appendSafe (cs c176) (appendSafe (cs c180) (cs c184)))) (appendSafe (appendSafe (cs c188) (cs c192)) (appendSafe (cs c196) (appendSafe (cs c200) (cs c204))))) (appendSafe (appendSafe (appendSafe (cs c208) (cs c212)) (appendSafe (cs c216) (appendSafe (cs c220) (cs c224)))) (appendSafe (appendSafe (cs c228) (appendSafe (cs c232) (cs c236))) (appendSafe (cs c240) (appendSafe (cs c244) (cs c248)))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c252) (cs c256)) (appendSafe (cs c260) (appendSafe (cs c264) (cs c268)))) (appendSafe (appendSafe (cs c272) (appendSafe (cs c276) (cs c280))) (appendSafe (cs c284) (appendSafe (cs c288) (cs c292))))) (appendSafe (appendSafe (appendSafe (cs c296) (cs c300)) (appendSafe (cs c304) (appendSafe (cs c308) (cs c312)))) (appendSafe (appendSafe (cs c316) (appendSafe (cs c320) (cs c324))) (appendSafe (cs c328) (appendSafe (cs c332) (cs c336))))))))
end Cp10u2d3
namespace Cp10u2d2
def R := chunk book p10u2d2 p10u2d3 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d2 i n := chunkSafe Cp10u2d3.safe ok
theorem c0 : R 0 4 0x204812068120683e04852068620481a0481a188120b81a188120b81a0481a0f8101681815812068120684a048760683a048320685e04052068121a86a068621a04e1a83204856068620683e06862188320681a068621804a068620684a188960684a068620683a06861a44090240d0240d0c4090340903431024290343102429034290242903409030230240d0240c084090440d114090440d0a40807c0d024350d40d0c43407435064090ac0d0a43406c0d0340d074300640d0c40d0c4311a40d0740d0c40d06c0d0c40d0c40d0a40d0c43112b488120481a0481a188121181a0485206812068620482e068620482e068120602e1502a04846068100981a0481a128121d81a0e8100886a178121781a0401e1a86a068621a01a1a85a04856068560683e0686218016068620681a1881a128622581a188623481a1281a1881a0e81a186e108c230bc1f0c4290a45908c3f0a4230a4230b808018050a46708c3f0a4230a4230a8030ac3b0bc6f0a8010bc2b0bc450c44b21ccb07c550c41f0c4310a4d1134293442916226 = true := by decide +kernel
theorem c4 : R 4 4 0x20380e0385e038460380e0480a0280e0285e038360285e03836030d2038460380e0480a0280e020ce038760288a039ce048620385e0285e150ca038460285e158760286a0280e0285e038a2170c60285e278ae0480e048560485604856048560285e0285e0285e0285da44090240d0240d0c409034090342b024290343102417034310241703409030610240d0240d0ac0817c0d0940905c0d0740905c0d02434174350342b0d05b034310d0590d4190242b0343106c0d094300bc0d0940d0740d0943112c0d0940d0c40d0740d0c40d0942b16c0d0c43015c0d074311a40d0c42b0b3c08120481a0481a048520681206862048520686204846068620485206812068102a81a04818298120b818288121181a168120881a0409e1a86a068621a09a068561a85e1a83204856068620681a188601281a0d8620c81a1881a1281a1881a1581a1481a0d81a1881a18862256b905c170904b094161242505c2411c170fc310a04505c2505843094170904105c3e0fc170903c0e8380dc25168340c8310ac240bc25070190c44b0945b09467074310c44b12a26 = true := by decide +kernel
theorem c8 : R 8 4 0x80a0280a0281a04812028121580a0f8121580a118121580a0f80a0281a04812028105180a1d8121580a118121680a0c8121a8120280a178562d8121589e0c80a1781a0281a1881a188121581a1881a1881a1881215812158121581214812158121580a1785e2266901c0701c2301c1f01c070d40d014070142f01c1b0142f01c1b01c23018a101c0627c0d014070109d0189b0142d01c190d4310d0290142b01c2f0142f0ac19014350142b01c050bc2b16c050bc071442f1143501c341343409c35064350b4050bc050bc050bc050bb3e1304b8a21f8362a8a20d1284985e0d85e0c8344887c4787628118451104383442104408943f876178b6288de178321d85c3e85c3d8a217832280c42c8a00e01a1785e1643901405014050d40d024050242b0141f0242b0141f024290141f0a879014041dc0d02405020750143b0242d0141902429010730a8710243502431014090ac4f0ec050bc050bc4f15c35014340c4350ec35064350b4090a4341bc2a1b4090ac090ac090ac090ac090ac090ac050bc2e1ab7a = true := by decide +kernel
theorem c12 : R 12 4 0x80a0280a0281a048121580a11812028121580a128121580a1280a0281a048121580a11812028106980a0b8121680a0b86a188620480a048560285e048560285e0680a0684a0689e0683a0689e048560283e0482e158b60285e0f90e048221489a0285e17a5a0484a048560483a04855bd405014050bc04344090140833c0502405020cd0140f024190140f010cb010c902405020c7014090140905c0503c090440503c08310c23040508c082fc2a2f405038290ec09060bb0640503c2f1bc350c4310d4350d43b0d07d0d4190d445024090c4080f04e0ec0905c09064090580f0b40905c0800c0904409563d480a0280a0286a068120283e048560283e15172048560281e048560281e028085b81a0480a0f812158085a854598105880a078121680a078121a80a17856048560285e150f604856188320285e1a0ba028121586857854568681c86a2786a0c86a278120b8121585400812088562b812158120b8562d8121585455812088562b812158545484901c0701c2301c2301c070d40d014070142f01c130142f01c1301c2301c2301c0629c0d01407010a501c130142d01c130d43101c230142f0a45901c130bc6f0142f0ac1901c1308c3f014350142f0ac050bc07144050bc071443501c340dc3513c350643513c0503c050bc05054050bb7a = true := by decide +kernel
theorem c16 : R 16 4 0x20b82c7d1f07b84a0b84a0b8487a82e1f85211848791e21282e1282e0e1c61187c6982c5814a128b4771d83a0ce1284a12082128941084a128ce128ce148521187e1f42501c2301c2301c2301c0701c090140501c0508c0704c0508c0704c070bc06284090c4040b4050a40708c0508c290b40701c083ac0501407014230a0e90142301c1308c3f01405014070143b0189b0141901c4502407024170243b024110242d0140f014230141501422d22028520280a0281a04812028121480a118121480a118121480a118507380a02818728120480a0483a181c602846028461489a048120480a048760210a0485a0288a04852021c20680a0607e0683a0688a0683a04852061be141ba048520485204852048520485204852028461187db840708c0708c0701c2301c0702405014070142301c130142301c1301c2f01c2302422368d901c230142901c23014230a0d701c06354090140501c0508c0704c230fc0508c29134050140501c050ec0620c050640739c0901c0905c090ec09044080440503c0508c050540508b5c = true := by decide +kernel
theorem c20 : R 20 4 0x2048109181a0481a042420623e048448e8b206812062360482e068320482e068108c81082a1a068120684a0482c75876068387285a0482e068106381a158121716c5381a1d13c450ee0c812228183081a0684a068481587606838118320684a068560683e0684828082068760f90e0683a1489a0622c8a2260684a0600e0683a0685a0840508c0444405014090140843c05024050210d0140f024190140f0242f010c90210b01423021090a4590140e0b43b0244441c450140f08c3f0240502105434090140905c0503c090440503c090140d034090ec0c2240d0640511409024090585410c0905c0904409058130b40905c0801409044090b3ac80a0280a0281a04812028121480a118121480a078121480a0780a0281a0480a1184e0484a0281e0483a0281e048120480a0485602206048760210e048320288a0680a04856062020684a0684a0683a0684a0482e0485204822048520482e148ce04852141fe048221489a04852148b1bd40501429014050340902405024290142302429014230242901423014043f40d024090140508c283a40906c310b40508c09024090140828c04274090ac050bc09064051140d0140c14c0d0940c1440d0c40d0640d074090a4090a4090a4090a4090a4090a40508c230fb48 = true := by decide +kernel
theorem c24 : R 24 4 0x80a118088881217808688121880a11812148522c80a0785233812148620c80a078461f80a0226a0480a0485218812028121480a078121480a07812028109080a0480a0482e0281e048220281e0480a0681a0485206126068320283e048120482e140920482e048220482e148ce0482e048520482204851db423089330bc1e4c4310a42908c29224230fc2e4a91a4342908c283d4230fc2908c2a3342b0bc2b0ec2f1bc2b0bc450c41f0c0470c44b0c4310a4670a4590a42908c3f0fa1c80e0380e0380e1780e1181a0480a0380a1780e0980a1780e0980e9785e068120280e0284a038260283a03826028120280e0285e038a20285e038a2028560485602856038460281e158b6038a21195a0282a1489a038a2179ce0680e0608a0684a068320684a0281e0285e0282a0285dbd40708c064bc064b40701c0702405014070112b01c130141901c1302431010c90112901c23011270a45901c122843b0142c4942d01c1308c3f01d2f0bc0846405014070bc043c8fc3c40704c050b407048d5064050140501c050ec0623405064071140901c0905c0905c090440905c0503c0402405054050b3c0 = true := by decide +kernel
theorem c28 : R 28 4 0x80e1780c97812188088880a1480e1180a118522c80e098461f80a118521680e098461f80e118460380e048089a80a0380a118509980e0980a1180e098461f80e038109180a0280e0282e141f60382602822038261187e0280a0280e028760312e028320388a0480e0482e0482e048220482e0281e028460282a02845ef40701c0707c1f03409014070142f01c130142f01c1301c0701c2f01c230340901407010f901c130142d01c1301409014070142f01c510142f01c510142b0242b0142b01c230142f0ac3b01c5108cad0142f0a45901c510bc450340703425034250341d034250140f0142f014150142edea038460325e04862021a202856038460283e148b2038260f8aa0283e15832038261187e0380e0383e0f8120280a0383e0283e15262038260283e038260f8aa0380e0480a0280e021ee038260285a038260280a0280e0283e038360283e038360480e040960482e048320482e0281e0283e0282a0283dd64090240d024090a4310340903431024170343102417034090340843c0c47c0908c0d0240d0940905c0d0740905c0d020cf0342b0242f0d435034310d0950d4190242b034310340d0940d0943112c0d074310640d0940d0ac0d07c0d0943011c0d0941f12c0d074291340d0943112c0d0940d0c40d0740d0c3c0 = true := by decide +kernel
theorem c32 : R 32 4 0x80e0380e0381a0480a0f80e0980a0380a0380e0327a0480a0780e0980a0380a0380a0680a0383e0280e0d83e0281e0682e0680e0681a0281e028460283e0283e0f9560280a158920c866158321686e15832158d6158755940701c0701c0d0240501c130140707c0501c070193b0240501c130140707c0501c050340501c1307c0501c1b07d310342506c5501c050341f0340d0141f0141f0ac5d064330acb32cd5b0ac610acb30a800a2a05816058160581606812038360580e0581605816052720480e0580e0581a0680e0d83e5581603836238160381a038360f816038360fa620581a0e81606816178820c8661726e178321686e1785a17a1d4040708c2301c0702405014070142301c130142301c1301c064b4090140501c0505c0704c230fc05044290b40704c070bc0707c0847c050a4050a40708c0505c283d40704c230fc05044291a40704c230fc050140501c050ec0626405064071140901c0905c0905c090440905c0503c0508c050540508bac = true := by decide +kernel
theorem c36 : R 36 4 0x20380e0380e008120280e0228e0080e0980e0228a0380a0380e038120080a078020380a038020381600816098020580e028ba0283202832028320486e0285a0287a020110e4090140901c0908c0900409014070040102405014064f4004e9390040905c01024090040905c0901c27014070240702c090345d034330644303437031430342d0343d0300689a0380a0280a0080e028020482e0080e098120380a028460280a038020081200812048020281e0080a0580a0488204832049a6068860485a0485a0487a04008fa407014050140101c050140100405021410040704c050213f01c050140501c0d0040d034010140f004050140b01409124090cc090b435064090b4092dc090f40800a08 = true := by decide +kernel
theorem c40 : R 40 4 0x202802028160080a0480205812138020081e028120b8020080a058120b80202810a980a018160029a0081605806048ba04832048320c8860485a0485a0492a04875044010040104c0103c010040103c010040101401004130040f004010040f00401004030040103c165440104c01004010040d03401004050540100c0504441044330442d14c190442d0443c0a43a98a00802058120681a0080205810a729a058121381a0081e068121280200802058120d81a0680a0181a0581a0681a1a8ba0c8661a2961a8321a85a1a85a1a87a1a04d0440300c0300c0300c1500c030240502c1100c0300c0300c1500c0302c0302c1100c0300c1500c030240d02c0300c1100c0b0240b00c1b1741b0cc194441b6441b384300941a52230 = true := by decide +kernel
theorem c44 : R 44 4 0x81605816058160584e0581606812038360582203836058220581605816138160581a0580e0d8160880e0d81608816052e6058160686a03836052e20383205822058360581a0f836038360f8320381a038360583a038360583a06862128d1774110441c5bc1d0416d074110c42906c2d0443e5ac11074105a41d041670441b0b4110fc1c591625815f0c15c56c570445b071590741b0c44a5241b0615706c3106c57074670c4691a24480209802078020080200802078020080202802008260081e0082e00826008020081e098020080201802008020080202812008020182a0080602822208220c8220c83a21822168221e05a1d4b10040105c01004010040f004170041700401024010040105c010040f04c0100403011530040103c01004010040853c0105c010040100c11024030241d1741d0cc194441d3bc1c5541d3802b0ea62 = true := by decide +kernel
theorem c48 : R 48 4 0x20180a0481a068160280604302058060680a0a8060181a0680a0580e0581a0681a0680e0386a2083219868bf86a0c86a1b86a3686826868ae38500c0300c030040300c0300c0100c030097d00c030240d00c0300c0900c0b0540302c0300c0102c4902c330297b02c1902c3702c6d0d03502970732008020082600826008020080200802038160082600826008020080200802038020082e0081e0081e008260383e058360082e008021280203822058020080606806038a624832198a4bc8a60c8a61b8a61e85c1953d00c0300c0300c0300c03054090140b0440300c0300c0300c030540900c0b044030097700c03009750240d02c0302c0902c030841102c0908c2902c0305c110fc1b1041b0cc191f41b1b41b0dc300bc1a5628a = true := by decide +kernel
theorem c52 : R 52 4 0x80601806018060080601806018060080601822018120280601806008060180202806008162481619816168160c81616816368101e814b237100c0300c0261c0300c0300c0501c0b0540300c030540300c0300c0500c0b05403009850418300c0501c1500c030340d02c1500c0b0140b00c0f11449064330b43706419064c61383a5c9629620180601806018220180201806018060182201802018060181a018020184a01804bb80601806088020181a018020181e0580e0484e018160a8020182e0588205866058320586e058c2058321a072052c14040300c0300c0100c0300c030040300c1100c0900c0302c110040304c0300c0300c0100c0100c030040b1240b0cc0b0640b1f40b0dc0b1b4340dc0a579e0 = true := by decide +kernel
theorem c56 : R 56 4 0x201806018060080601806018020180600806018060f80601816028060582a008060d80600806018020588205866058fa058320586e0592a0608a052d4f040300c1500c0300c0300c030140702c1500c0300c1500c1100c0500c1500c0300c030140302c1500c0300c050240b00c0b0140b00c27104270642734c1910c276485410c265a230812028120580a0580e0480a018160580e04822028120581a0580e048020581604812088120580602806058160880a0484606882068660c8860686e068c2060a606316062cd1340300c1100c0300c030540300c090140b0440304c110fc0300c1100c030540300c0b00c1100c030540300c086040b0540304c030440302c030440b0240b0540303c1b1041b0cc1910c1b0dc1b0f0501041a62294 = true := by decide +kernel
theorem c60 : R 60 4 0x20280a0480a04852028121180a07812028120281202810c980a0481e0281e0480a0480a0480a0483e0684a06322068120631e0482e1487e0482e048120484e148120482e048460484e048622e832198322186216862168621e8602b5b500c0300c030098700c030240500c0b0440100c1300c0300c03024030040300c0100c03004030040300c0102c4502c4102c3302c1902c3702c6b0204b0296e7d2018060a8060130e018220180a0382a018060a806018060180a038160a8060180601806028060582a018060180a0481601816028160184e1b84eca84e198323e84e368502484cb647500c0300c0300c030540300c090140300c0300c1500c0302c0302c1100c1300c030540300c090340b0540304c030440302c090440b0240b0540303c1b1041b0cc1910c1b0dc1b0f43011c1a63262 = true := by decide +kernel
theorem c64 : R 64 4 0x2008260081e0081e0080200802078020080202802008260081e0081e0b87e0081e0082e00826028460081e00802078020782cd28020082e0080608802008020034200808cc802008060a8020180a0888208832088320c8860885a088d82f8757c4010040100401094010040109401004170340100401001a3004010042500400684030040100401004250940d031970040105c250097700401004250599d00c0d06c030319114c410643314c1914c2d14c1914c6a1743aaca00802008260081e008020084a008020081a00802098020780200800cf80200802018020082e0081e0084a0b33a008260683e0084a0082e008021284a0081a1481a008020b804ba8020181a298920c83229832298322985a298782d875724010040d01c09034010019b019990340105c010340105c0101c0103c0d004250340c65c070340500c0d00c0d034070340c63c35104190cc346543506435234351b4350643416230 = true := by decide +kernel
theorem c68 : R 68 4 0x20380e0380e068120280e1380a0383e0283e0380e033b20480a0384e0280e0f80a0381a0680a0383607818cb80e0281a0f81a0680a0283e0fa620282a0283e159c6998661536289a26158c215aba150f54040701c070bc0707c0701c350340501c050bc070142f01c1b019d7019d501c0674c0d01407014070142d01c190d1d10d1cf0142b01c2f014350142b01c0508c2701c510bc450d4070d4350d4190d42d014050bc050bc050bc050bc2f062e4398e585e0f390e38560f854e283e1589a0f8aa17384e037cde83cdd370db898da8321536615362178562c90e1785e2235cca85cbf294d68d0d585a158549b8562b8562d8560c3511d40100417004010041700417004010040103c090040100417004010040103c16694030041700401001a3004010019f0219b0040105c210040105c170fc030440900c0900c0864c1d1041d0cc1910c1c69c1d1b41d0d8610eabc = true := by decide +kernel
theorem c72 : R 72 4 0x2058160580200816058162380205826058160d81606812038160581623800f381603802008020080e05804a681603882038320383203372038321686e0392a0313504401014090340b03405004087940b0340d03c010040d01c0b0340500c0d0340702c0d02c0d0d441064330d1d10d4190d4370d1e30d46d0d08070a05812008020681a0581200800f081a063be0581a0681e008020680e0181a0686a208321986a16868e786a0c86a1686a1e8683f33502c09004010340d02c09004007740102c250040d03c0d031db02c0d01c1b0340d0042500401004090340d01c030240d03435124190cc350b4346cc35064350b4350f4341f226 = true := by decide +kernel
theorem c76 : R 76 4 0x100802003fcfe814fd834fc802003ee0b3e8f6814f3800f0802073ca0082e0580209802003ba03814ec80a01334a780e05300f98160e272228820c864e93820c8321686cf83de0c8784f1152c40b02401004090240702c470040903c0b0240d02c0702401001ed02c090040f004010040901c0302409034410341906419031bf034190342d0343d030887aa0080203816038020081601802008020080e0081e058020980a03816038060381a0380e0380cf580a2080a19808de80a0c86a4680a1e80a0c808433ad01c0301c0701c0b00c0701c1101c0b01c0900c0500c0501c0b01c0a6040d01c0701c05104050cc046ec050642d0dc050f404274047a1ae = true := by decide +kernel
theorem c80 : R 80 4 0x8160081605816058160581e05816028020380205814f281a038160381603816018160388203866033ae03406038321686e0387a03120d740b02c0b0040102c0d0240702c0b02c0e7dc07004010040101c0b00c0b01c4101c1901c19019d501c190b43701c3d0188e61a0082600826008260080200802008020080e008020b802078020780209802008020b802008020382200802008020080e0580200806008060382a2082a0c82a0c82a0c8221b82a1e1421d49d02c0b02c010040b0040b04c0102c130340901c0b02c0706c0b0040b04c0102c0a7d40b01c01004010040702c0302c071ec07064070640670c070642d0dc070f40623212 = true := by decide +kernel
theorem c84 : R 84 4 0x8020582600816098160581a0480e0581603836058160580205826004120580d03802058260040203802008020080e058060580e0c80e6f80e0c80ce580e0c85a1b80e1e80c4b461004010240d03401004087f40b0040d0040f0340105c0b00413004010340702c0d014030340d01c0b0340b03435104190cc3472435064350dc35234350f434251fe816048020581e00812078160481a058120383604412008020481a04802003fe0480207802008020480e018120481a1681a7683219818e381a0c81a1681a368184941102c0a81c0b02c1306c0b02c1b0340901c0b02c0b02c0a7e40901c0b01c0b0340d01c0b01c0d01c1f02c0711c0b0340b0340d01c0706c2f1241917c2e7142f0642d0dc2f4542e8123a = true := by decide +kernel
theorem c88 : R 88 4 0x80e0380e038020380e0480a0280e0480e0280e0081601806028060380a2480a0c80a0c80a218121b80a4a80a1d80a0c2f901c0701c070040701c090140501c0501c0702407014070141502c0300c0500c070147b01419014190144302437014950143b01418692038120680a0080e0441a01802068190580e0281a048120680e01812068060482a008060286a248321986a1686a0c86a1686a3586a1d86a0c38502c0b0040102c010040b04c0b02c0102c130040b04c0b029fd0240702c0702c01004010040702c0302c07104070cc0742c06734070642d0dc070f406261ea = true := by decide +kernel
theorem c92 : R 92 4 0x81202812038120f8120042a0280e04806008120b41a0280e0280604812018020482e0280e0480e0180a0a812038360181206892068660c8860686e064260692a068760683113407014050140101c09024070140507c0500c05054010140f0140700c0101c0301403004030140910409064090640d10c090b4091ac090ec09061cc80a0380a0080e058060080a038090880e0180a04806008060280a028060282a0280a1181224812198122181a1b812358120c8121d8120c371014070140701403014070140b01c0508c0702c0501c05054090240902c03014050140b0140b014150140508c09174090cc0910c0d0dc091840828c0883c09061fe = true := by decide +kernel
theorem c96 : R 96 4 0x20380e038020380e01802038260380e0480a0280e0280e0180a0a8020382605806018020180e028920286602a16028860486e028d60287602830e640701c090140501c0501c070141f0040704c0701c050140700409014030040b00c030040301c050640537c050640510c090dc050f4050ec05061cc80e0380e038460480a0280e0280e0380e0480a0280e0280e0282a038260280a0280e0280e23812038120480a0a8120b80a0280a0a80a118562483219856218621b8561e8561d8560c48901c0701c07004090240501c0501c0701a1501c0500c050540101c0b00c030040301c051ec0506405064050642d0dc051ac050ec05061ae = true := by decide +kernel
theorem c100 : R 100 4 0x20380e0380e0480a02846038260280e0283e038720380e0480a0282e038260280e0284e038720280a0283e038360280e0283e038360482e0482e0480e0484e048220281e028460288e0283e158ba0c866158321686e1543a158c215155724390e4390e4110541f0e4470e4390e411054270e4470e4150541f06c470e427044270e44707cad104190ccad0642d0da1b0ecad439a4802008020080200802098020080200802008020082e008020081e0080209812008020080200802008020080201816018920186601832018860186e0143201878538750940300c0300c0100c0300c0100c0300c010141700c0302c150040304c0300c0300403004030040b1040b0cc0b0640b10c0b0dc0b0f4042940a859cc = true := by decide +kernel
theorem c104 : R 104 4 0x209826098260b81e078260f826098260b81e07825148260781e078260f8360b8260882e0a83e2b8820c8662b8321686e2b8d459874d240300c0300c0289c030040300c0300c028940100c0300c0500c0100c0f00c0300c03044030040500c0100c0f02c070142700c0b0540100a2302c4102c3302c1902c3702c6102c19020b102a2098a00802008020082e0081e0082e0081e0080204802008020082e0081e0082e0081e0080201802008260081e0081e0081e008020681a0082e0b33a00826018220082e0082e0b80209806088020b8060483a2083a198a60c83a1683a1683a1e15e1d60504c1304c1305c0f03c1307c1304c1305c0f03c130441303c0f03c1307c1b05a1f04c1105c1507c57104190cc570642d0dc57578ad0e9ae = true := by decide +kernel
theorem c108 : R 108 4 0x20380e0380e0480a0280e0280e0780a0f80e0980e038120280a0380a0b80e02822038260480a0280e0280e0d80a0f80e12812048120482e048220482e0280a0282a02846158920c866158fa1886e158c21517a154595441304c1304c1703c0f04c1f04c1304c1703c0f04a2704c0f03c0f04c1f06c1704c1105c1507c57104190cc570642d0dc571a8b90e9a4802008020080207802008020082e0080200802008020082e008020080200800ec80200346008020082e0080200802098020081e008020b8060327601816048220188201866018320186e014560192a018305b8754f40104c0104c0104c0104c010040100401004070040104c0104c0105c0103c0103c0104c0308c0104c0104c0104c0105c0103c0103c0104c028940104c01004010040702c01004030040301c15104150641506415064110dc15250b50eae4 = true := by decide +kernel
theorem c112 : R 112 4 0x802008020780207802008020780200802028020081e0081e008020081e008020080600809188020780207826008020681a0080207804c28020180a08892088660885a298320885a088786287531401004010040105c01004170040f0040f0040f0240100401004170040105c0103c0103c0103c0300401004010940103c0103c010940d0340105c0105c21004170041705c5500c1100403044084fc03054088ec1d1041d0cc530641d2341d65c1d060c30eb2081e0782e0782d1c81e0b81d1b81e0b81e0b46a0782e078220784a0784a12414ed82e0b43e083060b8211988a20832198320c85a168321e1821d39901c05014010140101c050140100c01014088c4070040504c0501c0d0340101405004030117d0040301409124090cc090b435064090b409184082fc088b9ea = true := by decide +kernel
theorem c116 : R 116 4 0x80a0380a0280a0080a0380a028060080a0446e0380a0280a0283e0080a0780a0381a028020280a0180a0a8020180a04892048660485a1a8320485a0487a0419a044850940100413004130041300401004010040101c010040104c010040f0040100c0103c0104c0104c0105c0103c0103c0104c030440104c01004010040702c01004030040301c15104150cc149041510c110dc150f0cb0eaa8802098020780200802008020780200802028020081e0b47e008260281e1187e0081e008020081e098020080201802008020080204812008020182a0080602822208220c8220c83a0c822168221e1921d5010040103c010040f004010040f0040f00401014010040103c130040103c01004030040f0040f05a35004050040f0040f004010020c774010040f00c1501403014111241117c110dc19064108f411350c70ea8a = true := by decide +kernel
theorem c120 : R 120 4 0x2018060880601806018060180a038160880601806088060180601806018060180a03816018060181601816088060580a058060da320d8666bac20da2e0db32141d20d4910e40300c0300c0100c0300c0308c0100c0300c03004030040300c0b01c0302c150040309c030040b1040b0cc0b10c0b0dc0b0640b0f40834c0a919cc80209802078020782d228020980a11802078020080200802078020080202802008020081e00802008060080200802008120480200804c38020180a0885a08882088660e8320885a088786887531401004010040f0040100401014010040103c010040103c010040100c010040f05a39004050040f0040f004010040d034010040f00c1500403014111241117c110dc530641123411350cf0ea58 = true := by decide +kernel
theorem c124 : R 124 4 0x200802008260082600802008020080203816008260082600826008020080200806058020b80207802078020980e118160d80200802078020382a058020081a0080e0382a3d82a2f8292f82a0c85a1b82a1e85c7653d02c0b06c0b02c0b02c0b02c090140706c0b0440706c0b0440b02a5d02c0b02c0b0142306c0706c2f0b40b02c0b02c090140706c0a96c070640b0440b02c0d02c0706c0b0740706c0b074090240706c0b0740706c0b074090a425132da822084b12b4aa0e8220e822148460d8320887e0e4a52883a0883a088361187d248361649d238211042d073d1268ae0888a0e838c583a0d8320e896148520d89a0e8ce1489a264610040105c01004010040f004170041700401024010040105c010040f04c01004010040f0040100401021e70041700403021530040100c11024030241d4641d0ccd75841d45c1c92c1d4d0eb0ea62 = true := by decide +kernel
theorem c128 : R 128 4 0x806018220880601806018060180a038060182201806018060580e08806018060180a038160a806098060181601816088060b816028160a806078362083619832218361b8361e8507a835334b100c0300c0300c0100c0300c030140700c0300c0300c030040700c0100c0100c0102c7b02c1902c1902c1902c3702c3d010f302a52692018053280601806018060180a038160880601806018060280e08806018060180a038160a8060180604806058220180a028160181e229920c8be0c8321686e0c9707e1e12e4a11840300c0300c0100c0300a6300c0302c0300c0300c030140700c0500c0b05403004030040b1ec0b17c0a9840b0640b0dc0b0f4043bc0a969b8 = true := by decide +kernel
theorem c132 : R 132 4 0x80e0380e038120280a1180e0980a0380a0380e038120280a0780e0980a0380a1380e0280a0283e038260280e0280cf58120b8120b812038120480a0780a1180a2380a148ba148660c8861686e1496e148c2141fd4f40300a6500c0300c03014070440300c0300c1100c030142901c0b0441b00c0300c0300c0501c0b00c0300c0900c0b044030140502c0306c5f06cdf0644306c3706c3d0a0fb06a588ea0180601806008060180601822008060180201806018060280e018160a802018260180201802058ba058be05886058320586e0587a021f2054ace640300c029940300c0300c0501c0302c110040304c0300c0300c0500c0100c0100c0300403004030040b1140b1040b17c0b0640b0dc0b0f4043dc0a951e0 = true := by decide +kernel
theorem c136 : R 136 4 0x8020081e00802078020080207802078020080a008020081e0082e0080a0081e00802078020081e01802078020080200808f6802008060a80a0180a0888208832089b20c886084d208878828753140100413004010040104c01004170040101c010040104c0100407004130040104c01004010040702c010041300c0104c01004030240301c1566c15364151f4150b41d364151b50d4324480200802098020980200802008020080e00802098020980209802008020080210806008020780207802078020980e11802098020080207802034220580200806008060382a2482a0c82a0c82a0c8a61b82a352061d5510040100401004130040f004170040100409004010040104c0103c0105c010040100c01004130040f0040103c01004090340105c0104c030440105c0105c0100c11004030241d1041d0cc5310c1d0b41d0b41d0f1010eab2 = true := by decide +kernel
theorem c140 : R 140 4 0x2008020780200802008020080a008020081e0082e0080a0081e008020081e008020080600802008020080a04802008060a8020180a0888208832089b20e8860891a08878878751840701405014050040501c05024070140508c0500c05044010140f0140700c01024050040500c050540100c050244902419024d9034430242d0243d0210d0226e7fa00802008020082e0080200802078020781200802008020b802008020780207802078060080200802128020081e0084a0481a008020b8020b8020b80608802018120182a044da0e8820e866298860e91a0e8320e830858755e4070140501403004070140901c010141301407004030040500c090140100c05054010140300409104090640934c0d10c090b40918408424089a9cc = true := by decide +kernel
theorem c144 : R 144 4 0x81204802028120581213812008020482e0281202812048020280e053e6008120082e008120480a0480e0580a0488e068ba068660c8860651a0686e0650e0692a068750940300c1d00c0300c0304403074030441ca2c0300c0d00c0b07450a240305c0300c1d00c110740300c0b00c1d02c1d1442d00c0304403074030440300c0c7c40b0740305c030740302c030740b0741b06403074030740b06c0ca1c0b0340b074030940ca140309334822085060e8220e8214083a084fe088353e4f53c8221f83a084ee0e821349b20e8220d821258361691e0e8211e4550c424f78362b82237838d383a0d838aa8360c4ea0d2860d8ae0e8cd394e20e8cd3b40104c0103c0105c0104c0503c230fc0103c01004010040103c010040101401004010040f04c010040100c010040100401014090040100c150040301411064113b4110641d10c110b4110f1110ea6c = true := by decide +kernel
theorem c148 : R 148 4 0x8020082e00802008020780200812008020082e0080207802008060082e0080207802078020980200810fe8020b802018020b802078020980608812138060483a2083a198322183a1b8394983a1e23e1d5010040105c01004010040f00401024010040105c0103c170040100c0105c010040f0040f0041300401021fb0041700403004170040f0041300c110242700c0907441074332d443074370728b0743c47536a020481148812028120381211802048120280e04806008120b80a0280cfc8120081204806008120b80a0381203806048220480e138060481a2481a198322181a1b8193f81a1e8188d8194749d0040105c01004010040f004170041700401024010040103c13004010240105c010040f0040f00401002147d40105c0100c0105c010041300c11024030241d3241d17c190641d0dc1c9dc1d469190ea76 = true := by decide +kernel
theorem c152 : R 152 4 0x20380e03802038020480a0280e0080e0980e038120380a00806024c6008160380201806008060180e028f60283202832028320486e028c20224e0252cf0401004010040100401004010040700401004010040700401004010040300401004010040302c01004030040301c151041510c150641558c1158c150f52f2c1f48020082e008020782600802048020b802008020081e0b52a0082e0082e0080204522008020081e0080200802044020082e008060082e0080201822048060483a2f83a6f9e22183a1b8394183a1e2461d5010040104c0f0040103c0105c010140103c010040f03a95004010040f0040f00401014010040103c01004030040f0040100401011ff0040100c1501403014110dc113b41117c1910c10a04110f1210ea76 = true := by decide +kernel
theorem c156 : R 156 4 0x20082e0081e0081e008260384600826008260080200802008020080d4e802008020082e00802008053280200802008020381600802018020180e0a8320a8820a8320a8320886e0a878978752c4010041300401004010040101c01004010040101c0104c0104c0100417004010041300c1100401004010040702c01004030040301c153241517c1542c15064110dc154692d0ea3080e0380d4e80e0380e0080e0480a0280e0280e0380a11802038260380e0480e02806028220081603802018020180e028f60283202832028320486e0287a022560253509401004010040100401004130040f004130140100401004010040104c210040f0041303c5500c01004010040104c0103c0104c0501c0105c010040f0041700c0100c045140305404a6411104110cc110641d234111ac11061290ead0 = true := by decide +kernel
theorem c160 : R 160 4 0x8020981e1f802008020081e0b80200802028020081e0980200802008020284600802008020782d4a802008020182200802008020080904802008060a8020180a0896a089e60896a5a886089e6088789aa6d4540701a9d02405014070140708c0701c08a4405014070142901c050442901c050140501c0501a070140702407024090240905c0501405014291ec290653b10c2d4e4290f4284cc28a824480e0353a0480a0280e0280e0983e0380e0480a0280e0280e0280e0280a0280e0280e0d80a1180e0480e04812048120280a0280a0f85624832ce8560c85a1b856b2854988554f46108c22a842f07a9f0c4290a4230a4230fc590a4592242ea6a8e9bc2908c2908c290b4230fc2a90c2b0bc2b0ba050ac190bc6f0c41f0c4310c4190c44b0a4290a44d0a4590a44d1323a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (cs c4)) (appendSafe (cs c8) (appendSafe (cs c12) (cs c16)))) (appendSafe (appendSafe (cs c20) (cs c24)) (appendSafe (cs c28) (appendSafe (cs c32) (cs c36))))) (appendSafe (appendSafe (appendSafe (cs c40) (cs c44)) (appendSafe (cs c48) (appendSafe (cs c52) (cs c56)))) (appendSafe (appendSafe (cs c60) (cs c64)) (appendSafe (cs c68) (appendSafe (cs c72) (cs c76)))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c80) (cs c84)) (appendSafe (cs c88) (appendSafe (cs c92) (cs c96)))) (appendSafe (appendSafe (cs c100) (cs c104)) (appendSafe (cs c108) (appendSafe (cs c112) (cs c116))))) (appendSafe (appendSafe (appendSafe (cs c120) (cs c124)) (appendSafe (cs c128) (appendSafe (cs c132) (cs c136)))) (appendSafe (appendSafe (cs c140) (appendSafe (cs c144) (cs c148))) (appendSafe (cs c152) (appendSafe (cs c156) (cs c160)))))))
end Cp10u2d2
namespace Cp10u2d1
def R := chunk book p10u2d1 p10u2d2 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d1 i n := chunkSafe Cp10u2d2.safe ok
theorem c0 : R 0 4 0x2088220e0fa0e8203d83a08862148343c8221f0ee0883a080ea0e820398220d0e20887e0e0dc360d434860338362b0c8318383083a1889428836188362b83a3388a20832198323e85a1b83236014040bc2e51505c17094170945505c670944b05c2505c3105c2505c251541616c2416417094170705713c6f0585513c1713c4f0c0530944b09455094250c44a1441d0c49b174190cc1910c9b0b49b0b49b0f0070ea768461185e0f862148522c8461f852118521185c2709825852338461f8521185211854248542385e378542285e1585c218622590e6583e2a8620f86218852688b2448ba0c8660c8861686e4485a4487a44001450400f83c0e8380dc89164880d45932c8906459328320c02e0b02b16028098250e8230b0210601e0701a060170e814048110600f1100d6380a020070e805060030b48955c88004892fc890b258 = true := by decide +kernel
theorem c4 : R 4 4 0x2098260987e0987e098262784a07826178260987e0987e098246584a0782464826278960987e178b2098de0789e078de2d85e2889e090d22782a17946248320c9460c9462185a1b9461e0321d4c4318c50bc1f0c4290ac1f0ac1f0a8c307c3f0b8c02f8bc2ec1e2e0b70ac562d43f0a8b30ac2f0bcad15c310bc310c42b15c3112c2b0ac2b15c2b16445124190cc1910c2d0dc191a8170ec1906262160578a21f8362a8a20d1585585e0d85c548345387c52146281404f1384d8344c12c4a894490aa178b6288de171221711e2885e568ac408a0330a61785c2188a2083219118458320c85a1b8321e0280950105c17094170944b05c2505c2516c1719c3105c2505c2422417094170945b0588707417094171388513c2516c4e20c302042512c93070610941d0c41d15c301fc9b104190cc191f49b2349b1b49b0600d0ea8a = true := by decide +kernel
theorem c8 : R 8 4 0x20987e0987e0987e098260982e0781e0984609826378245182e2581c2d81e338261f8260982c7c81e078261187c7b82e0781e0916c4b82e0b8202b82a1189a2089a0c89a0c8322185a1b89a4a04a1d4ed03c0f03c0f0941705c5b03c3f05c0f0ac2503c0f0941705c5b03c3f05c0e3d41713c4b12c1703c2b0bc2503c1d13c1716c0f1541115c2f21c1d0acaf104190ccaf10c9b0dcaf064af1a81f0ea6281e0781e3781c7982e0782c7881e0b81c7781e071da071d60b81e0b1d20782e078220782c731c87181e1f1c06f81c2a89e258962789c591220b82e250dc3682e08092228920c8661685a0c8321685a0c8780e8754f40f03c0f03c4f0941703c5505c5b03c55168dd0ac0f03c0e36c2505c0f1541716c0e3645a358d503c1713c0f1bc5b0ac2e23c4e2140f05c5b138d3168d01ac4f0442a1141115c2b2b0ce334af104190ccaf0642d0dcaf1acaf0601b0eae4 = true := by decide +kernel
theorem c12 : R 12 4 0x20b82c9984a0b84a0b2621225e0b87c969961282c9582e1282c9482c8b22a1282e0e82c7c84a0b1d2128b60b8dc6d1945f13e121121283a120b2128b6128aa0e0e09390e0e09a228820c8660c8861686c922460c878178755e40f0fc0e4840f03c1703c1647c0f05c0e4740f0946f038eb0591b03c3e464590385b05c0f059164541703c1103c1703c25090bc2741705c101d4170404b114410641906419064430b42d0643c0b43a9da0781e0781e1282e0b81e0b8ce0787e1481e0781e1282e0787e3283a0782e0b82e0782e2d81c891744d84a0782e2d8488883a128221482226850878d2208d2198322191a468d21e8d20c0561d4c5044104310a4241d0441d0442908c1a41c110fc1c41103074110741108c3e3d8f5040d4320b82641b159003fc1d070730741a1c41d12c290a41b1341d19c45104190cc1910c2d0dc190f028098fc3ea76 = true := by decide +kernel
theorem c16 : R 16 4 0x81e1f81c9082e3781c7982e2581e1f8522c81e3381e0728e0b81e0b8ce2582e078520782e0782c9881e0b81e0881e0b81e1284a141560b82e080f60b822148d2168d276832198323e8d2168d23606e1d50108c225142f079430c4290a42308c3f1642e4e92a4742908c2908c2841c230fc2a3bc2b0bc2b0b8a90a8c30bc6f0c41f0c4310c0790c44b0a4290a44d0a4592244906433064430b4372243d2203522140a020982609826098de0987e1282e07826178260926a3784a0b81e0983a0981e0b81e0985e2881e2d82e2d81e2d8261f82a2b8a25684a090ee1282a179462083219946219460c85a1b9461e0661d4c504c3f0493f0493d04c1304c1703c0f0493b04c1712c0e3ac0e4e4130f9371641228c124d46f0592903c0f04c6e4110304c0f03c0f048c02841704c1105c1413c451ec1906419064190642d0dc190f0310ea8a = true := by decide +kernel
theorem c20 : R 20 4 0x826378249f82e2581c9081e338261f8462c8261f8261f87e098260b81ca381e09844a2826098260b2660781e09820868260781e078246215e0b8260882e0a84626832269be268320c8861686e268781f8754541304c13154550941703c130bc1304c1304c6f04c3f0941703c1242c1303c1703c130bc5103c5b05c5b03c5b04c3f0b8c3144ad09413074250542f28c490641928c4328c1926c3728c3c0f43a98a0987e0927e0b896071e6078b60987e0f8b2098aa09826098aa2a82e0781e098aa0f286098260982e0781e092120981e0781e0983e0d82e090fa0b82a0f8ae228ae208322f8ae0c85a1b8ae350761d4ed05c170941705c6712c2505c3105c2505c250591f0912f05c3f0941707417094163c42516c171bc4f13c302b42512c250742512c2516c251541c1e42512c1d0c49b104190cc1910c9b0dc9b2349b0f0390ea8a = true := by decide +kernel
theorem c24 : R 24 1 0x104c3f0fc1304c1703c0f04c2304c130493d05c0f03c13044130fc131bc13154164bc0f19c0f19c130fc1041c130fc0f03c0f048c62c41704c1105c1508c4d1044d0cc4d42c1910c2d0dc4d0f0410ea76 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (cs c0) (appendSafe (cs c4) (cs c8))) (appendSafe (appendSafe (cs c12) (cs c16)) (appendSafe (cs c20) (cs c24))))
end Cp10u2d1
namespace Cp10u2d0
def R := chunk book p10u2d0 p10u2d1 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d0 i n := chunkSafe Cp10u2d1.safe ok
theorem c0 : R 0 1 0x300b82c0a82809d5732825328220801e0701b3281805814048100380c028093f006014be00c45104190cc1910c2d0dc190f0010e9a4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (cs c0)
end Cp10u2d0
theorem close10u2 : ¬Possible full target (MorningSuffix.rootState 10 2) := Cp10u2d0.safe 0 _ (by decide +kernel)
end ExactFront

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness13 : Circuit := ⟨[⟨.or, [0, 3]⟩, ⟨.and, [0, 5]⟩, ⟨.not, [7]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [6, 10]⟩, ⟨.not, [11]⟩, ⟨.and, [2, 12]⟩, ⟨.or, [3, 13]⟩, ⟨.and, [1, 14]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [12, 16]⟩, ⟨.or, [15, 17]⟩], 18⟩
theorem upper13 : HasCircuitSize 6 (fun x : Fin 6 → Bool => (14870867277012913216 : ℕ).testBit (tableIndex x)) 13 :=
  ⟨witness13, by simp [witness13, FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_127383__k13

open PEqualNP.Outside.V_meta_127383__k13 in
theorem PEqualNP.Outside.V_meta_127383__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14870867277012913216 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14870867277012913216 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) := by
  refine ⟨upper13, ?_⟩
  intro s ok
  obtain ⟨b,u,total,bm,um,run⟩ := Core.MorningSuffix.counts ok
  by_contra! short
  by_cases h : b ≤ 9
  · apply ExactFront.close9u3
    exact ⟨b,u,h,by change u ≤ 3; omega,run⟩
  · apply ExactFront.close10u2
    exact ⟨b,u,by change b ≤ 10; omega,by change u ≤ 2; omega,run⟩

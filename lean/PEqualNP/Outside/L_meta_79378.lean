import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_79378_aux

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

end PEqualNP.Outside.L_meta_79378_aux

namespace PEqualNP.Outside.L_meta_79378_aux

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

end PEqualNP.Outside.L_meta_79378_aux

namespace PEqualNP.Outside.L_meta_79378_aux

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

end PEqualNP.Outside.L_meta_79378_aux

namespace PEqualNP.Outside.L_meta_79378_aux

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

end PEqualNP.Outside.L_meta_79378_aux

namespace PEqualNP.Outside.L_meta_79378_aux

private def delete (xs : List Nat) (a : Nat) : List Nat :=
  xs.filter (· != a)

private def retain (xs : List Nat) (keep : Bool) (a : Nat) : List Nat :=
  if keep then a :: xs else xs

private theorem delete_set (xs : List Nat) (a : Nat) :
    (delete xs a).toFinset = xs.toFinset.erase a := by
  ext x
  simp [delete, Finset.mem_erase, and_comm]

private theorem retain_set (xs : List Nat) (keep : Bool) (a : Nat) :
    (retain xs keep a).toFinset = optional xs.toFinset keep a := by
  cases keep <;> simp [retain, optional]

def covers (pairs : List (Nat × Nat)) (xs : List Nat) : Bool :=
  pairs.all fun (a,b) => xs.any fun w => w.testBit a != w.testBit b

theorem covers_of_run {d out s : Nat} {xs : List Nat}
    (pairs : List (Nat × Nat))
    (valid : ∀ p ∈ pairs, d.testBit p.1 = d.testBit p.2 ∧ out.testBit p.1 ≠ out.testBit p.2)
    (h : Run d out s xs.toFinset) :
    covers pairs xs = true := by
  refine List.all_eq_true.mpr fun p hp => ?_
  rcases valid p hp with ⟨domain, different⟩
  apply List.any_eq_true.mpr
  by_contra! no
  apply different
  refine h.agree p.1 p.2 domain fun x hx => ?_
  have off := no x (List.mem_toFinset.mp hx)
  simpa using off

private def put (d : Nat) (xs : List Nat) (w : Nat) (test : Bool) : Bool :=
  (w != 0) && (w != d) && !(xs.contains w) && test

private def allow1 (test : List Nat → Bool) (z a : Nat) (rest : List Nat) : Bool :=
  test (z :: rest) || test (z :: a :: rest)

private def allow2 (test : List Nat → Bool) (z a b : Nat) (rest : List Nat) : Bool :=
  test (z :: rest) || test (z :: a :: rest) || test (z :: b :: rest) || test (z :: a :: b :: rest)

def expand (d : Nat) (xs : List Nat) (test : List Nat → Bool) : Bool :=
  xs.any fun a =>
    let rest := delete xs a
    let z := inverter d a
    put d xs z (allow1 test z a rest) ||
      rest.any fun b =>
        let r := delete rest b
        let c := gateOut d true a b
        let q := gateOut d false a b
        put d xs c (allow2 test c a b r) || put d xs q (allow2 test q a b r)

private theorem allow1_complete (test : List Nat → Bool) (z a : Nat) (rest : List Nat) (ka : Bool)
    (wins : test (z :: retain rest ka a) = true) : allow1 test z a rest = true := by
  cases ka <;> simp_all [allow1, retain]

private theorem allow2_complete (test : List Nat → Bool) (z a b : Nat) (rest : List Nat) (ka kb : Bool)
    (wins : test (z :: retain (retain rest kb b) ka a) = true) :
    allow2 test z a b rest = true := by
  cases ka <;> cases kb <;> simp_all [allow1, allow2, retain, Bool.or_assoc]

theorem next_of_run {d out s : Nat} {S : Finset Nat} (h : Run d out (s+1) S)
    (xs : List Nat) (repr : xs.toFinset = S) (test : List Nat → Bool)
    (admits : ∀ ys : List Nat, Run d out s ys.toFinset → test ys = true) :
    expand d xs test = true := by
  cases h with
  | unary a keep aoutside fresh useful child =>
    rename_i tail
    have ma : a ∈ xs := List.mem_toFinset.mp (repr ▸ Finset.mem_insert_self _ _)
    have z : inverter d a ∉ xs := fun e => fresh (repr ▸ List.mem_toFinset.mpr e)
    have rest : (delete xs a).toFinset = tail := by
      rw [delete_set, repr, Finset.erase_insert aoutside]
    have covered : Run d out s (inverter d a :: retain (delete xs a) keep a).toFinset := by
      simpa only [List.toFinset_cons, retain_set, rest] using child
    apply List.any_eq_true.mpr
    refine ⟨a, ma, ?_⟩
    have wins := allow1_complete test (inverter d a) a (delete xs a) keep (admits _ covered)
    simp [put, z, useful.1, useful.2, wins]
  | binary a b conj ka kb neq an bn fresh useful child =>
    rename_i tail
    have ma : a ∈ xs := List.mem_toFinset.mp (repr ▸ Finset.mem_insert_self _ _)
    have mb : b ∈ delete xs a := by
      have hb : b ∈ xs := List.mem_toFinset.mp (repr ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      simp [delete, hb, Ne.symm neq]
    have rset : (delete (delete xs a) b).toFinset = tail := by
      rw [delete_set, delete_set, repr, Finset.erase_insert (by simp [an, neq]), Finset.erase_insert bn]
    have covered : Run d out s (gateOut d conj a b ::
        retain (retain (delete (delete xs a) b) kb b) ka a).toFinset := by
      simpa only [List.toFinset_cons, retain_set, rset] using child
    have wins := allow2_complete test (gateOut d conj a b) a b (delete (delete xs a) b) ka kb
      (admits _ covered)
    have z : gateOut d conj a b ∉ xs := fun e => fresh (repr ▸ List.mem_toFinset.mpr e)
    apply List.any_eq_true.mpr
    refine ⟨a, ma, ?_⟩
    rw [Bool.or_eq_true]
    right
    apply List.any_eq_true.mpr
    refine ⟨b, mb, ?_⟩
    have notZero := useful.1
    have notFull := useful.2
    cases conj <;> simp_all [put]

theorem done_set {d out : Nat} {S : Finset Nat} (h : Run d out 0 S) : S = {out} := by
  cases h
  rfl

end PEqualNP.Outside.L_meta_79378_aux

namespace PEqualNP.Outside.L_meta_79378_aux

private def orderInsert (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: orderInsert x ys

def ordered : List Nat → List Nat
  | [] => []
  | x :: xs => orderInsert x (ordered xs)

private theorem orderInsert_set (a : Nat) (xs : List Nat) :
    (orderInsert a xs).toFinset = insert a xs.toFinset := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold orderInsert
    split
    · exact List.toFinset_cons
    · simpa only [List.toFinset_cons, ih] using Finset.insert_comm x a xs.toFinset

theorem ordered_set (xs : List Nat) : (ordered xs).toFinset = xs.toFinset := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [ordered, orderInsert_set, List.toFinset_cons, ih]

def key (ws : List Nat) : Nat :=
  ws.foldl (fun h w => ((h * 11400714819323198485) ^^^ w) &&& 18446744073709551615) 1

private def binarySearch (read : Nat → Nat) (h : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    if lo < hi then
      let mid := (lo + hi) / 2
      if read mid < h then binarySearch read h fuel (mid + 1) hi
      else binarySearch read h fuel lo mid
    else lo

structure Table where
  count : Nat → Nat
  read : Nat → Nat → List Nat
  readKey : Nat → Nat → Nat

def Table.locate (T : Table) (s : Nat) (xs : List Nat) : Nat :=
  binarySearch (T.readKey s) (key (ordered xs)) 16 0 (T.count s)

def Table.tracked (T : Table) (s : Nat) (xs : List Nat) : Bool :=
  let i := T.locate s xs
  decide (i < T.count s) && (T.read s i == ordered xs)

theorem Table.tracked_set (T : Table) (s : Nat) (xs : List Nat)
    (found : T.tracked s xs = true) :
    ∃ i < T.count s, (T.read s i).toFinset = xs.toFinset := by
  simp only [Table.tracked, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at found
  exact ⟨T.locate s xs, found.1, by rw [found.2, ordered_set]⟩

def Table.blocks (T : Table) (d out : Nat) (pairs : List (Nat × Nat)) : Nat → List Nat → Bool
  | 0, xs => !(xs.contains out)
  | s+1, xs => !(expand d xs fun ys =>
      decide (ys.toFinset.card ≤ s + 1) && covers pairs ys && !(T.tracked s ys))

theorem Table.no_run (T : Table) (d out : Nat) (pairs : List (Nat × Nat))
    (valid : ∀ p ∈ pairs, d.testBit p.1 = d.testBit p.2 ∧ out.testBit p.1 ≠ out.testBit p.2)
    (closed : ∀ s i, i < T.count s → T.blocks d out pairs s (T.read s i) = true) :
    ∀ s i, i < T.count s → Run d out s (T.read s i).toFinset → False := by
  intro s
  induction s with
  | zero =>
    intro i hi run
    have yes : out ∈ T.read 0 i := List.mem_toFinset.mp (by rw [done_set run]; simp)
    have certified := closed 0 i hi
    simpa [Table.blocks, yes] using certified
  | succ s ih =>
    intro i hi run
    have certified := closed (s+1) i hi
    have advance := next_of_run run (T.read (s+1) i) rfl
      (fun ys => decide (ys.toFinset.card ≤ s + 1) && covers pairs ys && !(T.tracked s ys))
      fun ys h => by
        have cov := covers_of_run pairs valid h
        have fit := h.card_le
        have missing : T.tracked s ys = false := by
          cases e : T.tracked s ys
          · rfl
          · obtain ⟨j, hj, eq⟩ := T.tracked_set s ys e
            exact (ih j hj (eq.symm ▸ h)).elim
        simp [fit, cov, missing]
    simp only [Table.blocks, advance, Bool.not_true, Bool.false_eq_true] at certified

private theorem equivalent_seed {roots : List Nat} {S : Finset Nat}
    (sub : ∀ x ∈ S, x ∈ roots) :
    ∃ xs ∈ roots.sublists, xs.toFinset = S := by
  classical
  let xs := roots.filter fun x => decide (x ∈ S)
  refine ⟨xs, List.mem_sublists.mpr List.filter_sublist, ?_⟩
  ext i
  simp only [xs, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨sub _ h, h⟩⟩

def Table.checkSeeds (T : Table) (cap : Nat) (pairs : List (Nat × Nat)) (roots : List Nat) : Bool :=
  (List.range (cap + 1)).all fun s =>
    roots.sublists.all fun xs =>
      !(decide (xs.toFinset.card ≤ s+1) && covers pairs xs) || T.tracked s xs

theorem Table.reject (T : Table) (d out cap : Nat) (pairs : List (Nat × Nat))
    (valid : ∀ p ∈ pairs, d.testBit p.1 = d.testBit p.2 ∧ out.testBit p.1 ≠ out.testBit p.2)
    (closed : ∀ s i, i < T.count s → T.blocks d out pairs s (T.read s i) = true)
    (roots : List Nat) (seeded : T.checkSeeds cap pairs roots = true) :
    ∀ s ≤ cap, ∀ S : Finset Nat, (∀ x ∈ S, x ∈ roots) → Run d out s S → False := by
  intro s small S inRoots run
  obtain ⟨xs, sub, eq⟩ := equivalent_seed inRoots
  have hs : s ∈ List.range (cap+1) := List.mem_range.mpr (by omega)
  have c := List.all_eq_true.mp (List.all_eq_true.mp seeded s hs) xs sub
  have refined : Run d out s xs.toFinset := eq.symm ▸ run
  have enough := refined.card_le
  have cov := covers_of_run pairs valid refined
  have tracked : T.tracked s xs = true := by simpa [enough, cov] using c
  obtain ⟨i, hi, eg⟩ := T.tracked_set s xs tracked
  exact T.no_run d out pairs valid closed s i hi (eg.symm ▸ refined)

end PEqualNP.Outside.L_meta_79378_aux
namespace PEqualNP.Outside.L_meta_79378_aux.Cert

private def rawBlock : Nat → Nat → List (List Nat)
  | 2, 0 => [[2155905152, 2281736192, 4294901760], [2281736192, 2290614272, 4042322160], [2155905152, 2290614272, 4278255360]]
  | 3, 0 => [[2863311530, 3233857728, 3422604288, 4294901760], [65535, 2290649224, 4042322160, 4278255360], [2852170240, 2863267840, 3435973836, 4042322160], [2863311530, 3233857728, 3435921408, 4278255360], [2694881440, 2863267840, 3435973836, 4278255360], [2290649224, 3233857728, 4278255360, 4294901760], [2155905152, 2290649224, 4278255360, 4294901760], [2290649224, 3422604288, 4042322160, 4294901760], [2694881440, 2852170240, 3435973836, 4294901760], [2290649224, 2694881440, 4278255360, 4294901760], [2290649224, 2852170240, 4042322160, 4294901760], [2290649224, 3435921408, 4042322160, 4278255360], [2290649224, 2863267840, 4042322160, 4278255360], [2290649224, 4042322160, 4278255360, 4294901760], [16711935, 2290649224, 4042322160, 4294901760], [2004318071, 4042322160, 4278255360, 4294901760]]
  | 3, 1 => [[2281736192, 2290649224, 4042322160, 4294901760], [2863311530, 3422604288, 3435921408, 4042322160], [252645135, 2290649224, 4278255360, 4294901760], [2290614272, 2290649224, 4042322160, 4278255360]]
  | 4, 0 => [[2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [252645135, 2863311530, 3435973836, 4278255360, 4294901760], [2863311530, 3422604288, 3435973836, 4042322160, 4294901760], [858993459, 2863311530, 4042322160, 4278255360, 4294901760], [2863267840, 2863311530, 3435973836, 4042322160, 4278255360], [2863311530, 3233857728, 3435973836, 4278255360, 4294901760], [2863311530, 3435921408, 3435973836, 4042322160, 4278255360], [1431655765, 3435973836, 4042322160, 4278255360, 4294901760], [16711935, 2863311530, 3435973836, 4042322160, 4294901760], [2290649224, 3435973836, 4042322160, 4278255360, 4294901760], [2852170240, 2863311530, 3435973836, 4042322160, 4294901760], [2290649224, 4042322160, 4278255360, 4294901760], [2694881440, 2863311530, 3435973836, 4278255360, 4294901760], [65535, 2863311530, 3435973836, 4042322160, 4278255360], [2290649224, 2863311530, 4042322160, 4278255360, 4294901760]]
  | 5, 0 => [[2863311530, 3435973836, 4042322160, 4278255360, 4294901760]]
  | _, _ => []

private def keyBlock : Nat → Nat → List Nat
  | 2, 0 => [295439838306466989, 6702848336827072733, 12660797456126094253]
  | 3, 0 => [1324996687500170579, 1382631645745325210, 2940634492174533765, 3507675242588399187, 4700845360079622165, 6774900088091104217, 6778219347788350441, 6964141662142397673, 7519183539015034133, 8318972487744859385, 8923860996838093545, 8932113214015379433, 10709534107323045865, 11913070544505229897, 12286919459919409306, 12358818228809577130]
  | 3, 1 => [13801101307784864025, 15802762949699093347, 15918060768738129114, 16413760125570156057]
  | 4, 0 => [1391486444749726635, 1533082774559107524, 2436404093483824675, 3794375362865914516, 5693921224786471867, 7510495624121649395, 8445045120440028451, 8679340235653514540, 9781716068406080324, 10893704896573772281, 11233118910262022843, 11913070544505229897, 14281314390816814283, 15236862049520960836, 16747077028191968095]
  | 5, 0 => [1391486444749726635]
  | _, _ => []

end PEqualNP.Outside.L_meta_79378_aux.Cert

namespace PEqualNP.Outside.L_meta_79378_aux.Cert

open PEqualNP.Outside.L_meta_79378_aux

def domain : Nat := 4294967295
def target : Nat := 2290122752
def raw : List Nat := [2863311530, 3435973836, 4042322160, 4278255360, 4294901760]
def seeds : List Nat := [2863311530, 3435973836, 4042322160, 4278255360, 4294901760]
def cap : Nat := 5

private def pairs : List (Nat × Nat) := [(7, 15), (7, 23), (11, 15), (11, 27), (13, 15), (14, 15), (19, 23), (19, 27), (21, 23), (22, 23), (25, 27), (26, 27)]

private def count : Nat → Nat
  | 2 => 3
  | 3 => 20
  | 4 => 15
  | 5 => 1
  | _ => 0

private def readState (s i : Nat) : List Nat := (rawBlock s (i / 16)).getD (i % 16) []
private def readKey (s i : Nat) : Nat := (keyBlock s (i / 16)).getD (i % 16) 0

private def table : PEqualNP.Outside.L_meta_79378_aux.Table := ⟨count, readState, readKey⟩

private def blocks : Nat → List Nat → Bool := table.blocks domain target pairs

private def span (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n+1,o => f o && span f n (o+1)

private theorem span_ok {f n o} (h : span f n o = true) :
    ∀ i, o ≤ i → i < o+n → f i = true := by
  induction n generalizing o with
  | zero => intro i lo hi; omega
  | succ n ih =>
    simp only [span, Bool.and_eq_true] at h
    intro i lo hi
    by_cases eq : i = o
    · simpa [eq] using h.1
    · exact ih h.2 i (by omega) (by omega)

private theorem range_split {P : Nat → Prop} {lo mid hi : Nat}
    (A : ∀ i, lo ≤ i → i < mid → P i) (B : ∀ i, mid ≤ i → i < hi → P i) :
    ∀ i, lo ≤ i → i < hi → P i := by
  intro i hlo hhi
  by_cases h : i < mid
  · exact A i hlo h
  · exact B i (by omega) hhi

end PEqualNP.Outside.L_meta_79378_aux.Cert

namespace PEqualNP.Outside.L_meta_79378_aux.Cert

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_2_0 :
    ∀ k, 0 ≤ k → k < 3 → blocks 2 (readState 2 k) = true :=
  span_ok (show span (fun k => blocks 2 (readState 2 k)) 3 0 = true from by decide +kernel)

private theorem all_2 :
    ∀ k, 0 ≤ k → k < 3 → blocks 2 (readState 2 k) = true :=
  span_2_0

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_3_0 :
    ∀ k, 0 ≤ k → k < 16 → blocks 3 (readState 3 k) = true :=
  span_ok (show span (fun k => blocks 3 (readState 3 k)) 16 0 = true from by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_3_16 :
    ∀ k, 16 ≤ k → k < 20 → blocks 3 (readState 3 k) = true :=
  span_ok (show span (fun k => blocks 3 (readState 3 k)) 4 16 = true from by decide +kernel)

private theorem all_3 :
    ∀ k, 0 ≤ k → k < 20 → blocks 3 (readState 3 k) = true :=
  range_split span_3_0 (span_3_16)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_4_0 :
    ∀ k, 0 ≤ k → k < 15 → blocks 4 (readState 4 k) = true :=
  span_ok (show span (fun k => blocks 4 (readState 4 k)) 15 0 = true from by decide +kernel)

private theorem all_4 :
    ∀ k, 0 ≤ k → k < 15 → blocks 4 (readState 4 k) = true :=
  span_4_0

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_0 :
    ∀ k, 0 ≤ k → k < 1 → blocks 5 (readState 5 k) = true :=
  span_ok (show span (fun k => blocks 5 (readState 5 k)) 1 0 = true from by decide +kernel)

private theorem all_5 :
    ∀ k, 0 ≤ k → k < 1 → blocks 5 (readState 5 k) = true :=
  span_5_0

private theorem allStates : ∀ d i, i < count d → blocks d (readState d i) = true := by
  intro d i hi
  have bound : d < 6 := by
    by_contra! large
    have zero : count d = 0 := by
      have sum : d = (d - 6) + 6 := by omega
      rw [sum]
      rfl
    omega
  interval_cases d
  · simp [count] at hi
  · simp [count] at hi
  · exact all_2 i (Nat.zero_le i) hi
  · exact all_3 i (Nat.zero_le i) hi
  · exact all_4 i (Nat.zero_le i) hi
  · exact all_5 i (Nat.zero_le i) hi

end PEqualNP.Outside.L_meta_79378_aux.Cert

namespace PEqualNP.Outside.L_meta_79378_aux.Cert

open PEqualNP.Outside.L_meta_79378_aux

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem pairs_valid : ∀ p ∈ pairs, domain.testBit p.1 = domain.testBit p.2 ∧
    target.testBit p.1 ≠ target.testBit p.2 := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem good_seeds : table.checkSeeds cap pairs seeds = true := by decide +kernel

theorem rejects :
    ∀ s ≤ cap, ∀ S : Finset Nat, (∀ x ∈ S, x ∈ seeds) → Run domain target s S → False :=
  table.reject domain target cap pairs pairs_valid allStates seeds good_seeds

end PEqualNP.Outside.L_meta_79378_aux.Cert

namespace PEqualNP.Outside.L_meta_79378_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def f (x : Fin 5 → Bool) : Bool := (2290122752 : Nat).testBit (tableIndex x)
private def point (r : Fin 32) (i : Fin 5) : Bool := r.val.testBit i.val

private theorem rawGood : ∀ x ∈ Cert.raw, Valid Cert.domain x := by unfold Valid; decide +kernel
private theorem seeded : ∀ x ∈ Cert.raw, x ∈ Cert.seeds := by decide +kernel
private theorem sampleRows : ∀ r : Fin 32, Cert.raw.map (·.testBit r.val) = List.ofFn (point r) :=
  by decide +kernel
private theorem sampleValues : ∀ r : Fin 32, f (point r) = Cert.target.testBit r.val := by decide +kernel

private theorem domain_eq (i : Nat) : Cert.domain.testBit i = true ↔ i < 32 := by
  change (2 ^ 32 - 1 : Nat).testBit i = true ↔ i < 32
  rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]

def witness : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [8, 9]⟩], 10⟩

theorem permitted : Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp

theorem calculates : ∀ x : Fin 5 → Bool, witness.eval (List.ofFn x) = f x := by decide +kernel

theorem lower {C : Circuit} (fan : FanInTwo C)
    (compute : ∀ x : Fin 5 → Bool, C.eval (List.ofFn x) = f x) : 6 ≤ C.size := by
  have output (r : Fin 32) : C.eval (List.ofFn (point r)) = Cert.target.testBit r.val :=
    (compute (point r)).trans (sampleValues r)
  have good : Valid Cert.domain Cert.target := rfl
  have nontrivial : Nonconstant Cert.domain Cert.target := by unfold Nonconstant; decide
  obtain ⟨size, S, boundCost, input, run⟩ :=
    circuit_run fan domain_eq rawGood sampleRows output good nontrivial
  by_contra! tooSmall
  refine Cert.rejects size (by unfold Cert.cap; omega) S ?_ run
  intro w hw
  exact seeded _ (input _ hw)

end PEqualNP.Outside.L_meta_79378_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem PEqualNP.Outside.L_meta_79378 : ∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j k : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get k).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j ∨ i = k ∨ j = k) → (∀ x : Fin 5 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = Nat.testBit 2290122752 (∑ i : Fin 5, if x i then 2 ^ (i : ℕ) else 0)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 5 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = Nat.testBit 2290122752 (∑ i : Fin 5, if x i then 2 ^ (i : ℕ) else 0) := by
  intro gates o permitted _notCount computes
  let C : Circuit := ⟨gates,o⟩
  have fan : FanInTwo C := by
    simpa only [C, FanInTwo, Set.mem_insert_iff, Set.mem_singleton_iff] using permitted
  have low := PEqualNP.Outside.L_meta_79378_aux.lower fan computes
  have rules : ∀ g ∈ PEqualNP.Outside.L_meta_79378_aux.witness.gates, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧
      g.inputs.length ≤ 2 := by
    simpa only [Monotone2, Set.mem_insert_iff, Set.mem_singleton_iff] using PEqualNP.Outside.L_meta_79378_aux.permitted
  have enough : PEqualNP.Outside.L_meta_79378_aux.witness.gates.length ≤ gates.length := by
    change 6 ≤ gates.length
    exact low
  exact ⟨PEqualNP.Outside.L_meta_79378_aux.witness.gates, PEqualNP.Outside.L_meta_79378_aux.witness.output, rules, enough, PEqualNP.Outside.L_meta_79378_aux.calculates⟩

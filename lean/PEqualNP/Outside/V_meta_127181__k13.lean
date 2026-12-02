import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127181__k13
open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 64
abbrev Row := Fin 64
def zero : Sig := 0
def one : Sig := BitVec.allOnes 64
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=
  if d = 0 then a &&& b else if d = 1 then a ||| b else if d = 2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
def allowed (u : Bool) (d : Nat) : Prop := d < 2 ∨ (u = true ∧ d < 4)
def flipOp (d : Nat) : Nat := if d = 2 then 3 else if d = 3 then 2 else d
theorem allowed_four {u d} (h : allowed u d) : d = 0 ∨ d = 1 ∨ (u = true ∧ d = 2) ∨ (u = true ∧ d = 3) := by
  rcases h with h | ⟨h, j⟩
  · omega
  · have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h, h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h, h1⟩))
theorem bin_flip {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (flipOp d) b a := by
  rcases allowed_four h with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp only [bin, flipOp, Nat.reduceEqDiff, ite_false, ite_true, BitVec.and_comm, BitVec.or_comm]
theorem flip_flip {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d) = d := by
  rcases allowed_four h with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
def Live (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0, S => S = {target} ∧ proper target
  | k + 1, S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S = insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live u target k (insert (bin d a b) U)
theorem Live.stop {u} {target : Sig} (hp : proper target) : Live u target 0 {target} := ⟨rfl, hp⟩
theorem Live.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)) :
    Live u target (k + 1) (insert a (insert b U)) :=
  ⟨U, a, b, d, hd, rfl, ha, hb, hab, hfresh, tail⟩
theorem Live.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), Live u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (Live.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k + 1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : Live u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl, hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, ha, hb, hab, hf, tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma live_proper {u target k S} (h : Live u target k S) : ∀ a ∈ S, proper a := by
  induction h using Live.ind with
  | stop hp => exact fun a ha => (Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha, hb, fun a h => ih a (Finset.mem_insert_of_mem h)⟩
private lemma live_size {u target k S} (h : Live u target k S) : S.card ≤ k + 1 := by
  induction h using Live.ind with
  | stop hp => simp only [Finset.card_singleton, Nat.zero_add, Nat.le_refl]
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega
def bit (i : Row) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp only [bit, zero]; exact Nat.zero_testBit _
private lemma bit_one (i) : bit i one = true := by simp only [bit, one, BitVec.getLsbD_allOnes, i.isLt, decide_true]
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp only [bit, neg, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d = 0 then bit i a && bit i b else if d = 1 then bit i a || bit i b else
      if d = 2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp only [bit, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j, hj⟩
def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
theorem nrm_false (a : Sig) : nrm false a = a := rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp only [nrm, h, Bool.and_false, Bool.and_true, Bool.false_eq_true, ite_false, ite_true, bit_neg, Bool.not_true]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp only [nrm, h, Bool.and_false, Bool.false_eq_true, ite_false]
theorem neg_neg' (a : Sig) : neg (neg a) = a := by simp only [neg, BitVec.not_not]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp only [nrm, bit_neg, h, Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false, Bool.false_eq_true, ite_true, ite_false, neg_neg']
theorem proper_neg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_, ?_⟩
  · rintro rfl; exact h.2 (by decide)
  · rintro rfl; exact h.1 (by decide)
theorem proper_nrm {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact proper_neg h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
theorem bit_prime (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> [simp only [prime, bit, Bool.false_eq_true, ite_false, BitVec.getLsbD_and]; simp only [prime, bit, ite_true, BitVec.getLsbD_or]]
theorem nrm_prime (d : Bool) (a b : Sig) :
    ∃ e, e < 4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)), ?_, ?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm, bit_prime, ha, hb, bit_bin, bit_neg, Bool.and_true, Bool.and_false,
        Bool.or_false, Bool.or_true, Bool.false_eq_true, ite_true, ite_false] <;>
      cases bit i a <;> cases bit i b <;> rfl
def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (prime false) one
  | .or => xs.foldr (prime true) zero
  | .not => neg (xs.headD zero)
  | _ => zero
def execute : List Gate → List Sig → List Sig
  | [], w => w
  | g :: gs, w => execute gs (w ++ [gv w g])
def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def Repr (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)
private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply bit_ext <;> intro i <;>
    simp only [bit_bin, bit_zero, bit_one, Nat.reduceEqDiff, ite_false, ite_true,
      Bool.and_true, Bool.or_false, Bool.and_false, Bool.or_true, Bool.false_and, Bool.false_or,
      Bool.true_and, Bool.true_or, Bool.and_self, Bool.or_self, Bool.not_true, Bool.not_false, Bool.and_not_self, Bool.not_and_self]
private lemma neg_laws : neg zero = one ∧ neg one = zero := by decide
private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz, ho⟩), hz, ho⟩)
def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b
private lemma bin_rep {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u = true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ := bin_laws a
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16⟩ := bin_laws b
  by_cases he : a = b
  · subst b
    left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases operand_cases ha with rfl | rfl | ⟨ham, hap⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases operand_cases hb with rfl | rfl | ⟨hbm, hbp⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d, a, b, hd, ham, hbm, hap, hbp, he, rfl⟩
theorem norm_ne_one (a : Sig) : nrm true a ≠ one := by
  intro h
  have := nrm_bit a
  rw [h, bit_one] at this
  exact Bool.noConfusion this
theorem prime_rep {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := bin_rep (u := false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h => Bool.noConfusion h)
    unfold Repr
    simp only [nrm_false] at h ⊢
    rwa [e]
  · obtain ⟨e, he, eq⟩ := nrm_prime d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl, he⟩) ha hb (fun _ => ⟨norm_ne_one a, norm_ne_one b⟩)
theorem repr_const {u w} {v : Sig} (h : v = zero ∨ v = one) : Repr u w v := by
  refine Or.inr fun hp => ?_
  have := proper_nrm hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma get_rep {u} (w : List Sig) (i : Nat) : Repr u (w.map (nrm u)) (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact repr_const (Or.inl rfl)
  | some a => exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem repr_neg {w a} (h : Repr true w a) : Repr true w (neg a) := by
  unfold Repr
  rwa [nrm_neg]
def isNot (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false
private lemma gate_rep (u : Bool) (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → isNot g = false) :
    Repr u (w.map (nrm u)) (gv w g) ∨ (isNot g = false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  obtain ⟨ho, hl⟩ := h
  have prim (d : Bool) : Repr u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply bit_ext
      intro i
      cases d <;> [simp only [ite_false, Bool.false_eq_true, bit_prime, bit_one, Bool.and_true]; simp only [ite_true, bit_prime, bit_zero, Bool.or_false]]
    cases l with
    | nil => exact Or.inl (repr_const (by cases d <;> [exact Or.inr rfl; exact Or.inl rfl]))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
        exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons a l => simp only [List.length_cons] at hl; omega
        | nil =>
          simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
          exact prime_rep d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl, h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl, h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil => exact repr_const (Or.inr (by simp only [gv, List.map_nil, List.headD_nil, neg_laws]))
    | cons i l => exact repr_neg (get_rep w i)
private lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : represented w z ∨ (c = 1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w ++ [z]) :
    ∃ k' S', k' ≤ k + c ∧ Live u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k, S, by omega, h, ?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := List.mem_append.mp (sub a ha) |>.imp id List.mem_singleton.mp
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | ⟨rfl, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live u target k (insert (bin d a b) U) := (Finset.insert_erase hm).symm ▸ h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hv
          exact (List.mem_append.mp (sub v hm)).resolve_right (fun h => hne (List.mem_singleton.mp h))
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_, _, Nat.le_refl _, Live.binary hd pa pb hab hf ht, fun v hv => by rcases Finset.mem_insert.mp hv with rfl | hv; exact ha; rcases Finset.mem_insert.mp hv with rfl | hv; exact hb; exact hu v hv⟩
  · refine ⟨k, S, by omega, h, ?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    exact (List.mem_append.mp (sub a ha)).resolve_right (fun h => hn (List.mem_singleton.mp h))
private lemma extract {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → ∀ g ∈ gs, isNot g = false)
    (hp : proper target) (hout : target ∈ (execute gs w).map (nrm u)) :
    ∃ k S, k ≤ gs.countP (fun g => !isNot g) ∧ Live u target k S ∧ ∀ a ∈ S, a ∈ w.map (nrm u) := by
  induction gs generalizing w with
  | nil => exact ⟨0, {target}, Nat.zero_le _, Live.stop hp, fun a ha => by rw [Finset.mem_singleton.mp ha]; exact hout⟩
  | cons g gs ih =>
    obtain ⟨k, S, hk, ht, hs⟩ := ih (w ++ [gv w g]) (fun a ha => legal a (List.mem_cons_of_mem _ ha))
      (fun hu a ha => mono hu a (List.mem_cons_of_mem _ ha)) hout
    have rep := gate_rep u w g (legal g (List.mem_cons_self ..)) (fun hu => mono hu g (List.mem_cons_self ..))
    rw [List.map_append] at hs
    have rep' : represented (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1) = 1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h => ⟨by simp only [h.1, Bool.false_eq_true, ite_false], h.2⟩)
    obtain ⟨l, T, hl, hu, hT⟩ := pull_gate ht rep' hs
    refine ⟨l, T, ?_, hu, hT⟩
    rw [List.countP_cons]
    cases hn : isNot g <;> simp only [hn, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false] at hl ⊢ <;> omega
private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some a => rfl
private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  simp only [gv, b_read]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact bit_one _
    | cons a l ih =>
      change bit i (prime false _ _) = (_ && _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact bit_zero _
    | cons a l ih =>
      change bit i (prime true _ _) = (_ || _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (neg zero) = !false
      rw [bit_neg, bit_zero]
    | cons a l => exact bit_neg _ _
private lemma execute_bits (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l ++ [g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (List.mem_cons_of_mem _ ha))]
    simp only [List.foldl_cons, List.map_append, List.map_singleton, run_bit i g w (hg g (List.mem_cons_self ..))]
abbrev Wire (R : Type) := R → Bool
def inv {R} (a : Wire R) : Wire R := fun r => !(a r)
def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d = 0 then combine false a b else if d = 1 then combine true a b else
    if d = 2 then combine false a (inv b) else combine false (inv a) b
def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b
noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0
noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum
def Available {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ Constant v ∨ (u = true ∧ inv v ∈ pool)
def supply {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a ∈ xs, Available u pool a
def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0, b => b = roots
  | p + 1, c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R), Reach u roots p bank ∧ Available u bank a ∧
      Available u bank b ∧ c = combine op a b :: bank
theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots := rfl
theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) : Reach u roots (p + 1) (combine op a b :: bank) :=
  ⟨op, bank, a, b, h, ha, hb, rfl⟩
theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank, Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : Available u bank a)
      (hb : Available u bank b), motive p bank h →
      motive (p + 1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h : Reach u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero => obtain rfl := h; exact start
  | succ p ih => obtain ⟨op, bank, a, b, h, ha, hb, rfl⟩ := h; exact two op h ha hb (ih h)
def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x :: xs else xs
def Run {R} (u : Bool) (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0, zs => List.Perm [goal] zs
  | s + 1, zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)), allowed u op ∧ (a :: b :: rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal : Wire R} : Run u goal 0 [goal] := List.Perm.refl _
theorem Run.perm {R u} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s => obtain ⟨op, ka, kb, a, b, rest, hd, q, h⟩ := h; exact ⟨op, ka, kb, a, b, rest, hd, q.trans p, h⟩
theorem Run.two {R u} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s + 1) (a :: b :: rest) :=
  ⟨op, ka, kb, a, b, rest, hd, List.Perm.refl _, h⟩
theorem Run.ind {R u} {goal : Wire R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s + 1) (a :: b :: rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih => obtain ⟨op, ka, kb, a, b, rest, hd, p, h⟩ := h; exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem mass_cons {R} (a : Wire R) (xs) : mass (a :: xs) = cost a + mass xs := by simp only [mass, List.map_cons, List.sum_cons]
theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k; exact Nat.le_refl _; exact Nat.le_add_left ..
theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by obtain ⟨v, rfl⟩ := h; exact ⟨!v, rfl⟩
theorem inv_inv' {R} (a : Wire R) : inv (inv a) = a := by funext r; simp only [inv, Bool.not_not]
theorem cost_inv {R} (a : Wire R) : cost (inv a) = cost a := by
  have : Constant (inv a) ↔ Constant a := ⟨fun h => inv_inv' a ▸ inv_constant h, inv_constant⟩
  by_cases h : Constant a
  · simp only [cost, h, this.mpr h, ite_true]
  · simp only [cost, h, show ¬Constant (inv a) from fun x => h (this.mp x), ite_false]
theorem avail_inv {R u} {bank : List (Wire R)} {a} (hu : u = true) (h : Available u bank a) : Available u bank (inv a) := by
  rcases h with h | h | ⟨_, h⟩
  · exact Or.inr (Or.inr ⟨hu, (inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (inv_constant h))
  · exact Or.inl h
theorem both_constant {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) : Constant (combine op a b) := by
  obtain ⟨v, rfl⟩ := h; obtain ⟨w, rfl⟩ := g; cases op <;> exact ⟨_, rfl⟩
theorem from_constant {R u} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : Available u bank a) (hb : Available u bank b) : Available u bank (combine op a b) := by
  rcases h with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp only [combine, Bool.false_eq_true, ite_false, Bool.false_and]⟩)
    · simpa only [combine, Bool.false_eq_true, ite_false, Bool.true_and] using hb
    · simpa only [combine, ite_true, Bool.false_or] using hb
    · exact Or.inr (Or.inl ⟨true, by funext x; simp only [combine, ite_true, Bool.true_or]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp only [combine, Bool.false_eq_true, ite_false, Bool.and_false]⟩)
    · simpa only [combine, Bool.false_eq_true, ite_false, Bool.and_true] using ha
    · simpa only [combine, ite_true, Bool.or_false] using ha
    · exact Or.inr (Or.inl ⟨true, by funext x; simp only [combine, ite_true, Bool.or_true]⟩)
theorem available_cons {R u} {bank v} (w : Wire R) (h : Available u bank v) : Available u (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem extend_two {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (combine op a b) ∧
      (∀ v, Available u bank v → Available u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (combine op a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p, bank, hp, from_constant op c ha hb, fun _ h => h, ?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp only [cost, ca, cb, both_constant op ca cb, ite_true]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    refine ⟨p + 1, _, Reach.two op hp ha hb, Or.inl (List.mem_cons_self ..), fun _ h => available_cons _ h, ?_⟩
    simp only [cost, ca, cb, ite_false]; omega
theorem comb_prime {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : Available u bank a) (hb : Available u bank b) :
    ∃ op x y, comb d a b = combine op x y ∧ Available u bank x ∧ Available u bank y ∧ cost x = cost a ∧ cost y = cost b := by
  rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨false, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨true, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨false, a, inv b, rfl, ha, avail_inv hu hb, rfl, cost_inv b⟩
  · exact ⟨false, inv a, b, rfl, avail_inv hu ha, hb, cost_inv a, rfl⟩
theorem extend_comb {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (comb d a b) ∧
      (∀ v, Available u bank v → Available u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (comb d a b) := by
  obtain ⟨op, x, y, e, hx, hy, cx, cy⟩ := comb_prime hd ha hb
  rw [e, ← cx, ← cy]
  exact extend_two roots op hp hx hy
theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) : x = a ∨ x ∈ xs := by
  cases k; exact Or.inr h; exact List.mem_cons.mp h
theorem contraction {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next, Reach u roots q next ∧ Available u next goal ∧ q + mass ws ≤ p + s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop => exact ⟨p, bank, hp, hs _ (List.mem_cons_self ..), by simp only [mass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cost, nc, ite_false]; omega⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q, W, hW, hv, hl⟩ := ih hp hsub
    exact ⟨q, W, hW, hv, by simpa only [mass, ← (eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r, T, hT, hz, inc, le⟩ := extend_comb roots op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v; apply hs
        rcases mem_kept hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q, W, hW, hv, hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q, W, hW, hv, ?_⟩
    rw [mass_cons, mass_cons]
    omega
def observe (a : Sig) : Wire Row := fun r => bit r a
def table (f : Wire Row) : Sig := (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bit_table (f : Wire Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit, table, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_ofFn, r.isLt, dite_true, Option.getD_some]
theorem table_observe (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; exact bit_table (observe v) ⟨j, hj⟩
theorem observe_table (f : Wire Row) : observe (table f) = f := by funext r; exact bit_table f r
theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by funext r; exact bit_neg _ _
theorem obs_bin (d : Nat) (a b : Sig) : observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r; simp only [observe, bit_bin, comb]; split_ifs <;> rfl
theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k; exact hn; exact List.nodup_cons.mpr ⟨ha, hn⟩
theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by cases k; rfl; exact List.toFinset_cons ..
private lemma kept_insert_erase (a b : Sig) (U : Finset Sig) :
    (if decide (a ∈ U) then insert a (if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b)
      else if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b) = U := by
  ext j
  by_cases aa : a ∈ U <;> by_cases bb : b ∈ U
  · simp only [decide_eq_true aa, decide_eq_true bb, ite_true, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun ha => ha ▸ aa) (fun h => h.elim (fun hb => hb ▸ bb) (fun h => h.2.2)),
           fun hj => if ha : j = a then Or.inl ha else if hb : j = b then Or.inr (Or.inl hb) else Or.inr (Or.inr ⟨hb, ha, hj⟩)⟩
  · simp only [decide_eq_true aa, decide_eq_false bb, ite_true, Bool.false_eq_true, ite_false, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun ha => ha ▸ aa) (fun h => h.2.2),
           fun hj => if ha : j = a then Or.inl ha else Or.inr ⟨fun hb => bb (hb ▸ hj), ha, hj⟩⟩
  · simp only [decide_eq_false aa, decide_eq_true bb, Bool.false_eq_true, ite_false, ite_true, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun hb => hb ▸ bb) (fun h => h.2.2),
           fun hj => if hb : j = b then Or.inl hb else Or.inr ⟨hb, fun ha => aa (ha ▸ hj), hj⟩⟩
  · simp only [decide_eq_false aa, decide_eq_false bb, Bool.false_eq_true, ite_false, Finset.mem_erase]
    exact ⟨fun ⟨_, _, hj⟩ => hj, fun hj => ⟨fun hb => bb (hb ▸ hj), fun ha => aa (ha ▸ hj), hj⟩⟩
theorem list_run {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_singleton T) hv; rw [eqv]; ext x; simp only [List.mem_toFinset, List.mem_singleton, Finset.mem_singleton]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tail := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := Finset.toList_toFinset _
    have ar : a ∉ rest := fun h => Finset.notMem_erase a U (Finset.mem_erase.mp (Finset.mem_toList.mp h)).2
    have br : b ∉ rest := fun h => Finset.notMem_erase b (U.erase a) (Finset.mem_toList.mp h)
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := kept_nd kb b rest hr br
    have am : a ∉ mid := by
      cases h : kb
      · dsimp only [mid, kept]; rw [h]; exact ar
      · dsimp only [mid, kept]; rw [h]; intro hm; exact (List.mem_cons.mp hm).elim hab ar
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin, kept_fin, er]
      exact kept_insert_erase a b U
    have hf : bin d a b ∉ tail := fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b :: tail) (List.nodup_cons.mpr ⟨hf, nd⟩) (by rw [List.toFinset_cons, ht])
    change Run _ _ _ ((bin d a b :: kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons, map_kept, map_kept, obs_bin] at progress
    have perm : (a :: b :: rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm => (List.mem_cons.mp hm).elim hab ar, List.nodup_cons.mpr ⟨br, hr⟩⟩) hv
      rw [List.toFinset_cons, List.toFinset_cons, er, eqv]
      ext j
      simp only [Finset.mem_insert, Finset.mem_erase]
      exact ⟨fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun h => Or.inr (Or.inr h.2.2))),
             fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj => if ha' : j = a then Or.inl ha' else if hb' : j = b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb', ha', hj⟩)))⟩
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem table_inv (f : Wire Row) : table (inv f) = neg (table f) := by
  rw [← table_observe (neg (table f)), obs_neg, observe_table]
theorem table_prime (d : Bool) (f g : Wire Row) : table (combine d f g) = prime d (table f) (table g) := by
  apply bit_ext; intro r; rw [bit_table, bit_prime, bit_table, bit_table]; cases d <;> rfl
theorem available_rep {u} {bank : List (Wire Row)} {a} (h : Available u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b, rfl⟩ | ⟨rfl, hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (bit_table _ i).trans (bit_one i).symm)
  · have := table_inv a
    refine Or.inl ?_
    rw [← nrm_neg, ← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem reach_live_sub {u} {roots : List (Wire Row)} {p bank}
    (h : Reach u roots p bank) {T k S} (run : Live u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p + k ∧ Live u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using Reach.ind generalizing k S with
  | start => exact ⟨k, S, by omega, run, sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons, List.map_cons, table_prime] at sub
    have rep := prime_rep d (available_rep ha) (available_rep hb)
    obtain ⟨k', S', hk, run', sub'⟩ := pull_gate (c := 1) run (rep.imp id (fun h => ⟨rfl, h⟩))
      (fun a hm => (List.mem_cons.mp (sub a hm)).elim (fun e => List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l, V, hl, hr, hs⟩ := ih run' sub'
    exact ⟨l, V, by omega, hr, hs⟩
def plainWord (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all plainWord = true) : w.map (nrm u) = w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by have hw := List.all_eq_true.mp h a ha; simp only [plainWord, Bool.not_eq_true'] at hw; exact hw)
  rw [e, List.map_id]
theorem reach_live {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : plainWord T = true) (nR : roots.all plainWord = true)
    (h : Reach u (roots.map observe) p bank) (hit : Available u bank (observe T)) :
    ∃ k S, k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := available_rep hit
  rw [table_observe] at hm
  unfold Repr at hm
  rw [nrm_id (by simp only [plainWord, Bool.not_eq_true'] at nT; exact nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l, V, hl, hr, hs⟩ := reach_live_sub h (Live.stop hp) (fun a ha => by rw [Finset.mem_singleton.mp ha]; exact mem)
  refine ⟨l, V, by omega, hr, ?_⟩
  have e : (roots.map observe).map table = roots := by simp only [List.map_map, Function.comp_def, table_observe, List.map_id']
  rw [e, nrm_map nR] at hs
  exact hs
theorem live_row_difference {u T k S} (h : Live u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using Live.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), ?_⟩
        intro beq
        exact hd (by rw [bit_bin, bit_bin, aeq, beq])
      · exact ⟨a, Finset.mem_insert_self .., aeq⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hd⟩
theorem raw_required {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v, hv, hd⟩ := live_row_difference h diff
  by_cases veq : v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem mono_row_difference {u T k S} (h : Live u T k S) (none : u = false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) : ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using Live.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, pos, negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hp, hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      subst none
      rcases allowed_four hd with rfl | rfl | ⟨h, _⟩ | ⟨h, _⟩
      · simp only [ite_true, Bool.and_eq_true, Bool.and_eq_false_iff] at hp hn
        rcases hn with hn | hn
        · exact ⟨a, Finset.mem_insert_self .., hp.1, hn⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.2, hn⟩
      · simp only [Nat.reduceEqDiff, ite_false, ite_true, Bool.or_eq_true, Bool.or_eq_false_iff] at hp hn
        rcases hp with hp | hp
        · exact ⟨a, Finset.mem_insert_self .., hp, hn.1⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp, hn.2⟩
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hp, hn⟩
def Lower (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (observe T) → L ≤ p
def Impossible (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop := ∀ k, k ≤ cap → ¬Live u T k S
def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v
theorem lower_impossible {u roots T L} (hp : proper T) (nT : plainWord T = true) (nR : roots.all plainWord = true)
    (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : Impossible u T L roots.toFinset) : Lower u roots T (L + 1) := by
  intro p bank h ha
  obtain ⟨k, S, hk, run, hs⟩ := reach_live hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_, hs a⟩
    obtain ⟨r, s, hd, iso⟩ := essential _ hm
    exact raw_required run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b, h⟩
  have hr : Repr false [] v := by
    apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (congrFun h i).trans (bit_one i).symm)
  exact (hr.resolve_left List.not_mem_nil) hv
def W (a : Nat) : Sig := BitVec.ofNat 64 a
def full : Nat := 18446744073709551615
def tbF (w p : Nat) : Bool := Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem tbF_eq (w p : Nat) : tbF w p = w.testBit p := by
  unfold tbF
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1) = (w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
theorem mod2_eq_tb (r : Nat) : Nat.beq (Nat.mod r 2) 1 = r.testBit 0 := by
  change (r % 2 == 1) = r.testBit 0
  rw [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one r with h | h <;> rw [h] <;> rfl
def tbMask (w m : Nat) : Bool := !(Nat.beq (Nat.land w m) 0)
def xN : Nat → Nat
  | 0 => 12297829382473034410
  | 1 => 14757395258967641292
  | 2 => 17361641481138401520
  | 3 => 18374966859414961920
  | 4 => 18446462603027742720
  | _ => 18446744069414584320
def nb (o a b : Nat) : Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else
    bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem bit_W (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W; rw [BitVec.getLsbD_ofNat]; simp only [r.isLt, decide_true, Bool.true_and]
theorem tb_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
theorem tb_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
theorem tb_xor (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem tbMask_pow2 (w p : Nat) : tbMask w (Nat.pow 2 p) = w.testBit p := by
  unfold tbMask
  cases hw : w.testBit p
  · have hz : Nat.land w (Nat.pow 2 p) = 0 := Nat.eq_of_testBit_eq fun i => by
      rw [tb_land, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hi : p = i
      · subst hi; rw [hw]; rfl
      · simp only [hi, decide_false, Bool.and_false]
    rw [hz]; rfl
  · have hnz : Nat.land w (Nat.pow 2 p) ≠ 0 := by
      intro hz
      have htb := congrArg (fun z => z.testBit p) hz
      rw [tb_land, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, decide_eq_true rfl, Bool.and_true, hw, Nat.zero_testBit] at htb
      exact Bool.noConfusion htb
    rw [nbeq hnz]; rfl
theorem W_nb (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply bit_ext; intro r; rw [bit_bin, bit_W, bit_W, bit_W]
  by_cases h0 : o = 0
  · subst h0; exact tb_land a b _
  by_cases h1 : o = 1
  · subst h1; exact tb_lor a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [tb_xor, tb_land]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb; rw [nbeq h0, nbeq h1, nbeq h2]; simp only [Bool.cond_false, h0, h1, h2, ite_false]
    rw [tb_xor, tb_land]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem bin_four (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e, allowed u e ∧ ∀ a b, bin o a b = bin e a b := by
  cases u
  · refine ⟨o, Or.inl ?_, fun _ _ => rfl⟩; simpa only [Bool.false_or, Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o, Or.inr ⟨rfl, h⟩, fun _ _ => rfl⟩
    · refine ⟨3, Or.inr ⟨rfl, by omega⟩, fun a b => ?_⟩
      have h0 : o ≠ 0 := by omega
      have h1 : o ≠ 1 := by omega
      have h2 : o ≠ 2 := by omega
      simp only [bin, h0, h1, h2, Nat.reduceEqDiff, ite_false]
theorem W_full : W full = one := by
  apply bit_ext; intro r; rw [bit_W, bit_one]; revert r; decide +kernel
theorem W_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this
def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2 ^ 64 ∧ plainWord (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all plainWord = true ∧
  (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)
theorem baseOK_ok {T R E} (h : baseOK T R E = true) : BaseP T R := by
  simp only [baseOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT, h0⟩, hE⟩, hne⟩, nd⟩, pr⟩, he⟩ := h
  have ess : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    rw [← hE] at hi
    obtain ⟨e, hem, rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := he e hem
    refine ⟨⟨e.2.1, h1⟩, ⟨e.2.2, h2⟩, ?_, ?_⟩
    · rw [bit_W, bit_W]; intro eq; simp only [eq, bne_self_eq_false, Bool.false_eq_true] at h3
    · intro v hv hne
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
      rw [bit_W, bit_W]
      have := h4 j hj
      simp only [Bool.or_eq_true, beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT, ?_, nd, ?_, ess, ?_⟩
  · have : bit 0 (W T) = false := (bit_W 0 T).trans h0; simp only [plainWord, this, Bool.not_false]
  · rw [List.all_eq_true]; intro a ha; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (bit_W 0 _).trans (by have hp := pr i hi; cases he : (xN i).testBit 0; exact he; rw [he] at hp; exact Bool.noConfusion hp)
    simp only [plainWord, this, Bool.not_false]
  · cases R with
    | nil => exact False.elim (Bool.noConfusion hne)
    | cons i R =>
      obtain ⟨r, s, hd, _⟩ := ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
      constructor
      · intro hh; rw [hh, bit_zero, bit_zero] at hd; exact hd rfl
      · intro hh; rw [hh, bit_one, bit_one] at hd; exact hd rfl
theorem lowOf {u T R E K} (hB : baseOK T R E = true) (h : Impossible u (W T) K (rootsW R).toFinset) :
    LowN u R T (K + 1) := by
  have b := baseOK_ok hB
  exact lower_impossible b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
theorem lowCount {u T R E K} (hB : baseOK T R E = true) (h : K + 2 ≤ R.length) : LowN u R T (K + 1) := by
  apply lowOf hB
  intro k hk run
  have b := baseOK_ok hB
  have := live_size run
  rw [List.toFinset_card_of_nodup b.2.2.1, rootsW, List.length_map] at this
  omega
theorem xN_tb : ∀ (i : Fin 6) (q : Fin 64), (xN i.val).testBit q.val = q.val.testBit i.val := by
  intro i; fin_cases i <;> decide +kernel
def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x; simp only [List.mem_toFinset, h.mem_erase_iff, Finset.mem_erase]
theorem enum_step {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible u T (cap - 1) (childTwo ws a b d ka kb).toFinset) :
    Impossible u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp => exact out (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := live_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest = (ws.erase a).erase b by rfl, erase_fin (hn.erase _) b, erase_fin hn a]
    have her : ((insert a (insert b U)).erase a).erase b = (U.erase a).erase b := by
      ext j; simp only [Finset.mem_erase, Finset.mem_insert]
      exact ⟨fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, hj.elim (fun h => absurd h haj) (fun h => h.elim (fun h => absurd h hbj) id)⟩,
             fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, Or.inr (Or.inr hj)⟩⟩
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kept_fin, kept_fin, er, he, her]
      exact kept_insert_erase a b U
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases hkb : kb; exact ar; simp only [kept, ite_true, List.mem_cons, not_or]; exact ⟨hab, ar⟩
    have nd : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_, kept_nd ka a _ nk ax⟩
      intro h; exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b :: kept ka a (kept kb b rest)).toFinset = _; rw [List.toFinset_cons, ke]
    have sc := live_size tail
    have len : (childTwo ws a b d ka kb).length ≤ cap := by rw [← List.toFinset_card_of_nodup nd, eq]; omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def opOK (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def bl (b : Bool) : Nat := bif b then 1 else 0
def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig := W z :: kept ka (W a) (kept kb (W b) (rest.map W))
def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def kidRaw (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  z :: (bif ka then a :: (bif kb then b :: rest else rest) else bif kb then b :: rest else rest)
theorem kidRaw_fin (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidRaw rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset := by
  ext v; cases ka <;> cases kb <;> simp only [kidRaw, kidW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, List.mem_map]
theorem kidRaw_len (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    (kidRaw rest a b z ka kb).length = (kidW rest a b z ka kb).length := by
  cases ka <;> cases kb <;> simp only [kidRaw, kidW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map]
theorem mem_kidRaw {rest : List Nat} {a b z x : Nat} {ka kb : Bool} (hx : x ∈ kidRaw rest a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest := by
  cases ka <;> cases kb <;> simp only [kidRaw, Bool.cond_false, Bool.cond_true, List.mem_cons] at hx
  · exact hx.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h)))))
theorem kidRaw_nd {rest : List Nat} {a b z : Nat} {ka kb : Bool} (nk : (kidW rest a b z ka kb).Nodup) :
    ((kidRaw rest a b z ka kb).map W).Nodup := by
  apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
  have c1 : ((kidRaw rest a b z ka kb).map W).toFinset.card = (kidW rest a b z ka kb).length := by
    rw [kidRaw_fin, List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1; rw [c1, List.length_map, kidRaw_len]
def nth : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => nth xs n
theorem nth_mem : ∀ {l : List α} {n : Nat} {x : α}, nth l n = some x → x ∈ l
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => by cases h; exact List.mem_cons_self ..
  | _ :: _, _ + 1, _, h => List.mem_cons_of_mem _ (nth_mem h)
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2 ^ 64)
  | x :: y :: l => Nat.blt x y && asc (y :: l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2 ^ 64 := by
  induction l with
  | nil => exact ⟨List.Pairwise.nil, fun _ h => by cases h⟩
  | cons x l ih =>
    cases l with
    | nil => simp only [asc, Nat.blt_eq] at h; exact ⟨List.pairwise_singleton _ _, fun v hv => by rw [List.mem_singleton.mp hv]; exact h⟩
    | cons y l =>
      simp only [asc, Bool.and_eq_true, Nat.blt_eq] at h
      obtain ⟨i1, i2⟩ := ih h.2
      have hy := List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨fun v hv => ?_, i1⟩, fun v hv => ?_⟩
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (List.mem_cons_self ..))
        · exact i2 v hv
theorem asc_nodup {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1, h2⟩ := asc_ok h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd, nd.map_on fun x hx y hy e => W_inj (h2 x hx) (h2 y hy) e⟩
def LevelN (u : Bool) (T k : Nat) (Ws : List (List Nat)) : Prop :=
  ∀ s ∈ Ws, Impossible u (W T) k (s.map W).toFinset
theorem LevelN_nil (u T k) : LevelN u T k [] := fun _ h => by cases h
theorem LevelN_append {u T k D1 D2} (h1 : LevelN u T k D1) (h2 : LevelN u T k D2) : LevelN u T k (D1 ++ D2) := by
  intro st hst; rcases List.mem_append.mp hst with h | h
  · exact h1 st h
  · exact h2 st h
private lemma not_skip_of {z : Nat} {s : List Nat} (hnot0 : W z ≠ zero) (hnot1 : W z ≠ one) (hfresh : W z ∉ s.map W) :
    (Nat.beq z 0 || Nat.beq z full || mem1 z s) = false := by
  cases h : Nat.beq z 0 || Nat.beq z full || mem1 z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0]; rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf]; exact W_full))
    · obtain ⟨y, hy, e⟩ := List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e]; exact List.mem_map_of_mem hy))
theorem lowSearch {u R T E K W'} (hB : baseOK T R E = true) (hI : LevelN u T K W')
    (h : W'.contains (R.map xN) = true) : LowN u R T (K + 1) := by
  apply lowOf hB
  simp only [List.contains_eq_mem, decide_eq_true_eq] at h
  have := hI (R.map xN) h
  simpa only [rootsW, List.map_map, Function.comp_def] using this
def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S := fun r => a (rows r)
theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) = kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by cases k <;> rfl
theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (comb d a b) = comb d (restrictRows rows a) (restrictRows rows b) := by unfold comb; split_ifs <;> rfl
theorem restrict_run {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih => simp only [List.map_cons, restrict_kept, restrict_comb] at ih ⊢; exact Run.two op hd ka kb ih
theorem projected_bound {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, Reach u roots q bs → Available u bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p + s := by
  obtain ⟨q, bs, hq, ht, hle⟩ := contraction nc (restrict_run rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega
abbrev SliceD := Nat × Nat × List Nat × Bool
def SliceProp (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  (∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) (W s.1) = true) ∧
    (∀ a ∈ rootsW R, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2.1, v ∈ R
def nodupB : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupB xs
theorem nodupB_ok {l : List Nat} (h : nodupB l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, ih h.2⟩
def rowOf : List Nat → Nat → Nat → Nat
  | [], w, _ => w
  | v :: vs, w, r => rowOf vs (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 then Nat.pow 2 v else 0)) (r / 2)
theorem tb_bit_add (v i : Nat) (b : Bool) :
    (if b = true then Nat.pow 2 v else 0 : Nat).testBit i = (b && decide (i = v)) := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit, Bool.false_and]
  · simp only [↓reduceIte, Bool.true_and, show Nat.pow 2 v = 2 ^ v from rfl]
    by_cases h : i = v
    · subst h; rw [Nat.testBit_two_pow_self, decide_eq_true rfl]
    · rw [Nat.testBit_two_pow, decide_eq_false (Ne.symm h), decide_eq_false h]
theorem rowOf_lt (vs : List Nat) (w r : Nat) (hw : w < 64) (hv : ∀ v ∈ vs, v < 6) :
    rowOf vs w r < 64 := by
  induction vs generalizing w r with
  | nil => exact hw
  | cons v vs ih =>
    apply ih _ _ _ (fun x hx => hv x (List.mem_cons_of_mem v hx))
    have hv6 : v < 6 := hv v (List.mem_cons_self ..)
    change Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0) < 2 ^ 6
    refine Nat.or_lt_two_pow hw ?_
    split_ifs
    · exact Nat.pow_lt_pow_right (by omega) hv6
    · decide
theorem rowOf_tb_not_mem (vs : List Nat) (w r i : Nat) (hi : i ∉ vs) :
    (rowOf vs w r).testBit i = w.testBit i := by
  induction vs generalizing w r with
  | nil => rfl
  | cons v vs ih =>
    have hne : i ≠ v := fun h => hi (h ▸ List.mem_cons_self ..)
    have hni : i ∉ vs := fun h => hi (List.mem_cons_of_mem v h)
    rw [rowOf, ih _ _ hni, tb_lor, tb_bit_add, decide_eq_false hne, Bool.and_false, Bool.or_false]
theorem rowOf_tb_get (vs : List Nat) (w r j : Nat) (hj : j < vs.length) (nd : vs.Nodup)
    (hw : ∀ v ∈ vs, w.testBit v = false) :
    (rowOf vs w r).testBit vs[j] = r.testBit j := by
  induction vs generalizing w r j with
  | nil => exact absurd hj (Nat.not_lt_zero _)
  | cons v vs ih =>
    obtain ⟨hv_not, nd_vs⟩ := List.nodup_cons.mp nd
    cases j with
    | zero =>
      simp only [rowOf, List.getElem_cons_zero]
      rw [rowOf_tb_not_mem vs _ _ v hv_not, tb_lor, tb_bit_add, hw v (List.mem_cons_self ..), mod2_eq_tb, decide_eq_true rfl, Bool.and_true, Bool.false_or]
    | succ j =>
      simp only [rowOf, List.getElem_cons_succ]
      have hj' : j < vs.length := by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj
      have hw' : ∀ x ∈ vs, (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0)).testBit x = false := by
        intro x hx
        have hxv : x ≠ v := fun h => hv_not (h ▸ hx)
        rw [tb_lor, tb_bit_add, hw x (List.mem_cons_of_mem v hx), decide_eq_false hxv, Bool.and_false, Bool.or_false]
      rw [ih _ (r / 2) j hj' nd_vs hw', ← Nat.pow_one 2, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.add_comm 1 j]
def sliceChk (u : Bool) (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) (flip : Bool) : Bool :=
  (!flip || u) &&
  Nat.blt w 64 &&
  R.all (fun i => Nat.blt i 6) &&
  vs.all (fun v => R.contains v && !(tbF w v)) &&
  nodupB vs &&
  (List.range vs.length).all (fun j => Nat.blt j 6 && R'.contains j) &&
  (List.range 64).all (fun r => let q := rowOf vs w r; tbF d q && ((tbF T q ^^ flip) == tbF G r))
theorem mkSlice {u R T E R' E' G d L vs w flip} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : sliceChk u R T R' G d vs w flip = true) : SliceProp u R T (d, L, vs, flip) := by
  have b' := baseOK_ok hB'
  simp only [sliceChk, tbF_eq, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hfu, hw64⟩, hR6⟩, hvs⟩, hnd⟩, hR'⟩, hr⟩ := h
  have hv6 : ∀ v ∈ vs, v < 6 := fun v hv' => hR6 v (hvs v hv').1
  have nd_vs : vs.Nodup := nodupB_ok hnd
  let f : Row → Row := fun r => ⟨rowOf vs w r.val, rowOf_lt vs w r.val hw64 hv6⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (f r).val := bit_W _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ rootsW R, Available u ((rootsW R').map observe) (restrictRows f (observe a)) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have hi6 : i < 6 := hR6 i hi
    by_cases hiv : i ∈ vs
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hiv
      obtain ⟨hj6, hjR'⟩ := hR' j hj
      have e : restrictRows f (observe (W (xN vs[j]))) = observe (W (xN j)) := by
        funext r
        change bit (f r) (W (xN vs[j])) = bit r (W (xN j))
        rw [fe, bit_W, xN_tb ⟨vs[j], hi6⟩ (f r), xN_tb ⟨j, hj6⟩ r]
        exact rowOf_tb_get vs w r.val j hj nd_vs (fun x hx => (hvs x hx).2)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have e : restrictRows f (observe (W (xN i))) = fun _ => w.testBit i := by
        funext r
        change bit (f r) (W (xN i)) = w.testBit i
        rw [fe, xN_tb ⟨i, hi6⟩ (f r)]
        exact rowOf_tb_not_mem vs w r.val i hiv
      exact Or.inr (Or.inl ⟨w.testBit i, e⟩)
  refine ⟨⟨f, rootsW R', hdom, hav, ?_, ?_⟩, fun v hv' => (hvs v hv').1⟩
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact observe_proper b'.2.2.2.2.2
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      rw [obs]; exact fun hc => observe_proper b'.2.2.2.2.2 (by rw [← inv_inv' (observe (W G))]; exact inv_constant hc)
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact hL
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      intro p bank hrp ha
      rw [obs] at ha
      have ha' := avail_inv hu ha
      rw [inv_inv'] at ha'
      exact hL p bank hrp ha'
def av (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  let m := Nat.land v d
  Nat.beq m 0 || Nat.beq m d || P.any (fun x => Nat.beq x m || (u && Nat.beq x (Nat.xor d m)))
def cn (d v : Nat) : Nat :=
  let m := Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def sumc (d : Nat) : List Nat → Nat
  | [] => 0
  | v :: l => Nat.add (cn d v) (sumc d l)
def mkPool (u : Bool) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c :: cs => mkPool u (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def initPool (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d
abbrev RF (f : Row → Row) (v : Nat) : Wire Row := restrictRows f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop := ∀ v ∈ P, Available u bank (RF f v)
theorem rf_apply (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := bit_W _ _
theorem rf_land {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : RF f (Nat.land v d) = RF f v := by
  funext r; have h := dom r; rw [bit_W] at h; rw [rf_apply, rf_apply]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this, h, Bool.and_true]
theorem rf_zero {f : Row → Row} : RF f 0 = fun _ => false := by funext r; rw [rf_apply]; exact Nat.zero_testBit _
theorem rf_dom {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by funext r; exact dom r
theorem rf_xor {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) : RF f (Nat.xor d m) = inv (RF f m) := by
  funext r; have h := dom r; rw [bit_W] at h; change RF f (Nat.xor d m) r = !(RF f m r); rw [rf_apply, rf_apply]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this, h, Bool.true_xor]
theorem cn_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : Constant (RF f v) := by
      rw [← rf_land dom v]; rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact ⟨false, rfl⟩
      · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact ⟨true, rfl⟩
    simp only [cost, c, ↓reduceIte]; exact Nat.le_refl 1
theorem av_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Available u bank (RF f v) := by
  simp only [av, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  rw [← rf_land dom v]
  rcases h with (h | h) | ⟨x, hx, h | ⟨hu, h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact Or.inr (Or.inl ⟨false, rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact Or.inr (Or.inl ⟨true, rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h]; exact hP x hx
  · have e := hP x hx; rw [Nat.eq_of_beq_eq_true h, rf_xor dom] at e
    have e' := avail_inv hu e; rwa [inv_inv'] at e'
theorem pay_nb {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : opOK u o = true) (hr : Reach u roots p bank) (hP : PS u f bank P)
    (ha : Available u bank (RF f a)) (hb : Available u bank (RF f b)) :
    ∃ next, Reach u roots (p + 1) next ∧ PS u f next P ∧ Available u next (RF f (nb o a b)) ∧ ∀ v, Available u bank v → Available u next v := by
  obtain ⟨e, he, heq⟩ := bin_four u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by unfold RF; rw [W_nb, heq, obs_bin, restrict_comb]
  obtain ⟨op, x, y, e1, hx, hy, _, _⟩ := comb_prime (d := e) he ha hb
  refine ⟨_, Reach.two op hr hx hy, fun v hv => available_cons _ (hP v hv), ?_, fun v hv => available_cons _ hv⟩
  rw [hn, e1]; exact Or.inl (List.mem_cons_self ..)
theorem getD_ps {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : Available u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false, rf_zero⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
theorem mkPool_ok {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : Reach u roots p bank)
    (hP : PS u f bank P) : ∃ next, Reach u roots (p + cs.length) next ∧ PS u f next (mkPool u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank, hr, hP⟩
  | cons c cs ih =>
    have big : ∃ next, Reach u roots (p + 1) next ∧ PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : opOK u c.1
      · refine ⟨_, Reach.two false hr (Or.inr (Or.inl ⟨false, rfl⟩)) (Or.inr (Or.inl ⟨false, rfl⟩)), fun v hv => available_cons _ (hP v hv)⟩
      · obtain ⟨next, h1, h2, h3, _⟩ := pay_nb c.1 _ _ ho hr hP (getD_ps hP c.2.1) (getD_ps hP c.2.2)
        refine ⟨next, h1, fun v hv => ?_⟩
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]; exact h3
    obtain ⟨next, h1, this⟩ := big
    obtain ⟨out, o1, o2⟩ := ih h1 this
    exact ⟨out, by rw [List.length_cons, show p + (cs.length + 1) = p + 1 + cs.length by omega]; exact o1, o2⟩
abbrev CutV := Nat × Nat × Nat × List Nat
def avD (u : Bool) (d : Nat) (P : List Nat) (m : Nat) : Bool :=
  let dm := Nat.xor d m
  P.any (fun x => Nat.beq x m || (u && Nat.beq x dm))
def cutRest (u : Bool) (d : Nat) (P : List Nat) : List Nat → Nat → Option Nat
  | [], acc => some acc
  | v :: vs, acc =>
    let m := Nat.land v d
    if Nat.beq m 0 || Nat.beq m d then cutRest u d P vs (Nat.add acc 1)
    else if avD u d P m then cutRest u d P vs acc
    else none
def keepC (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def cutEval (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : CutV) : Bool :=
  match cutRest u c.1 c.2.2.2 rest 0 with
  | none => false
  | some s0 =>
    let ma := Nat.land a c.1
    let ca := Nat.beq ma 0 || Nat.beq ma c.1
    if ka && !(ca || avD u c.1 c.2.2.2 ma) then false else
    let mb := Nat.land b c.1
    let cb := Nat.beq mb 0 || Nat.beq mb c.1
    if kb && !(cb || avD u c.1 c.2.2.2 mb) then false else
    let mz := Nat.land z c.1
    let cz := Nat.beq mz 0 || Nat.beq mz c.1
    let sum := Nat.add s0 (Nat.add (bif cz then 1 else 0) (Nat.add (bif ka && ca then 1 else 0) (bif kb && cb then 1 else 0)))
    if cz || avD u c.1 c.2.2.2 mz then Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 sum)
    else (ca || avD u c.1 c.2.2.2 ma) && (cb || avD u c.1 c.2.2.2 mb) &&
      Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 sum)
theorem avD_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) {v}
    (h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avD u d P (Nat.land v d)) = true) :
    Available u bank (RF f v) :=
  av_ok dom hP (by simpa only [av, avD] using h)
theorem cutRest_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) :
    ∀ (l : List Nat) (acc s0 : Nat), cutRest u d P l acc = some s0 →
      (∀ v ∈ l, Available u bank (RF f v)) ∧ acc + sumc d l = s0
  | [], acc, s0, h => by
    simp only [cutRest, Option.some.injEq] at h
    exact ⟨fun _ hv => (by cases hv), by rw [sumc, Nat.add_zero]; exact h⟩
  | v :: vs, acc, s0, h => by
    unfold cutRest at h; dsimp only at h
    cases hc : Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      cases ha : avD u d P (Nat.land v d)
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [ha, ↓reduceIte] at h
        obtain ⟨ih1, ih2⟩ := cutRest_ok dom hP vs acc s0 h
        refine ⟨fun x hx => ?_, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact avD_ok dom hP (by rw [ha, Bool.or_true])
          · exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
          rw [hc]; simp only [Bool.cond_false, Nat.add_eq, Nat.zero_add]; exact ih2
    · simp only [hc, ↓reduceIte] at h
      obtain ⟨ih1, ih2⟩ := cutRest_ok dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact avD_ok dom hP (by rw [hc, Bool.true_or])
        · exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
        rw [hc]
        simp only [Bool.cond_true, Nat.add_eq] at ih2 ⊢
        omega
theorem sumc_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons v l ih => rw [List.map_cons, mass_cons]; exact Nat.add_le_add (cn_ok dom v) ih
theorem mass_keep {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp only [keepC, kept, Bool.cond_false, Bool.false_eq_true, ite_false, Nat.zero_add, Nat.le_refl]
  · exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (restrictRows f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.map_map, Function.comp_def, RF]
def CutP (u : Bool) (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → c.2.1 ≤ p
theorem cut_sound {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h : cutEval u k rest a b (nb o a b) ka kb c = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨f, roots, bank, dom, nc, hr, hP, lo⟩ := hc
  unfold cutEval at h
  cases hr0 : cutRest u c.1 c.2.2.2 rest 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h; dsimp only at h
    obtain ⟨h1, hs0⟩ := cutRest_ok dom hP rest 0 s0 hr0
    simp only [Nat.zero_add] at hs0
    set ma := Nat.land a c.1
    set ca := Nat.beq ma 0 || Nat.beq ma c.1
    set mb := Nat.land b c.1
    set cb := Nat.beq mb 0 || Nat.beq mb c.1
    set mz := Nat.land (nb o a b) c.1
    set cz := Nat.beq mz 0 || Nat.beq mz c.1
    have hka : ka = true → (ca || avD u c.1 c.2.2.2 ma) = true := by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (ca || avD u c.1 c.2.2.2 ma)
      · rw [hx] at h; exact Bool.noConfusion h
      · rfl
    simp only [show (ka && !(ca || avD u c.1 c.2.2.2 ma)) = false by cases ka; rfl; simp only [Bool.true_and, hka rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hkb : kb = true → (cb || avD u c.1 c.2.2.2 mb) = true := by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (cb || avD u c.1 c.2.2.2 mb)
      · rw [hx] at h; exact Bool.noConfusion h
      · rfl
    simp only [show (kb && !(cb || avD u c.1 c.2.2.2 mb)) = false by cases kb; rfl; simp only [Bool.true_and, hkb rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hsum : s0 + ((bif cz then 1 else 0) + ((bif ka && ca then 1 else 0) + (bif kb && cb then 1 else 0))) =
        (sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b) := by
      have e1 : (bif cz then 1 else 0) = cn c.1 (nb o a b) := rfl
      have e2 : (bif ka && ca then 1 else 0) = keepC c.1 ka a := by cases ka <;> rfl
      have e3 : (bif kb && cb then 1 else 0) = keepC c.1 kb b := by cases kb <;> rfl
      rw [← hs0, e1, e2, e3]; omega
    have key : ∃ q bank', Reach u (roots.map observe) q bank' ∧ PS u f bank' c.2.2.2 ∧ Available u bank' (RF f (nb o a b)) ∧
        (∀ v, Available u bank v → Available u bank' v) ∧
        k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b)) := by
      cases hz : cz || avD u c.1 c.2.2.2 mz
      · simp only [hz, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq] at h
        obtain ⟨⟨ha', hb'⟩, hlt⟩ := h
        obtain ⟨next, n1, n2, n3, n4⟩ := pay_nb o a b ho hr hP (avD_ok dom hP ha') (avD_ok dom hP hb')
        refine ⟨_, next, n1, n2, n3, n4, ?_⟩
        simp only [Nat.add_eq] at hlt
        rw [hsum] at hlt
        exact hlt
      · simp only [hz, ↓reduceIte, Nat.blt_eq] at h
        refine ⟨_, bank, hr, hP, avD_ok dom hP hz, fun _ h => h, ?_⟩
        simp only [Nat.add_eq] at h
        rw [hsum] at h
        exact h
    obtain ⟨q, bank', r1, r2, r3, hadv, r4⟩ := key
    intro k' hk run
    have supp : supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (restrictRows f)) := by
      rw [kid_map]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), Available u bank' v := by
        intro v hv
        cases kb
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact avD_ok dom r2 (hkb rfl)
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
      cases ka
      · exact kb' v hv
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact avD_ok dom r2 (hka rfl)
        · exact kb' v hv
    have bound := projected_bound f (list_run run _ nd rfl) nc r1 supp lo
    rw [kid_map, mass_cons] at bound
    have m1 := mass_keep dom ka a (kept kb (RF f b) (rest.map (RF f)))
    have m2 := mass_keep dom kb b (rest.map (RF f))
    have m3 := sumc_ok dom rest
    have m4 := cn_ok dom (nb o a b)
    omega
def mkCut (u : Bool) (Z : List SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := Z.getD c.1 (0, 0, [], false)
  (s.1, s.2.1, c.2.length, mkPool u (initPool s.1 s.2.2.1) c.2)
theorem cutsGood {u R T} {Z : List SliceD} {C : List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z, SliceProp u R T s)
    (hC : C.all (fun c => Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (mkCut u Z), CutP u R T c := by
  intro c hc
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm : Z.getD q.1 (0, 0, [], false) ∈ Z := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
  obtain ⟨⟨f, roots, dom, base, nc, lo⟩, hv⟩ := hZ _ hm
  have ps : PS u f (roots.map observe) (initPool (Z.getD q.1 (0, 0, [], false)).1 (Z.getD q.1 (0, 0, [], false)).2.2.1) := by
    intro v hv'
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv'
    rw [rf_land dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank, b1, b2⟩ := mkPool_ok q.2 (Reach.start (u := u) (roots := roots.map observe)) ps
  exact ⟨f, roots, bank, dom, nc, by simpa only [mkCut, Nat.zero_add] using b1, b2, lo⟩
def rowEq (vs : List Nat) (src dst r : Nat) : Nat :=
  if tbF (rowOf vs 0 r) src then Nat.lor (rowOf vs 0 r) (Nat.pow 2 dst) else rowOf vs 0 r
theorem rowEq_lt (vs : List Nat) (src dst r : Nat) (hv : ∀ v ∈ vs, v < 6) (hd : dst < 6) :
    rowEq vs src dst r < 64 := by
  have hq : rowOf vs 0 r < 2 ^ 6 := rowOf_lt vs 0 r (by decide) hv
  unfold rowEq
  split_ifs
  · exact Nat.or_lt_two_pow hq (Nat.pow_lt_pow_right (by omega) hd)
  · exact hq
theorem rowEq_tb_mem (vs : List Nat) (src dst r i : Nat) (hi : i ≠ dst) :
    (rowEq vs src dst r).testBit i = (rowOf vs 0 r).testBit i := by
  unfold rowEq
  split_ifs
  · rw [tb_lor]
    have hp : (Nat.pow 2 dst).testBit i = false := by
      have htb := tb_bit_add dst i true
      simp only [↓reduceIte, Bool.true_and, decide_eq_false hi] at htb
      exact htb
    rw [hp, Bool.or_false]
  · rfl
theorem rowEq_tb_dst (vs : List Nat) (src dst r : Nat) (hd : dst ∉ vs) :
    (rowEq vs src dst r).testBit dst = (rowOf vs 0 r).testBit src := by
  have h0 : (rowOf vs 0 r).testBit dst = false := by
    rw [rowOf_tb_not_mem vs 0 r dst hd]; exact Nat.zero_testBit dst
  unfold rowEq
  rw [tbF_eq]
  cases hb : (rowOf vs 0 r).testBit src
  · simp only [Bool.false_eq_true, ↓reduceIte, h0]
  · simp only [↓reduceIte, tb_lor]
    change ((rowOf vs 0 r).testBit dst || (2 ^ dst).testBit dst) = true
    rw [h0, Bool.false_or, Nat.testBit_two_pow_self]
def eqSliceChk (u : Bool) (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat)
    (src dst : Nat) (flip : Bool) : Bool :=
  (!flip || u) &&
  Nat.blt dst 6 &&
  vs.contains src &&
  !(vs.contains dst) &&
  R.all (fun i => Nat.blt i 6 && (vs.contains i || i == dst)) &&
  vs.all (fun v => R.contains v) &&
  nodupB vs &&
  (List.range vs.length).all (fun j => Nat.blt j 6 && R'.contains j) &&
  (List.range 64).all (fun r => let q := rowEq vs src dst r; tbF d q && ((tbF T q ^^ flip) == tbF G r))
theorem mkEqSlice {u R T E R' E' G d L vs src dst flip} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : eqSliceChk u R T R' G d vs src dst flip = true) : SliceProp u R T (d, L, vs, flip) := by
  have b' := baseOK_ok hB'
  simp only [eqSliceChk, tbF_eq, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq, decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hfu, hdst⟩, hsrc⟩, hndst⟩, hR⟩, hvs⟩, hnd⟩, hR'⟩, hr⟩ := h
  have hv6 : ∀ v ∈ vs, v < 6 := fun v hv' => (hR v (hvs v hv')).1
  have nd_vs : vs.Nodup := nodupB_ok hnd
  let f : Row → Row := fun r => ⟨rowEq vs src dst r.val, rowEq_lt vs src dst r.val hv6 hdst⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (f r).val := bit_W _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ rootsW R, Available u ((rootsW R').map observe) (restrictRows f (observe a)) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    obtain ⟨hi6, hid⟩ := hR i hi
    by_cases hiv : i ∈ vs
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hiv
      obtain ⟨hj6, hjR'⟩ := hR' j hj
      have hneq : vs[j] ≠ dst := fun e => hndst (e ▸ List.getElem_mem hj)
      have e : restrictRows f (observe (W (xN vs[j]))) = observe (W (xN j)) := by
        funext r
        change bit (f r) (W (xN vs[j])) = bit r (W (xN j))
        rw [fe, bit_W, xN_tb ⟨vs[j], hi6⟩ (f r), xN_tb ⟨j, hj6⟩ r]
        change (rowEq vs src dst r.val).testBit vs[j] = r.val.testBit j
        rw [rowEq_tb_mem vs src dst r.val vs[j] hneq]
        exact rowOf_tb_get vs 0 r.val j hj nd_vs (fun _ _ => Nat.zero_testBit _)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have hidst : i = dst := by
        rcases hid with hm | he
        · exact absurd hm hiv
        · exact he
      obtain ⟨js, hjs, hs_eq⟩ := List.mem_iff_getElem.mp hsrc
      obtain ⟨hjs6, hjsR'⟩ := hR' js hjs
      have e : restrictRows f (observe (W (xN i))) = observe (W (xN js)) := by
        funext r
        change bit (f r) (W (xN i)) = bit r (W (xN js))
        rw [fe, bit_W, xN_tb ⟨i, hi6⟩ (f r), xN_tb ⟨js, hjs6⟩ r]
        change (rowEq vs src dst r.val).testBit i = r.val.testBit js
        rw [hidst, rowEq_tb_dst vs src dst r.val hndst, ← hs_eq]
        exact rowOf_tb_get vs 0 r.val js hjs nd_vs (fun _ _ => Nat.zero_testBit _)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjsR'))
  refine ⟨⟨f, rootsW R', hdom, hav, ?_, ?_⟩, fun v hv' => hvs v hv'⟩
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact observe_proper b'.2.2.2.2.2
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      rw [obs]; exact fun hc => observe_proper b'.2.2.2.2.2 (by rw [← inv_inv' (observe (W G))]; exact inv_constant hc)
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact hL
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      intro p bank hrp ha
      rw [obs] at ha
      have ha' := avail_inv hu ha
      rw [inv_inv'] at ha'
      exact hL p bank hrp ha'
def rename (f : Row → Row) (a : Sig) := table fun r => bit (f r) a
theorem bit_rename (f : Row → Row) (a : Sig) (r : Row) : bit r (rename f a) = bit (f r) a := bit_table _ _
theorem rename_bin (f : Row → Row) (d : Nat) (a b : Sig) : rename f (bin d a b) = bin d (rename f a) (rename f b) := by
  apply bit_ext; intro r; simp only [bit_rename, bit_bin]
theorem rename_inj (f : Row → Row) (onto : Function.Surjective f) : Function.Injective (rename f) := by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r, hr⟩ := onto ⟨j, hj⟩
  have he := congrArg (bit r) h
  change bit ⟨j, hj⟩ a = bit ⟨j, hj⟩ b
  rw [bit_rename, bit_rename, hr] at he
  exact he
theorem rename_constants (f : Row → Row) : rename f zero = zero ∧ rename f one = one := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (bit_rename f zero ⟨j, hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j, hj⟩).symm)
  · exact (bit_rename f one ⟨j, hj⟩).trans ((bit_one _).trans (bit_one ⟨j, hj⟩).symm)
theorem live_rename {u T k S} (h : Live u T k S) (f : Row → Row) (onto : Function.Surjective f) :
    Live u (rename f T) k (S.image (rename f)) := by
  have inj := rename_inj f onto
  obtain ⟨fz, fo⟩ := rename_constants f
  have pp (v) (p : proper v) : proper (rename f v) :=
    ⟨fun e => p.1 (inj (e.trans fz.symm)), fun e => p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp => simp only [Finset.image_singleton]; exact Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh : rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f) := by
      intro hm; obtain ⟨v, hv, eq⟩ := Finset.mem_image.mp hm; exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert, rename_bin] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh => hab (inj hh)) fresh ih
def hiM : Nat → Nat
  | 0 => 2459565876494606882 | 1 => 868082074056920076 | 2 => 67555025218437360
  | 3 => 280375465148160 | _ => 4294901760
def loM : Nat → Nat
  | 0 => 4919131752989213764 | 1 => 3472328296227680304 | 2 => 1080880403494997760
  | 3 => 71776119077928960 | _ => 281470681743360
def keM : Nat → Nat
  | 0 => 11068046444225730969 | 1 => 14106333703424951235 | 2 => 17298308644996116495
  | 3 => 18374687579166474495 | _ => 18446462598732906495
def shM : Nat → Nat | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | _ => 16
def swapN (i v : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.land v (keM i)) (Nat.land v (hiM i) <<< shM i)) (Nat.land v (loM i) >>> shM i)
def sig (i : Nat) (r : Row) : Row :=
  if (hiM i).testBit r.val then Fin.ofNat 64 (r.val + shM i) else
    if (loM i).testBit r.val then Fin.ofNat 64 (r.val - shM i) else r
def swapFacts (i : Nat) (r : Row) : Prop :=
  ((keM i).testBit r.val = true ∧ (sig i r).val = r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ shM i ≤ r.val ∧ (sig i r).val = r.val - shM i ∧ (hiM i).testBit (r.val - shM i) = true ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ (sig i r).val = shM i + r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = true)
theorem swap_facts : ∀ (i : Fin 5) (r : Row), swapFacts i.val r ∧ sig i.val (sig i.val r) = r := by
  unfold swapFacts; decide +kernel
theorem swap_ok (i : Nat) (hi : i < 5) (v : Nat) : W (swapN i v) = rename (sig i) (W v) := by
  apply bit_ext; intro r; rw [bit_W, bit_rename, bit_W]
  have e : (swapN i v).testBit r.val = (((v.testBit r.val && (keM i).testBit r.val) ||
      (decide (shM i ≤ r.val) && (v.testBit (r.val - shM i) && (hiM i).testBit (r.val - shM i)))) ||
      (v.testBit (shM i + r.val) && (loM i).testBit (shM i + r.val))) := by
    have s1 : ((Nat.land v (hiM i) <<< shM i).testBit r.val) =
        (decide (shM i ≤ r.val) && (Nat.land v (hiM i)).testBit (r.val - shM i)) := by
      simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (hiM i))
    have s2 : ((Nat.land v (loM i) >>> shM i).testBit r.val) =
        (Nat.land v (loM i)).testBit (shM i + r.val) :=
      Nat.testBit_shiftRight (Nat.land v (loM i))
    unfold swapN; rw [tb_lor, tb_lor, s1, s2, tb_land, tb_land, tb_land]
  rw [e]
  rcases (swap_facts ⟨i, hi⟩ r).1 with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4⟩
  · change (sig i r).val = r.val at h2; rw [h2]; simp only [] at h1 h3 h4; rw [h1, h4]
    cases hd : decide (shM i ≤ r.val) <;> simp only [hd, Bool.false_and, Bool.true_and] at h3 ⊢
    · simp only [Bool.and_true, Bool.and_false, Bool.or_false]
    · rw [h3]; simp only [Bool.and_false, Bool.or_false, Bool.and_true]
  · change (sig i r).val = r.val - shM i at h3; rw [h3]; simp only [] at h1 h2 h4 h5; rw [h1, h4, h5, decide_eq_true h2]
    simp only [Bool.and_false, Bool.and_true, Bool.true_and, Bool.false_or, Bool.or_false]
  · change (sig i r).val = shM i + r.val at h2; rw [h2]; simp only [] at h1 h3 h4; rw [h1, h4]
    cases hd : decide (shM i ≤ r.val) <;> simp only [hd, Bool.false_and, Bool.true_and] at h3 ⊢
    · simp only [Bool.and_false, Bool.false_or, Bool.and_true]
    · rw [h3]; simp only [Bool.and_false, Bool.false_or, Bool.and_true]
def permN (l : List Nat) (v : Nat) : Nat := l.foldl (fun v i => swapN i v) v
theorem permN_inj : ∀ (l : List Nat) (_hl : ∀ i ∈ l, i < 5) {a b : Nat}, W (permN l a) = W (permN l b) → W a = W b
  | [], _, _, _, h => h
  | i :: l, hl, a, b, h => by
    have hi : i < 5 := hl i (List.mem_cons_self ..)
    have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
    have e : W (swapN i a) = W (swapN i b) := permN_inj l hl' h
    rw [swap_ok i hi a, swap_ok i hi b] at e
    apply bit_ext; intro r
    have e' := congrArg (bit (sig i r)) e
    rw [bit_rename, bit_rename, (swap_facts ⟨i, hi⟩ r).2] at e'
    exact e'
def symOK (T : Nat) (l : List Nat) : Bool := l.all (fun i => Nat.blt i 5) && Nat.beq (permN l T) T
theorem perm_sound {u T k} (l : List Nat) (hT : symOK T l = true) (s : List Nat)
    (h : Impossible u (W T) k ((s.map (permN l)).map W).toFinset) : Impossible u (W T) k (s.map W).toFinset := by
  simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hT
  have hp : ∀ (l : List Nat) (hl : ∀ i ∈ l, i < 5) (T : Nat) (s : List Nat)
      (h : Impossible u (W (permN l T)) k ((s.map (permN l)).map W).toFinset),
      Impossible u (W T) k (s.map W).toFinset := by
    intro l
    induction l with
    | nil => intro _ _ s hs; rw [show (s.map (permN [])) = s from List.map_id s] at hs; exact hs
    | cons i l ih =>
      intro hl T s h
      have hi : i < 5 := hl i (List.mem_cons_self ..)
      have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
      have hs' : Impossible u (W (swapN i T)) k ((s.map (swapN i)).map W).toFinset := by
        apply ih hl' (swapN i T) (s.map (swapN i))
        have e1 : (s.map (swapN i)).map (permN l) = s.map (permN (i :: l)) := by rw [List.map_map]; rfl
        have e2 : permN l (swapN i T) = permN (i :: l) T := rfl
        rw [e1, e2]; exact h
      intro k' hk run
      have onto : Function.Surjective (sig i) := fun r => ⟨sig i r, (swap_facts ⟨i, hi⟩ r).2⟩
      have r2 := live_rename run (sig i) onto
      rw [← swap_ok i hi T] at r2
      apply hs' k' hk
      have e : ((s.map (swapN i)).map W).toFinset = (s.map W).toFinset.image (rename (sig i)) := by
        ext v; simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, exists_exists_and_eq_and, swap_ok i hi]
      rw [e]; exact r2
  apply hp l hT.1 T s
  rw [Nat.eq_of_beq_eq_true hT.2]; exact h
abbrev KwD := Nat × Nat × Nat × Nat × Nat × Nat
abbrev KwM := Unit
def mkKwM (_ : KwD) : KwM := ()
def kwOK (_ : Nat) (_ : KwD) : Bool := false
def kwFast (_ : List Nat) (_ : KwM) : Bool := false
theorem kw_sound {T k : Nat} {l : List Nat} (_nd : (l.map W).Nodup) (_size : l.length = k + 1) (_lt : ∀ x ∈ l, x < 2 ^ 64) (q : KwD)
    (hT : kwOK T q = true) (_h : kwFast l (mkKwM q) = true) : Impossible false (W T) k (l.map W).toFinset := by
  cases hT
def ofL : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.add x (Nat.mul (ofL xs) 1152921504606846976)
theorem disjoint_add_eq_xor (x y : Nat) (h : x &&& y = 0) : x + y = x ^^^ y := by
  induction x using Nat.strong_induction_on generalizing y with
  | ind x ih =>
    by_cases hx : x = 0
    · subst hx; simp only [Nat.zero_add, Nat.zero_xor]
    · have h0 : x.testBit 0 = false ∨ y.testBit 0 = false := by
        have hb := congrArg (fun t => t.testBit 0) h
        simp only [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff] at hb
        exact hb
      have hxdiv : (x &&& y) / 2 = (x / 2) &&& (y / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two, Nat.testBit_and]
      have ih' := ih (x / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hx) (by decide)) (y / 2)
        (by rw [← hxdiv, h])
      have hdiv : (x ^^^ y) / 2 = x / 2 ^^^ y / 2 := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two, Nat.testBit_xor]
      have hmod_x : x % 2 = 0 ∨ x % 2 = 1 := Nat.mod_two_eq_zero_or_one x
      have hmod_y : y % 2 = 0 ∨ y % 2 = 1 := Nat.mod_two_eq_zero_or_one y
      have hxm : (x ^^^ y) % 2 = (x + y) % 2 := by
        have hb : (x ^^^ y).testBit 0 = (x + y).testBit 0 := by
          rw [Nat.testBit_xor, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero, Nat.add_mod]
          rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [h1, h2]
          · rfl
          · rfl
          · rfl
          · exfalso; rw [Nat.testBit_zero, Nat.testBit_zero, h1, h2] at h0; exact absurd h0 (by decide)
        simp only [Nat.testBit_zero, decide_eq_decide] at hb
        have : (x ^^^ y) % 2 < 2 := Nat.mod_lt _ (by decide)
        have : (x + y) % 2 < 2 := Nat.mod_lt _ (by decide)
        omega
      have hc : (x + y) / 2 = x / 2 + y / 2 := by
        rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [Nat.testBit_zero, Nat.testBit_zero, h1, h2] at h0
        · omega
        · omega
        · omega
        · exact absurd h0 (by decide)
      have hd1 := Nat.div_add_mod (x ^^^ y) 2
      have hd2 := Nat.div_add_mod (x + y) 2
      omega
theorem and_sub_eq_xor (a b : Nat) : b - (a &&& b) = (a &&& b) ^^^ b := by
  have h0 : (a &&& b) &&& ((a &&& b) ^^^ b) = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have h1 : (a &&& b) ^^^ ((a &&& b) ^^^ b) = b := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor, Nat.testBit_and]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have hadd := disjoint_add_eq_xor (a &&& b) ((a &&& b) ^^^ b) h0
  rw [h1] at hadd
  omega
theorem sub_land_lt {a b K : Nat} (ha : a < 2 ^ K) : Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
theorem sub_land_tb (a b i : Nat) : (Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)) := by
  change (a - (a &&& b)).testBit i = _
  rw [Nat.and_comm a b]
  have he := and_sub_eq_xor b a
  rw [he, Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
theorem sub_allM_lt {K v : Nat} : Nat.sub (2 ^ K - 1) v < 2 ^ K := by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos : 0 < 2 ^ K := Nat.two_pow_pos K
  omega
theorem allM_land_eq {K v : Nat} (hv : v < 2 ^ K) : Nat.land (2 ^ K - 1) v = v := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [tb_land, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < K
  · simp only [hi, decide_true, Bool.true_and]
  · have hv0 : v.testBit i = false := Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi, hv0, decide_false, Bool.false_and]
theorem sub_allM_tb {K v : Nat} (hv : v < 2 ^ K) {i : Nat} (hi : i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i) := by
  conv_lhs => rw [← allM_land_eq hv]
  rw [sub_land_tb, Nat.testBit_two_pow_sub_one]
  simp only [hi, decide_true, Bool.true_and]
theorem exists_false_tb_of_lt_ne_all {K m : Nat} (hm : m < 2 ^ K) (hne : Nat.beq m (2 ^ K - 1) = false) :
    ∃ idx < K, m.testBit idx = false := by
  by_contra h
  have hm_eq : m = 2 ^ K - 1 := by
    apply Nat.eq_of_testBit_eq; intro idx
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hlt : idx < K
    · simp only [hlt, decide_true]
      cases hb : m.testBit idx
      · exact False.elim (h ⟨idx, hlt, hb⟩)
      · rfl
    · simp only [hlt, decide_false]
      exact Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega)))
  rw [hm_eq, Nat.beq_refl] at hne
  exact Bool.noConfusion hne
def mkRep (N : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => Nat.add 1 (Nat.mul (mkRep N m) (Nat.pow 2 N))
theorem mul_mkRep_lt (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → Nat.mul x (mkRep N m) < 2 ^ (m * N)
  | 0, x, _ => by simp only [mkRep, Nat.zero_mul, Nat.pow_zero]; exact Nat.zero_lt_one
  | m + 1, x, hx => by
    have ih := mul_mkRep_lt N m x hx
    change x * (1 + mkRep N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm x (mkRep N m), Nat.succ_mul, Nat.pow_add, Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1 : x * mkRep N m + 1 ≤ 2 ^ (m * N) := ih
    calc x + mkRep N m * x * 2 ^ N < 2 ^ N + mkRep N m * x * 2 ^ N := Nat.add_lt_add_right hx _
      _ = mkRep N m * x * 2 ^ N + 2 ^ N := Nat.add_comm _ _
      _ = (x * mkRep N m + 1) * 2 ^ N := by rw [Nat.mul_comm (mkRep N m) x, Nat.add_mul, Nat.one_mul]
      _ ≤ 2 ^ (m * N) * 2 ^ N := Nat.mul_le_mul_right _ h1
      _ = 2 ^ N * 2 ^ (m * N) := Nat.mul_comm _ _
theorem mul_mkRep_tb (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → ∀ i j, i < m → j < N →
    (Nat.mul x (mkRep N m)).testBit (i * N + j) = x.testBit j
  | 0, _, _, i, _, hi, _ => by omega
  | m + 1, x, hx, i, j, hi, hj => by
    have e : Nat.mul x (mkRep N (m + 1)) = 2 ^ N * Nat.mul x (mkRep N m) + x := by
      change x * (1 + mkRep N m * 2 ^ N) = _
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm x, ← Nat.mul_assoc, Nat.mul_comm x (mkRep N m)]
      rw [Nat.mul_comm (mkRep N m) x, Nat.mul_comm (x * mkRep N m) (2 ^ N)]
      rfl
    rw [e, Nat.testBit_two_pow_mul_add _ hx]
    cases i with
    | zero => simp only [Nat.zero_mul, Nat.zero_add, hj, ite_true]
    | succ i' =>
      have hge : ¬ (Nat.succ i' * N + j < N) := by
        have h1 : N ≤ Nat.succ i' * N := Nat.le_mul_of_pos_left N (Nat.succ_pos i')
        omega
      simp only [hge, ↓reduceIte]
      rw [Nat.succ_mul, Nat.add_assoc, Nat.add_comm N j, ← Nat.add_assoc, Nat.add_sub_cancel]
      exact mul_mkRep_tb N m x hx i' j (by omega) hj
def packU (blkM pow2N : Nat) (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif tbMask w m then blkM else 0) (Nat.mul (packU blkM pow2N w ms) pow2N)
theorem packU_lt (N w : Nat) : ∀ P : List Nat,
    packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | [] => by simp only [List.map_nil, packU, List.length_nil, Nat.zero_mul, Nat.pow_zero, Nat.lt_one_iff]
  | p :: ps => by
    have ih := packU_lt N w ps
    simp only [List.map_cons, packU, List.length_cons, Nat.succ_mul, tbMask_pow2]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
        cases w.testBit p
        · exact Nat.two_pow_pos N
        · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)
theorem packU_tb (N w : Nat) : ∀ (P : List Nat) i j (hi : i < P.length) (_hj : j < N),
    (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i * N + j) = w.testBit P[i]
  | [], _, _, hi, _ => by simp only [List.length_nil, Nat.not_lt_zero] at hi
  | p :: ps, i, j, hi, hj => by
    simp only [List.map_cons, packU, tb_lor, tbMask_pow2]
    have hblk : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
      cases w.testBit p
      · exact Nat.two_pow_pos N
      · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      have h2 : (Nat.mul (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))) (Nat.pow 2 N)).testBit j = false := by
        change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit j = false
        rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
          packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
        rw [Nat.testBit_shiftLeft]; simp only [show ¬(j ≥ N) by omega, decide_false, Bool.false_and]
      rw [h2, Bool.or_false]
      cases w.testBit p
      · simp only [Bool.cond_false, Nat.zero_testBit]
      · simp only [Bool.cond_true]
        change (2 ^ N - 1).testBit j = true
        rw [Nat.testBit_two_pow_sub_one]; simp only [hj, decide_true]
    | succ i' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0).testBit (Nat.succ i' * N + j) = false := by
        apply Nat.testBit_eq_false_of_lt
        refine Nat.lt_of_lt_of_le hblk (Nat.pow_le_pow_right (by omega) ?_)
        have := Nat.le_mul_of_pos_left N (Nat.succ_pos i'); omega
      rw [h1, Bool.false_or]
      change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit (Nat.succ i' * N + j) = _
      rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
        packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
      rw [Nat.testBit_shiftLeft, Nat.succ_mul]
      have hge : i' * N + N + j ≥ N := by omega
      rw [decide_eq_true hge, Bool.true_and]
      have hsub : i' * N + N + j - N = i' * N + j := by omega
      rw [hsub]
      exact packU_tb N w ps i' j (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi; exact hi) hj
def packVraw (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif tbMask w m then 1 else 0) (Nat.mul (packVraw w ms) 2)
theorem packVraw_lt (w : Nat) : ∀ Q : List Nat, packVraw w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | [] => by simp only [List.map_nil, packVraw, List.length_nil, Nat.pow_zero, Nat.lt_one_iff]
  | q :: qs => by
    have ih := packVraw_lt w qs
    simp only [List.map_cons, packVraw, List.length_cons, Nat.pow_succ, tbMask_pow2]
    change ((bif w.testBit q then 1 else 0) ||| (packVraw w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ]; exact Nat.mul_lt_mul_of_pos_right ih (by decide)
theorem packVraw_tb (w : Nat) : ∀ (Q : List Nat) j (hj : j < Q.length),
    (packVraw w (Q.map (Nat.pow 2))).testBit j = w.testBit Q[j]
  | [], _, hj => by simp only [List.length_nil, Nat.not_lt_zero] at hj
  | q :: qs, j, hj => by
    simp only [List.map_cons, packVraw, tb_lor, tbMask_pow2]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero]
      have h2 : (Nat.mul (packVraw w (qs.map (Nat.pow 2))) 2).testBit 0 = false := by
        change (packVraw w (qs.map (Nat.pow 2)) * 2).testBit 0 = false
        rw [show packVraw w (qs.map (Nat.pow 2)) * 2 = packVraw w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
        simp only [Nat.not_le_of_gt Nat.zero_lt_one, decide_false, Bool.false_and]
      rw [h2, Bool.or_false]
      cases w.testBit q <;> rfl
    | succ j' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit q then 1 else 0).testBit (j' + 1) = false := by
        apply Nat.testBit_eq_false_of_lt
        have : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
        exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega))
      rw [h1, Bool.false_or]
      change (packVraw w (qs.map (Nat.pow 2)) * 2).testBit (j' + 1) = _
      rw [show packVraw w (qs.map (Nat.pow 2)) * 2 = packVraw w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
      simp only [show decide (j' + 1 ≥ 1) = true by simp, Bool.true_and, Nat.add_sub_cancel]
      exact packVraw_tb w qs j' (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj)
theorem killMask_sound {T k : Nat} {uB : Bool} {P Q l : List Nat} {mask : Nat}
    (hP : P.all (fun p => Nat.blt p 64 && T.testBit p) = true)
    (hQ : Q.all (fun q => Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt : mask < 2 ^ (P.length * Q.length))
    (hne : Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false →
      if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true) :
    Impossible uB (W T) k (l.map W).toFinset := by
  obtain ⟨idx, hidx, htb⟩ := exists_false_tb_of_lt_ne_all hlt hne
  have hQpos : 0 < Q.length := by
    by_contra hq0
    have he0 : Q.length = 0 := by omega
    rw [he0, Nat.mul_zero] at hidx; omega
  let i := idx / Q.length
  let j := idx % Q.length
  have hi : i < P.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)
  have hj : j < Q.length := Nat.mod_lt idx hQpos
  have eidx : i * Q.length + j = idx := by rw [Nat.mul_comm]; exact Nat.div_add_mod idx Q.length
  have hpi := List.all_eq_true.mp hP P[i] (List.getElem_mem hi)
  have hqj := List.all_eq_true.mp hQ Q[j] (List.getElem_mem hj)
  simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hpi hqj
  have hw0 : ∀ w ∈ l, if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true :=
    fun w hw => hcov i j hi hj w hw (eidx.symm ▸ htb)
  intro k' _ run
  cases uB
  · obtain ⟨v, hv, hvp, hvq⟩ := mono_row_difference run rfl (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [bit_W]; exact hpi.2) (by rw [bit_W]; exact hqj.2)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [bit_W] at hvp hvq
    have hwx := hw0 x hx
    simp only [hvp, hvq, Bool.not_true, Bool.false_or] at hwx; exact Bool.noConfusion hwx
  · obtain ⟨v, hv, hne'⟩ := live_row_difference run (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [bit_W, bit_W, hpi.2, hqj.2]; decide)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne'; rw [bit_W, bit_W]; exact hw0 x hx
def grp16 : Nat → List α → List α → List (List α)
  | _, acc, [] => bif acc.isEmpty then [] else [acc.reverse]
  | 0, acc, x :: xs => acc.reverse :: grp16 15 [x] xs
  | n + 1, acc, x :: xs => grp16 n (x :: acc) xs
def toC16 (l : List α) : List (List α) := grp16 16 [] l
theorem grp16_mem {l : List α} : ∀ {k : Nat} {acc : List α} {b : List α} {x : α},
    b ∈ grp16 k acc l → x ∈ b → x ∈ acc ∨ x ∈ l := by
  induction l with
  | nil =>
    intro k acc b x hb hx; unfold grp16 at hb
    cases he : acc.isEmpty
    · rw [he, Bool.cond_false, List.mem_singleton] at hb; subst hb; exact Or.inl (List.mem_reverse.mp hx)
    · rw [he, Bool.cond_true] at hb; cases hb
  | cons y ys ih =>
    intro k acc b x hb hx
    cases k with
    | zero =>
      unfold grp16 at hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Or.inl (List.mem_reverse.mp hx)
      · rcases ih hb hx with h | h
        · rw [List.mem_singleton] at h; subst h; exact Or.inr (List.mem_cons_self ..)
        · exact Or.inr (List.mem_cons_of_mem _ h)
    | succ n =>
      unfold grp16 at hb
      rcases ih hb hx with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr (List.mem_cons_self ..)
        · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
theorem toC16_mem {l b : List α} {x : α} (hb : b ∈ toC16 l) (hx : x ∈ b) : x ∈ l := by
  rcases grp16_mem hb hx with h | h
  · cases h
  · exact h
def get16 (cs : List (List α)) (i : Nat) : Option α :=
  match nth cs (Nat.div i 16) with
  | some blk => nth blk (Nat.mod i 16)
  | none => none
theorem get16_mem {l : List α} {i : Nat} {x : α} (h : get16 (toC16 l) i = some x) : x ∈ l := by
  unfold get16 at h
  cases hb : nth (toC16 l) (Nat.div i 16) with
  | none => rw [hb] at h; cases h
  | some blk => rw [hb] at h; exact toC16_mem (nth_mem hb) (nth_mem h)
abbrev Tabs := List CutV × List KwD × List (List Nat) × List Nat × List Nat
def Tabs.cuts (t : Tabs) : List CutV := t.1
def Tabs.kws (t : Tabs) : List KwD := t.2.1
def Tabs.perms (t : Tabs) : List (List Nat) := t.2.2.1
def Tabs.mts (t : Tabs) : List Nat := t.2.2.2.1
def Tabs.xts (t : Tabs) : List Nat := t.2.2.2.2
def hintOK (u : Bool) (k n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i n0 then (match get16 cuts i with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i n1 then
    if !u && Nat.beq (Nat.add rest.length (Nat.add (bl ka) (bl kb))) k then
      match get16 kwms (Nat.sub i n0) with
      | some q => kwFast (kidRaw rest a b z ka kb) q
      | none => false
    else false
  else
    let d := Nat.sub i n1
    match nth perms (Nat.div d nl), get16 nx (Nat.mod d nl) with
    | some l, some s =>
      let kd := kidRaw rest a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w => mem1 w s) else kd.all (fun w => mem1 (permN l w) s))
    | _, _ => false
def suffOr : List (Nat × Nat × Nat × Nat) → List Nat
  | [] => [0]
  | (_, _, _, kw) :: ws => match suffOr ws with | [] => [kw] | sf :: sfs => Nat.lor kw sf :: sf :: sfs
def chkBr (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (prefWs bsWs : List Nat) (a b z : Nat) (ka kb : Bool) (m : Nat) (hs : List Nat) : Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m allM) then some hs
  else match hs with
    | h :: hs' => if hintOK u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h then some hs' else none
    | [] => none
def chkOpKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (a b z kaM kbM kRest kz : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  let m0 := Nat.lor kRest kz
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => none
  | some hs1 =>
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
  | none => none
  | some hs2 =>
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
  | none => none
  | some hs3 =>
  chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false false m0 hs3
def pairKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM b ub vb kbM kRest : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  bif u then
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    match (if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
    | none => none
    | some hs2 =>
    let z2 := Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0 || Nat.beq z2 full || mem1 z2 s then some hs2
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z2 kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
    | none => none
    | some hs3 =>
    let z3 := Nat.xor b (Nat.land a b)
    if Nat.beq z3 0 || Nat.beq z3 full || mem1 z3 s then some hs3
    else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z3 kaM kbM kRest (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) prefWs bsWs hs3
  else
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
    else chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.land (Nat.lor ua ub) (Nat.land va vb)) prefWs bsWs hs1
def goBK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM : Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (b, ub, vb, kbM) :: bs, _ :: bsWs, _ :: sfs, prefK, hs =>
    let sfAfter := match sfs with | x :: _ => x | [] => 0
    let kRest := Nat.lor prefK sfAfter
    match pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM kRest prefWs bsWs hs with
    | none => none
    | some hs' => goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (b :: prefWs) bs bsWs sfs (Nat.lor prefK kbM) hs'
  | _, _, _, _, hs => some hs
def goAK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (a, ua, va, kaM) :: as, _ :: asWs, _ :: sfs, prefK, hs =>
    match goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs as asWs sfs prefK hs with
    | none => none
    | some hs' => goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (a :: prefWs) as asWs sfs (Nat.lor prefK kaM) hs'
  | _, _, _, _, hs => some hs
def mkWI (u : Bool) (blkM pow2N repM allM : Nat) (PM QM : List Nat) (w : Nat) : Nat × Nat × Nat × Nat :=
  let uw := packU blkM pow2N w PM
  let vw := Nat.mul (packVraw w QM) repM
  let vw' := bif u then vw else Nat.sub allM vw
  (w, uw, vw', bif u then Nat.xor uw vw' else Nat.land uw vw')
def stOK (u : Bool) (T : Nat) (k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s hs : List Nat) : Option (List Nat) :=
  if !(asc s && !(mem1 T s)) then none
  else
    let winfo := s.map (mkWI u blkM pow2N repM allM PM QM)
    goAK u allM k (s.length - 2) n0 n1 nl cuts kwms perms nx s [] winfo s (suffOr winfo) 0 hs
def levelLoop (u : Bool) (T k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM)) (perms : List (List Nat)) (nx : List (List (List Nat))) :
    List (List Nat) → List Nat → Bool
  | [], _ => true
  | s :: ss, hs =>
    match stOK u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs with
    | none => false
    | some hs' => levelLoop u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx ss hs'
abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  (∀ c ∈ t.cuts, CutP u R T c) ∧ t.kws.all (kwOK T) = true ∧ t.perms.all (symOK T) = true ∧
  t.mts.all (fun p => Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n => Nat.blt n 64 && !(T.testBit n)) = true
def tabsRestOK (T : Nat) (t : Tabs) : Bool :=
  t.kws.all (kwOK T) && t.perms.all (symOK T) &&
  t.mts.all (fun p => Nat.blt p 64 && tbF T p) &&
  t.xts.all (fun n => Nat.blt n 64 && !(tbF T n))
theorem mkTabsP {u R T t} (hc : ∀ c ∈ t.cuts, CutP u R T c) (h : tabsRestOK T t = true) : TabsP u R T t := by
  simp only [tabsRestOK, tbF_eq, Bool.and_eq_true] at h
  exact ⟨hc, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
theorem hint_sound {u R T t k next o rest a b ja jb i} (ht : TabsP u R T t)
    (hn : ∀ s ∈ next, Impossible u (W T) k (s.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW rest a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, x < 2 ^ 64)
    (hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) rest a b (nb o a b) ja jb i = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ja jb).toFinset := by
  unfold hintOK at hi
  dsimp only at hi
  cases h1 : Nat.blt i t.cuts.length
  · rw [h1, Bool.cond_false] at hi
    cases h2 : Nat.blt i (t.cuts.length + t.kws.length)
    · rw [h2, Bool.cond_false] at hi
      cases hp1 : nth t.perms (Nat.div (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
      | none => rw [hp1] at hi; exact Bool.noConfusion hi
      | some l =>
        cases hn1 : get16 (toC16 next) (Nat.mod (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
        | none => rw [hp1, hn1] at hi; exact Bool.noConfusion hi
        | some s =>
          rw [hp1, hn1] at hi
          dsimp only at hi
          simp only [Bool.and_eq_true] at hi
          obtain ⟨hlen, hall0⟩ := hi
          have hall : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, mem1 (permN l x) s = true := by
            cases hel : l.isEmpty
            · rw [hel, Bool.cond_false, List.all_eq_true] at hall0; exact hall0
            · rw [hel, Bool.cond_true, List.all_eq_true] at hall0
              have hl0 : l = [] := by cases l with | nil => rfl | cons _ _ => exact False.elim (Bool.false_ne_true hel)
              subst hl0; exact hall0
          have hsym := List.all_eq_true.mp ht.2.2.1 l (nth_mem hp1)
          have hlt5 : ∀ j ∈ l, j < 5 := by
            simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hsym; exact hsym.1
          rw [← kidRaw_fin]
          apply perm_sound l hsym
          have hsub : (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset ⊆ (s.map W).toFinset := by
            intro v hv
            rw [List.mem_toFinset, List.mem_map] at hv
            obtain ⟨y, hy, rfl⟩ := hv
            rw [List.mem_map] at hy
            obtain ⟨x, hx, rfl⟩ := hy
            have hm := hall x hx
            obtain ⟨y, hy, he⟩ := List.any_eq_true.mp hm
            rw [List.mem_toFinset]
            exact List.mem_map.mpr ⟨y, hy, by rw [Nat.eq_of_beq_eq_true he]⟩
          have ndp : (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).Nodup := by
            have hgen : ∀ kr : List Nat, (kr.map W).Nodup → ((kr.map (permN l)).map W).Nodup := by
              intro kr
              induction kr with
              | nil => intro _; exact List.nodup_nil
              | cons x xs ih =>
                intro hd
                simp only [List.map_cons, List.nodup_cons, List.mem_map] at hd ⊢
                refine ⟨?_, ih hd.2⟩
                rintro ⟨_, ⟨y, hy, rfl⟩, he⟩
                exact hd.1 ⟨y, hy, permN_inj l hlt5 he⟩
            exact hgen _ (kidRaw_nd nk)
          have hcard : (s.map W).toFinset.card ≤ (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset.card := by
            rw [List.toFinset_card_of_nodup ndp, List.length_map, List.length_map, Nat.eq_of_beq_eq_true hlen]
            have hle := List.toFinset_card_le (s.map W)
            rw [List.length_map] at hle
            exact hle
          rw [Finset.eq_of_subset_of_card_le hsub hcard]
          exact hn s (get16_mem hn1)
    · rw [h2, Bool.cond_true] at hi
      by_cases hkwu : (!u && Nat.beq (Nat.add rest.length (Nat.add (bl ja) (bl jb))) k) = true
      · simp only [hkwu, ite_true] at hi
        cases hg : get16 (toC16 (t.kws.map mkKwM)) (Nat.sub i t.cuts.length) with
        | none => rw [hg] at hi; exact Bool.noConfusion hi
        | some qm =>
          rw [hg] at hi
          dsimp only at hi
          rw [← kidRaw_fin]
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (get16_mem hg)
          have hqok : kwOK T q = true := List.all_eq_true.mp ht.2.1 q hq
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hkwu
          obtain ⟨hu, hlen⟩ := hkwu
          have hlen' : (kidRaw rest a b (nb o a b) ja jb).length = k + 1 := by
            rw [kidRaw_len]
            have e := Nat.eq_of_beq_eq_true hlen
            cases ja <;> cases jb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map, bl, Bool.cond_true, Bool.cond_false, Nat.add_eq] at e ⊢ <;> omega
          subst hu
          exact kw_sound (kidRaw_nd nk) hlen' sub q hqok hi
      · simp only [hkwu] at hi; exact False.elim (Bool.noConfusion hi)
  · rw [h1, Bool.cond_true] at hi
    cases hg : get16 (toC16 t.cuts) i with
    | none => rw [hg] at hi; exact Bool.noConfusion hi
    | some q => rw [hg] at hi; exact cut_sound (ht.1 q (get16_mem hg)) ho4 nk hi
def WInv (u : Bool) (P Q : List Nat) (x : Nat × Nat × Nat × Nat) : Prop :=
  x.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.2 < 2 ^ (P.length * Q.length) ∧
  x.1 < 2 ^ 64 ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
    x.2.1.testBit (i * Q.length + j) = x.1.testBit P[i] ∧
    x.2.2.1.testBit (i * Q.length + j) = (if u = true then x.1.testBit Q[j] else !(x.1.testBit Q[j])) ∧
    x.2.2.2.testBit (i * Q.length + j) = (if u = true then (x.1.testBit P[i] != x.1.testBit Q[j]) else (x.1.testBit P[i] && !(x.1.testBit Q[j])))
def KMaskCov (u : Bool) (P Q : List Nat) (mask : Nat) (l : List Nat) : Prop :=
  mask < 2 ^ (P.length * Q.length) ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
    mask.testBit (i * Q.length + j) = false →
    if u = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true
theorem kmCov_zero (u : Bool) (P Q : List Nat) : KMaskCov u P Q 0 [] :=
  ⟨Nat.two_pow_pos _, fun _ _ _ _ _ hw => by cases hw⟩
theorem kmCov_lor {u P Q m1 m2 l1 l2} (h1 : KMaskCov u P Q m1 l1) (h2 : KMaskCov u P Q m2 l2) :
    KMaskCov u P Q (Nat.lor m1 m2) (l1 ++ l2) := by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1, fun i j hi hj w hw hm => ?_⟩
  rw [tb_lor, Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2
theorem kmCov_single {u P Q x} (hx : WInv u P Q x) : KMaskCov u P Q x.2.2.2 [x.1] := by
  refine ⟨hx.2.2.1, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have htb := (hx.2.2.2.2 i j hi hj).2.2
  rw [hm] at htb
  cases hu : u <;> simp only [hu, Bool.false_eq_true, ite_false, ite_true] at htb ⊢
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
theorem wInv_mk (u : Bool) (P Q : List Nat) {w : Nat} (hw : w < 2 ^ 64) :
    let vw := Nat.mul (packVraw w (Q.map (Nat.pow 2))) (mkRep Q.length P.length)
    let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    WInv u P Q (w, packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2)),
      vw',
      bif u then Nat.xor (packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'
      else Nat.land (packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw') := by
  set M := P.length; set N := Q.length
  set uw := packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw := Nat.mul (packVraw w (Q.map (Nat.pow 2))) (mkRep N M)
  set vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw : uw < 2 ^ (M * N) := packU_lt N w P
  have hvw : vw < 2 ^ (M * N) := mul_mkRep_lt N M (packVraw w (Q.map (Nat.pow 2))) (packVraw_lt w Q)
  have hall : Nat.sub (Nat.pow 2 (Nat.mul M N)) 1 = 2 ^ (M * N) - 1 := rfl
  have hvw' : vw' < 2 ^ (M * N) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, hall]; exact sub_allM_lt
    · simp only [vw', hu, Bool.cond_true]; exact hvw
  have hkw : (bif u then Nat.xor uw vw' else Nat.land uw vw') < 2 ^ (M * N) := by
    cases u
    · exact Nat.and_lt_two_pow _ hvw'
    · exact Nat.xor_lt_two_pow huw hvw'
  refine ⟨huw, hvw', hkw, hw, fun i j hi hj => ?_⟩
  have etu := packU_tb N w P i j hi hj
  have etv : vw.testBit (i * N + j) = w.testBit Q[j] := by
    rw [mul_mkRep_tb N M (packVraw w (Q.map (Nat.pow 2))) (packVraw_lt w Q) i j hi hj, packVraw_tb w Q j hj]
  have hlt_idx : i * N + j < M * N := by
    calc i * N + j < i * N + N := Nat.add_lt_add_left hj _
      _ = (i + 1) * N := by rw [Nat.succ_mul]
      _ ≤ M * N := Nat.mul_le_mul_right N hi
  have etv' : vw'.testBit (i * N + j) = (if u = true then w.testBit Q[j] else !(w.testBit Q[j])) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, Bool.false_eq_true, ↓reduceIte]
      rw [hall, sub_allM_tb hvw hlt_idx, etv]
    · simp only [vw', hu, Bool.cond_true, ↓reduceIte]; exact etv
  refine ⟨etu, etv', ?_⟩
  cases u
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_false, tb_land, etu, etv']
    simp only [Bool.false_eq_true, ↓reduceIte]
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_true, tb_xor, etu, etv']
    simp only [↓reduceIte]
theorem suffOr_ok (u : Bool) (P Q : List Nat) : ∀ (ws : List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws, WInv u P Q x) →
    KMaskCov u P Q ((suffOr ws).headD 0) (ws.map Prod.fst)
  | [], _ => kmCov_zero u P Q
  | x :: xs, hxs => by
    have ih := suffOr_ok u P Q xs (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    have hx := kmCov_single (hxs x (List.mem_cons_self ..))
    unfold suffOr
    cases hs : suffOr xs with
    | nil =>
      rw [hs] at ih
      simp only [List.headD_nil] at ih ⊢
      have hlz : Nat.lor x.2.2.2 0 = x.2.2.2 := Nat.eq_of_testBit_eq fun i => by rw [tb_lor, Nat.zero_testBit, Bool.or_false]
      rw [List.headD_cons, List.map_cons, ← hlz, ← List.singleton_append]
      exact kmCov_lor hx ih
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      simpa only [List.map_cons, List.singleton_append] using kmCov_lor hx ih
theorem kz_cov_raw {u : Bool} {P Q : List Nat} {z kz : Nat}
    (hk_lt : kz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      kz.testBit (i * Q.length + j) =
        (if u = true then (z.testBit P[i] != z.testBit Q[j]) else (z.testBit P[i] && !(z.testBit Q[j])))) :
    KMaskCov u P Q kz [z] := by
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have eb := hz_bit i j hi hj
  rw [hm] at eb
  cases hu : u <;> simp only [hu, ite_true, ite_false, Bool.false_eq_true] at eb ⊢
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
theorem kz_cov {u : Bool} {P Q : List Nat} {z uz vz : Nat}
    (hu_lt : uz < 2 ^ (P.length * Q.length)) (hv_lt : vz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      uz.testBit (i * Q.length + j) = z.testBit P[i] ∧ vz.testBit (i * Q.length + j) = z.testBit Q[j]) :
    KMaskCov u P Q (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z] := by
  set K := P.length * Q.length
  have hk_lt : (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ K - 1) vz)) < 2 ^ K := by
    cases u
    · exact Nat.and_lt_two_pow _ sub_allM_lt
    · exact Nat.xor_lt_two_pow hu_lt hv_lt
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  obtain ⟨eu, ev⟩ := hz_bit i j hi hj
  have hlt_idx : i * Q.length + j < K := by
    calc i * Q.length + j < i * Q.length + Q.length := Nat.add_lt_add_left hj _
      _ = (i + 1) * Q.length := by rw [Nat.succ_mul]
      _ ≤ P.length * Q.length := Nat.mul_le_mul_right Q.length hi
  cases hu : u <;> simp only [hu, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_false, ite_true] at hm ⊢
  · rw [tb_land, sub_allM_tb hv_lt hlt_idx, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
  · rw [tb_xor, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
theorem kidW_append_fin (rest : List Nat) (a b z : Nat) (ja jb : Bool) :
    ((rest ++ z :: kept ja a (kept jb b [])).map W).toFinset = (kidW rest a b z ja jb).toFinset := by
  ext v; cases ja <;> cases jb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_append, List.map_cons, List.map_nil, List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] <;> simp only [or_comm, or_left_comm, or_assoc]
theorem chkBr_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {m : Nat} {prefWs bsWs hs hs' : List Nat} {extra : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw (prefWs ++ bsWs) a b (nb o a b) ja jb, x < 2 ^ 64)
    (rlen_eq : s.length - 2 = (prefWs ++ bsWs).length) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (hmc : KMaskCov u t.mts t.xts m ((prefWs ++ bsWs) ++ extra))
    (hefin : (((prefWs ++ bsWs) ++ extra).map W).toFinset = (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset)
    (hbr : chkBr u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      prefWs bsWs a b (nb o a b) ja jb m hs = some hs') :
    Impossible u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  unfold chkBr at hbr
  cases hc : Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hbr
    cases hs with
    | nil => cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) (prefWs ++ bsWs) a b (nb o a b) ja jb h
      · rw [hi] at hbr; cases hbr
      · exact hint_sound ht hn ho4 nk sub hi
  · simp only [Bool.or_eq_true, Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso; rw [Nat.blt_eq] at hsz; change k < s.length - 2 + (bl ja + bl jb) at hsz; rw [rlen_eq] at hsz; omega
    · rw [← hefin]; exact killMask_sound ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
theorem chkOpKill_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {kaM kbM kRest kz : Nat} {prefWs bsWs hs hs' : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s)
    (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha_lt : a < 2 ^ 64) (hb_lt : b < 2 ^ 64)
    (hfresh : W (nb o a b) ∉ s.map W)
    (hkR : KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hka : KMaskCov u t.mts t.xts kaM [a]) (hkb : KMaskCov u t.mts t.xts kbM [b])
    (hkz : KMaskCov u t.mts t.xts kz [nb o a b])
    (hchk : chkOpKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      a b (nb o a b) kaM kbM kRest kz prefWs bsWs hs = some hs') :
    Impossible u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have _ := R
  set z := nb o a b
  have opk : opOK u o = true := by
    cases u
    · rcases ho4 with h | ⟨h, _⟩
      · simpa only [opOK, Bool.false_or, Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp : ((a :: b :: (prefWs ++ bsWs)).map W).Nodup := (hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at ndp
  have nk : (kidW (prefWs ++ bsWs) a b z ja jb).Nodup := by
    have n1 := kept_nd jb (W b) _ ndp.2.2 ndp.2.1
    have n2 : W a ∉ kept jb (W b) ((prefWs ++ bsWs).map W) := by
      cases jb
      · exact ndp.1.2
      · simp only [kept, ite_true, List.mem_cons, not_or]; exact ndp.1
    refine List.nodup_cons.mpr ⟨?_, kept_nd ja _ _ n1 n2⟩
    intro hm; apply hfresh
    have sub : W z ∈ (a :: b :: (prefWs ++ bsWs)).map W := by
      rcases mem_kept hm with h | h
      · rw [h]; exact List.mem_cons_self ..
      · rcases mem_kept h with h | h
        · rw [h]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    exact (hperm.map W).mem_iff.mp sub
  have sub : ∀ x ∈ kidRaw (prefWs ++ bsWs) a b z ja jb, x < 2 ^ 64 := by
    intro x hx'
    rcases mem_kidRaw hx' with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | hx'
    · have la : Nat.land a b < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.and_le_left) ha_lt
      dsimp only [z, nb]
      cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_lt hb_lt | exact Nat.xor_lt_two_pow ha_lt la | exact Nat.xor_lt_two_pow hb_lt la
    · exact ha_lt
    · exact hb_lt
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  unfold chkOpKill at hchk
  dsimp only at hchk
  have rlen_eq : s.length - 2 = (prefWs ++ bsWs).length := by
    have hp := hperm.length_eq; simp only [List.length_cons] at hp; omega
  set allM := 2 ^ (t.mts.length * t.xts.length) - 1
  set n0 := t.cuts.length
  set n1 := t.cuts.length + t.kws.length
  set nl := next.length
  set cuts := toC16 t.cuts
  set kwms := toC16 (t.kws.map mkKwM)
  set nx := toC16 next
  set m0 := Nat.lor kRest kz
  cases h1 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => rw [h1] at hchk; cases hchk
  | some hs1 =>
    rw [h1] at hchk; dsimp only at hchk
    cases h2 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
    | none => rw [h2] at hchk; cases hchk
    | some hs2 =>
      rw [h2] at hchk; dsimp only at hchk
      cases h3 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
      | none => rw [h3] at hchk; cases hchk
      | some hs3 =>
        rw [h3] at hchk; dsimp only at hchk
        cases ja <;> cases jb
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (kmCov_lor hkR hkz) (kidW_append_fin (prefWs ++ bsWs) a b z false false) hchk
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) hkb; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z false true) h3
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) hka; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true false) h2
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) (kmCov_lor hka hkb); rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true true) h1
theorem pairKill_ok {u : Bool} {R : List Nat} {T : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a ua va kaM b ub vb kbM kRest o : Nat} {ja jb : Bool}
    {prefWs bsWs hs hs_out : List Nat}
    (ht : TabsP u R T t) (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha : WInv u t.mts t.xts (a, ua, va, kaM)) (hb : WInv u t.mts t.xts (b, ub, vb, kbM))
    (hkR : KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hfresh : W (nb o a b) ∉ s.map W) (hnot0 : W (nb o a b) ≠ zero) (hnot1 : W (nb o a b) ≠ one)
    (hpk : pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      s a ua va kaM b ub vb kbM kRest prefWs bsWs hs = some hs_out) :
    Impossible u (W T) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have chk1 := fun hs1 hs2 kz hkz hchk =>
    chkOpKill_ok ht hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (kmCov_single ha) (kmCov_single hb) (kz := kz) hkz (hs := hs1) (hs' := hs2) hchk
  have ha_u := fun i j hi hj => (ha.2.2.2.2 i j hi hj).1
  have ha_v := fun i j hi hj => (ha.2.2.2.2 i j hi hj).2.1
  have hb_u := fun i j hi hj => (hb.2.2.2.2 i j hi hj).1
  have hb_v := fun i j hi hj => (hb.2.2.2.2 i j hi hj).2.1
  dsimp only at ha_u ha_v hb_u hb_v
  unfold pairKill at hpk
  cases u
  · simp only [Bool.cond_false] at hpk
    simp only [Bool.false_eq_true, ↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else chkOpKill false (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          a b (Nat.land a b) kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf, _⟩
      · have ho01 : o = 0 ∨ o = 1 := by omega
        rcases ho01 with rfl | rfl
        · have hns := not_skip_of hnot0 hnot1 hfresh
          change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
          have hkz := kz_cov_raw (u := false) (z := nb 0 a b) (kz := Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj => by
            rw [tb_land, tb_land, tb_lor, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [tb_land, tb_land]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns := not_skip_of hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
          have hkz := kz_cov_raw (u := false) (z := nb 1 a b) (kz := Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj => by
            rw [tb_land, tb_lor, tb_land, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [tb_lor, tb_lor]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          a b (Nat.land a b) kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      cases hr1 : (if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s then some hs1
          else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
            a b (Nat.lor a b) kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
      | none => rw [hr1] at hpk; cases hpk
      | some hs2 =>
        rw [hr1] at hpk; dsimp only at hpk
        cases hr2 : (if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s then some hs2
            else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
              a b (Nat.xor a (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
        | none => rw [hr2] at hpk; cases hpk
        | some hs3 =>
          rw [hr2] at hpk; dsimp only at hpk
          have ho03 : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases ho4 with h | ⟨_, h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
            have hkz := kz_cov (u := true) (z := nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_and, Nat.testBit_and, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [tb_land, tb_land]; exact ⟨rfl, rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr1
            have hkz := kz_cov (u := true) (z := nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_or, Nat.testBit_or, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [tb_lor, tb_lor]; exact ⟨rfl, rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr2
            have hkz := kz_cov (u := true) (z := nb 2 a b) (@sub_land_lt ua ub _ ha.1) (@sub_land_lt va vb _ ha.2.1) (fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) full || mem1 (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
            have hkz := kz_cov (u := true) (z := nb 3 a b) (@sub_land_lt ub ua _ hb.1) (@sub_land_lt vb va _ hb.2.1) (fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, hb_u i j hi hj, ha_u i j hi hj, hb_v i j hi hj, ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk
theorem goBK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat}
    {a ua va kaM : Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ w ∈ ws, ∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
      (w.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
      KMaskCov u P Q kRest (pW ++ bW) ∧
      pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM w.1 w.2.1 w.2.2.1 w.2.2.2 kRest pW bW hs' = some hs_r := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ w hw; cases hw
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo w hw
    cases wsWs with
    | nil => cases hwsWs
    | cons b0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl, WInv u P Q x := fun x hx => hws x (List.mem_cons_of_mem _ hx)
      have hsuf := suffOr_ok u P Q tl htl
      unfold goBK at hgo
      cases hst : suffOr tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), suffOr l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold suffOr; cases suffOr tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        have hsf_cov : KMaskCov u P Q sf (tl.map Prod.fst) := by simp only [hst, List.headD_cons] at hsuf; exact hsuf
        have hkR := kmCov_lor hkP hsf_cov
        cases hpk_eq : pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor prefK sf) prefWs tlWs hs with
        | none => rw [hpk_eq] at hgo; cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨prefWs, tlWs, Nat.lor prefK sf, hs, hs1, ?_, ?_, hpk_eq⟩
            · rw [htlWs, List.map_cons]; exact List.perm_middle.symm
            · rw [htlWs]; exact hkR
          · have hkP' : KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCov_lor (kmCov_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by
              rw [hst]; exact hgo
            obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW, bW, kRest, hs', hs_r, hp'.trans ?_, hk', hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
theorem goAK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goAK u allM k rlen n0 n1 nl cuts kwms perms nx s prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ x ∈ ws, ∀ y ∈ ws, x.1 ≠ y.1 →
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest (pW ++ bW) ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 kRest pW bW hs' = some hs_r) ∨
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest (pW ++ bW) ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 kRest pW bW hs' = some hs_r) := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ x hx; cases hx
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo x hx y hy hxy
    cases wsWs with
    | nil => cases hwsWs
    | cons a0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl, WInv u P Q z := fun z hz => hws z (List.mem_cons_of_mem _ hz)
      unfold goAK at hgo
      cases hst : suffOr tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), suffOr l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold suffOr; cases suffOr tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        cases hbk0 : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (sf :: sfs) prefK hs with
        | none => rw [hbk0] at hgo; cases hgo
        | some hs1 =>
          rw [hbk0] at hgo; dsimp only at hgo
          have hbk : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (suffOr tl) prefK hs = some hs1 := by
            rw [hst]; exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons x.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons y.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · have hkP' : KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCov_lor (kmCov_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by rw [hst]; exact hgo
            have res := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm : ((hd.1 :: prefWs) ++ tl.map Prod.fst).Perm (prefWs ++ (hd :: tl).map Prod.fst) := by
              rw [List.map_cons]; exact List.perm_middle.symm
            rcases res with ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ | ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩
            · exact Or.inl ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
            · exact Or.inr ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
theorem stStep {u R T E t k next s hs hs_out} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (h : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) s hs = some hs_out) :
    Impossible u (W T) (k + 1) (s.map W).toFinset := by
  have b := baseOK_ok hB
  unfold stOK at h
  dsimp only at h
  cases hpre : asc s && !(mem1 T s)
  · simp only [hpre, Bool.not_false, ↓reduceIte] at h; cases h
  · simp only [hpre, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpre
    obtain ⟨ha, hT⟩ := hpre
    obtain ⟨nd, ndW⟩ := asc_nodup ha
    have lt := (asc_ok ha).2
    have hTm : W T ∉ s.map W := by
      intro hm; obtain ⟨x, hx, e⟩ := List.mem_map.mp hm
      have := W_inj (lt x hx) b.1 e; subst this
      have : mem1 x s = true := List.any_eq_true.mpr ⟨x, hx, Nat.beq_refl x⟩
      rw [hT] at this; exact Bool.noConfusion this
    let winfo := s.map (mkWI u (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (mkRep t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst : winfo.map Prod.fst = s := by
      rw [List.map_map]; exact (List.map_congr_left fun _ _ => rfl).trans (List.map_id s)
    have hwinfo : ∀ x ∈ winfo, WInv u t.mts t.xts x := by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      exact wInv_mk u t.mts t.xts (lt w hw)
    apply enum_step ndW hTm
    intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
    obtain ⟨a, ham, rfl⟩ := List.mem_map.mp ha'
    obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hb'
    have hac : a ≠ c := fun h => hab (by rw [h])
    have ha_ex : ∃ xa ∈ winfo, xa.1 = a := by
      rw [← hfst] at ham
      obtain ⟨xa, hxa, e⟩ := List.mem_map.mp ham
      exact ⟨xa, hxa, e⟩
    have hc_ex : ∃ xc ∈ winfo, xc.1 = c := by
      rw [← hfst] at hcm
      obtain ⟨xc, hxc, e⟩ := List.mem_map.mp hcm
      exact ⟨xc, hxc, e⟩
    obtain ⟨xa, hxa, exa⟩ := ha_ex
    obtain ⟨xc, hxc, exc⟩ := hc_ex
    have hne_xc : xa.1 ≠ xc.1 := by rw [exa, exc]; exact hac
    have allM_eq : Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 = 2 ^ (t.mts.length * t.xts.length) - 1 := rfl
    have hgo' : goAK u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
        s [] winfo s (suffOr winfo) 0 hs = some hs_out := by rw [← allM_eq]; exact h
    have hpairs := goAK_ok winfo s [] 0 hs hs_out hfst.symm hwinfo (kmCov_zero u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb},
        WInv u t.mts t.xts (p1, u1, v1, k1) → WInv u t.mts t.xts (p2, u2, v2, k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        KMaskCov u t.mts t.xts kRest (pW ++ bW) →
        pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          s p1 u1 v1 k1 p2 u2 v2 k2 kRest pW bW hs' = some hs_r →
        allowed u o → W (nb o p1 p2) = bin d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        Impossible u (W T) k (kidW (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset := by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact pairKill_ok ht hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨pW, bW, kRest, hs', hs_r, hperm, hkR, hpk⟩ | ⟨pW, bW, kRest, hs', hs_r, hperm, hkR, hpk⟩
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e1 := (hperm.map W).erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl ka + bl kb) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have r := runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hkR hpk hd (W_nb d a c) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) a c (nb d a c) ka kb).toFinset := by
        unfold childTwo kidW; rw [W_nb]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff]
      rw [e]; exact r
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e := ((List.Perm.swap _ _ _).trans hperm).map W
        have e1 := e.erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl kb + bl ka) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have hfl := flip_flip hd
      have r := runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) c a (nb (flipOp d) c a) kb ka).toFinset := by
        unfold childTwo kidW; rw [W_nb, bin_flip hd]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff, or_left_comm]
      rw [e]; exact r
theorem levelLoop_ok {u R T E t k next} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset) :
    ∀ (Ws : List (List Nat)) (hs : List Nat),
    levelLoop u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) Ws hs = true →
    LevelN u T (k + 1) Ws
  | [], _, _, _, h => by cases h
  | s :: ss, hs, hl, st, hst => by
    unfold levelLoop at hl
    cases h1 : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) s hs with
    | none => rw [h1] at hl; cases hl
    | some hs' =>
      rw [h1] at hl; dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact stStep hB ht hn h1
      · exact levelLoop_ok hB ht hn ss hs' hl st hst
def cfgChk (t : Tabs) (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) : Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq pow2N (Nat.pow 2 t.xts.length) &&
  Nat.beq blkM (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq repM (mkRep t.xts.length t.mts.length) &&
  Nat.beq allM (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def DagCfg (u : Bool) (R : List Nat) (T : Nat) (E : List (Nat × Nat × Nat)) (t : Tabs)
    (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) (cuts : List (List CutV)) (kwms : List (List KwM)) : Prop :=
  baseOK T R E = true ∧ TabsP u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  pow2N = Nat.pow 2 t.xts.length ∧
  blkM = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  repM = mkRep t.xts.length t.mts.length ∧
  allM = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  cuts = toC16 t.cuts ∧ kwms = toC16 (t.kws.map mkKwM)
theorem mkDagCfg {u R T E t n0 n1 blkM M N pow2N repM allM PM QM} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hc : cfgChk t n0 n1 blkM M N pow2N repM allM PM QM = true) :
    DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) := by
  simp only [cfgChk, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, hM⟩, hN⟩, hpow⟩, hblk⟩, hrep⟩, hall⟩, hPM⟩, hQM⟩ := hc
  exact ⟨hB, ht, Nat.eq_of_beq_eq_true h0, Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM, Nat.eq_of_beq_eq_true hN, Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk, Nat.eq_of_beq_eq_true hrep, Nat.eq_of_beq_eq_true hall,
    hPM, hQM, rfl, rfl⟩
theorem levelStep_fast {u R T E t k next Wpart n0 n1 nl blkM M N pow2N repM allM PM QM cuts kwms nx}
    (hs : List Nat) (hC : DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hI : LevelN u T k next) (hnl : nl = next.length) (hnx : nx = toC16 next)
    (h : levelLoop u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx Wpart hs = true) :
    LevelN u T (k + 1) Wpart := by
  obtain ⟨hB, ht, e0, e1, _eM, _eN, epow, eblk, erep, eall, ePM, eQM, ecuts, ekwms⟩ := hC
  subst e0 e1 epow eblk erep eall ePM eQM ecuts ekwms hnl hnx
  exact levelLoop_ok hB ht hI Wpart hs h
def get16D (cs : List (List Nat)) (i : Nat) : Nat :=
  match get16 cs i with | some v => v | none => 0
def unpack16 : List Nat → List Nat
  | [] => []
  | w :: ws =>
    let w1 := Nat.div w 16; let w2 := Nat.div w1 16; let w3 := Nat.div w2 16
    let w4 := Nat.div w3 16; let w5 := Nat.div w4 16; let w6 := Nat.div w5 16
    let w7 := Nat.div w6 16; let w8 := Nat.div w7 16; let w9 := Nat.div w8 16
    let w10 := Nat.div w9 16; let w11 := Nat.div w10 16; let w12 := Nat.div w11 16
    let w13 := Nat.div w12 16; let w14 := Nat.div w13 16; let w15 := Nat.div w14 16
    Nat.mod w 16 :: Nat.mod w1 16 :: Nat.mod w2 16 :: Nat.mod w3 16 ::
    Nat.mod w4 16 :: Nat.mod w5 16 :: Nat.mod w6 16 :: Nat.mod w7 16 ::
    Nat.mod w8 16 :: Nat.mod w9 16 :: Nat.mod w10 16 :: Nat.mod w11 16 ::
    Nat.mod w12 16 :: Nat.mod w13 16 :: Nat.mod w14 16 :: w15 :: unpack16 ws
def pushRep (v : Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | n + 1, acc => pushRep v n (v :: acc)
def rdNib (pal : List (List Nat)) (prev : Nat) : Nat → List Nat → List Nat → List Nat
  | 0, _, acc => acc.reverse
  | _ + 1, [], acc => acc.reverse
  | n + 1, b :: bs, acc =>
    if Nat.blt b 11 then
      let h := get16D pal b
      rdNib pal h n bs (h :: acc)
    else if Nat.blt b 14 then
      match bs with
      | x :: rest =>
        let h := get16D pal (Nat.add 11 (Nat.add (Nat.mul 16 (Nat.sub b 11)) x))
        rdNib pal h n rest (h :: acc)
      | [] => acc.reverse
    else if Nat.beq b 14 then
      match bs with
      | r :: rest =>
        if Nat.beq r 15 then
          match rest with
          | r0 :: r1 :: rest2 =>
            rdNib pal prev n rest2 (pushRep prev (Nat.add 17 (Nat.add r0 (Nat.mul 16 r1))) acc)
          | _ => acc.reverse
        else rdNib pal prev n rest (pushRep prev (Nat.add r 2) acc)
      | [] => acc.reverse
    else
      match bs with
      | a :: rest =>
        if Nat.blt a 13 then
          match rest with
          | b2 :: rest2 =>
            let h := get16D pal (Nat.add 59 (Nat.add (Nat.mul 16 a) b2))
            rdNib pal h n rest2 (h :: acc)
          | [] => acc.reverse
        else if Nat.beq a 13 then
          match rest with
          | n0 :: n1 :: n2 :: rest2 =>
            let h := Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else if Nat.beq a 14 then
          match rest with
          | n0 :: n1 :: n2 :: n3 :: rest2 =>
            let h := Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else
          match rest with
          | n0 :: n1 :: n2 :: n3 :: n4 :: n5 :: rest2 =>
            let h := Nat.add n5 (Nat.mul 16 (Nat.add n4 (Nat.mul 16 (Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))))))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
      | [] => acc.reverse
def decHints (pal : List (List Nat)) (tokens : Nat) (ws : List Nat) : List Nat :=
  rdNib pal 0 tokens (unpack16 ws) []
def fOf (T : Nat) (x : Fin 6 → Bool) : Bool := T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def plainOf (T : Nat) : Nat := if T.testBit 0 then T ^^^ full else T
def theInputs : List Sig := rootsW [0, 1, 2, 3, 4, 5]
def sample (r : Row) (i : Fin 6) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 6 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by rw [← theList, List.map_ofFn]; rfl
theorem ti_row : ∀ p : Fin 64, PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => (p : Nat).testBit i) = p := by
  intro p
  unfold PEqualNP.MetaComplexity.tableIndex
  rw [Fin.sum_univ_six]
  change (if p.val.testBit 0 = true then 2 ^ 0 else 0) + (if p.val.testBit 1 = true then 2 ^ 1 else 0) +
    (if p.val.testBit 2 = true then 2 ^ 2 else 0) + (if p.val.testBit 3 = true then 2 ^ 3 else 0) +
    (if p.val.testBit 4 = true then 2 ^ 4 else 0) + (if p.val.testBit 5 = true then 2 ^ 5 else 0) = p.val
  have hp := p.isLt
  have hb : ∀ (k : Nat), (if p.val.testBit k = true then 2 ^ k else 0) = (p.val / 2 ^ k % 2) * 2 ^ k := by
    intro k; rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one (p.val / 2 ^ k) with h | h <;> rw [h] <;> simp
  simp only [hb]
  omega
theorem sample_eq (r : Row) (i : Fin 6) : sample r i = r.val.testBit i.val := by
  match i with
  | ⟨0, _⟩ => exact (bit_W r (xN 0)).trans (xN_tb 0 r)
  | ⟨1, _⟩ => exact (bit_W r (xN 1)).trans (xN_tb 1 r)
  | ⟨2, _⟩ => exact (bit_W r (xN 2)).trans (xN_tb 2 r)
  | ⟨3, _⟩ => exact (bit_W r (xN 3)).trans (xN_tb 3 r)
  | ⟨4, _⟩ => exact (bit_W r (xN 4)).trans (xN_tb 4 r)
  | ⟨5, _⟩ => exact (bit_W r (xN 5)).trans (xN_tb 5 r)
theorem sample_ti (r : Row) : PEqualNP.MetaComplexity.tableIndex (sample r) = r.val := by
  have he : sample r = fun i : Fin 6 => r.val.testBit i.val := funext (sample_eq r)
  rw [he]; exact ti_row r
theorem theTable (T : Nat) : ∀ r : Row, bit r (W T) = fOf T (sample r) := by
  intro r; rw [bit_W]; simp only [fOf, sample_ti]
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C) (i : Nat) (r : Row) :
    bit r ((execute C.gates theInputs).getD i zero) = (C.wires (List.ofFn (sample r))).getD i false := by
  rw [← b_read, execute_bits _ _ _ (fun g hg => (h g hg).1), sampled]; rfl
def pack6 (b0 b1 b2 b3 b4 b5 : Bool) : Row :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64, Nat.mod_lt _ (by decide)⟩
theorem sample_pack6 (b0 b1 b2 b3 b4 b5 : Bool) (i : Fin 6) :
    sample (pack6 b0 b1 b2 b3 b4 b5) i =
      (match i with | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2 | ⟨3, _⟩ => b3 | ⟨4, _⟩ => b4 | ⟨5, _⟩ => b5) := by
  rw [sample_eq]
  change (((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64).testBit i.val = _
  set a0 := bif b0 then 1 else 0
  set a1 := bif b1 then 1 else 0
  set a2 := bif b2 then 1 else 0
  set a3 := bif b3 then 1 else 0
  set a4 := bif b4 then 1 else 0
  set a5 := bif b5 then 1 else 0
  have h1 : (bif b1 then 2 else 0) = 2 * a1 := by cases b1 <;> rfl
  have h2 : (bif b2 then 4 else 0) = 4 * a2 := by cases b2 <;> rfl
  have h3 : (bif b3 then 8 else 0) = 8 * a3 := by cases b3 <;> rfl
  have h4 : (bif b4 then 16 else 0) = 16 * a4 := by cases b4 <;> rfl
  have h5 : (bif b5 then 32 else 0) = 32 * a5 := by cases b5 <;> rfl
  have c0 : a0 ≤ 1 := by cases b0 <;> decide
  have c1 : a1 ≤ 1 := by cases b1 <;> decide
  have c2 : a2 ≤ 1 := by cases b2 <;> decide
  have c3 : a3 ≤ 1 := by cases b3 <;> decide
  have c4 : a4 ≤ 1 := by cases b4 <;> decide
  have c5 : a5 ≤ 1 := by cases b5 <;> decide
  rw [h1, h2, h3, h4, h5, Nat.mod_eq_of_lt (by omega), Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  match i with
  | ⟨0, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 != 0) = b0; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 = a0 by omega]; cases b0 <;> rfl
  | ⟨1, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 != 0) = b1; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 = a1 by omega]; cases b1 <;> rfl
  | ⟨2, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 != 0) = b2; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 = a2 by omega]; cases b2 <;> rfl
  | ⟨3, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 != 0) = b3; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 = a3 by omega]; cases b3 <;> rfl
  | ⟨4, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 != 0) = b4; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 = a4 by omega]; cases b4 <;> rfl
  | ⟨5, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 != 0) = b5; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 = a5 by omega]; cases b5 <;> rfl
theorem sample_surj (x : Fin 6 → Bool) :
    sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x := by
  funext i; rw [sample_pack6]
  match i with
  | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl
theorem witOK_sound {C : Circuit} {T : Nat} (h : PEqualNP.MetaComplexity.FanInTwo C)
    (heq : ((execute C.gates theInputs).getD C.output zero == W T) = true) :
    ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x := by
  have heq' : (execute C.gates theInputs).getD C.output zero = W T := eq_of_beq heq
  intro x
  rw [← sample_surj x]
  change (C.wires (List.ofFn (sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← theEval C h C.output (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)), heq', theTable]
theorem physical {T_raw : Nat} {E} (hB : baseOK (if T_raw.testBit 0 then T_raw ^^^ full else T_raw) [0, 1, 2, 3, 4, 5] E = true)
    (u : Bool) (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (mono : u = false → ∀ g ∈ C.gates, isNot g = false)
    (h0 : T_raw.testBit 0 = false ∨ u = true)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T_raw x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live u (W (if T_raw.testBit 0 then T_raw ^^^ full else T_raw)) k theInputs.toFinset := by
  let Tp := if T_raw.testBit 0 then T_raw ^^^ full else T_raw
  have b := baseOK_ok hB
  have goalEq : (execute C.gates theInputs).getD C.output zero = W T_raw := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j, hj⟩
    exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable T_raw r).symm)
  have hnorm : nrm u (W T_raw) = W Tp := by
    cases hb0 : T_raw.testBit 0
    · have ht : Tp = T_raw := by simp only [Tp, hb0, Bool.false_eq_true, ite_false]
      have hbw : bit 0 (W T_raw) = false := (bit_W 0 T_raw).trans hb0
      rw [ht, nrm_id hbw]
    · have hu : u = true := h0.resolve_left (by rw [hb0]; exact (fun hh => Bool.noConfusion hh))
      subst hu
      have ht : Tp = T_raw ^^^ full := by simp only [Tp, hb0, ite_true]
      have hbw : bit 0 (W T_raw) = true := (bit_W 0 T_raw).trans hb0
      rw [ht]; unfold nrm; simp only [hbw, Bool.true_and, ite_true]
      apply bit_ext; intro r; rw [bit_neg, bit_W, bit_W]
      have hfr : full.testBit r.val = true := by have := r.isLt; revert r; decide +kernel
      rw [Nat.testBit_xor, hfr]; cases T_raw.testBit r.val <;> rfl
  have out := get_rep (u := u) (execute C.gates theInputs) C.output
  unfold Repr at out
  rw [goalEq, hnorm] at out
  obtain ⟨k, S, hk, run, sub⟩ := extract (u := u) C.gates theInputs legal mono b.2.2.2.2.2 (out.resolve_right (fun h => h b.2.2.2.2.2))
  unfold theInputs at sub
  rw [nrm_map b.2.2.2.1] at sub
  have eq : S = theInputs.toFinset := by
    ext a; constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha; obtain ⟨r, s, hd, iso⟩ := b.2.2.2.2.1 a (List.mem_toFinset.mp ha); exact raw_required run theInputs a sub r s hd iso
  exact ⟨k, hk, eq ▸ run⟩
theorem excludes {u : Bool} {T L : Nat} {E} (hB : baseOK T [0, 1, 2, 3, 4, 5] E = true) (low : LowN u [0, 1, 2, 3, 4, 5] T L) :
    ∀ k, k < L → ¬Live u (W T) k theInputs.toFinset := by
  intro k small run
  have nd : theInputs.Nodup := (baseOK_ok hB).2.2.1
  have steps := list_run run theInputs nd rfl
  obtain ⟨q, bank, built, hit, _⟩ := contraction (observe_proper (baseOK_ok hB).2.2.2.2.2) steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
theorem gate_mono (g : Gate) (hg : g.op = GateOp.and ∨ g.op = GateOp.or) (a b : List Bool)
    (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i => a.getD i false) = true →
    g.op.eval (g.inputs.map fun i => b.getD i false) = true := by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq]; rintro h1 _ ⟨i, hi, rfl⟩; exact hle i (h1 _ ⟨i, hi, rfl⟩)
  · simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq]; rintro ⟨_, ⟨i, hi, rfl⟩, h1⟩; exact ⟨_, ⟨i, hi, rfl⟩, hle i h1⟩
theorem wires_mono (gs : List Gate) (hgs : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
    (a b : List Bool) (hlen : a.length = b.length) (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    ∀ i, (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).getD i false = true →
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) b).getD i false = true := by
  induction gs generalizing a b with
  | nil => exact fun i hi => hle i hi
  | cons g gs ih =>
    intro i hi
    apply ih (fun g' hg' => hgs g' (List.mem_cons_of_mem g hg')) _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, hlen]) ?_ i hi
    intro j hj
    by_cases hlt : j < a.length
    · have hltb : j < b.length := hlen ▸ hlt
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hlt] at hj
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hltb, ← List.getD_eq_getElem _ _ hltb]
      rw [← List.getD_eq_getElem _ _ hlt] at hj
      exact hle j hj
    · have heq : j = a.length := by by_contra hne; rw [List.getD_eq_default _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)] at hj; exact Bool.false_ne_true hj
      subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)] at hj
      rw [hlen, List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero] at hj ⊢
      exact gate_mono g (hgs g (List.mem_cons_self ..)) a b hle hj
private lemma mono_ops (gs : List Gate)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hno : ∀ g ∈ gs, isNot g = false) :
    ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or := by
  intro g hg
  rcases (legal g hg).1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · simp only [Set.mem_singleton_iff] at h
    have := hno g hg
    simp only [isNot, h, Bool.true_eq_false] at this
private lemma foldl_split_not (gs : List Gate) (h : gs.countP isNot = 1) :
    ∃ pre g post, gs = pre ++ g :: post ∧ isNot g = true ∧
      (∀ x ∈ pre, isNot x = false) ∧ (∀ x ∈ post, isNot x = false) := by
  induction gs with
  | nil => simp only [List.countP_nil] at h; exact absurd h (by decide)
  | cons g gs ih =>
    rw [List.countP_cons] at h
    cases hg : isNot g
    · simp only [hg, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨pre, g', post, eq, hg', hp, hq⟩ := ih h
      refine ⟨g :: pre, g', post, by rw [eq]; rfl, hg', ?_, hq⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hg
      · exact hp x hx
    · simp only [hg, ↓reduceIte] at h
      refine ⟨[], g, gs, rfl, hg, fun _ h' => False.elim (List.not_mem_nil h'), ?_⟩
      intro x hx
      have hz0 : gs.countP isNot = 0 := by omega
      rw [List.countP_eq_zero] at hz0
      cases hqx : isNot x
      · rfl
      · exact absurd hqx (hz0 x hx)
private lemma wires_len (gs : List Gate) (a : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).length = a.length + gs.length := by
  induction gs generalizing a with
  | nil => exact Nat.add_zero _
  | cons g gs ih => simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]; omega
private lemma le_inputs (p q : Nat) (hle : p &&& q = p) :
    ∀ i, (List.ofFn fun j : Fin 6 => p.testBit j).getD i false = true →
      (List.ofFn fun j : Fin 6 => q.testBit j).getD i false = true := by
  intro i hi
  have hi6 : i < 6 := by
    by_contra hge
    rw [List.getD_eq_default _ _ (by simp only [List.length_ofFn]; omega)] at hi
    exact Bool.false_ne_true hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn, hi6]), List.getElem_ofFn] at hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn, hi6]), List.getElem_ofFn]
  have he : (p &&& q).testBit i = p.testBit i := congrArg (fun z => z.testBit i) hle
  rw [Nat.testBit_and, hi, Bool.true_and] at he
  exact he
private lemma le_step_eq {wa wb : List Bool} {va vb : Bool} (hlen : wa.length = wb.length)
    (hle : ∀ i, wa.getD i false = true → wb.getD i false = true) (hveq : va = vb) :
    ∀ i, (wa ++ [va]).getD i false = true → (wb ++ [vb]).getD i false = true := by
  intro i hi
  by_cases hlt : i < wa.length
  · have hltb : i < wb.length := hlen ▸ hlt
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hlt] at hi
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hltb, ← List.getD_eq_getElem _ _ hltb]
    exact hle i (by rwa [List.getD_eq_getElem _ _ hlt])
  · by_cases heq : i = wa.length
    · subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)] at hi
      rw [hlen, List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero] at hi ⊢
      exact hveq ▸ hi
    · rw [List.getD_eq_default _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)] at hi
      exact Bool.noConfusion hi
private lemma not_eval_anti (g : Gate) (hg : g.op = GateOp.not) {wa wb : List Bool}
    (hle : ∀ i, wa.getD i false = true → wb.getD i false = true) :
    g.op.eval (g.inputs.map fun j => wb.getD j false) = true →
      g.op.eval (g.inputs.map fun j => wa.getD j false) = true := by
  intro hv
  rw [hg] at hv ⊢
  cases hin : g.inputs with
  | nil => simp only [List.map_nil, List.headD_nil, GateOp.eval]; decide
  | cons idx _ =>
    simp only [hin, List.map_cons, List.headD_cons, GateOp.eval, Bool.not_eq_true'] at hv ⊢
    by_contra hwt
    have hwa : wa.getD idx false = true := by cases hq : wa.getD idx false; exact absurd hq hwt; rfl
    rw [hle idx hwa] at hv
    exact Bool.noConfusion hv
private lemma countP_split (gs : List Gate) :
    gs.countP isNot + gs.countP (fun q => !isNot q) = gs.length := by
  induction gs with
  | nil => exact rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons]
    cases isNot g <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ite_true, ite_false, List.length_cons] <;> omega
def nm2OK (T p0 p1 p2 p3 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
theorem tooSmall_two_not {T Tp V p0 p1 p2 p3 : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hnm : nm2OK T p0 p1 p2 p3 = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 2))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  simp only [nm2OK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, h01'⟩, h12'⟩, h23'⟩, ht0⟩, ht1⟩, ht2⟩, ht3⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  have h12 : p1 &&& p2 = p1 := Nat.eq_of_beq_eq_true h12'
  have h23 : p2 &&& p3 = p2 := Nat.eq_of_beq_eq_true h23'
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have twoNots : 2 ≤ C.gates.countP isNot := by
    by_contra hlt2
    have hle1 : C.gates.countP isNot ≤ 1 := by omega
    let x := fun p : Nat => List.ofFn fun i : Fin 6 => p.testBit i
    have eval_bit : ∀ (p : Nat) (hp : p < 64), C.eval (x p) = T.testBit p := by
      intro p hp
      rw [correct]; unfold fOf; have := ti_row ⟨p, hp⟩; simp only at this; rw [this]
    rcases Nat.eq_zero_or_pos (C.gates.countP isNot) with h0 | hpos
    · have hno : ∀ g ∈ C.gates, isNot g = false := fun g hg => Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
      have hw : (C.wires (x p1)).getD C.output false = true :=
        wires_mono C.gates (mono_ops C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (le_inputs p0 p1 h01) C.output
          ((eval_bit p0 hp0).trans ht0 ▸ rfl)
      have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
    · have h1 : C.gates.countP isNot = 1 := by omega
      obtain ⟨pre, g, post, eqg, hgnot, hpre, hpost⟩ := foldl_split_not C.gates h1
      have lgpre : ∀ q ∈ pre, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_left _ hq)
      have lgpost : ∀ q ∈ post, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hq))
      have hgop : g.op = GateOp.not := by cases hgo : g.op <;> simp only [isNot, hgo] at hgnot <;> first | exact False.elim (Bool.false_ne_true hgnot) | rfl
      let stepW := fun (w : List Bool) (q : Gate) => w ++ [q.op.eval (q.inputs.map fun j => w.getD j false)]
      let preW := fun p : Nat => pre.foldl stepW (x p)
      let gval := fun p : Nat => g.op.eval (g.inputs.map fun j => (preW p).getD j false)
      have wsplit : ∀ p : Nat, C.wires (x p) = post.foldl stepW (preW p ++ [gval p]) := by
        intro p; unfold Circuit.wires; rw [eqg, List.foldl_append, List.foldl_cons]
      have hpre01 : ∀ i, (preW p0).getD i false = true → (preW p1).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p0) (x p1) rfl (le_inputs p0 p1 h01)
      have hpre12 : ∀ i, (preW p1).getD i false = true → (preW p2).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p1) (x p2) rfl (le_inputs p1 p2 h12)
      have hpre23 : ∀ i, (preW p2).getD i false = true → (preW p3).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p2) (x p3) rfl (le_inputs p2 p3 h23)
      have l01 : (preW p0).length = (preW p1).length := by
        dsimp only [preW, stepW]; rw [wires_len, wires_len]; simp only [x, List.length_ofFn]
      have l23 : (preW p2).length = (preW p3).length := by
        dsimp only [preW, stepW]; rw [wires_len, wires_len]; simp only [x, List.length_ofFn]
      cases hv1 : gval p1
      · have hv2 : gval p2 = false := by
          by_contra hv2t
          have h2t : gval p2 = true := by cases hq : gval p2; exact absurd (by simp only [hq]) hv2t; rfl
          have := not_eval_anti g hgop hpre12 h2t
          change gval p1 = true at this
          rw [hv1] at this; exact Bool.noConfusion this
        have hv3 : gval p3 = false := by
          by_contra hv3t
          have h3t : gval p3 = true := by cases hq : gval p3; exact absurd (by simp only [hq]) hv3t; rfl
          have := not_eval_anti g hgop hpre23 h3t
          change gval p2 = true at this
          rw [hv2] at this; exact Bool.noConfusion this
        have hstep23 := le_step_eq l23 hpre23 (hv2.trans hv3.symm)
        have hw : (C.wires (x p3)).getD C.output false = true := by
          rw [wsplit p3]
          apply wires_mono post (mono_ops post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append, List.length_cons, List.length_nil, l23]) hstep23 C.output
          rw [← wsplit p2]; exact (eval_bit p2 hp2).trans ht2
        have hq0 : C.eval (x p3) = false := (eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
      · have hv0 : gval p0 = true := not_eval_anti g hgop hpre01 hv1
        have hstep01 := le_step_eq l01 hpre01 (hv0.trans hv1.symm)
        have hw : (C.wires (x p1)).getD C.output false = true := by
          rw [wsplit p1]
          apply wires_mono post (mono_ops post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append, List.length_cons, List.length_nil, l01]) hstep01 C.output
          rw [← wsplit p0]; exact (eval_bit p0 hp0).trans ht0
        have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  have hsum := countP_split C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V - 2 := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)

def nm1OK (T p0 p1 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 &&
  Nat.beq (Nat.land p0 p1) p0 &&
  T.testBit p0 && !(T.testBit p1)

theorem tooSmall_one_not {T Tp V p0 p1 : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hnm : nm1OK T p0 p1 = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 1))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  simp only [nm1OK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨hp0, hp1⟩, h01'⟩, ht0⟩, ht1⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have oneNot : 1 ≤ C.gates.countP isNot := by
    by_contra hlt1
    have h0 : C.gates.countP isNot = 0 := by omega
    let x := fun p : Nat => List.ofFn fun i : Fin 6 => p.testBit i
    have eval_bit : ∀ (p : Nat) (hp : p < 64), C.eval (x p) = T.testBit p := by
      intro p hp
      rw [correct]; unfold fOf; have := ti_row ⟨p, hp⟩; simp only at this; rw [this]
    have hno : ∀ g ∈ C.gates, isNot g = false := fun g hg => Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
    have hw : (C.wires (x p1)).getD C.output false = true :=
      wires_mono C.gates (mono_ops C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (le_inputs p0 p1 h01) C.output
        ((eval_bit p0 hp0).trans ht0 ▸ rfl)
    have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
    simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  have hsum := countP_split C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V - 1 := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)

theorem tooSmall_zero_not {T Tp V : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp V)
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have hsum := countP_split C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)


def w0 := 12297829382473034410
def w1 := 12731870419501494448
def w2 := 16927600444109941482
def w3 := 17361641481138401520
def w4 := 17216961135462248174
def w5 := 4919131752989213764
def w6 := 13889313184910721216
def w7 := 3472328296227680304
def w8 := 14757395258967641292
def w9 := 868082074056920076
def w10 := 18085043209519168250
def w11 := 18229723555195321596
def w12 := 723401728380766730
def w13 := 3617008641903833650
def w14 := 6076574518398440532
def w15 := 5787213827046133840
def w16 := 3684563667122271010
def w17 := 18374966859414961920
def w18 := 18422818335611355050
def w19 := 47851476196393130
def w20 := 9838263505978427528
def w21 := 17506321826814554866
def w22 := 15046755950319947984
def w23 := 17651002172490708212
def w24 := 17072280789786094828
def w25 := 5497853135693827148
def w26 := 14468034567615334600
def w27 := 3038287259199220266
def w28 := 12153149036796881064
def w29 := 2459565876494606882
def w30 := 11574427654092267680
def w31 := 16204198715729174752
def w32 := 15914838024376868060
def w33 := 6124988953138320640
def w34 := 17294086455919964160
def w35 := 13455272147882261178
def w36 := 13522827173100698538
def w37 := 17149969068787297792
def w38 := 18062524867779689130
def w39 := 5711777382218878788
def w40 := 17279449533789302732
def w41 := 12610271374108307200
def w42 := 14916149568230969088
def w43 := 12727366751153598624
def w44 := 3674993371882992384
def w45 := 1157442765409226768
def w46 := 1224997790627664128
def w47 := 1080880403494997760
def w48 := 5764695485306654720
def w49 := 15982393049595305420
def w50 := 11596945995831746800
def w51 := 3458817291183992832
def w52 := 13902824189954408688
def w53 := 18216212550151634124
def w54 := 18158790778715962368
def w55 := 14973571339666640844
def w56 := 18442521884633399280
def w57 := 18446462603027742720
def w58 := 18378908608601456640
def w59 := 67555025218437360
def w60 := 8102099357864587376
def w61 := 17721934948970067440
def w62 := 18014673391583296000
def w63 := 922126094231669964
def w64 := 12658122850304700330
def w65 := 6845575888801652480
def w66 := 71776119077928960
def w67 := 9800113166905048832
def w68 := 17868014964358770928
def w69 := 8608349214746279936
def w70 := 12286095695026387696
def w71 := 9836137497166412528
def w72 := 18082228416801733360
def w73 := 18082228459751406330
def w74 := 18412967080791375872
def w75 := 9871608910517829632
def w76 := 8574984534393648896
def w77 := 18408462381651328768
def w78 := 8574853692509913088
def w79 := 12249977906276641280
def w80 := 9259665749612490992
def w81 := 18408368923162946048
def w82 := 12249978636421081770
def w83 := 18374686483949813760
def w84 := 48038393173158570
def w85 := 18442505391958978800
def w86 := 67818908009165040
def w87 := 72056494543077120
def w88 := 4238617326063360
def w89 := 18413248040372076424
def w90 := 1083132237668945672
def w91 := 33495522236366848
def w92 := 18413117198488340616
def w93 := 9871759028214794376
def w94 := 6196671613727866880
def w95 := 18398611856975790080
def w96 := 18443912766842859760
def w97 := 45300909867069680
def w98 := 14757170082422194176
def w99 := 17365598692207165440
def w100 := 18082217421685453040
def w101 := 12249790989299875840
def w102 := 18446742978492890880
def w103 := 9838113388281462784
def w104 := 2459715994191571626
def w105 := 18442240478376099840
def w106 := 18374950366740541440
def w107 := 71777149870080240
def w108 := 1080863910820577280
def w109 := 1085102528146640640
def w110 := 280375465148160
def w111 := 17365863605790044400
def w112 := 12297641735351828480
def w113 := 18446727516610621680
def w114 := 1085086035472220160
def w115 := 1012762419733073422
def w116 := 17940362863843014904
def w117 := 12297818344407081120
def w118 := 8608472841084956784
def w119 := 18446612720724707464
def w120 := 11574438692158220970
def w121 := 144689176128915978
def w122 := 18229710309516177648
def w123 := 12153140206344118432
def w124 := 18446639212082995360
def w125 := 225176545447116
def w126 := 18085032171453214960
def w127 := 17361652519204354810
def w128 := 187647121205930
def w129 := 4539697694678990592
def w130 := 18446674533894045888
def w131 := 4557361348983324672
def w132 := 14757382013288497344
def w133 := 14757183328101338124
def w134 := 18374702976624234240
def w135 := 17361376567555522560
def w136 := 264913582878960
def w137 := 14719114078010526788
def w138 := 12259548201515919906
def w139 := 5832250510525092080
def w140 := 3526372316402430192
def w141 := 14699973487531969536
def w142 := 57421771435671756
def w143 := 1220494122279768304
def w144 := 12297829379609722880
def w145 := 13907046288833495232
def w146 := 71776849211228160
def w147 := 18446726829415854320
def w148 := 5787213829741015280
def w149 := 18422818189582466952
def w150 := 18446727035574284416
def w151 := 13811061945210126080
def w152 := 18422818155222728576
def w153 := 12731870417345589296
def w154 := 18422817605466914560
def w155 := 4629771063792812224
def w156 := 15914838024915844348
def w157 := 52982716575792
def w158 := 18440832278858497984
def w159 := 12297694718068404272
def w160 := 18446550907555410160
def w161 := 17733103922774016
def w162 := 17294086799527833840
def w163 := 33495668263026688
def w164 := 6148820867675914240
def w165 := 15046755950858924272
def w166 := 4919131755279862988
def w167 := 18446692194799579376
def w168 := 18422817949064298480
def w169 := 6148891513453920448
def w170 := 6148997476731125760
def w171 := 6148873850392490032
def w172 := 17361411889366564864
def w173 := 71776265106817024
def w174 := 13889330845816254704
def w175 := 18374967804307767292
def w176 := 1157442765948203056
def w177 := 17339123001959968896
def w178 := 13907046288836247744
def w179 := 71776849222369280
def w180 := 4551519643703590656
def w181 := 6148944494014591088
def w182 := 18422818198172401546
def w183 := 5497853137849732300
def w184 := 18446639212082954240
def w185 := 18446687779573189836
def w186 := 3689327842416590848
def w187 := 71776806272696320
def w188 := 11574427651397386240
def w189 := 68962056494448640
def w190 := 17216961134889585868
def w191 := 18446650250148904960
def w192 := 10127624195174829068
def w193 := 23926103170416640
def w194 := 18440832828614311872
def w195 := 13455272145557925936
def w196 := 6148895929387699404
def w197 := 18446744069414584320
def w198 := 6149046044221361356
def w199 := 6149083573645593804
def w200 := 6149008514797076480
def w201 := 3689330050029780992
def w202 := 16927412796988768448
def w203 := 17361553176610734080
def w204 := 12297730039879495920
def w205 := 18429010879589711808
def w206 := 17733103925526570
def w207 := 4557407708860328490
def w208 := 18429010948309188560
def w209 := 18446692194799571152
def w210 := 88308569927920
def w211 := 17361570834282459184
def w212 := 12297923203170304000
def w213 := 18446650247285637120
def w214 := 88307222507760
def w215 := 75061139131596
def w216 := 18446463333172183040
def w217 := 15987084371363692544
def w218 := 9838263503687778304
def w219 := 16204198715190198464
def w220 := 15408433634571829440
def w221 := 17723319164851306688
def w222 := 18446500132451975168
def w223 := 2459565875921944576
def w224 := 18446480263933276208
def w225 := 176609055211520
def w226 := 16927600443402535104
def w227 := 2314903191723978800
def w228 := 18434921854102011840
def w229 := 16131764717006159872
def w230 := 18422818481640243148
def w231 := 17294086799517348080
def w232 := 3472328299461538032
def w233 := 17361588498421776384
def w234 := 8102099360020492528
def w235 := 10995706269635981360
def w236 := 7089336939714756800
def w237 := 18446709855705088192
def w238 := 17361623820232868032
def w239 := 71777141280145612
def w240 := 18446515585744318512
def w241 := 10416984887066112048
def w242 := 229591771836656
def w243 := 17506092235009032192
def w244 := 194269960745008
def w245 := 17361464872083190000
def w246 := 17361588498421825728
def w247 := 242837450980604
def w248 := 11285066961123032124
def w249 := 18374967203012345840
def w250 := 12297829382472990720
def w251 := 47851476196392960
def w252 := 11574445312302919728
def w253 := 18446705440478723324
def w254 := 14757412919873174780
def w255 := 12297791853048793224
def w256 := 18374966928134438704
def w257 := 5787196168835481792
def w258 := 12297829382472993290
def w259 := 47851476196392970
def w260 := 4557407708860317696
def w261 := 17733103925526528
def w262 := 71777124100276416
def w263 := 9982943849330245632
def w264 := 18422537230001766400
def w265 := 18422724877122928640
def w266 := 6148891514161316032
def w267 := 6148891511298015296
def w268 := 71776299466555392
def w269 := 71776299466555434
def w270 := 4551519824092217130
def w271 := 11822129413226538
def w272 := 12297783022596030592
def w273 := 12297847043378559674
def w274 := 12297794060661983882
def w275 := 18446497924838785024
def w276 := 17361517854799691776
def w277 := 280959580700552
def w278 := 12297852559548219392
def w279 := 12297847040515244032
def w280 := 15625477333563537656
def w281 := 71777141280145408
def w282 := 17216961131453612032
def w283 := 71776256516882464
def w284 := 17361411889366573088
def w285 := 71776265106817058
def w286 := 2863311530
def w287 := 18374967752768159696
def w288 := 18446500132451983906
def w289 := 17361641477096079360
def w290 := 4042322160
def w291 := 17294087349273161936
def w292 := 6872295449986845900
def w293 := 17072280789247118540
def w294 := 18446723101384232140
def w295 := 88304527667440
def w296 := 17723248519073300480
def w297 := 18374967804307767260
def w298 := 5787196169088126156
def w299 := 12659530243715891200
def w300 := 4629771063994928332
def w301 := 18446655769181880320
def w302 := 71776870697205760
def w303 := 17216923606038006988
def w304 := 4919281870686178508
def w305 := 5787390436101386480
def w306 := 18422818335611354880
def w307 := 18441958780061024204
def w308 := 12297829379778152970
def w309 := 18446725308997422284
def w310 := 16927554084232937664
def w311 := 71776849222369450
def w312 := 18446650245854003200
def w313 := 14757395255531667456
def w314 := 17361553176610775200
def w315 := 18446667907567988784
def w316 := 75062284438732
def w317 := 14974415773995368448
def w318 := 13889330845816246480
def w319 := 18446650246106647050
def w320 := 18446725308188970702
def w321 := 3689330049221329410
def w322 := 18446725308138441932
def w323 := 70646855942336
def w324 := 14757412920681626876
def w325 := 17661713985584
def w326 := 14757324612111698956
def w327 := 11574515958619894000
def w328 := 15987159430212157440
def w329 := 18446725308424768716
def w330 := 262705969679564
def w331 := 8608386743597858816
def w332 := 187647121162240
def w333 := 3038287258491813888
def w334 := 12297866911897275596
def w335 := 17216961134923271886
def w336 := 3689348813882916864
def w337 := 12659491610737708044
def w338 := 15914838024713728240
def w339 := 12297847040515256368
def w340 := 2459565878785256106
def w341 := 2314885533142788778
def w342 := 18446691090992922624
def w343 := 12297848144321839104
def w344 := 281470681743360
def w345 := 52982716625136
def w346 := 18084954904823070720
def w347 := 18229670572276580352
def w348 := 18422817605466914730
def w349 := 123626338709744
def w350 := 15625477333428793584
def w351 := 8608386746461126656
def w352 := 17940239237369561088
def w353 := 17361394228461056048
def w354 := 13527556024293326848
def w355 := 6148895926524396612
def w356 := 17650807902664707276
def w357 := 14757432788391873740
def w358 := 17660905533488
def w359 := 3689310181511082032
def w360 := 18446720893771038912
def w361 := 14757320200119123968
def w362 := 23925373025976320
def w363 := 18446508962904735744
def w364 := 18446508962904746538
def w365 := 18440833009002938346
def w366 := 18446743803126611904
def w367 := 205308026695728
def w368 := 6148838531444715568
def w369 := 71776325236359216
def w370 := 2314885530279477248
def w371 := 18413810998906519296
def w372 := 18446614928337862656
def w373 := 18413810998915563402
def w374 := 12297677057162879008
def w375 := 18085025548445204672
def w376 := 18422817648416587530
def w377 := 18374967808602734540
def w378 := 5787249148857184368
def w379 := 18440833004709347328
def w380 := 18446462783416369194
def w381 := 206158430256
def w382 := 18429011145881812992
def w383 := 71777124100276458
def w384 := 18446720889476087808
def w385 := 11574445314997792944
def w386 := 11574392332281217152
def w387 := 17361588494379515904
def w388 := 17361517854799724672
def w389 := 18420003405454966656
def w390 := 18446725308997422798
def w391 := 6148895929219269828
def w392 := 3689330050029781506
def w393 := 71776849222369290
def w394 := 18446650250148907530
def w395 := 9838394856672591872
def w396 := 17940239237504338056
def w397 := 16204198711956340736
def w398 := 1157442769182060784
def w399 := 18446725308997369856
def w400 := 17216961131689414158
def w401 := 18446497924838793248
def w402 := 229591771828432
def w403 := 17361606159327350992
def w404 := 37529424241186
def w405 := 15987178193492639744
def w406 := 17361641478443520080
def w407 := 17506092235042726434
def w408 := 12731870416537124864
def w409 := 13527612317570695168
def w410 := 17072280785811144704
def w411 := 18420002855699152640
def w412 := 71776806272696480
def w413 := 18446639207788052480
def w414 := 11574532513023918080
def w415 := 6872211557990727680
def w416 := 242837450972380
def w417 := 18446550907555369040
def w418 := 12659337080509235200
def w419 := 17289301307710819532
def w420 := 12659491613432581260
def w421 := 15914838022018846800
def w422 := 6148914689804861440
def w423 := 5787390438796226800
def w424 := 6149008514797120170
def w425 := 6148820870539182080
def w426 := 18446650250148948650
def w427 := 3689330050029789730
def w428 := 3689330053465746090
def w429 := 17361553172568473600
def w430 := 14757432784955899904
def w431 := 46359877003818
def w432 := 11574515955924992000
def w433 := 5787125525213409520
def w434 := 6148820870370816240
def w435 := 3472328295419215872
def w436 := 12297791850185490432
def w437 := 18446687775278235648
def w438 := 187649984473770
def w439 := 12297641735351872170
def w440 := 14757451553103989964
def w441 := 17361376567555584240
def w442 := 4919281872976792780
def w443 := 18422817605455773440
def w444 := 2314885530818453536
def w445 := 9982943851654580874
def w446 := 17216886076041068544
def w447 := 12297652773417781770
def w448 := 15046755950050459840
def w449 := 243941257563340
def w450 := 15987178196928613580
def w451 := 11574427655439708400
def w452 := 13889382721492353024
def w453 := 16927600440168677376
def w454 := 17732923536900096
def w455 := 18446720893771049706
def w456 := 13889366167627297008
def w457 := 264917625139440
def w458 := 18446614928337898122
def w459 := 16131858539135107072
def w460 := 13455272144749461504
def w461 := 17289301304274845696
def w462 := 18446691086698020864
def w463 := 723401731075648170
def w464 := 52986758885616
def w465 := 17361588498421838064
def w466 := 15046755948164042832
def w467 := 14757448238248230912
def w468 := 15914838024107379916
def w469 := 4557361352217133056
def w470 := 262705969688302
def w471 := 15986934255957377024
def w472 := 13527405908887011328
def w473 := 11574251045037015040
def w474 := 176609055252640
def w475 := 2694881440
def w476 := 6872316418017198080
def w477 := 12297641732488560640
def w478 := 6149102336926023680
def w479 := 14757432788391882478
def w480 := 17361464872083148880
def w481 := 18446556422293422080
def w482 := 18446462598732840960
def w483 := 18446556426588323840
def w484 := 12297641736783462400
def w485 := 14974187289516638208
def w486 := 3472540227093983472
def w487 := 56294136348672
def w488 := 3689292524041469952
def w489 := 723578337436019370
def w490 := 18229670572478745804
def w491 := 868294004923223244
def w492 := 17361376563513262080
def w493 := 1085367505901322240
def w494 := 14757448241684217084
def w495 := 264913582817280
def w496 := 18446479155831767040
def w497 := 5787213825698693120
def w498 := 13889313181676863488
def w499 := 18446687778714209484
def s0_T := 1880844493789993498
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [2,8,16]
def s0_QM : List Nat := [1,4,32,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 31 3 5 32 1057 32767 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,1,2,3]]
def s0_d_1 : List (List Nat) := [[w0,w1],[w2,w3]]
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 2 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w0,w4,w3],[w5,w0,w3],[w0,w6,w3],[w7,w0,w3]]
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 2) (nx := s0_x_1) (decHints s0_P 2 [16]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 4 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w0,w8,w3]]
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 4) (nx := s0_x_2) (decHints s0_P 4 [12816]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T := 7668058320836127338
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,3,5,6],[0,2,4,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [2,8,32,64]
def s1_QM : List Nat := [1,4,16,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 15 4 4 16 4369 65535 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,1,2,3,4]]
def s1_d_1 : List (List Nat) := [[w0,w6]]
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 1 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w0,w6,w8],[w0,w6,w3],[w0,w6],[w9,w0,w8],[w7,w0,w3]]
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 1) (nx := s1_x_1) (decHints s1_P 2 [0]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 5 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w0,w8,w3]]
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 5) (nx := s1_x_2) (decHints s1_P 5 [274960]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T := 434041037028460038
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,2],[0,3,4,5,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [2,4]
def s2_QM : List Nat := [1,8,16,32,64,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 63 2 6 64 65 4095 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,1,2,3]]
def s2_d_1 : List (List Nat) := [[w10,w11],[w12,w9]]
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 2 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w8,w3,w10],[w12,w8,w3],[w0,w3,w11],[w9,w0,w3]]
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 2) (nx := s2_x_1) (decHints s2_P 4 [4112]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 4 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w0,w8,w3]]
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 4) (nx := s2_x_2) (decHints s2_P 4 [12816]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T := 10995706271387654296
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[3,4,7],[0,1,2,5,6])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [8,16,128]
def s3_QM : List Nat := [1,2,4,32,64]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 31 3 5 32 1057 32767 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,1,2,3]]
def s3_d_1 : List (List Nat) := [[w13,w0],[w14,w8]]
set_option maxHeartbeats 0 in
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1 := toC16 s3_d_1
theorem s3_n_1 : 2 = s3_d_1.length := rfl
def s3_d_2 : List (List Nat) := [[w0,w8,w10],[w15,w0,w8],[w0,w8,w11],[w7,w0,w8]]
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 2) (nx := s3_x_1) (decHints s3_P 2 [16]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 4 = s3_d_2.length := rfl
def s3_d_3 : List (List Nat) := [[w0,w8,w3]]
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 4) (nx := s3_x_2) (decHints s3_P 4 [12816]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T := 16782920098433788136
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[3,5,6,7],[0,1,2,4])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [8,32,64,128]
def s4_QM : List Nat := [1,2,4,16]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 15 4 4 16 4369 65535 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := []
def s4_d_3 : List (List Nat) := [[w0,w8,w3]]
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T := 12442509728149187756
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [4,8,32,128]
def s5_QM : List Nat := [1,2,16,64]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 15 4 4 16 4369 65535 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := []
def s5_d_2 : List (List Nat) := [[w0,w8,w3]]
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 3 := lowSearch s5_B s5_l_2 (by decide +kernel)

def s6_T := 16922533817218558680
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (61680,4,[0,3,1],true) := mkSlice (w := 4) s6_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_1 : SliceProp true s6_R s6_T (13107,4,[0,3,2],false) := mkSlice (w := 0) s6_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_2 : SliceProp true s6_R s6_T (61455,4,[0,1,2],false) := mkEqSlice (src := 2) (dst := 3) s6_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_3 : SliceProp true s6_R s6_T (255,3,[1,2,0],false) := mkSlice (w := 0) s6_B s5_B s5_L (by decide +kernel)
def s6_Z : List SliceD := [(61680,4,[0,3,1],true),(13107,4,[0,3,2],false),(61455,4,[0,1,2],false),(255,3,[1,2,0],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_3
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(3,0,2)]),(2,[]),(1,[]),(3,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[3,4,6,7,9,11,13,14,15],[0,1,2,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [8,16,64,128,512,2048,8192,16384,32768]
def s6_QM : List Nat := [1,2,4,32,256,1024,4096]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 5 5 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,1,3,5,4,2,6,7]]
def s6_d_3 : List (List Nat) := [[w16,w0,w3,w17]]
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
theorem s6_n_3 : 1 = s6_d_3.length := rfl
def s6_d_4 : List (List Nat) := [[w15,w0,w8,w17],[w0,w8,w3,w17,w18],[w19,w0,w8,w3,w17]]
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 1) (nx := s6_x_3) (decHints s6_P 7 [1345380608]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_x_4 := toC16 s6_d_4
theorem s6_n_4 : 3 = s6_d_4.length := rfl
def s6_d_5 : List (List Nat) := [[w0,w8,w3,w17]]
set_option maxHeartbeats 0 in
theorem s6_l_5 : LevelN true s6_T 5 s6_d_5 := levelStep_fast (nl := 3) (nx := s6_x_4) (decHints s6_P 21 [1288107989103809057,503456034]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 6 := lowSearch s6_B s6_l_5 (by decide +kernel)

def s7_T := 1736164148113840152
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[3,4],[0,1,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [8,16]
def s7_QM : List Nat := [1,2,4,32,64,128]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 63 2 6 64 65 4095 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,9,1,2,3,4,5,6,7,8,10,11,14,12,13]]
def s7_d_2 : List (List Nat) := [[w20,w4,w3],[w0,w8,w21],[w0,w8,w22],[w0,w8,w23],[w0,w1,w8],[w0,w24,w3],[w25,w0,w3],[w0,w26,w3],[w13,w0,w3],[w12,w15,w8],[w8,w2,w3],[w27,w8,w3],[w28,w8,w3],[w14,w8,w3],[w9,w7,w0]]
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 1) rfl rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
theorem s7_n_2 : 15 = s7_d_2.length := rfl
def s7_d_3 : List (List Nat) := [[w20,w0,w8,w3],[w0,w8,w4,w3],[w29,w0,w8,w3],[w5,w0,w8,w3],[w30,w0,w8,w3],[w0,w8,w3,w10],[w12,w0,w8,w3],[w15,w0,w8,w3],[w0,w6,w8,w3],[w0,w8,w3,w11],[w9,w0,w8,w3],[w7,w0,w8,w3]]
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 15) (nx := s7_x_2) (decHints s7_P 18 [12734510242861429248,28423090]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
theorem s7_n_3 : 12 = s7_d_3.length := rfl
def s7_d_4 : List (List Nat) := [[w0,w8,w3]]
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 12) (nx := s7_x_3) (decHints s7_P 12 [204618808509216]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 5 := lowSearch s7_B s7_l_4 (by decide +kernel)

def s8_T := 628261734531467448
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (43605,5,[0,1,2],false) := mkEqSlice (src := 0) (dst := 3) s8_B s7_B s7_L (by decide +kernel)
def s8_Z : List SliceD := [(43605,5,[0,1,2],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[3,4,5,7,11],[0,1,2,6,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [8,16,32,128,2048]
def s8_QM : List Nat := [1,2,4,64,256,512,1024,4096,8192,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0]]
def s8_d_4 : List (List Nat) := [[w0,w8,w3,w17]]
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 2 [480]) s8_cfg (LevelN_nil true s8_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 5 := lowSearch s8_B s8_l_4 (by decide +kernel)

def s9_T := 3327647950551526958
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,4,8,32]
def s9_QM : List Nat := [1,16,64,128]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 15 4 4 16 4369 65535 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := []
def s9_d_2 : List (List Nat) := [[w0,w8,w3]]
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 3 := lowSearch s9_B s9_l_2 (by decide +kernel)

def s10_T := 2170205185142300190
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,2,3,4],[0,5,6,7])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,4,8,16]
def s10_QM : List Nat := [1,32,64,128]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 15 4 4 16 4369 65535 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,1,2,3,4]]
def s10_d_1 : List (List Nat) := [[w4,w3]]
set_option maxHeartbeats 0 in
theorem s10_l_1 : LevelN true s10_T 1 s10_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 0) rfl rfl (by decide +kernel)
def s10_x_1 := toC16 s10_d_1
theorem s10_n_1 : 1 = s10_d_1.length := rfl
def s10_d_2 : List (List Nat) := [[w0,w4,w3],[w8,w4,w3],[w4,w3],[w29,w8,w3],[w5,w0,w3]]
set_option maxHeartbeats 0 in
theorem s10_l_2 : LevelN true s10_T 2 s10_d_2 := levelStep_fast (nl := 1) (nx := s10_x_1) (decHints s10_P 2 [0]) s10_cfg s10_l_1 s10_n_1 rfl (by decide +kernel)
def s10_x_2 := toC16 s10_d_2
theorem s10_n_2 : 5 = s10_d_2.length := rfl
def s10_d_3 : List (List Nat) := [[w0,w8,w3]]
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 5) (nx := s10_x_2) (decHints s10_P 5 [274960]) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T := 3182967604875373612
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [4,8,32]
def s11_QM : List Nat := [1,2,16,64,128]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 31 3 5 32 1057 32767 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0,1,2,3]]
def s11_d_1 : List (List Nat) := [[w8,w31],[w32,w3]]
set_option maxHeartbeats 0 in
theorem s11_l_1 : LevelN true s11_T 1 s11_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 0) rfl rfl (by decide +kernel)
def s11_x_1 := toC16 s11_d_1
theorem s11_n_1 : 2 = s11_d_1.length := rfl
def s11_d_2 : List (List Nat) := [[w8,w4,w3],[w29,w8,w3],[w30,w8,w3],[w15,w8,w3]]
set_option maxHeartbeats 0 in
theorem s11_l_2 : LevelN true s11_T 2 s11_d_2 := levelStep_fast (nl := 2) (nx := s11_x_1) (decHints s11_P 2 [16]) s11_cfg s11_l_1 s11_n_1 rfl (by decide +kernel)
def s11_x_2 := toC16 s11_d_2
theorem s11_n_2 : 4 = s11_d_2.length := rfl
def s11_d_3 : List (List Nat) := [[w0,w8,w3]]
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 4) (nx := s11_x_2) (decHints s11_P 4 [12816]) s11_cfg s11_l_2 s11_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T := 1940518099399613166
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (13107,4,[0,2,3],false) := mkSlice (w := 0) s12_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (61680,4,[0,1,3],false) := mkSlice (w := 4) s12_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SliceProp true s12_R s12_T (21845,4,[2,1,3],false) := mkSlice (w := 0) s12_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_3 : SliceProp true s12_R s12_T (65280,4,[0,1,2],false) := mkSlice (w := 8) s12_B s0_B s0_L (by decide +kernel)
def s12_Z : List SliceD := [(13107,4,[0,2,3],false),(61680,4,[0,1,3],false),(21845,4,[2,1,3],false),(65280,4,[0,1,2],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_3
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,1,2)]),(1,[(1,0,1)]),(2,[]),(3,[]),(0,[(3,1,2)]),(0,[]),(3,[(1,0,1)]),(2,[(0,0,2)]),(1,[(3,0,1)]),(3,[(3,0,1)]),(1,[]),(2,[(3,1,0)]),(3,[(3,1,2)]),(2,[(3,0,2)])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,2,3,5,6,7,9,11,12],[0,4,8,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,4,8,32,64,128,512,2048,4096]
def s12_QM : List Nat := [1,16,256,1024,8192,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 14 14 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,1,2,3,5,6,10,7,4,20,14,15,16,18,8,19],[21,22,23,28,17,26,27,29,35,43,24,25,30,31,32,33],[37,40,41,45,9,34,36,38,39,42,44,11,12,46,47,48],[49,50,51,52,53,13]]
def s12_d_3 : List (List Nat) := [[w33,w8,w4,w34],[w35,w4,w3,w17],[w36,w4,w3,w17],[w0,w8,w37,w34],[w33,w37,w4,w3],[w33,w4,w34,w3],[w33,w4,w34],[w0,w37,w4,w34],[w4,w3,w38,w17],[w4,w34,w38,w17],[w39,w0,w17],[w0,w40,w3,w17],[w0,w41,w8,w34],[w33,w8,w34,w38],[w0,w8,w42,w34],[w0,w43,w8,w17]]
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 11 [1104075088128]) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
theorem s12_n_3 : 16 = s12_d_3.length := rfl
def s12_d_4 : List (List Nat) := [[w33,w8,w4,w3,w17],[w7,w0,w4,w3,w17],[w44,w0,w4,w3,w17],[w0,w8,w31,w3,w17],[w45,w0,w8,w3,w17],[w0,w8,w37,w3,w17],[w46,w0,w8,w3,w17],[w0,w8,w4,w34,w17],[w47,w0,w8,w4,w17],[w33,w4,w3,w17],[w0,w31,w4,w3,w17],[w45,w0,w4,w3,w17],[w0,w37,w4,w3,w17],[w46,w0,w4,w3,w17],[w0,w4,w34,w3,w17],[w0,w4,w34,w17],[w47,w0,w4,w17],[w5,w0,w34,w3,w17],[w5,w0,w34,w17],[w47,w5,w0,w17],[w0,w8,w32,w3,w17],[w48,w0,w8,w3,w17],[w0,w41,w8,w3,w17],[w15,w0,w8,w34,w17],[w0,w8,w49,w3,w17],[w50,w0,w8,w3,w17],[w33,w0,w8,w34,w3],[w33,w0,w8,w34],[w0,w35,w8,w3,w17],[w51,w0,w8,w3,w17],[w0,w8,w42,w3,w17],[w7,w0,w8,w34,w17],[w0,w36,w8,w3,w17],[w0,w52,w8,w3,w17],[w0,w8,w3,w38,w17],[w0,w8,w3,w53,w17],[w0,w8,w34,w38,w17],[w48,w0,w8,w34,w17],[w0,w8,w34,w53,w17],[w51,w0,w8,w34,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 16) (nx := s12_x_3) (decHints s12_P 137 [12830810430211406336,12835562438542756361,148813269553204050,93187075236125483,6116264023468373936,9491179947939288456,1156325608587769915,1657381060375917227,10020790695196326311,15395134207200048,39140447860538235]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_x_4 := toC16 s12_d_4
theorem s12_n_4 : 40 = s12_d_4.length := rfl
def s12_d_5 : List (List Nat) := [[w0,w8,w4,w3,w17],[w0,w4,w3,w17],[w5,w0,w3,w17],[w15,w0,w8,w3,w17],[w33,w0,w8,w3,w17],[w7,w0,w8,w3,w17],[w44,w0,w8,w3,w17],[w0,w8,w34,w3,w17],[w0,w8,w34,w17],[w47,w0,w8,w17]]
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 40) (nx := s12_x_4) (decHints s12_P 240 [1450900223869067778,5416442334718279857,16293480577199618355,13525816771077978035,4630828799805955256,11257657854798332932,15790186244623911995,159416069480692787,8908369497759091148,17015505129608196322,4665662412987372075,3253441995129030157,295830462816531241,9057386612386751235,436480127493430390,12710023674027245708,3330367314557172917,7147215909806461052,13273856881112520211,6473799881158]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_x_5 := toC16 s12_d_5
theorem s12_n_5 : 10 = s12_d_5.length := rfl
def s12_d_6 : List (List Nat) := [[w0,w8,w3,w17]]
set_option maxHeartbeats 0 in
theorem s12_l_6 : LevelN true s12_T 6 s12_d_6 := levelStep_fast (nl := 10) (nx := s12_x_5) (decHints s12_P 28 [2533752399806466978,3942260678679880747,31587]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 7 := lowSearch s12_B s12_l_6 (by decide +kernel)

def s13_T := 9404222468949967490
def s13_R : List Nat := [0,1,2]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
def s13_Z : List SliceD := []
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := fun _ h => by cases h
def s13_C : List (Nat × List (Nat × Nat × Nat)) := []
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,7],[0,2,3,4,5,6])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,128]
def s13_QM : List Nat := [1,4,8,16,32,64]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 0 0 63 2 6 64 65 4095 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0,1,2,3]]
def s13_d_1 : List (List Nat) := [[w12,w20],[w29,w30]]
set_option maxHeartbeats 0 in
theorem s13_l_1 : LevelN true s13_T 1 s13_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 0) rfl rfl (by decide +kernel)
def s13_x_1 := toC16 s13_d_1
theorem s13_n_1 : 2 = s13_d_1.length := rfl
def s13_d_2 : List (List Nat) := [[w20,w0,w3],[w29,w0,w3],[w30,w0,w8],[w12,w0,w8]]
set_option maxHeartbeats 0 in
theorem s13_l_2 : LevelN true s13_T 2 s13_d_2 := levelStep_fast (nl := 2) (nx := s13_x_1) (decHints s13_P 4 [272]) s13_cfg s13_l_1 s13_n_1 rfl (by decide +kernel)
def s13_x_2 := toC16 s13_d_2
theorem s13_n_2 : 4 = s13_d_2.length := rfl
def s13_d_3 : List (List Nat) := [[w0,w8,w3]]
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 4) (nx := s13_x_2) (decHints s13_P 4 [12816]) s13_cfg s13_l_2 s13_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T := 12456020733192875228
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (21845,3,[1,2,3],false) := mkSlice (w := 0) s14_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (13107,4,[2,0,3],false) := mkSlice (w := 0) s14_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_2 : SliceProp true s14_R s14_T (61680,4,[3,1,0],true) := mkSlice (w := 4) s14_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_3 : SliceProp true s14_R s14_T (65280,3,[0,1,2],false) := mkSlice (w := 8) s14_B s5_B s5_L (by decide +kernel)
def s14_Z : List SliceD := [(21845,3,[1,2,3],false),(13107,4,[2,0,3],false),(61680,4,[3,1,0],true),(65280,3,[0,1,2],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_3
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[2,3,4,6,7,10,11,13,15],[0,1,5,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [4,8,16,64,128,1024,2048,8192,32768]
def s14_QM : List Nat := [1,2,32,256,512,4096,16384]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 4 4 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[1,2,0,3,4]]
def s14_d_4 : List (List Nat) := [[w33,w0,w8,w3,w17]]
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 1 [2]) s14_cfg (LevelN_nil true s14_T 3) rfl rfl (by decide +kernel)
def s14_x_4 := toC16 s14_d_4
theorem s14_n_4 : 1 = s14_d_4.length := rfl
def s14_d_5 : List (List Nat) := [[w0,w8,w3,w17]]
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := levelStep_fast (nl := 1) (nx := s14_x_4) (decHints s14_P 18 [16159533462109422082,15893]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 6 := lowSearch s14_B s14_l_5 (by decide +kernel)

def s15_T := 12234215067059005896
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (3855,4,[0,1,3],false) := mkSlice (w := 0) s15_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (13107,4,[3,0,2],false) := mkSlice (w := 0) s15_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SliceProp true s15_R s15_T (21845,5,[1,2,3],false) := mkSlice (w := 0) s15_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_3 : SliceProp true s15_R s15_T (65280,4,[1,2,0],true) := mkSlice (w := 8) s15_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_4 : SliceProp true s15_R s15_T (61680,3,[0,1,3],false) := mkSlice (w := 4) s15_B s5_B s5_L (by decide +kernel)
def s15_Z : List SliceD := [(3855,4,[0,1,3],false),(13107,4,[3,0,2],false),(21845,5,[1,2,3],false),(65280,4,[1,2,0],true),(61680,3,[0,1,3],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_4
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(1,[(3,2,0)]),(2,[(1,0,1)]),(3,[(1,0,1)]),(4,[]),(2,[(3,0,2)]),(0,[(3,1,2)]),(2,[(3,1,2)]),(2,[]),(3,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[3,6,7,8,11,13,15],[0,1,2,4,5,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [8,64,128,256,2048,8192,32768]
def s15_QM : List Nat := [1,2,4,16,32,512,1024,4096,16384]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 11 11 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0,1,3,4,5,6,9,2,11,7,12,10,8,13]]
def s15_d_4 : List (List Nat) := [[w0,w8,w3,w54,w17],[w0,w8,w55,w3,w17]]
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 3 [1808]) s15_cfg (LevelN_nil true s15_T 3) rfl rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
theorem s15_n_4 : 2 = s15_d_4.length := rfl
def s15_d_5 : List (List Nat) := [[w0,w8,w3,w11,w17],[w44,w0,w8,w3,w17],[w47,w0,w8,w3,w17]]
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 2) (nx := s15_x_4) (decHints s15_P 58 [3531157321734545922,1172063118711600000,11611435604609537361,53257662497556]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_x_5 := toC16 s15_d_5
theorem s15_n_5 : 3 = s15_d_5.length := rfl
def s15_d_6 : List (List Nat) := [[w0,w8,w3,w17]]
set_option maxHeartbeats 0 in
theorem s15_l_6 : LevelN true s15_T 6 s15_d_6 := levelStep_fast (nl := 3) (nx := s15_x_5) (decHints s15_P 24 [108194564143059553,2955122708657]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 7 := lowSearch s15_B s15_l_6 (by decide +kernel)

def s16_T := 9847103682547019936
def s16_R : List Nat := [0,1,2,3,4]
def s16_E : List (Nat × Nat × Nat) := [(0,4,5),(1,17,19),(2,1,5),(3,4,12),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (286331153,5,[2,3,4],false) := mkSlice (w := 0) s16_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SliceProp true s16_R s16_T (4294901760,7,[3,2,1,0],true) := mkSlice (w := 16) s16_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_2 : SliceProp true s16_R s16_T (168430090,4,[4,1,3],false) := mkSlice (w := 1) s16_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_3 : SliceProp true s16_R s16_T (13369548,4,[0,2,4],false) := mkSlice (w := 2) s16_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_4 : SliceProp true s16_R s16_T (252641280,4,[3,0,1],true) := mkSlice (w := 16) s16_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_5 : SliceProp true s16_R s16_T (2863311530,6,[1,2,4,3],false) := mkSlice (w := 1) s16_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_6 : SliceProp true s16_R s16_T (3435973836,7,[0,2,3,4],false) := mkSlice (w := 2) s16_B s15_B s15_L (by decide +kernel)
def s16_Z : List SliceD := [(286331153,5,[2,3,4],false),(4294901760,7,[3,2,1,0],true),(168430090,4,[4,1,3],false),(13369548,4,[0,2,4],false),(252641280,4,[3,0,1],true),(2863311530,6,[1,2,4,3],false),(3435973836,7,[0,2,3,4],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_6
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1)]),(1,[(0,3,2),(1,1,0)]),(2,[]),(3,[]),(0,[(3,0,1)]),(1,[(0,3,2),(3,1,0)]),(0,[(2,0,1),(3,3,2)]),(3,[(3,1,2)]),(4,[]),(0,[]),(1,[(0,3,2)]),(5,[]),(6,[(1,1,2)]),(1,[(1,1,0)]),(1,[(2,0,1)]),(6,[]),(1,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[5,7,12,13,14,15,16,17,18,21,23,27,31],[0,1,2,3,4,6,8,9,10,11,19,20,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [32,128,4096,8192,16384,32768,65536,131072,262144,2097152,8388608,134217728,2147483648]
def s16_QM : List Nat := [1,2,4,8,16,64,256,512,1024,2048,524288,1048576,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 17 17 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[2,3,0,1,9,8,10,12,11,7,13,4,16,6,5,17],[18,19,14,15,20,21]]
def s16_d_6 : List (List Nat) := [[w20,w0,w3,w17,w56,w57],[w47,w20,w0,w3,w17,w57],[w0,w8,w3,w17,w58]]
set_option maxHeartbeats 0 in
theorem s16_l_6 : LevelN true s16_T 6 s16_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 69 [1158234680336725730,2162327102788141107,792980099891860001,503841312353792177,16166000257104263467,23984136275]) s16_cfg (LevelN_nil true s16_T 5) rfl rfl (by decide +kernel)
def s16_x_6 := toC16 s16_d_6
theorem s16_n_6 : 3 = s16_d_6.length := rfl
def s16_d_7 : List (List Nat) := [[w20,w0,w3,w17,w57],[w0,w8,w34,w3,w17,w57],[w0,w8,w3,w17,w56,w57],[w59,w0,w8,w3,w17,w57],[w47,w0,w8,w3,w17,w57]]
set_option maxHeartbeats 0 in
theorem s16_l_7 : LevelN true s16_T 7 s16_d_7 := levelStep_fast (nl := 3) (nx := s16_x_6) (decHints s16_P 265 [4770477642868859970,2531096108776686630,446813157364615936,144399746873557582,1009138377117851966,2679102880417645315,2450523354892280395,1297619443274228224,8152537944940421650,1010246883694608640,3315223966113506097,8277688811841913346,5755718315171787232,5594664419008016,1288066142741532165,1013556692399297042,1360105803616031507,3319171617254322192,265729974764429691,7701]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_x_7 := toC16 s16_d_7
theorem s16_n_7 : 5 = s16_d_7.length := rfl
def s16_d_8 : List (List Nat) := [[w0,w8,w3,w17,w57]]
set_option maxHeartbeats 0 in
theorem s16_l_8 : LevelN true s16_T 8 s16_d_8 := levelStep_fast (nl := 5) (nx := s16_x_7) (decHints s16_P 44 [9548902813622617268,7040380161005749348,7357663100249279348,459676443]) s16_cfg s16_l_7 s16_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 9 := lowSearch s16_B s16_l_8 (by decide +kernel)

def s17_T := 13599952493558414524
def s17_R : List Nat := [0,1,2]
def s17_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
def s17_Z : List SliceD := []
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := fun _ h => by cases h
def s17_C : List (Nat × List (Nat × Nat × Nat)) := []
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[2,3,4,5,7],[0,1,6])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [4,8,16,32,128]
def s17_QM : List Nat := [1,2,64]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 0 0 7 5 3 8 4681 32767 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0,1,2,3]]
def s17_d_1 : List (List Nat) := [[w60,w8],[w25,w3]]
set_option maxHeartbeats 0 in
theorem s17_l_1 : LevelN true s17_T 1 s17_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelN_nil true s17_T 0) rfl rfl (by decide +kernel)
def s17_x_1 := toC16 s17_d_1
theorem s17_n_1 : 2 = s17_d_1.length := rfl
def s17_d_2 : List (List Nat) := [[w20,w8,w3],[w5,w8,w3],[w30,w8,w3],[w15,w8,w3]]
set_option maxHeartbeats 0 in
theorem s17_l_2 : LevelN true s17_T 2 s17_d_2 := levelStep_fast (nl := 2) (nx := s17_x_1) (decHints s17_P 2 [16]) s17_cfg s17_l_1 s17_n_1 rfl (by decide +kernel)
def s17_x_2 := toC16 s17_d_2
theorem s17_n_2 : 4 = s17_d_2.length := rfl
def s17_d_3 : List (List Nat) := [[w0,w8,w3]]
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 4) (nx := s17_x_2) (decHints s17_P 4 [12816]) s17_cfg s17_l_2 s17_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_l_3 (by decide +kernel)

def s18_T := 12529205343846182368
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (21845,4,[1,3,2],false) := mkSlice (w := 0) s18_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_1 : SliceProp true s18_R s18_T (52428,4,[0,2,3],false) := mkSlice (w := 2) s18_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_2 : SliceProp true s18_R s18_T (65280,4,[2,1,0],true) := mkSlice (w := 8) s18_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_3 : SliceProp true s18_R s18_T (13107,4,[0,2,3],false) := mkSlice (w := 0) s18_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_4 : SliceProp true s18_R s18_T (43605,4,[0,1,2],false) := mkEqSlice (src := 0) (dst := 3) s18_B s4_B s4_L (by decide +kernel)
def s18_Z : List SliceD := [(21845,4,[1,3,2],false),(52428,4,[0,2,3],false),(65280,4,[2,1,0],true),(13107,4,[0,2,3],false),(43605,4,[0,1,2],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_4
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(3,0,1)]),(0,[(0,0,2)]),(2,[]),(3,[(3,1,2)]),(3,[]),(1,[]),(4,[]),(1,[(3,0,2)]),(3,[(3,0,2)])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[5,6,7,8,10,11,13,15],[0,1,2,3,4,9,12,14])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [32,64,128,256,1024,2048,8192,32768]
def s18_QM : List Nat := [1,2,4,8,16,512,4096,16384]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 10 10 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0,3,1,4,7,10,5,6,11,22,12,13,14,15,18,2],[16,17,8,9,19,20,21,23]]
def s18_d_3 : List (List Nat) := [[w15,w8,w61,w17],[w47,w50,w0,w8]]
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 0 []) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
def s18_x_3 := toC16 s18_d_3
theorem s18_n_3 : 2 = s18_d_3.length := rfl
def s18_d_4 : List (List Nat) := [[w15,w8,w3,w10,w17],[w0,w26,w3,w10,w17],[w13,w0,w3,w10,w17],[w0,w8,w3,w62,w17],[w0,w41,w8,w3,w17],[w15,w33,w8,w3,w17],[w0,w8,w3,w61,w17],[w50,w0,w8,w3,w17],[w47,w33,w0,w8,w3],[w0,w8,w3,w38,w17],[w0,w34,w3,w53,w17],[w63,w0,w34,w3,w17],[w47,w0,w8,w34,w3],[w0,w64,w8,w3,w17]]
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 2) (nx := s18_x_3) (decHints s18_P 20 [9441798083922145824,197411]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_x_4 := toC16 s18_d_4
theorem s18_n_4 : 14 = s18_d_4.length := rfl
def s18_d_5 : List (List Nat) := [[w0,w8,w3,w10,w17],[w15,w0,w8,w3,w17],[w33,w0,w8,w3,w17],[w0,w8,w34,w3,w17],[w47,w0,w8,w3,w17]]
set_option maxHeartbeats 0 in
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := levelStep_fast (nl := 14) (nx := s18_x_4) (decHints s18_P 103 [34378595477508320,1242996942528844043,2607604735134401051,553950125861778471,11169966220399149744,1806267511086981952,1806280051537938718,3784389553]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_x_5 := toC16 s18_d_5
theorem s18_n_5 : 5 = s18_d_5.length := rfl
def s18_d_6 : List (List Nat) := [[w0,w8,w3,w17]]
set_option maxHeartbeats 0 in
theorem s18_l_6 : LevelN true s18_T 6 s18_d_6 := levelStep_fast (nl := 5) (nx := s18_x_5) (decHints s18_P 24 [8536186136460025968,116250079510]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 7 := lowSearch s18_B s18_l_6 (by decide +kernel)

def s19_T := 12452642981931953360
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (13107,4,[2,0,3],false) := mkSlice (w := 0) s19_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_1 : SliceProp true s19_R s19_T (52428,4,[0,2,3],false) := mkSlice (w := 2) s19_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_2 : SliceProp true s19_R s19_T (21845,4,[1,2,3],false) := mkSlice (w := 0) s19_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_3 : SliceProp true s19_R s19_T (43690,4,[1,2,3],false) := mkSlice (w := 1) s19_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_4 : SliceProp true s19_R s19_T (61680,4,[3,1,0],true) := mkSlice (w := 4) s19_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_5 : SliceProp true s19_R s19_T (65280,3,[0,1,2],false) := mkSlice (w := 8) s19_B s5_B s5_L (by decide +kernel)
def s19_Z : List SliceD := [(13107,4,[2,0,3],false),(52428,4,[0,2,3],false),(21845,4,[1,2,3],false),(43690,4,[1,2,3],false),(61680,4,[3,1,0],true),(65280,3,[0,1,2],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_5
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(0,1,0)]),(1,[(0,0,1)]),(2,[]),(3,[]),(4,[]),(0,[(3,1,0)]),(1,[(3,0,1)]),(0,[(0,0,2)]),(5,[]),(0,[(2,0,2)])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[4,6,7,10,11,13,15],[0,1,2,3,5,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [16,64,128,1024,2048,8192,32768]
def s19_QM : List Nat := [1,2,4,8,32,256,512,4096,16384]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 12 12 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[6,5,4,0,1,2,3,10,7,8,12,13,9,11,14,15]]
def s19_d_4 : List (List Nat) := [[w0,w34,w3,w53,w17],[w63,w0,w34,w3,w17]]
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 2 [67]) s19_cfg (LevelN_nil true s19_T 3) rfl rfl (by decide +kernel)
def s19_x_4 := toC16 s19_d_4
theorem s19_n_4 : 2 = s19_d_4.length := rfl
def s19_d_5 : List (List Nat) := [[w30,w8,w3,w17],[w15,w8,w3,w17],[w0,w8,w34,w3,w17],[w59,w0,w8,w3,w17]]
set_option maxHeartbeats 0 in
theorem s19_l_5 : LevelN true s19_T 5 s19_d_5 := levelStep_fast (nl := 2) (nx := s19_x_4) (decHints s19_P 70 [7306357150557820517,16149363877687189605,4827878669563824513,8277741123153212234,8264915051848274208,3591]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_x_5 := toC16 s19_d_5
theorem s19_n_5 : 4 = s19_d_5.length := rfl
def s19_d_6 : List (List Nat) := [[w0,w8,w3,w17]]
set_option maxHeartbeats 0 in
theorem s19_l_6 : LevelN true s19_T 6 s19_d_6 := levelStep_fast (nl := 4) (nx := s19_x_5) (decHints s19_P 26 [3540146727235499075,82479280305204]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 7 := lowSearch s19_B s19_l_6 (by decide +kernel)

def s20_T := 11140386617063807642
def s20_R : List Nat := [0,1,2]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
def s20_Z : List SliceD := []
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := fun _ h => by cases h
def s20_C : List (Nat × List (Nat × Nat × Nat)) := []
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[1,3,4,7],[0,2,5,6])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [2,8,16,128]
def s20_QM : List Nat := [1,4,32,64]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 0 0 15 4 4 16 4369 65535 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0,1,2,3,4]]
def s20_d_1 : List (List Nat) := [[w7,w0]]
set_option maxHeartbeats 0 in
theorem s20_l_1 : LevelN true s20_T 1 s20_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 0 []) s20_cfg (LevelN_nil true s20_T 0) rfl rfl (by decide +kernel)
def s20_x_1 := toC16 s20_d_1
theorem s20_n_1 : 1 = s20_d_1.length := rfl
def s20_d_2 : List (List Nat) := [[w0,w6,w3],[w0,w8,w11],[w7,w0,w8],[w7,w0,w3],[w7,w0]]
set_option maxHeartbeats 0 in
theorem s20_l_2 : LevelN true s20_T 2 s20_d_2 := levelStep_fast (nl := 1) (nx := s20_x_1) (decHints s20_P 2 [0]) s20_cfg s20_l_1 s20_n_1 rfl (by decide +kernel)
def s20_x_2 := toC16 s20_d_2
theorem s20_n_2 : 5 = s20_d_2.length := rfl
def s20_d_3 : List (List Nat) := [[w0,w8,w3]]
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 5) (nx := s20_x_2) (decHints s20_P 5 [274960]) s20_cfg s20_l_2 s20_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 4 := lowSearch s20_B s20_l_3 (by decide +kernel)

def s21_T := 12533709012194078192
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,8,9),(1,9,11),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (52428,4,[0,2,3],false) := mkSlice (w := 2) s21_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_1 : SliceProp true s21_R s21_T (13107,4,[2,0,3],false) := mkSlice (w := 0) s21_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_2 : SliceProp true s21_R s21_T (65280,4,[2,1,0],true) := mkSlice (w := 8) s21_B s0_B s0_L (by decide +kernel)
def s21_Z : List SliceD := [(52428,4,[0,2,3],false),(13107,4,[2,0,3],false),(65280,4,[2,1,0],true)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_2
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1),(3,3,2)]),(0,[]),(1,[]),(2,[]),(0,[(0,0,1)]),(0,[(3,0,1)])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[4,5,6,7,8,10,11,13,15],[0,1,2,3,9,12,14])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [16,32,64,128,256,1024,2048,8192,32768]
def s21_QM : List Nat := [1,2,4,8,512,4096,16384]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 6 6 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[1,3,2,6,0,4,5,7,8,9]]
def s21_d_3 : List (List Nat) := [[w65,w0,w8,w3]]
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 1 [4]) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
def s21_x_3 := toC16 s21_d_3
theorem s21_n_3 : 1 = s21_d_3.length := rfl
def s21_d_4 : List (List Nat) := [[w30,w0,w8,w3,w17],[w0,w8,w3,w10,w17],[w12,w0,w8,w3,w17],[w15,w0,w8,w3,w17]]
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 1) (nx := s21_x_3) (decHints s21_P 12 [107752678830368]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
def s21_x_4 := toC16 s21_d_4
theorem s21_n_4 : 4 = s21_d_4.length := rfl
def s21_d_5 : List (List Nat) := [[w0,w8,w3,w17]]
set_option maxHeartbeats 0 in
theorem s21_l_5 : LevelN true s21_T 5 s21_d_5 := levelStep_fast (nl := 4) (nx := s21_x_4) (decHints s21_P 20 [2441019277398106144,8071807488]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 6 := lowSearch s21_B s21_l_5 (by decide +kernel)

def s22_T := 9870352142957185274
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
def s22_Z : List SliceD := []
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := fun _ h => by cases h
def s22_C : List (Nat × List (Nat × Nat × Nat)) := []
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[1,3,4,5,6,7,11,15],[0,2,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [2,8,16,32,64,128,2048,32768]
def s22_QM : List Nat := [1,4,256,512,1024,4096,8192,16384]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := []
def s22_d_3 : List (List Nat) := [[w0,w8,w3,w17]]
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 0 []) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 4 := lowSearch s22_B s22_l_3 (by decide +kernel)

def s23_T := 9772960314933938080
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (43690,4,[2,1,3],false) := mkSlice (w := 1) s23_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_1 : SliceProp true s23_R s23_T (13107,4,[0,3,2],false) := mkSlice (w := 0) s23_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_2 : SliceProp true s23_R s23_T (52428,4,[0,2,3],false) := mkSlice (w := 2) s23_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_3 : SliceProp true s23_R s23_T (65280,4,[2,0,1],true) := mkSlice (w := 8) s23_B s1_B s1_L (by decide +kernel)
def s23_Z : List SliceD := [(43690,4,[2,1,3],false),(13107,4,[0,3,2],false),(52428,4,[0,2,3],false),(65280,4,[2,0,1],true)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_3
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[5,7,8,9,10,15],[0,1,2,3,4,6,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [32,128,256,512,1024,32768]
def s23_QM : List Nat := [1,2,4,8,16,64,2048,4096,8192,16384]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 4 4 1023 6 10 1024 1127000493261825 1152921504606846975 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0,1,3,2]]
def s23_d_5 : List (List Nat) := [[w0,w8,w3,w17]]
set_option maxHeartbeats 0 in
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 7 [129443437536]) s23_cfg (LevelN_nil true s23_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 6 := lowSearch s23_B s23_l_5 (by decide +kernel)

def s24_T := 9869631988610628096
def s24_R : List Nat := [0,1,2,3,4]
def s24_E : List (Nat × Nat × Nat) := [(0,8,9),(1,17,19),(2,8,12),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (3435973836,7,[0,2,3,4],false) := mkSlice (w := 2) s24_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_1 : SliceProp true s24_R s24_T (1145324612,4,[2,4,3],false) := mkSlice (w := 2) s24_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_2 : SliceProp true s24_R s24_T (2694881440,4,[1,3,4],false) := mkSlice (w := 5) s24_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_3 : SliceProp true s24_R s24_T (2863289685,7,[1,2,0,3],false) := mkEqSlice (src := 0) (dst := 4) s24_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_4 : SliceProp true s24_R s24_T (168430090,4,[3,1,4],false) := mkSlice (w := 1) s24_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_5 : SliceProp true s24_R s24_T (2863267840,4,[3,2,1],true) := mkSlice (w := 17) s24_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_6 : SliceProp true s24_R s24_T (252641280,4,[3,0,1],true) := mkSlice (w := 16) s24_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_7 : SliceProp true s24_R s24_T (50529027,4,[0,4,3],false) := mkSlice (w := 0) s24_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_8 : SliceProp true s24_R s24_T (2863311530,6,[1,2,3,4],false) := mkSlice (w := 1) s24_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_9 : SliceProp true s24_R s24_T (286331153,4,[2,4,3],false) := mkSlice (w := 0) s24_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_10 : SliceProp true s24_R s24_T (4278255360,4,[0,1,2,4],false) := mkSlice (w := 8) s24_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_11 : SliceProp true s24_R s24_T (3435921408,4,[3,2,0],true) := mkSlice (w := 18) s24_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_12 : SliceProp true s24_R s24_T (252645135,6,[0,1,3,4],false) := mkSlice (w := 0) s24_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_13 : SliceProp true s24_R s24_T (3435934515,7,[0,2,3,1],false) := mkEqSlice (src := 1) (dst := 4) s24_B s18_B s18_L (by decide +kernel)
def s24_Z : List SliceD := [(3435973836,7,[0,2,3,4],false),(1145324612,4,[2,4,3],false),(2694881440,4,[1,3,4],false),(2863289685,7,[1,2,0,3],false),(168430090,4,[3,1,4],false),(2863267840,4,[3,2,1],true),(252641280,4,[3,0,1],true),(50529027,4,[0,4,3],false),(2863311530,6,[1,2,3,4],false),(286331153,4,[2,4,3],false),(4278255360,4,[0,1,2,4],false),(3435921408,4,[3,2,0],true),(252645135,6,[0,1,3,4],false),(3435934515,7,[0,2,3,1],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_13
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(3,0,3),(1,4,1)]),(1,[(1,1,0)]),(2,[(3,0,2)]),(3,[(0,2,0),(3,4,2),(1,5,1)]),(3,[(0,2,0),(3,4,2),(3,5,1)]),(0,[(3,0,3),(3,4,1),(3,2,3)]),(0,[(3,0,3),(3,4,2),(3,2,3)]),(4,[(3,1,2)]),(5,[(1,0,1)]),(5,[(3,0,1)]),(1,[]),(2,[(3,0,1)]),(1,[(3,0,2)]),(5,[(2,2,1)]),(0,[(3,0,3),(3,4,1)]),(1,[(3,1,0)]),(5,[(0,2,1)]),(0,[(3,0,3),(0,4,2)]),(0,[(3,0,3),(1,4,2)]),(0,[(3,0,3),(2,4,2)]),(0,[(3,0,3),(3,4,2)]),(5,[]),(0,[(3,0,3),(3,2,3)]),(2,[]),(4,[]),(0,[(0,2,3),(1,1,4)]),(6,[]),(7,[]),(8,[(1,0,2)]),(0,[(3,0,2)]),(8,[(3,0,2)]),(0,[(3,0,3)]),(9,[]),(10,[]),(2,[(0,0,2)]),(11,[]),(0,[(3,1,2),(3,4,3)]),(0,[(0,2,3),(2,1,4)]),(0,[(0,2,3),(3,4,3)]),(8,[]),(3,[(0,2,0)]),(12,[]),(0,[(1,1,2)]),(0,[(3,1,2)]),(13,[]),(0,[(0,2,3)]),(0,[(3,2,3)]),(3,[]),(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[9,11,12,13,14,15,16,17,18,20,21,22,23,27,31],[0,1,2,3,4,5,6,7,8,10,19,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [512,2048,4096,8192,16384,32768,65536,131072,262144,1048576,2097152,4194304,8388608,134217728,2147483648]
def s24_QM : List Nat := [1,2,4,8,16,32,64,128,256,1024,524288,16777216,33554432,67108864,268435456,536870912,1073741824]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 49 49 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[21,2,10,1,8,23,26,7,0,27,24,25,29,35,33,39],[41,49,22,45,53,34,50,51,52,54,70,32,46,9,56,62],[67,68,69,71,89,55,57,58,59,60,65,79,48,3,61,72],[73,74,85,86,36,44,11,63,64,66,84,87,90,4,28,75],[76,77,78,81,82,83,88,96,97,37,99,42,5,12,14,15],[18,20,80,91,92,93,94,95,98,38,101,47,6,13,16,17],[19,30,31,100,102,40,43]]
def s24_d_3 : List (List Nat) := [[w66,w67,w0,w68],[w69,w70,w17,w57],[w69,w71,w17,w57],[w66,w69,w72,w17],[w66,w69,w73,w17]]
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 0 []) s24_cfg (LevelN_nil true s24_T 2) rfl rfl (by decide +kernel)
def s24_x_3 := toC16 s24_d_3
theorem s24_n_3 : 5 = s24_d_3.length := rfl
def s24_d_4 : List (List Nat) := [[w69,w0,w3,w17,w74],[w69,w75,w0,w3,w17],[w76,w0,w3,w77,w57],[w66,w67,w20,w0,w3],[w78,w0,w68,w17,w57],[w67,w0,w68,w17,w57],[w69,w79,w68,w17,w57],[w66,w69,w0,w68,w17],[w69,w80,w79,w17,w57],[w66,w69,w80,w0,w17],[w78,w0,w3,w77,w57],[w66,w69,w0,w3,w77],[w66,w69,w67,w0,w3],[w66,w12,w69,w3,w17],[w69,w3,w17,w81,w57],[w69,w72,w17,w57],[w66,w69,w79,w3,w17],[w66,w69,w82,w3,w17],[w20,w72,w83,w17,w57],[w66,w20,w72,w17,w57],[w84,w20,w17,w85,w57],[w84,w86,w20,w17,w57],[w66,w20,w73,w17,w57],[w87,w0,w8,w17,w85],[w88,w87,w0,w8,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 5) (nx := s24_x_3) (decHints s24_P 32 [1133617597216371512,14632988446989160946,3177779588007989555,39899]) s24_cfg s24_l_3 s24_n_3 rfl (by decide +kernel)
def s24_x_4 := toC16 s24_d_4
theorem s24_n_4 : 25 = s24_d_4.length := rfl
def s24_d_5 : List (List Nat) := [[w76,w0,w3,w17,w89,w57],[w69,w0,w3,w17,w89,w57],[w90,w20,w0,w17,w89,w57],[w20,w0,w3,w17,w74,w57],[w91,w20,w0,w3,w17,w57],[w78,w20,w0,w3,w17,w57],[w20,w75,w0,w3,w17,w57],[w76,w69,w0,w3,w17,w57],[w69,w20,w0,w68,w17,w57],[w20,w0,w3,w17,w77,w57],[w67,w20,w0,w3,w17,w57],[w66,w69,w20,w0,w3,w17],[w69,w0,w68,w17,w57],[w69,w80,w0,w17,w57],[w78,w69,w0,w3,w17,w57],[w69,w0,w3,w17,w77,w57],[w91,w69,w0,w3,w17,w57],[w69,w67,w0,w3,w17,w57],[w12,w69,w3,w17,w57],[w69,w79,w3,w17,w57],[w66,w69,w0,w3,w17],[w12,w20,w3,w83,w17,w57],[w66,w12,w20,w3,w17,w57],[w20,w72,w17,w57],[w20,w79,w3,w83,w17,w57],[w66,w20,w79,w3,w17,w57],[w20,w0,w3,w17,w92,w57],[w84,w20,w3,w83,w17,w57],[w20,w0,w83,w17,w85,w57],[w86,w20,w0,w83,w17,w57],[w66,w20,w0,w3,w83,w17],[w20,w93,w0,w3,w17,w57],[w66,w20,w82,w3,w17,w57],[w0,w8,w72,w83,w17,w57],[w66,w0,w8,w72,w17,w57],[w94,w0,w8,w3,w83,w17],[w0,w8,w17,w95,w96,w57],[w97,w0,w8,w17,w95,w57],[w0,w98,w83,w17,w85,w57],[w0,w98,w17,w85,w57],[w66,w0,w98,w3,w83,w17],[w0,w8,w3,w99,w83,w17],[w0,w8,w100,w83,w17,w57],[w101,w0,w8,w17,w85,w57],[w86,w101,w0,w8,w17,w57],[w84,w0,w8,w17,w85,w57],[w84,w86,w0,w8,w17,w57],[w66,w0,w8,w83,w17,w85],[w66,w0,w8,w17,w85,w57],[w0,w8,w83,w17,w85,w102],[w86,w66,w0,w8,w83,w17],[w87,w0,w8,w3,w83,w17],[w87,w0,w8,w3,w17],[w66,w0,w8,w73,w17,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_5 : LevelN true s24_T 5 s24_d_5 := levelStep_fast (nl := 25) (nx := s24_x_4) (decHints s24_P 278 [13652294421527122472,8178872734737101343,15184802325093118337,3752427247143824571,1661407758104386353,3256438620658330523,3600366156101332753,8917663007624868343,1737478163441782542,3298077334476880823,2257137629509406401,8174562686219136694,15330378344683736599,1234510843123379244,15002387287380250690,16054422034092160830,14344940163488828419,15934652689924895028,6659773111238726933,8941915120419360816,17084432654649508347,4912362345486965900,15130823813211914507,153933194874228]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_x_5 := toC16 s24_d_5
theorem s24_n_5 : 54 = s24_d_5.length := rfl
def s24_d_6 : List (List Nat) := [[w20,w0,w3,w17,w89,w57],[w76,w20,w0,w3,w17,w57],[w103,w0,w3,w17,w57],[w69,w20,w0,w3,w17,w57],[w69,w0,w3,w17,w57],[w12,w20,w3,w17,w57],[w20,w79,w3,w17,w57],[w20,w0,w3,w83,w17,w57],[w66,w20,w0,w3,w17,w57],[w12,w0,w8,w3,w83,w17,w57],[w66,w12,w0,w8,w3,w17,w57],[w0,w8,w72,w17,w57],[w94,w0,w8,w3,w17,w57],[w79,w0,w8,w3,w83,w17,w57],[w66,w79,w0,w8,w3,w17,w57],[w0,w8,w3,w17,w95,w57],[w19,w0,w8,w3,w83,w17,w57],[w104,w0,w3,w17,w57],[w0,w98,w3,w17,w56,w57],[w47,w0,w98,w3,w17,w57],[w0,w98,w3,w83,w17,w57],[w66,w0,w98,w3,w17,w57],[w0,w8,w3,w83,w17,w56,w57],[w0,w8,w3,w17,w105,w57],[w0,w8,w3,w99,w17,w57],[w47,w0,w8,w3,w83,w17,w57],[w66,w47,w0,w8,w3,w17,w57],[w0,w8,w3,w106,w17,w57],[w107,w0,w8,w3,w17,w57],[w101,w0,w8,w3,w83,w17,w57],[w84,w0,w8,w3,w83,w17,w57],[w0,w8,w3,w83,w17,w85,w57],[w0,w8,w83,w17,w85,w57],[w0,w8,w17,w85,w57],[w86,w0,w8,w83,w17,w57],[w108,w0,w8,w3,w83,w17,w57],[w66,w0,w8,w3,w83,w17,w57],[w66,w0,w8,w3,w83,w17],[w0,w8,w3,w83,w17,w102],[w109,w0,w8,w17,w57],[w110,w66,w0,w8,w3,w17],[w66,w82,w0,w8,w3,w17,w57],[w66,w0,w8,w3,w111,w17,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_6 : LevelN true s24_T 6 s24_d_6 := levelStep_fast (nl := 54) (nx := s24_x_5) (decHints s24_P 1040 [3646704496567067426,220421372943332130,12913450806645564175,79684365683635277,15144132539279937907,3612776664330056491,3617008641651388187,302905842125177058,4899991169578184771,5889707972037215296,9814430574686480273,4846474890342199575,9866269070456980000,8159703505254162689,76810705442819404,4616823014443587009,288642793699635458,8228113044450016260,3635285844912716403,5868655803608740402,3617388861548687383,3612768924814484355,2522827457822865090,26265178229842480,12745445554284137325,1010443648513343807,955918093397659415,1167447642130433024,59750835318951696,493355798253068411,1242913469901311246,5558067317798303543,1310883053890056755,4831275134080984339,17602617197481760035,4715575747584463776,2535582803315352048,16127411170982170578,2336640394387411717,8216861651869184014,91513459419076561,2464070576039539515,4846791300730790691,4659988358875063107,10674696920125161476,7226789397866294934,16621412463298364430,13121684652294759489,13299614868828069482,16623050173550998194,10539594950818513985,3102427931828721691,6226807303094434603,8434794156591756357,13147309221052970321,7536938152354992403,11549215261758155222,11606040607878876945,10763604420217281126,1608091235081259160,9885703839955292416,1246942118580131736,17951120504004288324,7404475372992000417,12804280824702046065,13905539241888248288,6130907688383675663,5899910405708403025,1516318089194550545,3342024266429500241,13976818081120449803,17492762078671146903,17757903402608387824,318928611845628176,17364771726316013598,9436237491864729056,1519143736892453360,4684026187236774933,306247745498427713,4255355324719973390,7579280081025097796,7432207]) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
def s24_x_6 := toC16 s24_d_6
theorem s24_n_6 : 43 = s24_d_6.length := rfl
def s24_d_7 : List (List Nat) := [[w20,w0,w3,w17,w57],[w12,w0,w8,w3,w17,w57],[w79,w0,w8,w3,w17,w57],[w19,w0,w8,w3,w17,w57],[w112,w0,w8,w3,w17,w57],[w0,w98,w3,w17,w57],[w0,w8,w3,w17,w56,w57],[w47,w0,w8,w3,w17,w57],[w0,w8,w3,w17,w57,w113],[w114,w0,w8,w3,w17,w57],[w0,w8,w3,w83,w17,w57],[w0,w8,w3,w17,w57,w102],[w110,w0,w8,w3,w17,w57],[w66,w0,w8,w3,w17,w57]]
set_option maxHeartbeats 0 in
theorem s24_l_7 : LevelN true s24_T 7 s24_d_7 := levelStep_fast (nl := 43) (nx := s24_x_6) (decHints s24_P 1030 [3148696918241161650,1058991336962334923,11741529651728747202,4305445388420490656,8228112955619877666,2466409298339197498,2545116608778613739,3616732797611495729,8437241504672563762,2531653835592632065,16302684365637518211,4405136308916345760,2543165048402657827,2644231057362340638,6495073622634472227,3612956727245277786,3036047519788841010,2536157512902779650,2464089889028846131,6495073622634472227,3612796201500412506,4769929622278359842,162202361621660208,3756919289210352419,2531906045558662148,19146507365396515,866396268065951812,3140866440082227392,28928547689181881,5828032943082178502,5769691742401025297,10737137020927299921,2234337807185564033,6129650971566257488,1501171362425360731,6129979704013557840,73554724696709144,5859487754371814869,15660442363154747729,6175272738321178009,7409851944889159249,1157707747458826486,81347509851787280,4899964303753679205,1947806942366830816,364809438224602389,6985084127216141376,1753327490129072132,6153413961464157784,5859201810687137114,7113765005649051905,4755478359203846,626194122287351301,9235908158082054,12734122242893398092,12734130306336426904,18043866177150824632,6602552382863766897,1010495608077444605,15551175807943347581,16430261755847917576,7255303552426504227,16160041548589509406,16580855250400497808,5765738211997402113,126628830041387248,9286495275361386500,19422094861304859,289356558994288650,8491658809443332,18260981203730500,10642587500463501468,13079010122217797755,13963613881724085843,12739854040798362379,13236580346192342531,4278920679970224051,13898264019686801654,9]) s24_cfg s24_l_6 s24_n_6 rfl (by decide +kernel)
def s24_x_7 := toC16 s24_d_7
theorem s24_n_7 : 14 = s24_d_7.length := rfl
def s24_d_8 : List (List Nat) := [[w0,w8,w3,w17,w57]]
set_option maxHeartbeats 0 in
theorem s24_l_8 : LevelN true s24_T 8 s24_d_8 := levelStep_fast (nl := 14) (nx := s24_x_7) (decHints s24_P 44 [5430016364106181405,5448031579476282299,12813217929100570671,15112622116552421841,14248199222023865786,20466027980]) s24_cfg s24_l_7 s24_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 9 := lowSearch s24_B s24_l_8 (by decide +kernel)

def s25_T := 12148645368448985240
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (13107,4,[2,0,3],false) := mkSlice (w := 0) s25_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_1 : SliceProp true s25_R s25_T (61680,4,[1,3,0],true) := mkSlice (w := 4) s25_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_2 : SliceProp true s25_R s25_T (255,4,[0,1,2],false) := mkSlice (w := 0) s25_B s3_B s3_L (by decide +kernel)
def s25_Z : List SliceD := [(13107,4,[2,0,3],false),(61680,4,[1,3,0],true),(255,4,[0,1,2],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_2
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[3,4,7,11,13,15],[0,1,2,5,6,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [8,16,128,2048,8192,32768]
def s25_QM : List Nat := [1,2,4,32,64,256,512,1024,4096,16384]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 3 3 1023 6 10 1024 1127000493261825 1152921504606846975 s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0,1,2]]
def s25_d_5 : List (List Nat) := [[w0,w8,w3,w17]]
set_option maxHeartbeats 0 in
theorem s25_l_5 : LevelN true s25_T 5 s25_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 10 [279678382799458784]) s25_cfg (LevelN_nil true s25_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 6 := lowSearch s25_B s25_l_5 (by decide +kernel)

def s26_T := 121036086849700270
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (21845,4,[1,3,2],false) := mkSlice (w := 0) s26_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_1 : SliceProp true s26_R s26_T (13107,4,[0,2,3],false) := mkSlice (w := 0) s26_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_2 : SliceProp true s26_R s26_T (3855,4,[0,1,3],false) := mkSlice (w := 0) s26_B s10_B s10_L (by decide +kernel)
def s26_Z : List SliceD := [(21845,4,[1,3,2],false),(13107,4,[0,2,3],false),(3855,4,[0,1,3],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_2
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[1,2,3,5,7,8],[0,4,6,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [2,4,8,32,128,256]
def s26_QM : List Nat := [1,16,64,512,1024,2048,4096,8192,16384,32768]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 3 3 1023 6 10 1024 1127000493261825 1152921504606846975 s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0,1,2]]
def s26_d_5 : List (List Nat) := [[w0,w8,w3,w17]]
set_option maxHeartbeats 0 in
theorem s26_l_5 : LevelN true s26_T 5 s26_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 9 [33143744699872]) s26_cfg (LevelN_nil true s26_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 6 := lowSearch s26_B s26_l_5 (by decide +kernel)

def s27_T := 12306360622043953608
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,0,8),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (252645135,6,[0,1,3,4],false) := mkSlice (w := 0) s27_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_1 : SliceProp true s27_R s27_T (65535,6,[1,2,3,0],false) := mkSlice (w := 0) s27_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_2 : SliceProp true s27_R s27_T (855651072,4,[4,2,0],true) := mkSlice (w := 8) s27_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_3 : SliceProp true s27_R s27_T (1431655765,5,[2,1,3,4],false) := mkSlice (w := 0) s27_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_4 : SliceProp true s27_R s27_T (4278255360,6,[4,1,2,0],true) := mkSlice (w := 8) s27_B s26_B s26_L (by decide +kernel)
def s27_Z : List SliceD := [(252645135,6,[0,1,3,4],false),(65535,6,[1,2,3,0],false),(855651072,4,[4,2,0],true),(1431655765,5,[2,1,3,4],false),(4278255360,6,[4,1,2,0],true)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_4
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(1,3,0),(2,4,1)]),(2,[(2,2,1)]),(2,[]),(3,[]),(0,[(1,0,1)]),(1,[(1,3,0)]),(4,[]),(1,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[3,6,7,8,11,12,13,14,15,19,22,23,25,27,29,31],[0,1,2,4,5,9,10,16,17,18,20,21,24,26,28,30])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [8,64,128,256,2048,4096,8192,16384,32768,524288,4194304,8388608,33554432,134217728,536870912,2147483648]
def s27_QM : List Nat := [1,2,4,16,32,512,1024,65536,131072,262144,1048576,2097152,16777216,67108864,268435456,1073741824]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 9 9 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0,3,2,4,6,7,1,5,9,8,10]]
def s27_d_5 : List (List Nat) := [[w115,w0,w8,w4,w17,w57],[w115,w0,w8,w17,w57]]
set_option maxHeartbeats 0 in
theorem s27_l_5 : LevelN true s27_T 5 s27_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 3 [608]) s27_cfg (LevelN_nil true s27_T 4) rfl rfl (by decide +kernel)
def s27_x_5 := toC16 s27_d_5
theorem s27_n_5 : 2 = s27_d_5.length := rfl
def s27_d_6 : List (List Nat) := [[w0,w8,w4,w3,w17,w57]]
set_option maxHeartbeats 0 in
theorem s27_l_6 : LevelN true s27_T 6 s27_d_6 := levelStep_fast (nl := 2) (nx := s27_x_5) (decHints s27_P 25 [754476113774650145,74696757793]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_x_6 := toC16 s27_d_6
theorem s27_n_6 : 1 = s27_d_6.length := rfl
def s27_d_7 : List (List Nat) := [[w0,w8,w3,w17,w57]]
set_option maxHeartbeats 0 in
theorem s27_l_7 : LevelN true s27_T 7 s27_d_7 := levelStep_fast (nl := 1) (nx := s27_x_6) (decHints s27_P 29 [304332797791703937,6130883297209934110,1]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 8 := lowSearch s27_B s27_l_7 (by decide +kernel)

def s28_T := 10002647400676625104
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (13107,5,[0,3,2],false) := mkSlice (w := 0) s28_B s7_B s7_L (by decide +kernel)
def s28_Z : List SliceD := [(13107,5,[0,3,2],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[4,6,7,9,11,15],[0,1,2,3,5,8,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [16,64,128,512,2048,32768]
def s28_QM : List Nat := [1,2,4,8,32,256,1024,4096,8192,16384]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0]]
def s28_d_5 : List (List Nat) := [[w0,w8,w3,w17]]
set_option maxHeartbeats 0 in
theorem s28_l_5 : LevelN true s28_T 5 s28_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 2 [45024]) s28_cfg (LevelN_nil true s28_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 6 := lowSearch s28_B s28_l_5 (by decide +kernel)

def s29_T := 9845053093360740256
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,0,8),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (202116108,4,[3,0,4],false) := mkSlice (w := 2) s29_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_1 : SliceProp true s29_R s29_T (2863267840,3,[1,2,3],false) := mkSlice (w := 17) s29_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_2 : SliceProp true s29_R s29_T (52428,4,[0,2,3],false) := mkSlice (w := 2) s29_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_3 : SliceProp true s29_R s29_T (4278255360,7,[4,2,1,0],true) := mkSlice (w := 8) s29_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_4 : SliceProp true s29_R s29_T (858993459,5,[0,2,3,4],false) := mkSlice (w := 0) s29_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_5 : SliceProp true s29_R s29_T (13107,3,[0,3,2],false) := mkSlice (w := 0) s29_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_6 : SliceProp true s29_R s29_T (168430090,4,[3,1,4],false) := mkSlice (w := 1) s29_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_7 : SliceProp true s29_R s29_T (3435973836,6,[0,2,3,4],false) := mkSlice (w := 2) s29_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_8 : SliceProp true s29_R s29_T (2863311530,6,[1,2,3,4],false) := mkSlice (w := 1) s29_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_9 : SliceProp true s29_R s29_T (251662080,4,[4,0,1],true) := mkSlice (w := 8) s29_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_10 : SliceProp true s29_R s29_T (572662306,3,[2,3,4],false) := mkSlice (w := 1) s29_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_11 : SliceProp true s29_R s29_T (2863289685,6,[0,1,3,2],false) := mkEqSlice (src := 0) (dst := 4) s29_B s28_B s28_L (by decide +kernel)
def s29_Z : List SliceD := [(202116108,4,[3,0,4],false),(2863267840,3,[1,2,3],false),(52428,4,[0,2,3],false),(4278255360,7,[4,2,1,0],true),(858993459,5,[0,2,3,4],false),(13107,3,[0,3,2],false),(168430090,4,[3,1,4],false),(3435973836,6,[0,2,3,4],false),(2863311530,6,[1,2,3,4],false),(251662080,4,[4,0,1],true),(572662306,3,[2,3,4],false),(2863289685,6,[0,1,3,2],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_11
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[(0,3,2),(1,4,1),(0,3,1)]),(4,[(0,0,1)]),(4,[(3,0,1)]),(3,[(0,3,2),(0,3,1),(1,1,0)]),(3,[(0,3,2),(1,1,0),(0,3,5)]),(3,[(0,3,2),(3,1,0),(3,5,3)]),(5,[]),(4,[]),(6,[]),(3,[(0,3,2),(1,4,1)]),(7,[]),(3,[(0,3,2),(1,4,0)]),(3,[(0,3,2),(3,4,0)]),(8,[(3,0,3)]),(3,[(0,3,2),(0,3,1)]),(3,[(0,3,2),(1,1,0)]),(3,[(0,3,2),(3,1,0)]),(3,[(2,3,2),(1,1,0)]),(3,[(0,3,1),(1,4,0)]),(3,[(0,3,1),(1,1,0)]),(3,[(2,3,1),(1,1,0)]),(3,[(0,3,0),(1,4,1)]),(3,[(0,3,0),(1,1,0)]),(3,[(2,3,0),(1,4,1)]),(3,[(2,3,0),(1,1,0)]),(3,[(2,3,0),(3,1,0)]),(9,[]),(10,[]),(3,[(0,2,0),(2,3,4)]),(3,[(0,2,0),(1,4,1)]),(3,[(1,1,0),(0,3,4)]),(3,[(3,1,0),(3,4,3)]),(3,[(0,3,2)]),(8,[]),(3,[(2,3,2)]),(3,[(2,3,1)]),(11,[]),(3,[(0,3,0)]),(3,[(2,3,0)]),(3,[(2,2,1)]),(3,[(0,2,0)]),(3,[(2,2,0)]),(3,[(1,1,0)]),(3,[(3,1,0)]),(3,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[5,7,8,9,10,13,15,21,23,27,31],[0,1,2,3,4,6,11,12,14,16,17,18,19,20,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [32,128,256,512,1024,8192,32768,2097152,8388608,134217728,2147483648]
def s29_QM : List Nat := [1,2,4,8,16,64,2048,4096,16384,65536,131072,262144,524288,1048576,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 48 48 2097151 11 21 2097152 (ofL [4398048608257,35184388866056,281475110928448,1073742336]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0,1,2,11,10,29,3,4,12,13,35,9,36,45,17,18],[26,47,6,38,50,20,23,39,41,48,49,51,57,61,52,55],[56,59,60,19,62,24,27,30,33,34,37,44,53,54,22,28],[31,32,40,42,43,46,7,8,15,58,21,25,16,63,64,66],[67,68,5,14,65,69,70,71,72,73,74,75,76,77,78,79]]
def s29_d_4 : List (List Nat) := [[w69,w30,w116,w17,w57],[w20,w30,w68,w17,w57],[w69,w20,w30,w17,w113],[w69,w20,w117,w3,w17],[w118,w20,w30,w17,w57]]
set_option maxHeartbeats 0 in
theorem s29_l_4 : LevelN true s29_T 4 s29_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 2 [16]) s29_cfg (LevelN_nil true s29_T 3) rfl rfl (by decide +kernel)
def s29_x_4 := toC16 s29_d_4
theorem s29_n_4 : 5 = s29_d_4.length := rfl
def s29_d_5 : List (List Nat) := [[w118,w0,w8,w3,w17,w57],[w20,w117,w8,w3,w17,w57],[w69,w0,w3,w116,w17,w57],[w20,w30,w116,w17,w57],[w20,w28,w3,w116,w17,w57],[w20,w30,w3,w17,w57,w119],[w20,w0,w3,w68,w17,w57],[w69,w20,w30,w3,w17,w57],[w69,w20,w0,w3,w17,w113],[w20,w30,w17,w57,w113],[w118,w20,w0,w3,w17,w57],[w20,w117,w3,w17,w57],[w20,w120,w3,w17,w57],[w121,w0,w8,w3,w17,w57],[w12,w0,w8,w122,w17,w57],[w123,w0,w8,w3,w17,w57]]
set_option maxHeartbeats 0 in
theorem s29_l_5 : LevelN true s29_T 5 s29_d_5 := levelStep_fast (nl := 5) (nx := s29_x_4) (decHints s29_P 80 [16966854204359442689,76807922648510704,11176166170795118843,1216037980439542540,13618951316345172347,14829509267454738877,125125836931595]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_x_5 := toC16 s29_d_5
theorem s29_n_5 : 16 = s29_d_5.length := rfl
def s29_d_6 : List (List Nat) := [[w0,w8,w3,w116,w17,w57],[w0,w8,w3,w17,w57,w119],[w20,w0,w8,w3,w17,w57,w113],[w20,w0,w3,w116,w17,w57],[w20,w0,w3,w17,w57,w119],[w69,w20,w0,w3,w17,w57],[w20,w30,w3,w17,w57],[w20,w0,w3,w17,w57,w113],[w114,w20,w0,w3,w17,w57],[w29,w0,w3,w17,w57,w113],[w0,w8,w3,w17,w57,w124],[w30,w0,w8,w17,w57,w113],[w12,w0,w98,w8,w3,w17,w57],[w125,w12,w0,w8,w3,w17,w57],[w12,w0,w8,w17,w57,w113],[w0,w8,w3,w126,w17,w57],[w112,w0,w8,w3,w17,w113],[w0,w8,w3,w127,w17,w57],[w128,w9,w0,w8,w3,w17,w57],[w128,w0,w8,w3,w17,w113],[w128,w114,w0,w8,w3,w17],[w129,w0,w8,w3,w57],[w0,w8,w3,w17,w57,w130],[w0,w8,w3,w17,w130],[w131,w0,w8,w3,w17],[w104,w0,w8,w3,w17,w57],[w0,w8,w3,w122,w17,w57],[w117,w0,w8,w3,w17,w57],[w0,w132,w8,w3,w17,w57,w113],[w0,w133,w3,w17,w57],[w0,w8,w3,w134,w57],[w120,w0,w8,w3,w17,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_6 : LevelN true s29_T 6 s29_d_6 := levelStep_fast (nl := 16) (nx := s29_x_5) (decHints s29_P 723 [4630228477495414276,2168626230782756608,1171253529403920400,6994284975257297168,17926500679885025,13007537047098753287,8205586267366277177,17343688179079210631,1225789563571410816,1590064309750206475,15935459665397223454,4715600659175027170,995899978715041612,13142549408367435920,16851135727760307,449017887256010780,13843732202842797232,8897760333051858961,27325824442175504,1259937053247217842,147365392196092514,770133730315535136,12763484047484969294,16212182472313188634,554239648377675738,3320226056238072094,14060239398487777341,13236081581453215522,13525964588547387671,1165886953155702795,13912652867904213024,72073064778634778,1310564121937056257,12713785031376703503,76661688838788533,1215991074003180379,16989232559727296769,5556879961718788656,2175886383986630989,16158927687836360768,13105758306192011445,1010513905888456192,16159724901451914756,2729214500012118205,310187500381668654,3227957232479052382,16303664043007567312,1124774306812863554,491488312905772050,1255697118898056480,4892672159387655,13898632027540618001,3545986847423336685,2671007167513756385,3315459877076590640,16308960684207865349,1219462762928807936,13989284571908940545,247599406]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
def s29_x_6 := toC16 s29_d_6
theorem s29_n_6 : 32 = s29_d_6.length := rfl
def s29_d_7 : List (List Nat) := [[w20,w0,w8,w3,w17,w57],[w20,w0,w3,w17,w57],[w29,w0,w3,w17,w57],[w30,w0,w8,w3,w17,w57],[w12,w0,w8,w3,w17,w57],[w112,w0,w8,w3,w17,w57],[w128,w0,w8,w3,w17,w57],[w0,w6,w8,w3,w17,w57],[w9,w0,w8,w3,w17,w57],[w0,w98,w8,w3,w17,w57],[w125,w0,w8,w3,w17,w57],[w0,w8,w135,w3,w17,w57],[w0,w8,w3,w17,w57,w113],[w136,w0,w8,w3,w17,w57],[w114,w0,w8,w3,w17,w57]]
set_option maxHeartbeats 0 in
theorem s29_l_7 : LevelN true s29_T 7 s29_d_7 := levelStep_fast (nl := 32) (nx := s29_x_6) (decHints s29_P 877 [8071715743718469856,2630014986667456580,14355531180278530,290768058034829370,299775424411993203,3073885006604142601,14171219047559741673,4051580562569370947,6644150457326482203,10419409835958905002,4229754175537291516,2313741628738771762,13691787497486073794,3468019021822365192,424274246990955216,6128843564696601902,4836307657809417531,1022895699286077923,3473119956679467979,12734781960671485488,3497942531187673032,13310595100740628636,1162509383744205339,9012309862634365455,1950924032167317025,2869885954807634625,3526643773288354094,162448524365078049,4373436128113773313,3683307569127607056,1274854256500874011,2598334143566844251,12907618739460168667,12853539508776524597,4674789399688229149,758821504004535776,869107806008046878,16514101999366631966,4674814342185631777,15411389256767119584,16160569283367286072,2173225231914229826,14700347335480577827,22004276507824252,15051734612778873074,9042667161923081,16285589993044181218,8480812915829202,16150542829079249186,15063699356594996256,63615561508072976,1216535952345596446,3738040694375194833,1011267047948149278,2674612475262935045,11254895695796128923,5832463947857072816,12817299287764377361,17294104193066009266,12703329697498399761,3103309164059951188,4469905278624772786,152891529315421699,193658217029478478,5971823765351521795,2172161439813359584,12817840483994635811,6638552884615581218,16300993999117754880,2450533044805853425,9570495155274240,2806498]) s29_cfg s29_l_6 s29_n_6 rfl (by decide +kernel)
def s29_x_7 := toC16 s29_d_7
theorem s29_n_7 : 15 = s29_d_7.length := rfl
def s29_d_8 : List (List Nat) := [[w0,w8,w3,w17,w57]]
set_option maxHeartbeats 0 in
theorem s29_l_8 : LevelN true s29_T 8 s29_d_8 := levelStep_fast (nl := 15) (nx := s29_x_7) (decHints s29_P 46 [4331068779361074155,1958251224808188699,14319662769032776012,14395411763899788689,2932859869772226]) s29_cfg s29_l_7 s29_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 9 := lowSearch s29_B s29_l_8 (by decide +kernel)

def s30_T := 10272304543006887566
def s30_R : List Nat := [0,1,2]
def s30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
def s30_Z : List SliceD := []
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := fun _ h => by cases h
def s30_C : List (Nat × List (Nat × Nat × Nat)) := []
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[1,2,3,7],[0,4,5,6])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [2,4,8,128]
def s30_QM : List Nat := [1,16,32,64]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 0 0 15 4 4 16 4369 65535 s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := []
def s30_d_3 : List (List Nat) := [[w0,w8,w3]]
set_option maxHeartbeats 0 in
theorem s30_l_3 : LevelN true s30_T 3 s30_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 0 []) s30_cfg (LevelN_nil true s30_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 4 := lowSearch s30_B s30_l_3 (by decide +kernel)

def s31_T := 10299326553094262510
def s31_R : List Nat := [0,1,2,3]
def s31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (61680,4,[0,1,3],false) := mkSlice (w := 4) s31_B s30_B s30_L (by decide +kernel)
def s31_Z : List SliceD := [(61680,4,[0,1,3],false)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[1,2,3,5,6,7,9,10,11,15],[0,4,8,12,13,14])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [2,4,8,32,64,128,512,1024,2048,32768]
def s31_QM : List Nat := [1,16,256,4096,8192,16384]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[0]]
def s31_d_4 : List (List Nat) := [[w0,w8,w3,w17]]
set_option maxHeartbeats 0 in
theorem s31_l_4 : LevelN true s31_T 4 s31_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 2 [736]) s31_cfg (LevelN_nil true s31_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 5 := lowSearch s31_B s31_l_4 (by decide +kernel)

def s32_T := 9863033681891854560
def s32_R : List Nat := [0,1,2,3]
def s32_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (43690,3,[1,2,3],false) := mkSlice (w := 1) s32_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_1 : SliceProp true s32_R s32_T (61680,4,[0,1,3],false) := mkSlice (w := 4) s32_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_2 : SliceProp true s32_R s32_T (52428,3,[0,2,3],false) := mkSlice (w := 2) s32_B s5_B s5_L (by decide +kernel)
def s32_Z : List SliceD := [(43690,3,[1,2,3],false),(61680,4,[0,1,3],false),(52428,3,[0,2,3],false)]
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  intro s hs
  unfold s32_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_2
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[5,6,7,11,15],[0,1,2,3,4,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [32,64,128,2048,32768]
def s32_QM : List Nat := [1,2,4,8,16,256,512,1024,4096,8192,16384]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 3 3 2047 5 11 2048 17600780175361 36028797018963967 s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[1,0,4,3,2,6,8,5,7,10,9]]
def s32_d_2 : List (List Nat) := [[w59,w0,w137],[w59,w138,w8]]
set_option maxHeartbeats 0 in
theorem s32_l_2 : LevelN true s32_T 2 s32_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 0 []) s32_cfg (LevelN_nil true s32_T 1) rfl rfl (by decide +kernel)
def s32_x_2 := toC16 s32_d_2
theorem s32_n_2 : 2 = s32_d_2.length := rfl
def s32_d_3 : List (List Nat) := [[w139,w0,w8,w17],[w59,w79,w0,w8],[w0,w137,w3,w17],[w19,w59,w0,w8],[w140,w0,w8,w17],[w59,w0,w141,w8],[w138,w8,w3,w17],[w142,w59,w0,w8]]
set_option maxHeartbeats 0 in
theorem s32_l_3 : LevelN true s32_T 3 s32_d_3 := levelStep_fast (nl := 2) (nx := s32_x_2) (decHints s32_P 4 [8755]) s32_cfg s32_l_2 s32_n_2 rfl (by decide +kernel)
def s32_x_3 := toC16 s32_d_3
theorem s32_n_3 : 8 = s32_d_3.length := rfl
def s32_d_4 : List (List Nat) := [[w20,w0,w8,w3,w17],[w79,w0,w8,w3,w17],[w19,w0,w8,w3,w17],[w0,w141,w8,w3,w17],[w142,w0,w8,w3,w17],[w59,w0,w8,w17]]
set_option maxHeartbeats 0 in
theorem s32_l_4 : LevelN true s32_T 4 s32_d_4 := levelStep_fast (nl := 8) (nx := s32_x_3) (decHints s32_P 19 [2308553752144257793,2405]) s32_cfg s32_l_3 s32_n_3 rfl (by decide +kernel)
def s32_x_4 := toC16 s32_d_4
theorem s32_n_4 : 6 = s32_d_4.length := rfl
def s32_d_5 : List (List Nat) := [[w0,w8,w3,w17]]
set_option maxHeartbeats 0 in
theorem s32_l_5 : LevelN true s32_T 5 s32_d_5 := levelStep_fast (nl := 6) (nx := s32_x_4) (decHints s32_P 22 [5899740878201689107,102630532]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 6 := lowSearch s32_B s32_l_5 (by decide +kernel)

def s33_T := 9863146931589541856
def s33_R : List Nat := [0,1,2,3,4]
def s33_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,0,8),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (1431655765,5,[1,2,3,4],false) := mkSlice (w := 0) s33_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_1 : SliceProp true s33_R s33_T (4042322160,5,[0,1,3,4],false) := mkSlice (w := 4) s33_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_2 : SliceProp true s33_R s33_T (4294901760,6,[0,1,2,3],false) := mkSlice (w := 16) s33_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_3 : SliceProp true s33_R s33_T (858993459,5,[0,2,3,4],false) := mkSlice (w := 0) s33_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_4 : SliceProp true s33_R s33_T (572662306,3,[2,3,4],false) := mkSlice (w := 1) s33_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_5 : SliceProp true s33_R s33_T (1145324612,3,[2,3,4],false) := mkSlice (w := 2) s33_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_6 : SliceProp true s33_R s33_T (4026593280,4,[0,1,4],false) := mkSlice (w := 12) s33_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_7 : SliceProp true s33_R s33_T (21845,3,[1,3,2],false) := mkSlice (w := 0) s33_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_8 : SliceProp true s33_R s33_T (13107,3,[0,3,2],false) := mkSlice (w := 0) s33_B s5_B s5_L (by decide +kernel)
def s33_Z : List SliceD := [(1431655765,5,[1,2,3,4],false),(4042322160,5,[0,1,3,4],false),(4294901760,6,[0,1,2,3],false),(858993459,5,[0,2,3,4],false),(572662306,3,[2,3,4],false),(1145324612,3,[2,3,4],false),(4026593280,4,[0,1,4],false),(21845,3,[1,3,2],false),(13107,3,[0,3,2],false)]
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  intro s hs
  unfold s33_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_8
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1)]),(1,[]),(2,[(1,0,1),(0,4,3)]),(0,[(0,2,3)]),(1,[(0,2,3)]),(2,[(2,2,3)]),(0,[]),(3,[]),(4,[]),(5,[]),(6,[]),(2,[(1,0,1)]),(2,[(3,0,2)]),(2,[(3,0,3)]),(2,[(3,1,2)]),(2,[(3,1,3)]),(3,[(0,2,3)]),(7,[]),(8,[]),(2,[])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[5,6,7,8,9,10,11,13,14,15,21,22,23,27,31],[0,1,2,3,4,12,16,17,18,19,20,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [32,64,128,256,512,1024,2048,8192,16384,32768,2097152,4194304,8388608,134217728,2147483648]
def s33_QM : List Nat := [1,2,4,8,16,4096,65536,131072,262144,524288,1048576,16777216,33554432,67108864,268435456,536870912,1073741824]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 20 20 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[10,1,7,8,6,0,9,5,4,2,3,19,20,22,16,17],[21,11,23,12,13,14,15,18,24,25]]
def s33_d_4 : List (List Nat) := [[w143,w0,w8,w17,w57]]
set_option maxHeartbeats 0 in
theorem s33_l_4 : LevelN true s33_T 4 s33_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 0 []) s33_cfg (LevelN_nil true s33_T 3) rfl rfl (by decide +kernel)
def s33_x_4 := toC16 s33_d_4
theorem s33_n_4 : 1 = s33_d_4.length := rfl
def s33_d_5 : List (List Nat) := [[w0,w8,w31,w3,w17,w57],[w0,w8,w37,w3,w17,w57],[w0,w8,w4,w3,w83,w17],[w86,w0,w8,w83,w17]]
set_option maxHeartbeats 0 in
theorem s33_l_5 : LevelN true s33_T 5 s33_d_5 := levelStep_fast (nl := 1) (nx := s33_x_4) (decHints s33_P 9 [15878102522645]) s33_cfg s33_l_4 s33_n_4 rfl (by decide +kernel)
def s33_x_5 := toC16 s33_d_5
theorem s33_n_5 : 4 = s33_d_5.length := rfl
def s33_d_6 : List (List Nat) := [[w0,w8,w4,w3,w17,w57],[w15,w0,w8,w3,w17,w57],[w33,w0,w8,w3,w17,w57],[w7,w0,w8,w3,w17,w57],[w44,w0,w8,w3,w17,w57],[w0,w8,w3,w83,w17]]
set_option maxHeartbeats 0 in
theorem s33_l_6 : LevelN true s33_T 6 s33_d_6 := levelStep_fast (nl := 4) (nx := s33_x_5) (decHints s33_P 179 [2748694695919113285,4149700933664706998,217110816696134443,1388024927705676179,3841589389451079904,3819128578822609817,3078656772900262227,3697701679804768550,2790993040810009189,9960733920609854050,612500588657424906,8863227966511631163,62151231496]) s33_cfg s33_l_5 s33_n_5 rfl (by decide +kernel)
def s33_x_6 := toC16 s33_d_6
theorem s33_n_6 : 6 = s33_d_6.length := rfl
def s33_d_7 : List (List Nat) := [[w0,w8,w3,w17,w57]]
set_option maxHeartbeats 0 in
theorem s33_l_7 : LevelN true s33_T 7 s33_d_7 := levelStep_fast (nl := 6) (nx := s33_x_6) (decHints s33_P 42 [4806471491489251764,8276244095069981559,16936656184113430711,2935]) s33_cfg s33_l_6 s33_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 8 := lowSearch s33_B s33_l_7 (by decide +kernel)

def s34_T := 9838377958266957984
def s34_R : List Nat := [0,1,2,3,4]
def s34_E : List (Nat × Nat × Nat) := [(0,4,5),(1,17,19),(2,1,5),(3,4,12),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0 : SliceProp true s34_R s34_T (11141290,3,[1,2,4],false) := mkSlice (w := 1) s34_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_1 : SliceProp true s34_R s34_T (3425946675,6,[0,1,2,4],false) := mkEqSlice (src := 1) (dst := 3) s34_B s32_B s32_L (by decide +kernel)
def s34_Z : List SliceD := [(11141290,3,[1,2,4],false),(3425946675,6,[0,1,2,4],false)]
theorem s34_Z_ok : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := by
  intro s hs
  unfold s34_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_1
  exact absurd hs (by simp)
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[[]],[5,7,12,13,14,15,19,23,27,31],[0,1,2,3,4,6,8,9,10,11,16,17,18,20,21,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [32,128,4096,8192,16384,32768,524288,8388608,134217728,2147483648]
def s34_QM : List Nat := [1,2,4,8,16,64,256,512,1024,2048,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 2 2 4194303 10 22 4194304 (ofL [17592190238721,1125900175278144,72057611217801216,262144]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := [[0,1]]
def s34_d_5 : List (List Nat) := [[w0,w8,w3,w17,w57]]
set_option maxHeartbeats 0 in
theorem s34_l_5 : LevelN true s34_T 5 s34_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 8 [8069911008]) s34_cfg (LevelN_nil true s34_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 6 := lowSearch s34_B s34_l_5 (by decide +kernel)

def stop_T := 13811045340866555952
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,16,17),(1,4,6),(2,0,4),(3,16,24),(4,1,17),(5,5,37)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (176609055252640,4,[1,3,5],true) := mkSlice (w := 5) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (1030792151280,4,[1,0,5],true) := mkSlice (w := 4) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (3689348813882916864,6,[4,3,2,0],false) := mkSlice (w := 32) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (1431655765,5,[3,4,2,1],false) := mkSlice (w := 0) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (2852170240,3,[4,2,1],false) := mkSlice (w := 9) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (1229782937960972288,3,[3,2,4],false) := mkSlice (w := 32) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (9799982325021313024,3,[5,4,2],false) := mkSlice (w := 11) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (14714328930390887475,9,[0,5,4,1,2],false) := mkEqSlice (src := 1) (dst := 3) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (14757226376558555955,9,[0,5,3,1,2],false) := mkEqSlice (src := 1) (dst := 4) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (14757170082422194176,4,[0,5,3,2],false) := mkSlice (w := 18) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (13511005043687472,4,[5,4,0],true) := mkSlice (w := 4) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (14699973484109365248,3,[0,4,2],false) := mkSlice (w := 42) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (67555025218437360,7,[1,4,5,0],true) := mkSlice (w := 4) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (45036683478958240,4,[1,4,5],true) := mkSlice (w := 5) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (1426085120,3,[4,2,1],false) := mkSlice (w := 8) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (16711935,5,[0,4,2,1],false) := mkSlice (w := 0) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (38281180957114504,3,[5,4,2],false) := mkSlice (w := 3) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (3472328295419215872,4,[0,4,3],true) := mkSlice (w := 36) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (17361376567555522560,4,[0,5,3,1],false) := mkSlice (w := 20) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (3342387,3,[0,2,4],false) := mkSlice (w := 0) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (47851476196393130,6,[5,4,2,1],false) := mkSlice (w := 1) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (18446744069414584320,8,[0,4,3,2,1],false) := mkSlice (w := 32) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (264913582817280,4,[1,3,0],true) := mkSlice (w := 36) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (71777214294589695,9,[0,5,4,2,1],false) := mkSlice (w := 0) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (18374966855153418495,8,[0,3,4,2,1],false) := mkEqSlice (src := 3) (dst := 5) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (14757395258967641292,6,[0,5,4,3,2],false) := mkSlice (w := 2) stop_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (17361641477096079360,6,[1,4,3,0],true) := mkSlice (w := 36) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (6148914689804861440,5,[3,4,2,1],false) := mkSlice (w := 32) stop_B s8_B s8_L (by decide +kernel)
def stop_Z : List SliceD := [(176609055252640,4,[1,3,5],true),(1030792151280,4,[1,0,5],true),(3689348813882916864,6,[4,3,2,0],false),(1431655765,5,[3,4,2,1],false),(2852170240,3,[4,2,1],false),(1229782937960972288,3,[3,2,4],false),(9799982325021313024,3,[5,4,2],false),(14714328930390887475,9,[0,5,4,1,2],false),(14757226376558555955,9,[0,5,3,1,2],false),(14757170082422194176,4,[0,5,3,2],false),(13511005043687472,4,[5,4,0],true),(14699973484109365248,3,[0,4,2],false),(67555025218437360,7,[1,4,5,0],true),(45036683478958240,4,[1,4,5],true),(1426085120,3,[4,2,1],false),(16711935,5,[0,4,2,1],false),(38281180957114504,3,[5,4,2],false),(3472328295419215872,4,[0,4,3],true),(17361376567555522560,4,[0,5,3,1],false),(3342387,3,[0,2,4],false),(47851476196393130,6,[5,4,2,1],false),(18446744069414584320,8,[0,4,3,2,1],false),(264913582817280,4,[1,3,0],true),(71777214294589695,9,[0,5,4,2,1],false),(18374966855153418495,8,[0,3,4,2,1],false),(14757395258967641292,6,[0,5,4,3,2],false),(17361641477096079360,6,[1,4,3,0],true),(6148914689804861440,5,[3,4,2,1],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  unfold stop_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_20
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_21
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_22
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_23
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_24
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_25
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_26
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_27
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(0,1,2)]),(2,[(1,3,0),(3,1,4)]),(3,[(3,3,2)]),(3,[(0,3,2)]),(0,[(1,0,1)]),(3,[(3,0,1)]),(4,[]),(5,[]),(6,[]),(7,[(0,0,2),(1,5,3),(0,0,1),(3,7,4)]),(8,[(0,0,3),(1,5,2),(0,0,1),(3,7,4)]),(1,[]),(9,[]),(10,[(0,2,0)]),(11,[]),(12,[(0,3,2),(1,0,1),(0,3,5)]),(0,[(3,0,1)]),(2,[(2,1,3)]),(13,[]),(7,[(0,0,1),(3,5,4),(2,6,3)]),(0,[(3,1,2)]),(3,[]),(12,[(0,3,2),(1,4,1)]),(8,[(0,0,3),(1,5,2),(0,0,1)]),(7,[(0,0,2),(1,5,3),(0,0,1)]),(8,[(3,0,3),(0,0,1),(1,6,3)]),(14,[]),(2,[(3,3,0)]),(7,[(0,0,2),(0,0,1),(3,6,4)]),(8,[(0,0,3),(0,0,1),(3,6,4)]),(15,[(3,0,1)]),(16,[]),(2,[(1,2,3)]),(17,[]),(12,[(1,0,1)]),(2,[(1,3,0)]),(12,[(1,3,1),(1,0,1),(3,0,4)]),(18,[]),(19,[]),(7,[(1,0,2),(0,5,1),(2,4,6)]),(2,[(3,3,0),(3,4,2)]),(20,[(3,0,3)]),(21,[(1,0,1),(3,2,5)]),(7,[(3,0,2),(0,0,1),(3,6,4)]),(8,[(3,0,3),(0,0,1),(3,6,4)]),(22,[]),(8,[(0,0,1),(3,3,4),(0,4,3)]),(2,[(2,2,0)]),(7,[(0,0,1),(3,5,4),(2,4,2)]),(12,[(0,3,2),(1,4,0),(1,0,1)]),(12,[(0,3,2),(2,4,0)]),(15,[]),(8,[(0,0,1),(3,5,4),(2,4,3)]),(12,[(0,3,2),(2,4,1)]),(8,[(0,0,1),(2,5,3)]),(8,[(0,0,1),(1,5,3),(3,2,6)]),(23,[(0,0,2),(0,0,1),(1,6,2)]),(23,[(0,0,1),(1,5,2),(0,0,6)]),(12,[(0,3,2),(1,4,0),(2,3,0)]),(12,[(0,3,2),(1,4,0)]),(23,[(0,0,1),(0,4,3),(2,0,6),(2,3,2)]),(23,[(0,0,1),(0,4,3),(2,0,6)]),(23,[(0,0,1),(0,4,3),(1,6,2),(2,3,2)]),(23,[(0,0,1),(0,4,3),(1,6,2),(3,0,7)]),(23,[(0,0,1),(0,4,3),(1,6,2),(2,3,7)]),(12,[(1,0,1),(0,3,4)]),(23,[(0,4,3),(1,5,2),(3,0,6),(3,7,3)]),(22,[(3,1,2)]),(2,[]),(21,[(3,0,3)]),(7,[(0,0,1),(3,5,4)]),(7,[(0,0,1),(3,3,4)]),(24,[(3,1,2)]),(23,[(2,0,4),(1,5,2),(0,0,1)]),(23,[(2,0,4),(1,5,2),(2,0,1)]),(23,[(2,0,4),(1,5,2),(0,4,3)]),(25,[]),(23,[(2,0,4),(2,5,2),(0,4,3)]),(23,[(2,0,4),(0,4,3),(2,3,2)]),(12,[(2,3,0),(0,2,3)]),(8,[(0,0,4),(0,5,1)]),(23,[(0,0,3),(0,5,1),(1,4,2)]),(8,[(3,0,4),(3,5,1)]),(23,[(0,0,2),(0,0,1)]),(7,[(0,0,2),(1,5,3)]),(8,[(0,0,3),(1,5,2)]),(8,[(0,0,3),(0,0,1)]),(23,[(0,0,2),(0,0,1),(3,6,4)]),(7,[(0,0,2),(0,0,1)]),(21,[(3,4,3)]),(8,[(3,0,3),(0,0,1)]),(10,[]),(8,[(2,4,1),(3,5,0)]),(7,[(1,0,2),(3,3,5)]),(8,[(2,0,3)]),(8,[(1,0,3),(3,2,5)]),(7,[(1,0,2),(0,5,1)]),(8,[(1,0,3),(0,5,1)]),(23,[(1,0,2),(0,4,3),(1,6,2)]),(23,[(2,0,2),(0,4,3),(2,5,6)]),(7,[(3,0,2),(3,5,1)]),(8,[(3,0,3),(3,5,1)]),(21,[(1,0,1)]),(20,[]),(7,[(3,0,2),(0,0,1)]),(25,[(0,4,1)]),(8,[(0,0,1),(3,5,4)]),(23,[(0,0,1),(3,5,3),(2,3,2)]),(26,[]),(23,[(0,0,1),(1,5,2)]),(23,[(0,0,1),(0,4,3),(2,3,2)]),(8,[(0,0,1),(3,3,4)]),(23,[(0,0,1),(1,4,2),(3,5,6)]),(7,[(0,0,1),(0,4,2)]),(7,[(0,0,1),(2,4,2)]),(8,[(0,0,1),(1,5,3),(3,5,4)]),(7,[(0,0,1),(1,5,3)]),(8,[(0,0,1),(1,5,3)]),(8,[(0,0,1),(1,5,3),(3,6,4)]),(23,[(0,0,1),(3,5,4),(1,5,2)]),(8,[(0,0,1),(3,5,3)]),(23,[(0,0,1),(3,5,4),(1,4,2)]),(12,[(0,3,2),(1,0,1)]),(8,[(0,0,1),(3,5,4),(2,6,3)]),(7,[(0,0,1),(1,5,2)]),(23,[(0,0,1),(0,4,3),(3,6,2)]),(23,[(0,0,1),(0,4,3),(3,4,3)]),(12,[(0,3,2)]),(23,[(0,0,1),(1,4,2),(0,0,6)]),(23,[(0,4,3),(2,0,5),(1,6,2)]),(23,[(0,4,3),(2,0,5),(2,3,2)]),(23,[(0,4,3),(2,0,5)]),(2,[(1,3,1)]),(2,[(1,1,0)]),(8,[(0,3,4),(1,5,2)]),(2,[(3,1,0)]),(23,[(0,4,3),(1,5,2),(1,0,6)]),(23,[(0,4,3),(1,5,2),(2,0,6)]),(23,[(0,4,3),(1,5,2),(3,0,6)]),(27,[]),(8,[(3,3,4)]),(7,[(0,0,1)]),(8,[(0,0,1)]),(7,[(3,3,4)]),(7,[(0,4,2)]),(7,[(2,4,2)]),(7,[(0,4,1)]),(8,[(0,4,1)]),(23,[(2,0,4),(3,5,3)]),(23,[(2,0,4),(0,5,3)]),(12,[(3,0,3)]),(23,[(2,0,4),(1,5,2)]),(23,[(2,0,4),(2,5,2)]),(23,[(2,0,4),(3,5,2)]),(8,[(3,0,4)]),(23,[(0,0,2),(1,5,4)]),(24,[]),(21,[]),(8,[(2,0,1)]),(8,[(0,3,4)]),(7,[(0,0,2)]),(8,[(0,0,3)]),(8,[(3,0,3)]),(8,[(2,4,1)]),(7,[(1,0,2)]),(8,[(1,0,3)]),(23,[(2,0,2),(1,5,4)]),(23,[(2,0,2),(3,5,3)]),(7,[(2,0,2)]),(23,[(2,0,2),(0,4,3)]),(23,[(2,0,2),(3,4,3)]),(23,[(2,0,2),(2,3,1)]),(7,[(3,0,2)]),(23,[(0,0,1),(1,5,4)]),(23,[(0,0,1),(3,5,4)]),(23,[(0,0,1),(3,5,2)]),(23,[(0,0,1),(0,4,2)]),(23,[(0,0,1),(1,4,2)]),(23,[(2,0,1),(3,5,3)]),(23,[(2,0,1),(0,4,3)]),(23,[(2,0,1),(3,4,3)]),(23,[(2,0,1),(1,4,2)]),(23,[(2,0,1),(0,3,2)]),(23,[(2,0,1),(2,3,2)]),(8,[(2,3,4)]),(12,[(3,0,1)]),(23,[(0,4,3),(3,4,3)]),(23,[(0,4,3),(2,3,2)]),(12,[]),(23,[(0,4,3),(3,2,1)]),(23,[(3,4,3),(3,2,1)]),(23,[(1,4,2),(0,0,5)]),(7,[(1,0,3)]),(23,[(3,4,1),(0,3,2)]),(23,[(0,3,1),(2,0,5)]),(23,[(3,2,1),(3,5,0)]),(23,[(3,2,1),(1,5,4)]),(23,[(3,2,1),(3,5,3)]),(23,[(2,0,4)]),(7,[]),(8,[]),(23,[(0,0,4)]),(8,[(0,0,4)]),(23,[(2,0,2)]),(23,[(0,0,2)]),(23,[(0,0,1)]),(23,[(2,0,1)]),(23,[(0,4,2)]),(23,[(1,4,2)]),(23,[(0,4,1)]),(23,[(3,4,1)]),(23,[(0,2,1)]),(23,[(3,2,1)]),(23,[])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[4,5,12,13,17,19,21,24,25,26,27,28,29,36,39,44,45,47,49,51,53,55,56,57,58,59,60,61,63],[0,1,2,3,6,7,8,9,10,11,14,15,16,18,20,22,23,30,31,32,33,34,35,37,38,40,41,42,43,46,48,50,52,54,62])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [16,32,4096,8192,131072,524288,2097152,16777216,33554432,67108864,134217728,268435456,536870912,68719476736,549755813888,17592186044416,35184372088832,140737488355328,562949953421312,2251799813685248,9007199254740992,36028797018963968,72057594037927936,144115188075855872,288230376151711744,576460752303423488,1152921504606846976,2305843009213693952,9223372036854775808]
def stop_QM : List Nat := [1,2,4,8,64,128,256,512,1024,2048,16384,32768,65536,262144,1048576,4194304,8388608,1073741824,2147483648,4294967296,8589934592,17179869184,34359738368,137438953472,274877906944,1099511627776,2199023255552,4398046511104,8796093022208,70368744177664,281474976710656,1125899906842624,4503599627370496,18014398509481984,4611686018427387904]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 215 215 34359738367 29 35 34359738368 (ofL [34359738369,35184372089856,36028797020012544,1073741824,1099511627808,1125899906875392,33554432,34359738369,35184372089856,36028797020012544,1073741824,1099511627808,1125899906875392,33554432,34359738369,35184372089856,1048576]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,36028797018963967]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0,3,22,8,9,7,1,34,12,14,18,69,13,5,19,2],[46,35,15,4,104,6,77,128,36,28,189,48,52,109,21,38],[39,60,92,23,31,158,151,27,51,90,32,84,103,70,43,123],[16,140,66,95,110,55,143,41,201,206,237,220,246,217,219,221],[42,288,401,403,216,228,229,236,242,248,222,260,295,323,340,80],[112,218,215,230,235,238,239,240,241,252,257,285,293,296,339,342],[353,387,416,417,419,435,447,111,118,141,231,232,243,245,249,224],[247,255,271,287,289,292,300,309,47,322,324,50,344,360,402,467],[488,148,186,223,225,233,234,26,250,251,253,258,264,265,282,291],[294,301,311,318,321,325,326,329,338,343,347,362,370,371,374,375],[385,386,388,396,413,415,418,423,62,427,433,434,107,108,662,692],[149,152,174,244,227,261,266,267,272,275,286,290,299,303,310,315],[316,320,327,328,333,334,335,341,346,354,355,357,368,373,376,378],[383,389,391,393,395,398,399,404,405,406,408,414,420,421,425,429],[432,437,438,442,443,445,450,106,473,485,185,209,226,259,270,274],[276,277,278,297,298,302,304,305,306,307,308,314,319,332,336,348],[350,351,352,356,358,359,361,363,364,365,366]]
def stop_d_3 : List (List Nat) := [[w144,w145,w3,w130],[w146,w144,w6,w147],[w148,w8,w149,w150],[w151,w3,w152,w130]]
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 4 = stop_d_3.length := rfl
def stop_d_4 : List (List Nat) := [[w148,w153,w8,w154,w57],[w155,w156,w3,w154,w57],[w157,w144,w6,w154,w130],[w148,w8,w3,w158,w57],[w159,w144,w6,w17,w130],[w146,w144,w8,w3,w160],[w144,w6,w145,w3,w57],[w161,w144,w6,w3,w57],[w146,w144,w6,w162,w57],[w146,w144,w6,w3,w130],[w146,w144,w8,w3,w147],[w144,w145,w8,w3,w57],[w163,w144,w6,w3,w57],[w164,w153,w165,w17,w57],[w166,w164,w3,w17,w167],[w144,w8,w3,w168,w160],[w169,w8,w3,w17,w160],[w148,w8,w3,w168,w160],[w148,w170,w8,w17,w160],[w171,w144,w6,w17,w130],[w0,w153,w172,w17,w57],[w173,w0,w153,w3,w57],[w0,w153,w174,w17,w57],[w155,w0,w3,w175,w57],[w155,w148,w3,w149,w57],[w176,w148,w3,w149,w57],[w148,w8,w177,w149,w57],[w27,w144,w178,w3,w57],[w179,w144,w0,w6,w147],[w136,w144,w6,w152,w130],[w180,w144,w3,w152,w130],[w157,w144,w6,w152,w130],[w181,w144,w6,w17,w130],[w157,w144,w6,w182,w130],[w144,w8,w3,w149,w150]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 4) (nx := stop_x_3) (decHints stop_P 18 [17920263773035121504,17738380091678963232,32]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 35 = stop_d_4.length := rfl
def stop_d_5_0 : List (List Nat) := [[w183,w0,w3,w17,w184,w185],[w186,w183,w0,w3,w17,w57],[w187,w183,w0,w8,w3,w57],[w148,w0,w8,w17,w160,w184],[w148,w164,w188,w8,w17,w160],[w148,w0,w8,w17,w184,w185],[w187,w148,w0,w8,w57,w184],[w188,w0,w174,w8,w17,w57],[w189,w188,w8,w3,w57],[w188,w8,w3,w149,w57,w185],[w148,w8,w190,w3,w154,w57],[w144,w153,w8,w3,w154,w57],[w166,w148,w8,w3,w154,w57],[w166,w8,w3,w154,w57,w191],[w7,w166,w144,w3,w154,w57],[w166,w144,w3,w154,w57,w185],[w155,w148,w8,w3,w154,w57],[w148,w8,w156,w3,w154,w57],[w176,w148,w8,w3,w154,w57],[w148,w192,w8,w3,w154,w57],[w193,w144,w8,w3,w57,w191],[w193,w144,w8,w3,w57],[w7,w144,w6,w154,w57],[w144,w6,w3,w194,w57],[w144,w6,w3,w154,w130],[w144,w195,w8,w3,w154,w57],[w7,w144,w195,w3,w154,w57],[w196,w144,w8,w3,w154,w57],[w157,w0,w6,w154,w130,w197],[w198,w144,w190,w3,w17,w57],[w199,w144,w8,w3,w17,w57],[w148,w112,w153,w8,w17,w57],[w166,w112,w156,w3,w17,w57],[w166,w200,w8,w3,w17,w57],[w201,w166,w112,w3,w17,w57],[w179,w166,w112,w8,w3,w57],[w148,w8,w202,w3,w17,w57],[w155,w112,w156,w3,w17,w57],[w196,w112,w8,w3,w17,w191],[w200,w144,w6,w3,w17,w191],[w7,w200,w144,w3,w17,w191],[w179,w112,w144,w6,w3,w191],[w112,w195,w8,w3,w17,w191],[w7,w112,w195,w3,w17,w191],[w7,w112,w144,w203,w17,w191],[w179,w7,w112,w144,w3,w191],[w199,w144,w8,w3,w17,w191],[w204,w144,w8,w3,w17,w191]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 35) (nx := stop_x_4) (decHints stop_P 84 [17366725578787826449,2238645275661971569,10444041109890928119,4495906802745358607,3523563558102512096,16144950978943332582,8211612496532938992,1035837877009641956]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := [[w144,w8,w3,w194,w57],[w144,w6,w3,w205,w194,w57],[w157,w112,w144,w6,w17,w130],[w159,w0,w6,w17,w130,w197],[w206,w207,w0,w3,w130,w197],[w0,w8,w3,w208,w209,w197],[w210,w0,w8,w211,w17,w57],[w157,w0,w212,w6,w17,w130],[w144,w8,w3,w17,w160,w213],[w146,w148,w144,w8,w3,w57],[w146,w144,w6,w3,w57,w213],[w146,w144,w6,w3,w57],[w146,w7,w144,w3,w57,w213],[w146,w7,w144,w3,w57],[w196,w8,w3,w17,w57,w213],[w214,w146,w144,w8,w3,w57],[w215,w146,w144,w8,w3,w57],[w146,w144,w8,w3,w57,w191],[w146,w144,w8,w162,w3,w57],[w146,w144,w8,w3,w57,w216],[w146,w166,w144,w8,w3,w57],[w146,w144,w6,w8,w3,w57],[w7,w144,w217,w3,w17,w57],[w164,w218,w8,w3,w17,w160],[w148,w164,w8,w219,w17,w57],[w144,w220,w190,w3,w17,w57],[w144,w8,w3,w221,w17,w57],[w163,w144,w8,w3,w57],[w166,w164,w165,w3,w17,w57],[w164,w144,w8,w3,w17,w167],[w166,w164,w3,w17,w57,w222],[w223,w164,w153,w3,w17,w57],[w148,w164,w153,w8,w17,w57],[w166,w164,w8,w3,w17,w160],[w189,w144,w8,w3,w57],[w204,w144,w8,w3,w17,w160],[w148,w169,w8,w3,w17,w57],[w155,w164,w156,w3,w17,w57],[w155,w164,w8,w3,w17,w160],[w148,w164,w8,w3,w17,w224],[w164,w192,w8,w3,w17,w160],[w148,w204,w8,w3,w17,w160],[w225,w148,w164,w8,w17,w160],[w144,w220,w226,w3,w17,w57],[w227,w144,w6,w220,w17,w57],[w164,w144,w226,w3,w205,w57],[w164,w144,w226,w3,w17,w130],[w144,w6,w3,w205,w228,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 35) (nx := stop_x_4) (decHints stop_P 65 [220431122750039637,13280944553449287695,7350143305170439012,6146112651909199951,1126168511071868235,17430714657094217979,11885003811186733185,417888]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2 : List (List Nat) := [[w157,w164,w144,w6,w17,w130],[w7,w144,w229,w3,w17,w57],[w144,w8,w3,w230,w57],[w171,w0,w6,w17,w130,w197],[w179,w0,w6,w231,w57,w197],[w232,w0,w8,w203,w17,w57],[w7,w144,w0,w233,w17,w57],[w234,w0,w8,w203,w17,w57],[w179,w234,w0,w8,w3,w57],[w148,w235,w0,w3,w17,w57],[w7,w218,w0,w203,w17,w57],[w148,w0,w156,w219,w17,w57],[w148,w236,w0,w3,w17,w57],[w148,w0,w219,w17,w57,w185],[w148,w0,w8,w17,w57,w237],[w148,w0,w8,w238,w17,w57],[w239,w148,w0,w8,w3,w57],[w239,w144,w0,w6,w3,w57],[w144,w0,w219,w17,w57,w240],[w241,w0,w165,w3,w17,w57],[w0,w153,w165,w17,w57],[w166,w0,w3,w17,w57,w167],[w242,w166,w0,w3,w17,w57],[w136,w166,w0,w165,w17,w57],[w0,w153,w3,w17,w57,w222],[w166,w0,w172,w3,w17,w57],[w173,w166,w0,w3,w57,w222],[w173,w166,w0,w3,w57],[w173,w148,w0,w8,w3,w57],[w173,w144,w0,w6,w3,w57],[w0,w195,w3,w17,w57,w222],[w223,w0,w153,w135,w17,w57],[w166,w0,w3,w243,w17,w57],[w148,w0,w153,w156,w17,w57],[w244,w148,w0,w8,w17,w57],[w148,w0,w153,w17,w57,w185],[w201,w0,w153,w3,w17,w57],[w0,w153,w8,w203,w17,w57],[w179,w0,w153,w8,w3,w57],[w0,w153,w8,w245,w17,w57],[w144,w0,w153,w246,w17,w57],[w166,w0,w3,w17,w184,w185],[w247,w166,w0,w3,w17,w57],[w166,w0,w3,w17,w160,w185],[w7,w166,w0,w203,w17,w57],[w166,w0,w174,w3,w17,w57],[w166,w144,w3,w149,w57,w185],[w248,w144,w0,w3,w17,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 35) (nx := stop_x_4) (decHints stop_P 46 [5412118336850168655,5454134091372343691,12345696024562048789,4689571804363158709,5734869226536913]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_3 : List (List Nat) := [[w144,w0,w8,w3,w249,w160],[w148,w0,w8,w203,w17,w160],[w179,w148,w0,w8,w3,w160],[w179,w144,w0,w8,w3,w160],[w196,w0,w8,w3,w17,w160],[w148,w250,w8,w203,w17,w57],[w179,w148,w250,w8,w3,w57],[w179,w148,w0,w8,w203,w57],[w251,w179,w148,w8,w3,w57],[w148,w252,w0,w8,w17,w57],[w148,w248,w0,w3,w17,w57],[w248,w0,w156,w3,w17,w57],[w155,w0,w3,w17,w57,w253],[w247,w155,w0,w3,w17,w57],[w136,w155,w0,w156,w17,w57],[w155,w0,w3,w17,w160,w185],[w136,w155,w0,w8,w17,w160],[w155,w0,w254,w3,w17,w57],[w155,w0,w8,w3,w249,w57],[w155,w148,w255,w3,w17,w57],[w148,w0,w8,w3,w175,w57],[w136,w148,w0,w8,w17,w224],[w148,w0,w8,w3,w256,w57],[w176,w148,w255,w3,w17,w57],[w136,w192,w0,w8,w17,w160],[w192,w0,w8,w3,w249,w57],[w148,w0,w8,w3,w249,w160],[w257,w0,w8,w3,w17,w160],[w148,w258,w8,w203,w17,w57],[w148,w258,w8,w3,w249,w57],[w148,w0,w8,w203,w249,w57],[w259,w148,w8,w3,w249,w57],[w148,w8,w3,w149,w57,w185],[w148,w8,w3,w149,w57],[w179,w144,w250,w6,w3,w57],[w7,w144,w250,w203,w17,w57],[w179,w7,w144,w250,w3,w57],[w7,w260,w144,w0,w17,w57],[w144,w0,w178,w8,w3,w57],[w179,w27,w144,w6,w3,w57],[w261,w144,w0,w6,w3,w57],[w260,w144,w0,w3,w17,w130],[w179,w144,w0,w6,w3,w130],[w262,w144,w0,w6,w3,w57],[w251,w179,w144,w6,w3,w57],[w144,w0,w6,w178,w3,w57],[w179,w144,w0,w6,w231,w57],[w7,w0,w195,w203,w17,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_3 : LevelN true stop_T 5 stop_d_5_3 := levelStep_fast (nl := 35) (nx := stop_x_4) (decHints stop_P 28 [13411633866042122059,3103474902542172664,13023582400062234411,1371924286212]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_4 : List (List Nat) := [[w7,w263,w0,w203,w17,w57],[w179,w7,w144,w0,w203,w57],[w179,w144,w8,w3,w264,w191],[w179,w144,w8,w3,w265,w57],[w179,w144,w8,w3,w264],[w179,w144,w0,w8,w3,w147],[w252,w144,w0,w6,w17,w57],[w144,w6,w3,w149,w57,w185],[w144,w6,w3,w149,w57],[w136,w27,w144,w226,w17,w57],[w136,w144,w0,w226,w205,w57],[w136,w144,w0,w226,w17,w130],[w266,w0,w226,w3,w17,w130],[w267,w144,w226,w3,w17,w130],[w157,w144,w0,w226,w17,w130],[w268,w144,w0,w6,w3,w57],[w269,w27,w144,w6,w3,w57],[w270,w144,w3,w205,w57],[w136,w271,w144,w6,w205,w57],[w144,w6,w3,w152,w57,w130],[w136,w272,w144,w6,w17,w130],[w157,w272,w144,w6,w17,w57],[w144,w6,w3,w152,w57],[w262,w144,w0,w6,w3,w130],[w252,w144,w0,w6,w17,w130],[w144,w6,w3,w152,w130],[w157,w272,w144,w6,w17,w130],[w157,w267,w144,w6,w17,w130],[w157,w144,w273,w6,w17,w130],[w157,w274,w144,w6,w17,w130],[w7,w144,w3,w149,w57],[w0,w195,w3,w17,w57,w275],[w7,w144,w0,w276,w17,w57],[w7,w144,w3,w182,w57],[w196,w144,w8,w3,w149,w57],[w144,w8,w246,w3,w149,w57],[w144,w8,w177,w3,w149,w57],[w277,w144,w8,w3,w149,w57],[w136,w0,w6,w152,w130,w197],[w180,w0,w3,w152,w130,w197],[w157,w0,w6,w152,w130,w197],[w157,w0,w278,w6,w17,w130],[w181,w0,w6,w17,w130,w197],[w157,w0,w279,w6,w17,w130],[w157,w0,w6,w182,w130,w197],[w0,w8,w3,w149,w150,w197]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_4 : LevelN true stop_T 5 stop_d_5_4 := levelStep_fast (nl := 35) (nx := stop_x_4) (decHints stop_P 120 [13120097210276406598,12927040856062117330,16337530099891646690,18780205626385333,7355269957887985791,6716504092747817651,1222114538902779443,1288294339851652864,12903165955981121715,15128515511512738584,12844099557678330868,17933600555478290674,51]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5 : List (List Nat) := ((stop_d_5_0 ++ stop_d_5_1) ++ (stop_d_5_2 ++ (stop_d_5_3 ++ stop_d_5_4)))
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append (LevelN_append stop_l_5_0 stop_l_5_1) (LevelN_append stop_l_5_2 (LevelN_append stop_l_5_3 stop_l_5_4)))
def stop_x_5 := toC16 stop_d_5
set_option maxHeartbeats 0 in
theorem stop_n_5 : 238 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[w148,w0,w8,w280,w3,w17,w57],[w176,w148,w20,w0,w3,w17,w57],[w281,w0,w8,w282,w3,w57],[w283,w0,w8,w3,w57,w197],[w0,w8,w22,w284,w17,w57,w197],[w285,w0,w8,w22,w3,w57,w197],[w7,w144,w0,w22,w17,w57],[w286,w7,w0,w22,w17,w57],[w0,w8,w22,w3,w287,w57,w197],[w0,w8,w3,w287,w57,w197],[w285,w29,w0,w6,w3,w57,w197],[w285,w144,w0,w8,w3,w57,w288],[w285,w144,w0,w8,w3,w57],[w286,w285,w0,w8,w3,w57,w288],[w286,w285,w0,w8,w3,w57],[w285,w0,w6,w3,w57,w197],[w285,w7,w0,w3,w57,w197],[w285,w0,w8,w289,w3,w57],[w290,w285,w0,w8,w3,w57],[w285,w0,w8,w291,w3,w57,w197],[w29,w155,w148,w0,w3,w17,w57],[w176,w29,w148,w0,w3,w17,w57],[w148,w30,w0,w8,w156,w17,w57],[w176,w148,w30,w0,w8,w17,w57],[w292,w0,w8,w3,w17,w57,w197],[w164,w188,w8,w293,w3,w17,w57],[w188,w0,w293,w3,w17,w57,w185],[w188,w0,w8,w3,w17,w57,w294],[w183,w0,w8,w3,w17,w57,w184],[w183,w164,w188,w8,w3,w17,w57],[w183,w188,w0,w3,w17,w57,w185],[w148,w188,w0,w8,w156,w17,w57],[w176,w148,w188,w0,w8,w17,w57],[w148,w188,w0,w8,w17,w57,w160],[w295,w148,w188,w0,w8,w17,w57],[w148,w0,w8,w17,w57,w184],[w148,w164,w188,w8,w17,w57],[w148,w188,w0,w8,w17,w57,w185],[w188,w0,w8,w3,w17,w184,w185],[w186,w188,w0,w8,w3,w17,w57],[w187,w188,w0,w8,w3,w57,w184],[w187,w188,w0,w8,w3,w57],[w188,w8,w3,w154,w57],[w188,w8,w3,w296,w17,w57],[w292,w188,w0,w8,w3,w17,w57],[w188,w255,w8,w3,w17,w57,w185],[w30,w8,w3,w149,w57,w185,w197],[w0,w8,w3,w297,w57,w197]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 238) (nx := stop_x_5) (decHints stop_P 219 [13899439632512158473,1964889118504364867,72075254960230443,17645861677364678673,13020674749480964365,5409119968580778676,5425477777946782478,1020992526750534443,5416438693708369483,1957741455402027819,1159871015372421931,17807007549825749008,441230817001344912,441136507818946800,360304463437496862,7277870805198049164,1225250811177661152,12370052229241966336,7190755532790786742,136799050909598662,7268913015740096544,4540823597832533590,254644]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w298,w0,w8,w3,w17,w57,w197],[w299,w8,w3,w154,w57],[w300,w0,w8,w3,w17,w57,w301],[w300,w0,w299,w3,w17,w57,w185],[w302,w0,w299,w8,w3,w57,w301],[w302,w0,w299,w8,w3,w57],[w298,w0,w299,w8,w3,w17,w57],[w15,w8,w3,w149,w57,w197],[w144,w8,w303,w3,w154,w57],[w304,w144,w8,w3,w154,w57],[w305,w0,w6,w205,w57,w197],[w305,w0,w6,w17,w130,w197],[w144,w8,w190,w3,w154,w57],[w166,w144,w8,w3,w154,w57],[w148,w144,w8,w3,w154,w57],[w148,w8,w3,w154,w57],[w144,w8,w3,w154,w306,w57],[w144,w8,w3,w154,w57,w191],[w144,w6,w8,w3,w154,w57],[w144,w6,w3,w154,w57],[w7,w144,w8,w3,w154,w57],[w7,w144,w3,w154,w57],[w144,w8,w3,w154,w307,w57],[w144,w8,w3,w154,w57,w185],[w144,w8,w3,w154,w57],[w7,w0,w6,w154,w57,w197],[w0,w6,w3,w194,w57,w197],[w0,w6,w3,w154,w130,w197],[w308,w8,w3,w154,w57],[w148,w112,w8,w190,w3,w17,w57],[w7,w112,w144,w190,w3,w17,w57],[w112,w144,w190,w3,w17,w57,w185],[w176,w112,w144,w8,w3,w17,w57],[w112,w144,w8,w3,w17,w57,w309],[w112,w144,w153,w8,w3,w17,w57],[w166,w148,w112,w8,w3,w17,w57],[w166,w112,w8,w3,w17,w57,w191],[w7,w166,w112,w144,w3,w17,w57],[w166,w112,w144,w3,w17,w57,w185],[w112,w144,w8,w156,w3,w17,w57],[w155,w148,w112,w8,w3,w17,w57],[w148,w112,w8,w156,w3,w17,w57],[w176,w148,w112,w8,w3,w17,w57],[w148,w192,w112,w8,w3,w17,w57],[w200,w144,w8,w3,w17,w57,w191],[w200,w144,w8,w3,w17,w57],[w112,w144,w8,w3,w17,w191,w185],[w201,w112,w144,w8,w3,w17,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 238) (nx := stop_x_5) (decHints stop_P 534 [16608714564183397392,12351885113293532673,4340532478254693046,3683428966693801492,136865035847741745,3593905916951605534,7053396963687276035,1153818713346026294,3770994005785043731,1239337897569959939,9299353123616976899,11597694276060918019,4913431050163261235,9162941923774586899,17507145547551612953,136799086285484095,1289794213852079742,6944566449494446822,459378222076135009,17646877969860452368,10031965064439533457,16614075851465760259,18231501513075655425,7196814548324450790,1038677187274924062,5842744359198464,49804857879684611,2238816910858845443,2190966164819870029,2190179979468561888,4640403498530258533,459381520404056095,16154747421361430576,3476743858549694051,11669686637308346621,16153896426008685355,16178675199590997808,2189840345712301040,3748003137305077728,13811632014962509044,17671862086609727745,2111963916536967319,378093373476221178,1006221424572960335,3476745923489558753,16165140937028467279,16209862780624721505,17586581786201182432,51]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w179,w112,w144,w8,w3,w57,w191],[w179,w112,w144,w8,w3,w57],[w200,w144,w8,w3,w17,w191],[w112,w144,w6,w3,w17,w191],[w7,w112,w144,w8,w3,w17,w191],[w7,w112,w144,w3,w17,w191],[w112,w144,w8,w3,w17,w191,w309],[w201,w112,w144,w8,w3,w17,w191],[w112,w144,w8,w203,w3,w17,w191],[w295,w112,w144,w8,w3,w17,w191],[w179,w112,w144,w8,w3,w191],[w144,w8,w310,w3,w17,w57],[w7,w112,w144,w6,w17,w57],[w144,w6,w310,w3,w17,w57],[w112,w144,w6,w3,w205,w57],[w112,w144,w6,w3,w17,w130],[w112,w144,w195,w8,w3,w17,w57],[w7,w112,w144,w195,w3,w17,w57],[w176,w7,w112,w144,w3,w17,w57],[w198,w144,w8,w3,w17,w57,w185],[w198,w144,w8,w3,w17,w57],[w196,w112,w144,w8,w3,w17,w57],[w0,w8,w3,w194,w57,w197],[w0,w6,w3,w205,w194,w57,w197],[w157,w112,w0,w6,w17,w130,w197],[w206,w207,w0,w8,w3,w57,w197],[w206,w0,w8,w3,w57,w197],[w7,w207,w0,w17,w57,w197],[w311,w7,w0,w6,w57,w197],[w7,w0,w6,w17,w57,w312],[w206,w0,w6,w3,w205,w57,w197],[w206,w0,w6,w3,w57,w197],[w0,w6,w3,w205,w57,w312],[w207,w0,w3,w17,w130,w197],[w311,w0,w6,w3,w130,w197],[w0,w6,w3,w17,w312,w130],[w206,w207,w0,w6,w3,w57,w197],[w7,w0,w313,w314,w17,w57,w197],[w0,w8,w3,w17,w57,w312,w315],[w316,w7,w0,w3,w17,w57,w312],[w7,w0,w317,w314,w17,w57,w197],[w7,w0,w3,w17,w57,w312,w315],[w311,w255,w8,w3,w57,w197],[w0,w318,w8,w3,w208,w57,w197],[w0,w8,w3,w208,w57,w197],[w0,w318,w8,w3,w17,w209,w197],[w232,w0,w8,w314,w17,w57,w197],[w0,w8,w3,w17,w57,w319,w320]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 238) (nx := stop_x_5) (decHints stop_P 343 [7691039190349605151,16621491914665944747,28146333183247698,216435625318954396,17518755160857654115,197877337887355141,14755759358230856182,489773064589065999,134939053637941942,16154417021153837552,3882156095871776308,244042232457723952,445910102546100451,16154524709184282115,2191598347782338097,220222345235883571,233818709774704131,1004970180695035440,18239421325634182930,17295630507584799493,15059668563941977028,16337107674583973711,4542864705318497122,13021389440552400561,4259847463087944882,338861010970346244,3119652291501864046,5408307804902214475,16338415558217902950,342287312657182722,12745270831723059998,12689741605781577220,5409119978117795261,17738304588759484404,3110671101268312093,1099965399519]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[w321,w0,w8,w3,w17,w57,w319],[w210,w0,w8,w3,w17,w57,w322],[w0,w8,w211,w3,w17,w57,w312],[w316,w210,w0,w8,w3,w17,w57],[w323,w210,w0,w8,w3,w17,w57],[w210,w0,w8,w324,w3,w17,w57],[w325,w210,w0,w8,w3,w17,w57],[w210,w0,w326,w8,w3,w17,w57],[w179,w0,w8,w3,w57,w312],[w327,w0,w6,w205,w57,w197],[w327,w0,w6,w17,w130,w197],[w7,w0,w212,w6,w17,w57],[w0,w212,w6,w3,w205,w57],[w0,w212,w6,w3,w17,w130],[w144,w8,w328,w3,w17,w57],[w144,w8,w190,w3,w17,w57,w213],[w148,w144,w8,w3,w17,w57,w213],[w144,w6,w3,w17,w57,w213],[w7,w144,w8,w3,w17,w57,w213],[w7,w144,w3,w17,w57,w213],[w144,w8,w3,w17,w57,w213,w185],[w144,w8,w3,w17,w57,w213,w329],[w214,w144,w8,w3,w17,w57,w213],[w146,w144,w8,w3,w57,w213],[w146,w144,w8,w3,w57],[w144,w8,w217,w3,w17,w57],[w164,w234,w144,w8,w3,w17,w57],[w148,w164,w218,w8,w3,w17,w57],[w164,w218,w8,w3,w17,w57,w191],[w7,w164,w218,w144,w3,w17,w57],[w164,w188,w8,w190,w3,w17,w57],[w148,w164,w8,w190,w3,w17,w57],[w164,w144,w6,w190,w3,w17,w57],[w164,w144,w8,w219,w3,w17,w57],[w330,w164,w144,w8,w3,w17,w57],[w331,w144,w8,w3,w17,w57],[w164,w144,w8,w165,w3,w17,w57],[w164,w144,w8,w3,w17,w57,w222],[w223,w166,w164,w3,w17,w57],[w223,w148,w164,w8,w3,w17,w57],[w223,w164,w144,w6,w3,w17,w57],[w164,w144,w153,w8,w3,w17,w57],[w166,w164,w188,w8,w3,w17,w57],[w166,w148,w164,w8,w3,w17,w57],[w166,w164,w8,w3,w17,w57,w191],[w332,w166,w164,w8,w3,w17,w57],[w7,w166,w164,w144,w3,w17,w57],[w166,w164,w144,w3,w17,w57,w185]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 238) (nx := stop_x_5) (decHints stop_P 279 [2157453048523982272,14304010746791403728,13021098718330772484,14800585580923308724,16180538321691324459,12982517952670513221,1059964397352302178,383860460256693936,17295862438139772592,15784473320947310807,342010916996776155,18338392025518001584,4976278939228242011,4496772761619157078,7301659133981299167,13143099840153413567,6875045957349979460,17756203194843359923,5072389410959644375,16933628256659465663,16138647843551662127,9507208777247190048,594194311429445135,6124905328246006772,1227863393869100251,6144582136903328047,13740787394509754671,17320474808091086525,6188214463857095697,83]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 : List (List Nat) := [[w144,w8,w3,w296,w17,w57],[w148,w164,w144,w8,w3,w17,w160],[w164,w144,w8,w3,w17,w160],[w155,w148,w164,w8,w3,w17,w57],[w148,w164,w8,w156,w3,w17,w57],[w176,w148,w164,w8,w3,w17,w57],[w148,w164,w192,w8,w3,w17,w57],[w148,w164,w8,w3,w17,w160],[w179,w164,w144,w8,w3,w57,w191],[w179,w164,w144,w8,w3,w57],[w144,w8,w220,w3,w17,w57],[w164,w144,w8,w226,w3,w17,w57],[w7,w164,w144,w6,w17,w57],[w144,w6,w220,w3,w17,w57],[w164,w144,w6,w226,w3,w17,w57],[w333,w164,w144,w6,w3,w17,w57],[w164,w144,w6,w3,w205,w57],[w164,w144,w6,w3,w17,w130],[w164,w144,w195,w8,w3,w17,w57],[w7,w164,w144,w195,w3,w17,w57],[w7,w164,w263,w144,w3,w17,w57],[w144,w334,w8,w3,w17,w57],[w164,w196,w144,w8,w3,w17,w57],[w227,w0,w6,w220,w17,w57,w197],[w0,w6,w3,w205,w228,w57,w197],[w157,w164,w0,w6,w17,w130,w197],[w164,w308,w8,w335,w3,w17,w57],[w148,w0,w8,w203,w17,w57,w197],[w179,w148,w0,w8,w3,w57,w197],[w148,w0,w8,w156,w289,w17,w57],[w176,w148,w0,w313,w3,w17,w57],[w176,w336,w148,w0,w3,w17,w57],[w176,w148,w0,w8,w289,w17,w57],[w136,w148,w0,w8,w17,w160,w197],[w148,w0,w8,w289,w17,w57,w160],[w148,w0,w8,w3,w249,w57,w197],[w295,w148,w0,w8,w289,w17,w57],[w0,w8,w3,w249,w57,w197],[w257,w0,w8,w3,w17,w57,w197],[w0,w337,w8,w3,w17,w57,w197],[w148,w0,w8,w289,w17,w57,w185],[w148,w0,w8,w338,w3,w17,w57],[w136,w148,w0,w313,w8,w17,w57],[w136,w336,w148,w0,w8,w17,w57],[w179,w144,w0,w6,w3,w57,w197],[w7,w144,w0,w203,w17,w57,w197],[w179,w7,w144,w0,w3,w57,w197],[w179,w0,w6,w3,w57,w197]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 238) (nx := stop_x_5) (decHints stop_P 264 [1011268558575764736,17868523005022241551,1004618283438965295,17753106103015438018,6845516447745589171,13542330874192668918,6245202658442604768,16995436420420486502,15780871506919580640,16961697515764037344,1058874691020381168,7980130113155919542,18154251835632839430,17358821141434448959,1037066977932273208,27268901360428779,16172057835313284083,12926600995131389424,16169753409085244212,17415576710038680755,13213345763784877624,12343025290403907511,16147006208919767979,4273917168832463280,1216054892457901141,5425565808135768432,2182913987291942716,1262230299]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 : List (List Nat) := [[w7,w0,w203,w17,w57,w197],[w179,w7,w0,w3,w57,w197],[w232,w0,w8,w3,w17,w57,w191],[w0,w313,w8,w203,w3,w17,w57],[w179,w0,w313,w8,w3,w57],[w179,w0,w8,w289,w3,w57],[w179,w0,w8,w231,w3,w57,w197],[w0,w339,w8,w3,w17,w57,w197],[w7,w196,w0,w3,w17,w57,w197],[w7,w144,w0,w246,w17,w57,w197],[w340,w7,w144,w3,w17,w57],[w7,w0,w339,w3,w17,w57,w197],[w341,w7,w144,w3,w17,w57],[w7,w144,w0,w3,w17,w57,w342],[w252,w0,w8,w3,w17,w57,w197],[w196,w0,w343,w8,w3,w17,w57],[w196,w0,w8,w289,w3,w17,w57],[w344,w196,w0,w8,w3,w17,w57],[w340,w144,w8,w135,w3,w17,w57],[w136,w340,w144,w8,w3,w17,w57],[w345,w144,w0,w8,w3,w17,w57],[w0,w313,w8,w3,w346,w17,w57],[w144,w0,w8,w3,w347,w17,w57],[w144,w8,w3,w348,w57],[w349,w144,w0,w8,w3,w17,w57],[w234,w0,w8,w3,w17,w57,w191],[w136,w234,w144,w0,w8,w17,w57],[w148,w0,w8,w350,w3,w17,w57],[w176,w148,w218,w0,w3,w17,w57],[w218,w0,w8,w3,w17,w57,w160],[w295,w218,w0,w8,w3,w17,w57],[w136,w148,w218,w0,w8,w17,w57],[w351,w0,w8,w3,w17,w57,w191],[w7,w218,w0,w3,w17,w57,w191],[w218,w0,w8,w203,w3,w17,w57],[w179,w218,w0,w8,w3,w57,w191],[w179,w218,w0,w8,w3,w57],[w144,w0,w8,w3,w352,w17,w57],[w218,w0,w8,w3,w346,w17,w57],[w188,w0,w190,w3,w17,w57,w185],[w188,w0,w8,w3,w17,w57,w309],[w148,w0,w156,w190,w3,w17,w57],[w148,w192,w0,w190,w3,w17,w57],[w148,w0,w190,w3,w17,w57,w185],[w148,w0,w8,w219,w17,w57],[w148,w0,w8,w3,w17,w57,w309],[w330,w148,w0,w8,w3,w17,w57],[w136,w148,w0,w8,w190,w17,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 238) (nx := stop_x_5) (decHints stop_P 202 [4950781864519093019,17849330870985112606,5438956693139168088,13020966197271378612,1441287121697196276,1225001149152825600,13898333853504772275,2394825597027348736,3772666017433604443,14219469534801507764,18283158669394400227,10045543470401179525,3521626615073476831,5446532412511031905,1030105279916979381,10763620788765110735,356052592110855152,6643145400750456383,17578661349355437875,3605007718051611557,3]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 : List (List Nat) := [[w144,w0,w6,w3,w17,w57,w309],[w136,w144,w0,w6,w190,w17,w57],[w144,w0,w190,w3,w17,w57,w240],[w7,w144,w0,w219,w17,w57],[w330,w7,w144,w0,w3,w17,w57],[w144,w0,w219,w3,w17,w57,w185],[w144,w0,w190,w246,w3,w17,w57],[w144,w0,w8,w3,w17,w57,w237],[w136,w144,w0,w8,w219,w17,w57],[w144,w0,w8,w3,w17,w57,w224],[w196,w144,w0,w8,w3,w17,w57],[w144,w0,w8,w238,w3,w17,w57],[w239,w144,w0,w8,w3,w57],[w144,w0,w8,w353,w3,w17,w57],[w148,w0,w8,w190,w3,w17,w57],[w166,w0,w165,w3,w17,w57],[w176,w144,w0,w165,w3,w17,w57],[w7,w144,w0,w165,w17,w57],[w144,w0,w8,w3,w17,w57,w167],[w242,w144,w0,w8,w3,w17,w57],[w136,w144,w0,w8,w165,w17,w57],[w166,w0,w3,w17,w57,w222],[w148,w0,w8,w3,w17,w57,w222],[w144,w0,w6,w3,w17,w57,w222],[w7,w144,w0,w3,w17,w57,w222],[w144,w0,w8,w172,w3,w17,w57],[w173,w144,w0,w8,w3,w57,w222],[w173,w144,w0,w8,w3,w57],[w223,w0,w153,w3,w17,w57],[w223,w166,w0,w135,w3,w17,w57],[w136,w223,w166,w0,w3,w17,w57],[w223,w155,w148,w0,w3,w17,w57],[w176,w223,w148,w0,w3,w17,w57],[w136,w223,w148,w0,w8,w17,w57],[w136,w223,w144,w0,w6,w17,w57],[w223,w0,w195,w3,w17,w57],[w144,w0,w8,w3,w243,w17,w57],[w148,w144,w0,w153,w8,w17,w57],[w148,w0,w153,w8,w17,w57],[w0,w153,w8,w3,w17,w57,w191],[w332,w0,w153,w8,w3,w17,w57],[w244,w144,w0,w8,w3,w17,w57],[w144,w0,w153,w3,w17,w57,w185],[w144,w0,w153,w8,w135,w17,w57],[w166,w0,w8,w3,w17,w57,w184],[w166,w188,w0,w3,w17,w57,w185],[w166,w144,w0,w156,w3,w17,w57],[w176,w148,w0,w8,w3,w17,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 238) (nx := stop_x_5) (decHints stop_P 279 [14738262292652171,17577835438832569439,1372013697329725579,6845553902344230400,6685469753747002379,11115410609016096911,17481018910819082014,17359574407304253765,15856628935598737832,1216000757322432788,10365879692906041189,2383232277434985915,6132944965490373818,17726971952933982687,14479951726444796722,12327792498418409489,5452639851744245163,1455214270260886879,10311470862666963246,17961191713031657755,14595908663957975525,1208948818444362224,1446009286660004110,1807333237837422475,1006995497938819358,18401667441098725715,16073406233751707468,17784593009662489904,16248130144901989186,49]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_7 : List (List Nat) := [[w166,w148,w0,w156,w3,w17,w57],[w166,w0,w156,w3,w17,w57],[w166,w0,w8,w3,w17,w57,w160],[w295,w166,w0,w8,w3,w17,w57],[w166,w148,w0,w3,w17,w57,w185],[w136,w166,w148,w0,w8,w17,w57],[w201,w166,w144,w0,w3,w17,w57],[w179,w166,w144,w0,w8,w3,w57],[w7,w166,w0,w3,w17,w57,w191],[w166,w0,w3,w17,w57,w191,w185],[w201,w166,w0,w3,w17,w57,w191],[w201,w166,w0,w3,w17,w57],[w166,w0,w8,w203,w3,w17,w57],[w179,w166,w0,w8,w3,w57,w191],[w179,w166,w0,w8,w3,w57],[w166,w0,w8,w245,w3,w17,w57],[w332,w7,w166,w0,w3,w17,w57],[w332,w166,w0,w3,w17,w57,w185],[w157,w166,w144,w0,w3,w17,w57],[w144,w0,w354,w3,w17,w57,w185],[w166,w255,w144,w3,w17,w57,w185],[w166,w355,w144,w3,w17,w57,w185],[w166,w144,w0,w246,w3,w17,w57],[w144,w0,w8,w3,w356,w17,w57],[w166,w0,w8,w3,w346,w17,w57],[w144,w0,w8,w3,w17,w184,w185],[w187,w144,w0,w8,w3,w57,w184],[w187,w144,w0,w8,w3,w57],[w201,w188,w0,w8,w3,w17,w57],[w179,w188,w0,w8,w3,w57,w191],[w179,w188,w0,w8,w3,w57],[w292,w144,w0,w8,w3,w17,w57],[w196,w188,w0,w8,w3,w17,w57],[w148,w0,w8,w226,w3,w17,w57],[w155,w144,w0,w156,w3,w17,w57],[w247,w144,w0,w8,w3,w17,w57],[w176,w192,w144,w0,w3,w17,w57],[w295,w144,w0,w8,w3,w17,w160],[w148,w0,w8,w3,w17,w160,w191],[w136,w148,w144,w0,w8,w17,w160],[w144,w0,w8,w3,w17,w160,w191],[w144,w0,w8,w3,w17,w160,w185],[w148,w144,w0,w8,w203,w17,w57],[w148,w144,w0,w8,w3,w249,w57],[w295,w144,w258,w8,w3,w17,w57],[w295,w144,w0,w8,w203,w17,w57],[w295,w144,w0,w8,w3,w249,w57],[w144,w0,w8,w3,w249,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7 : LevelN true stop_T 6 stop_d_6_7 := levelStep_fast (nl := 238) (nx := stop_x_5) (decHints stop_P 198 [4905749941857511673,2517603401053324607,5660981800264027791,18015712748355248018,12992819895202350328,6907134612149127965,5732876506585363535,13453577320829072459,5570859606266999012,17582863585154647115,9003824951522825225,12349128237322932239,305231285511580342,12370098134295887631,1169876413011675979,5978054653299864288,850939467988404687,13736192575041281,7837959674733513423,4352260907008416463,4]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_8 : List (List Nat) := [[w179,w148,w144,w0,w8,w3,w57],[w148,w250,w8,w3,w17,w57,w191],[w201,w148,w0,w8,w3,w17,w57],[w148,w0,w8,w203,w17,w57,w191],[w148,w0,w8,w203,w17,w57],[w179,w148,w0,w8,w3,w57,w191],[w179,w148,w0,w8,w3,w57],[w148,w0,w8,w357,w3,w17,w57],[w257,w144,w0,w8,w3,w17,w57],[w144,w0,w337,w8,w3,w17,w57],[w148,w196,w0,w8,w3,w17,w57],[w155,w148,w0,w156,w3,w17,w57],[w155,w0,w156,w3,w17,w57],[w155,w0,w8,w3,w17,w57,w160],[w295,w155,w0,w8,w3,w17,w57],[w155,w148,w0,w3,w17,w57,w185],[w136,w155,w148,w0,w8,w17,w57],[w176,w148,w0,w156,w3,w17,w57],[w148,w0,w8,w3,w17,w57,w253],[w247,w148,w0,w8,w3,w17,w57],[w136,w148,w0,w8,w156,w17,w57],[w148,w0,w8,w156,w3,w17,w57],[w176,w148,w0,w8,w219,w17,w57],[w148,w0,w8,w3,w17,w57,w224],[w358,w148,w0,w8,w3,w17,w57],[w176,w148,w192,w0,w3,w17,w57],[w176,w148,w0,w3,w17,w57,w185],[w136,w176,w148,w0,w8,w17,w57],[w192,w0,w8,w3,w17,w57,w160],[w295,w192,w0,w8,w3,w17,w57],[w136,w148,w192,w0,w8,w17,w57],[w295,w148,w0,w8,w3,w17,w160],[w148,w0,w8,w3,w17,w160,w185],[w359,w148,w0,w8,w3,w17,w57],[w136,w148,w0,w8,w17,w160],[w225,w148,w0,w8,w17,w57,w160],[w295,w148,w258,w8,w3,w17,w57],[w148,w0,w8,w254,w3,w17,w57],[w295,w148,w0,w8,w203,w17,w57],[w295,w148,w0,w8,w3,w249,w57],[w148,w0,w8,w3,w249,w57],[w257,w148,w0,w8,w3,w17,w57],[w148,w0,w337,w8,w3,w17,w57],[w148,w255,w8,w3,w17,w57,w185],[w148,w255,w8,w3,w17,w57],[w144,w250,w6,w3,w17,w57,w191],[w7,w144,w250,w3,w17,w57,w191],[w144,w250,w8,w3,w17,w57,w309]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_8 : LevelN true stop_T 6 stop_d_6_8 := levelStep_fast (nl := 238) (nx := stop_x_5) (decHints stop_P 231 [17730054967243554927,71205201356108012,14932918081505067599,13453579155044028270,12370047583861257396,922971855489219686,8002493356760232351,12969838721201028753,11498940951829256377,5112270808871273906,15633605580214105264,3521543646831654640,374044377596517125,155090783882900127,3023166454266715936,896743003391058937,8205397381944308227,3460170178754461489,17633174914213900767,17318295838310467613,8015847687717285686,25723134407629300,8026242331273266719,10117882345588760423,8887561849645523535,8022327236062469948,16412918599982834629,17712791407874873841,9358300943230295881,17357024655386727896,14322852788141336605,12]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_9 : List (List Nat) := [[w201,w144,w250,w8,w3,w17,w57],[w144,w250,w8,w203,w3,w17,w57],[w295,w144,w250,w8,w3,w17,w57],[w179,w144,w250,w8,w3,w57,w191],[w179,w144,w250,w8,w3,w57],[w260,w144,w0,w8,w3,w17,w57],[w7,w144,w0,w6,w17,w57,w191],[w201,w144,w0,w6,w3,w17,w57],[w179,w144,w0,w6,w8,w3,w57],[w27,w144,w6,w3,w17,w57,w191],[w144,w0,w6,w3,w205,w57,w191],[w144,w0,w6,w3,w17,w191,w130],[w144,w0,w6,w3,w17,w57,w360],[w260,w144,w0,w6,w3,w17,w57],[w179,w144,w0,w6,w3,w57,w191],[w179,w144,w0,w6,w3,w57],[w0,w195,w8,w3,w17,w57,w191],[w7,w144,w0,w8,w203,w17,w57],[w7,w0,w195,w3,w17,w57,w191],[w7,w263,w0,w3,w17,w57,w191],[w7,w144,w0,w203,w17,w57,w191],[w7,w144,w0,w203,w17,w57],[w179,w7,w144,w0,w3,w57,w191],[w179,w7,w144,w0,w3,w57],[w196,w0,w8,w3,w17,w57,w191],[w179,w144,w0,w361,w8,w3,w57],[w239,w144,w0,w8,w3,w57,w191],[w144,w0,w174,w8,w3,w17,w57],[w179,w144,w0,w8,w203,w3,w57],[w144,w0,w8,w3,w249,w57,w191],[w295,w179,w144,w0,w8,w3,w57],[w251,w179,w144,w8,w3,w57,w191],[w362,w179,w144,w8,w3,w57,w191],[w251,w179,w144,w8,w3,w57],[w362,w179,w144,w8,w3,w57],[w179,w144,w0,w8,w231,w3,w57],[w179,w144,w0,w8,w3,w57,w191],[w179,w144,w0,w8,w3,w57],[w332,w0,w195,w8,w3,w17,w57],[w332,w7,w0,w195,w3,w17,w57],[w332,w196,w0,w8,w3,w17,w57],[w144,w0,w226,w3,w17,w57,w185],[w144,w0,w8,w3,w17,w57,w360],[w136,w144,w0,w8,w226,w17,w57],[w144,w0,w6,w17,w57,w240],[w157,w144,w0,w6,w17,w57],[w196,w144,w0,w6,w3,w17,w57],[w255,w144,w6,w3,w17,w57,w185]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_9 : LevelN true stop_T 6 stop_d_6_9 := levelStep_fast (nl := 238) (nx := stop_x_5) (decHints stop_P 309 [757132352388183216,5408377535304985792,11094792635084155723,232057691551694864,15572878916569368307,4884207533093414069,7151076978059686107,10417353201242847737,10016937272273319695,10511268437216173920,17762468002646843232,4331983291047190473,1025819009589354254,17969138488017026847,17371766881561560056,47320724511422749,12940972445161987980,7610804051362201093,14157975885575344031,13021119006206485443,17363855987144682164,14960954640840413200,7351839103110245580,7687898151909929183,7052543878769322766,1005400401750819071,12339410331961157267,7690659685877022111,4883700568148981419,8094657461932296977,4674752427265165568,13837222169110907280,17314947760822158336,299842449302]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_10 : List (List Nat) := [[w255,w144,w6,w3,w17,w57],[w27,w144,w226,w3,w17,w57],[w144,w0,w226,w3,w205,w57],[w144,w0,w226,w3,w17,w57,w130],[w144,w0,w226,w3,w17,w130],[w136,w144,w0,w6,w226,w17,w57],[w144,w0,w6,w3,w17,w57,w363],[w136,w333,w144,w0,w6,w17,w57],[w27,w144,w6,w3,w17,w57,w364],[w136,w27,w144,w6,w17,w57],[w144,w6,w3,w205,w365,w57],[w271,w144,w6,w3,w205,w57],[w136,w144,w0,w6,w205,w57],[w144,w0,w6,w3,w205,w57,w366],[w266,w144,w0,w6,w3,w17,w57],[w272,w144,w6,w3,w17,w57,w130],[w272,w144,w6,w3,w17,w57],[w136,w144,w0,w6,w17,w130],[w157,w144,w0,w6,w17,w57,w130],[w144,w0,w6,w3,w17,w130,w360],[w266,w144,w0,w6,w3,w17,w130],[w272,w144,w6,w3,w17,w130],[w267,w144,w6,w3,w17,w130],[w157,w144,w0,w6,w17,w130],[w367,w144,w0,w8,w3,w17,w57],[w144,w0,w195,w3,w17,w57,w185],[w368,w144,w0,w8,w3,w17,w57],[w369,w144,w0,w8,w3,w57],[w144,w0,w339,w8,w3,w17,w57],[w7,w196,w144,w0,w3,w17,w57],[w7,w255,w144,w3,w17,w57],[w7,w144,w0,w246,w17,w57],[w7,w144,w0,w3,w17,w57,w275],[w370,w0,w195,w3,w17,w57],[w157,w144,w0,w195,w3,w17,w57],[w367,w7,w144,w0,w3,w17,w57],[w7,w144,w0,w3,w17,w57,w224],[w176,w144,w0,w3,w17,w57,w240],[w7,w144,w0,w3,w371,w57],[w7,w144,w0,w3,w17,w57,w372],[w7,w144,w0,w3,w373,w57],[w7,w368,w144,w0,w3,w17,w57],[w7,w374,w144,w3,w17,w57],[w369,w7,w144,w0,w3,w57],[w7,w144,w0,w339,w3,w17,w57],[w7,w274,w144,w3,w17,w57],[w196,w255,w144,w8,w3,w17,w57],[w355,w196,w144,w8,w3,w17,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_10 : LevelN true stop_T 6 stop_d_6_10 := levelStep_fast (nl := 238) (nx := stop_x_5) (decHints stop_P 468 [12030760267343219595,16357918870872296331,10055231750445665792,12902234089793124531,3700889702059882287,14119773253135515583,356597695370952843,5706534837980205811,3418358503818194944,11664147712376026872,3393146294635638,950505618940102491,3110744619999851248,15488636583980218931,3797491121843790521,1024866016950399923,13142263147435079988,3101998222318185282,3110593292290435852,16083364651885748915,11664057431379282593,12636409558823385276,39277856211646644,16200562627241324683,54057175385953264,1009018251272728799,12685692231524441865,13736506150472319805,12914406157752206084,3459667966047432756,17712660864120872206,18259649979330806,16999697367763627824,16162044648117235936,17384139813076793202,16144291992706159629,13065704666590547472,1225343048581800626,305683021648945411,1259583838859034747,4718348855879275616,14262922079128720401,1446017280255398209,16252139415567941377,1347749541229302448,10571107216080777488,1013422127203429188,2162036448348397827,555267232388878411]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_11 : List (List Nat) := [[w252,w144,w0,w8,w3,w17,w57],[w144,w8,w3,w149,w57,w185],[w255,w144,w8,w246,w3,w17,w57],[w144,w8,w3,w149,w57],[w144,w0,w8,w3,w375,w17,w57],[w144,w8,w3,w376,w57],[w286,w7,w0,w246,w17,w57],[w0,w8,w3,w377,w57,w197],[w0,w6,w3,w149,w57,w185,w197],[w378,w0,w6,w17,w57,w197],[w0,w6,w3,w149,w57,w197],[w269,w27,w0,w6,w3,w57,w197],[w269,w0,w6,w3,w57,w197],[w0,w6,w3,w205,w379,w57],[w0,w6,w3,w205,w57,w380,w197],[w136,w271,w0,w6,w205,w57,w197],[w381,w136,w0,w6,w205,w57,w197],[w136,w0,w6,w205,w57,w366,w197],[w0,w6,w3,w205,w382,w57],[w378,w0,w6,w17,w57,w130,w197],[w0,w6,w3,w152,w57,w130,w197],[w136,w272,w0,w6,w17,w130,w197],[w157,w272,w0,w6,w17,w57,w197],[w0,w6,w3,w152,w57,w197],[w157,w131,w0,w17,w130,w197],[w378,w0,w6,w17,w130,w197],[w0,w6,w3,w152,w130,w197],[w157,w272,w0,w6,w17,w130,w197],[w383,w0,w6,w3,w130,w197],[w0,w6,w3,w17,w130,w384],[w385,w0,w6,w17,w130,w197],[w0,w278,w6,w3,w17,w130],[w157,w267,w0,w6,w17,w130,w197],[w157,w0,w273,w6,w17,w130,w197],[w157,w274,w0,w6,w17,w130,w197],[w7,w0,w3,w149,w57,w197],[w7,w386,w0,w246,w17,w57,w197],[w7,w0,w387,w246,w17,w57,w197],[w283,w7,w0,w3,w57,w197],[w7,w0,w388,w17,w57,w197],[w7,w0,w3,w182,w57,w197],[w7,w0,w233,w17,w57,w197],[w0,w8,w246,w3,w149,w57,w197],[w0,w8,w289,w3,w149,w57,w185],[w255,w308,w8,w3,w17,w57,w185],[w0,w8,w177,w3,w149,w57,w197],[w277,w0,w8,w3,w149,w57,w197],[w166,w0,w343,w3,w17,w57,w185]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_11 : LevelN true stop_T 6 stop_d_6_11 := levelStep_fast (nl := 238) (nx := stop_x_5) (decHints stop_P 390 [4895587932697129216,16432220732761839519,10013144439661472560,12624481756041622571,2390040461762966536,17522118656972587487,12982562069653695398,6044592848772444994,7196806291107131871,12972546021944451102,12877115914116415495,12889381103857235122,10028261831195265800,12926088737682255755,13578090153149772002,13021228911830414516,12747767794304856290,13118587944517808866,1958550563803841202,17857536314240458779,16643240371169799082,12878237516598196288,3903234992104995000,12745310207455465003,15218138336525499905,16382674015602355767,3110736862232066000,17778855631958781821,16162027101391991030,13668454616092639665,16148502748052786701,926844335723318480,1058362086301690670,8105648227071618027,8912521339398570463,10030837843195862512,3103741080113320625,4612498231131118468,16073675930144452832,13020384471709456561,10055123014494974385,13969965585223925556,7702704820]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_12 : List (List Nat) := [[w0,w8,w246,w3,w389,w57,w197],[w292,w0,w8,w289,w3,w17,w57],[w308,w0,w335,w3,w17,w57,w185],[w308,w0,w8,w3,w17,w57,w390],[w391,w308,w0,w8,w3,w17,w57],[w187,w0,w8,w289,w3,w57],[w392,w308,w0,w8,w3,w17,w57],[w393,w308,w0,w8,w3,w57,w394],[w393,w308,w0,w8,w3,w57]]
set_option maxHeartbeats 0 in
theorem stop_l_6_12 : LevelN true stop_T 6 stop_d_6_12 := levelStep_fast (nl := 238) (nx := stop_x_5) (decHints stop_P 41 [12703471886887040139,8911282517220126954,5434356748807680016,7366951843466619678,15420]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := (((stop_d_6_0 ++ (stop_d_6_1 ++ stop_d_6_2)) ++ (stop_d_6_3 ++ (stop_d_6_4 ++ stop_d_6_5))) ++ ((stop_d_6_6 ++ (stop_d_6_7 ++ stop_d_6_8)) ++ ((stop_d_6_9 ++ stop_d_6_10) ++ (stop_d_6_11 ++ stop_d_6_12))))
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 (LevelN_append stop_l_6_1 stop_l_6_2)) (LevelN_append stop_l_6_3 (LevelN_append stop_l_6_4 stop_l_6_5))) (LevelN_append (LevelN_append stop_l_6_6 (LevelN_append stop_l_6_7 stop_l_6_8)) (LevelN_append (LevelN_append stop_l_6_9 stop_l_6_10) (LevelN_append stop_l_6_11 stop_l_6_12))))
def stop_x_6 := toC16 stop_d_6
set_option maxHeartbeats 0 in
theorem stop_n_6 : 585 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w60,w144,w0,w8,w3,w17,w57],[w395,w0,w8,w3,w17,w57],[w148,w20,w0,w8,w3,w17,w57],[w7,w20,w144,w0,w3,w17,w57],[w0,w8,w3,w396,w17,w57,w197],[w0,w6,w282,w3,w17,w57],[w7,w0,w31,w17,w57,w197],[w7,w0,w282,w3,w17,w57,w197],[w7,w0,w282,w3,w17,w57],[w0,w8,w397,w3,w17,w57],[w398,w0,w8,w3,w17,w57,w197],[w0,w8,w3,w17,w57,w399,w197],[w398,w0,w8,w282,w3,w17,w57],[w398,w0,w8,w3,w17,w57],[w0,w8,w282,w3,w17,w57,w399],[w308,w8,w4,w3,w17,w57],[w0,w8,w400,w3,w17,w57],[w0,w8,w3,w17,w57,w401,w197],[w0,w8,w22,w3,w17,w57,w288,w197],[w144,w0,w8,w22,w3,w17,w57],[w286,w0,w8,w22,w3,w17,w57],[w7,w0,w22,w17,w57,w197],[w0,w8,w22,w3,w17,w57,w209,w197],[w0,w8,w3,w17,w57,w209,w197],[w402,w0,w8,w22,w3,w17,w57,w197],[w402,w0,w8,w3,w17,w57,w197],[w136,w0,w8,w22,w17,w57,w197],[w29,w0,w6,w3,w17,w57,w288,w197],[w29,w0,w8,w284,w3,w17,w57,w197],[w285,w29,w0,w8,w3,w57,w197],[w144,w0,w8,w3,w17,w57,w288],[w286,w0,w8,w3,w17,w57,w288],[w0,w6,w3,w17,w57,w288,w197],[w7,w0,w3,w17,w57,w288,w197],[w0,w8,w284,w3,w17,w57,w197],[w0,w8,w289,w3,w17,w57,w288],[w290,w0,w8,w3,w17,w57,w288],[w285,w0,w8,w3,w57,w288,w197],[w285,w0,w8,w3,w57,w197],[w0,w8,w403,w3,w17,w57,w197],[w404,w0,w6,w3,w17,w57,w197],[w0,w8,w165,w3,w17,w57,w197],[w0,w8,w3,w17,w57,w222,w197],[w223,w0,w8,w135,w3,w17,w57,w197],[w7,w0,w405,w3,w17,w57,w197],[w0,w8,w405,w135,w3,w17,w57,w197],[w136,w0,w8,w405,w3,w17,w57,w197],[w29,w148,w0,w8,w3,w17,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 585) (nx := stop_x_6) (decHints stop_P 1075 [2163510542220661905,16144000588930126858,10367393365242811413,41339205682877792,1007001253596729593,656972757597591924,1598218083204338014,80505923852045812,1288140913553309982,10030513648641854283,792699037157621936,8097437601490319072,554844482582127328,1481998755774010110,9080968143602749699,4614783656582453569,1512656506627022878,157073298551739185,1491892900074639697,8905790210651346272,12889438025110389264,122076900284031137,10668448853704947262,1153840940605038608,34788244537824656,10943913909849817601,16183605791210175355,16150383389677883535,80506465529475506,2373877607573862734,664196480378200848,269055527194853934,16182439780601239550,5395383340282116919,73780646171384672,17501017954761526033,2387226669484322864,17314335312473892320,12835298384685695296,17316024161831045972,8076045102243054064,4733316513439549200,3314931904546110224,4270603282517344497,1963595515249668528,1945591330157081616,121843549716197600,12706437964152970094,4288819990935325457,17661816034589520304,1492011997512971587,12682623497170601696,5382662670036974344,12333999606869568299,12878801465435433771,13020665961977787578,153166070177659578,4963004370359816720,13787299368658757344,13063572587677784049,12974294068296540244,16145599252168684859,14433028416370049461,13308279787278622564,13115042873226867896,12804033851214292097,1288140913498513431,1162738274024901451,17637615136600359442,13669745223654182915,13280102515537218996,11821371822523054951,2013870662953383963,4950217626723076623,1057022427572939596,5452499240425835339,1957857417495923540,3119775506764606379,13022580171514530731,4950221384978247924,3107003442250694447,3144907496699702046,1995181361778608939,16146729236836013408,13153857885283682481,16357918869803469576,505002461095472640,6996794707527054340,1154893066849158741,135514885887597724,12971497507135823947,9346899007592776113,1153732480565622117,90506510244779200,1947266324451352833,85587846029697281,10579679055706259731,17438568903616455904,4468615231376723857]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w29,w144,w0,w6,w3,w17,w57],[w29,w7,w144,w0,w3,w17,w57],[w29,w0,w8,w406,w3,w17,w57],[w286,w29,w7,w0,w3,w17,w57],[w136,w29,w0,w6,w17,w57,w197],[w29,w0,w8,w3,w407,w17,w57,w197],[w0,w8,w3,w407,w17,w57,w197],[w29,w308,w8,w3,w17,w57],[w0,w408,w8,w3,w17,w57],[w7,w0,w409,w3,w17,w57],[w0,w8,w410,w3,w17,w57],[w0,w8,w3,w411,w57,w197],[w0,w8,w3,w17,w124,w185,w197],[w412,w0,w8,w3,w57,w197],[w0,w8,w3,w17,w57,w413],[w414,w0,w8,w3,w17,w57],[w415,w0,w8,w3,w17,w185,w197],[w148,w30,w0,w8,w17,w57],[w0,w8,w3,w17,w57,w184,w197],[w188,w0,w8,w3,w17,w57,w185,w197],[w188,w0,w8,w293,w3,w17,w57],[w183,w188,w0,w8,w3,w17,w57],[w148,w188,w0,w8,w17,w57],[w188,w0,w8,w3,w17,w57,w184],[w188,w112,w8,w3,w17,w57],[w164,w188,w8,w3,w17,w57],[w188,w0,w8,w3,w17,w57,w185],[w30,w0,w8,w406,w17,w57],[w30,w8,w3,w154,w57,w197],[w386,w0,w8,w3,w17,w57,w185,w197],[w30,w255,w8,w3,w17,w57,w185,w197],[w416,w0,w8,w3,w17,w57,w197],[w0,w8,w3,w17,w417,w185,w197],[w0,w313,w8,w3,w17,w57,w417,w197],[w0,w418,w8,w3,w17,w185,w197],[w0,w8,w3,w17,w57,w301,w197],[w0,w299,w8,w3,w17,w57,w185,w197],[w112,w299,w8,w3,w17,w57],[w0,w299,w8,w419,w3,w17,w57],[w300,w0,w299,w8,w3,w17,w57],[w0,w299,w8,w3,w17,w57,w301],[w0,w299,w8,w3,w17,w57,w185],[w15,w8,w3,w154,w57,w197],[w0,w420,w8,w3,w17,w57,w197],[w15,w255,w8,w3,w17,w57,w197],[w0,w8,w421,w3,w17,w57,w197],[w0,w8,w303,w3,w154,w57,w197],[w112,w144,w8,w303,w3,w17,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 585) (nx := stop_x_6) (decHints stop_P 1151 [2163569758209846923,12817397569327509643,16153875164502700040,77089377037119506,1011621151661633806,2162771617139151477,1010179610854641162,4751561570735415313,121601854325186625,1954006005453813262,18303104702511890871,16234151821938349572,4751860698798203168,1153238203168323505,2346792198077559075,664619730178454273,18305297666793866107,5839489840070015745,10449193401497149521,265729833269501972,86431852617875854,18304059452808319806,18302966512482604570,5421772877765957120,1233434459240512224,12345962373793993184,12673317897442996192,18302947405207065953,4468153674058061312,17151490104106180950,3314957789762216011,2178398753830088194,4265950419700727776,12991479430741342944,6348774021657205572,75999382966573910,1160555500008088654,1015211947040387379,6251860232427126800,17322346563610333685,10377153428294140880,3545180720633767254,3715772143969579569,76001696686880895,4275388521135534864,1374462244275871984,1157442841726813461,6045221445238395328,145158625652835253,2440968647380964338,3527713651619136000,14268879228284910863,1152954448068629432,2188784814550548992,2191811498500555264,6043944911801159648,136812571289148447,2593263079085172350,3166541746780704287,7926900428189797872,16188435358794804739,6004271706144956462,17440750316061328309,1382919572644487409,1982742727260901344,12540975758681682144,325978079243489718,16159724986495710385,1969394514131813559,338579301467888384,16186413013297660942,13131935426204615861,16145567451733910913,134848616821219344,1504226425304085527,136935385304269330,4702395732028638430,14147290500067117377,1178888006447138245,456386388402913536,17481022443250471135,10531091898888700240,2453901106279347545,5273153442097865440,14408533889274470473,2598018493232972255,134848572989326048,16159010392218279437,16169424861454606415,388822564141904977,5409351353296094318,1432216013464535371,338860984946212866,6145081447335810305,16163706151237935360,17540963625927922000,6205400841363644531,3593925284351565925,3545210348147630128,8446339037986865]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w304,w0,w8,w3,w154,w57,w197],[w304,w112,w144,w8,w3,w17,w57],[w305,w0,w6,w8,w17,w57,w197],[w305,w0,w6,w17,w57,w197],[w290,w305,w0,w8,w17,w57],[w112,w144,w8,w3,w154,w57],[w144,w0,w8,w3,w154,w57],[w144,w8,w3,w154,w57,w197],[w144,w8,w3,w154,w57],[w286,w0,w8,w3,w154,w57],[w422,w8,w3,w154,w57,w197],[w0,w6,w8,w3,w154,w57,w197],[w0,w6,w3,w154,w57,w197],[w7,w0,w8,w3,w154,w57,w197],[w7,w0,w3,w154,w57,w197],[w0,w8,w3,w154,w307,w57,w197],[w0,w8,w3,w154,w57,w185,w197],[w0,w8,w289,w3,w154,w57],[w290,w0,w8,w3,w154,w57],[w423,w0,w8,w17,w57,w197],[w424,w8,w3,w17,w57,w197],[w112,w8,w3,w17,w57,w312],[w112,w144,w8,w190,w3,w17,w57],[w166,w112,w144,w8,w3,w17,w57],[w148,w112,w144,w8,w3,w17,w57],[w148,w112,w8,w3,w17,w57],[w112,w144,w8,w3,w17,w57,w191],[w112,w144,w8,w3,w17,w191],[w425,w112,w144,w8,w3,w17],[w112,w144,w6,w8,w3,w17,w57],[w112,w144,w6,w3,w17,w57],[w7,w112,w144,w8,w3,w17,w57],[w7,w112,w144,w3,w17,w57],[w112,w144,w8,w3,w17,w57,w185],[w112,w144,w8,w3,w17,w57],[w0,w8,w310,w3,w17,w57,w197],[w7,w112,w0,w6,w17,w57,w197],[w0,w6,w310,w3,w17,w57,w197],[w112,w0,w6,w3,w205,w57,w197],[w112,w0,w6,w3,w17,w130,w197],[w112,w308,w8,w3,w17,w57],[w207,w0,w8,w3,w17,w57,w197],[w7,w0,w6,w17,w57,w426,w197],[w427,w0,w6,w3,w17,w57,w197],[w311,w0,w6,w8,w3,w57,w197],[w0,w6,w8,w3,w17,w57,w312],[w0,w6,w3,w205,w57,w426,w197],[w0,w6,w3,w17,w426,w130,w197]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 585) (nx := stop_x_6) (decHints stop_P 1522 [16146303094078400480,14355662403108660,3593905916951605507,230212274123309824,4242596676167393328,10024456659825328899,9660219051982490419,1010142225410101727,16180135358288835467,448215790604509222,2368938348204396286,7485220010247581920,2306377638204346592,221538600185915104,16150154704148583998,15998568656680312936,438368353919250737,6222702551602683922,1563693766206271589,16166568072841289826,3459352089864832608,17463819058072846427,8150941912891588849,17947371191897288802,17780525768009252917,1215963036340248322,937312111573730824,18303281055276224849,16144596728702915338,1143935407030031667,16181747869089355024,604420580830306353,16146303094078103299,4085293055062634544,4468520099845638323,10304383527860700687,6931005240016309760,2163510542740786019,49854020606497585,1288139745473728259,451591832185345972,1287849027513594142,13078981179129331212,5212075396384690866,9585076363426948451,16146901135153376085,16154418880833910708,2585087288095954505,7196772137514700575,5755707345811146325,4062282177987937712,7102141855441812998,7305366443604706901,1955090452785987073,18304995447239875419,18302947405206775309,3675783795837101568,4548126761302616052,3845859407215792954,3616115883892666371,7547751711271564032,13417071516146754508,12746132492455452212,4057989125152903966,7346440490384038131,16573582115798728195,16171289633199635969,6980614717377756961,14698551991582335006,8932588602857229759,6980614743700433632,17508868073397424607,17511055236940292120,17574741634778198818,216455361034575733,10600893952966405635,3521921724977328433,7191234371082256591,14917617988102462963,14324986202930188033,1373861632335189500,2162262450108775939,1287863333557571075,15960009102925321,16615201751372598787,2234715633434428161,1098647414687932002,255360153383466654,2445982418809775678,16192111921940788832,6931041003202613311,797664229081604126,328482070665031966,17392340898540560131,16149451012675755912,7701367697237216963,17726181112814698526,18109220070372860151,1310284450319720277,216989160959771343,221543759201689632,16149458426592880190,7052693839118545055,721429588035559251,319914865637765390,436638077758595259,17522946518827428736,16209567343781806113,3665986231952683057,218533679457332144,12817397695002643978,13190527960462176946,18054696895122370786,13020155801710046099,12910460748539243316,337823711458178658,40391679543215886,3665983195606707072,832899862942976863,17779663019898176030,136865021607338053,7183487559331668000,3593993796264906584,15415898353211584768,122639930756188128,7711523692408250443,225139359621252096,2163481797346763952,13668497301734902667,13020949632317722035,12949173558090615635,1004385181544350899,17314948593650622470,288509660236996658,267466448578764214,15806528446572392667,449017884761656833,16335084214734850846,5416505628581964613,17488242349994552283,16572596691525381064,16162308567604079435,986534934809870769,30126619059159375,47860993279353055,2897216779694083]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w207,w0,w6,w3,w17,w57,w197],[w311,w0,w6,w3,w57,w197],[w0,w6,w3,w17,w57,w312,w197],[w0,w6,w3,w17,w57,w312],[w7,w0,w313,w3,w17,w57,w426,w197],[w7,w0,w8,w314,w17,w57,w197],[w311,w7,w0,w8,w3,w57,w197],[w7,w0,w8,w3,w17,w57,w312,w197],[w7,w0,w8,w3,w17,w57,w312],[w7,w0,w317,w3,w17,w57,w426,w197],[w7,w0,w314,w17,w57,w197],[w311,w7,w0,w3,w57,w197],[w7,w0,w3,w17,w57,w312,w197],[w7,w0,w3,w17,w57,w312],[w255,w8,w3,w17,w57,w426,w197],[w311,w0,w8,w3,w57,w185,w197],[w0,w8,w3,w17,w57,w312,w185,w197],[w0,w8,w3,w17,w57,w312,w185],[w0,w318,w8,w3,w17,w57,w197],[w427,w0,w8,w289,w3,w17,w57,w197],[w427,w0,w8,w289,w3,w17,w57],[w290,w427,w0,w8,w3,w17,w57],[w232,w0,w8,w3,w17,w57,w426,w197],[w428,w0,w8,w3,w17,w57,w197],[w0,w313,w8,w314,w3,w17,w57,w197],[w311,w0,w313,w8,w3,w57,w197],[w336,w0,w8,w314,w3,w17,w57,w197],[w311,w336,w0,w8,w3,w57,w197],[w0,w8,w429,w3,w17,w57],[w311,w0,w8,w289,w3,w57,w197],[w311,w0,w8,w289,w3,w57],[w0,w8,w3,w17,w57,w319],[w290,w311,w0,w8,w3,w57],[w344,w311,w0,w8,w3,w57,w197],[w210,w0,w8,w3,w17,w57,w197],[w0,w8,w3,w17,w57,w312,w322],[w316,w0,w8,w3,w17,w57,w312],[w210,w0,w8,w3,w17,w57,w312],[w210,w0,w8,w3,w17,w57],[w0,w8,w3,w17,w57,w312,w191],[w0,w8,w430,w3,w17,w57],[w0,w8,w245,w3,w17,w57,w197],[w332,w0,w6,w3,w17,w57,w197],[w332,w7,w0,w3,w17,w57,w197],[w128,w7,w0,w6,w17,w57,w197],[w431,w0,w6,w3,w17,w57,w197],[w128,w0,w6,w3,w205,w57,w197],[w128,w0,w6,w3,w17,w130,w197]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 585) (nx := stop_x_6) (decHints stop_P 1039 [3403584370527942624,10037199254901088356,987341364365472736,12983611898564837711,2296901004529720836,12745350901286318832,12951702558182605284,15842409544595229453,13131204270418813067,16569787578548616712,14461305625830995515,10044071717934513589,1709561152406557152,16186020065386553467,19620015961546305,12334801600021153093,229407276634164043,12759983074636495694,16147010026599199053,15356695415660830787,4927184497432453140,12682418119323491846,5363232665109097719,5755720120538357790,13014842052415095937,8881907924555823943,1245545304912955316,7233172840279708763,1288139745290866177,16147170569958279119,17312927966082106433,4632713422429020242,13453582359853925679,15798991517334025396,7307336990421429761,10331344272843084805,16180572020547751774,4470860844041456402,8580448534403290225,5406494251105525249,10234342720558287739,12722677437941921718,12682553436195588605,7302111839854265524,13669921305738412368,12683461579585049927,13066267092501700359,16481680034880600756,12746506681987870721,7517037713810615,12370063589871653963,13019988988970027776,16479879724823956234,16146003927991892657,16168298704598881635,6776427990616464061,12957941002503763019,4275851450099041466,12324379702245110709,15627679015755858143,12817354163001622019,13114761437293288701,555270640779672419,16158086447614544702,12326631476328641716,16162199999279553205,338579331448964273,16169424600701356862,7052673310468546639,1157675909353027131,6639697892931290560,90664646585180224,456389474064731664,15801782056708479771,3581558449710044623,456376617943282144,1009386997974102718,18289061976765850550,16168964681490223084,1947241716624613551,7196824446124641794,16210176832734313243,4467908451017691152,647960984540955987,6151940945240962123,12919429516104941062,16180141216180864184,1951149597658066996,220114949088608577,3479890543178023195,16397048448083308592,7544761788338834176,224626603634241675,12910495405567770851,5418079610878419636,3326814540151008075,12695704387543124736,3315498905455570948,7262450435]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[w432,w0,w8,w3,w17,w57],[w327,w0,w6,w8,w17,w57,w197],[w327,w0,w6,w17,w57,w197],[w433,w0,w8,w3,w17,w57],[w0,w212,w6,w8,w3,w17,w57],[w0,w212,w6,w3,w17,w57],[w7,w0,w212,w8,w3,w17,w57],[w7,w0,w212,w3,w17,w57],[w0,w212,w8,w3,w17,w57,w185],[w164,w144,w8,w190,w3,w17,w57,w197],[w164,w144,w313,w8,w3,w17,w57],[w336,w164,w144,w8,w3,w17,w57],[w144,w8,w3,w17,w57,w213],[w164,w218,w144,w8,w3,w17,w57],[w164,w144,w8,w190,w3,w17,w57],[w223,w164,w144,w8,w3,w17,w57],[w166,w164,w144,w8,w3,w17,w57],[w164,w188,w144,w8,w3,w17,w57],[w148,w164,w144,w8,w3,w17,w57],[w148,w164,w8,w3,w17,w57],[w164,w144,w8,w3,w17,w57,w191],[w332,w164,w144,w8,w3,w17,w57],[w164,w144,w6,w8,w3,w17,w57],[w164,w144,w6,w3,w17,w57],[w7,w164,w144,w8,w3,w17,w57],[w7,w164,w144,w3,w17,w57],[w164,w144,w8,w3,w17,w57,w185],[w0,w8,w220,w3,w17,w57,w197],[w7,w164,w0,w6,w17,w57,w197],[w0,w6,w220,w3,w17,w57,w197],[w164,w0,w6,w3,w205,w57,w197],[w164,w0,w6,w3,w17,w130,w197],[w0,w8,w328,w3,w17,w57,w197],[w434,w0,w8,w3,w17,w57],[w164,w308,w8,w3,w17,w57],[w148,w0,w8,w190,w3,w17,w57,w197],[w425,w0,w8,w190,w3,w17,w57,w197],[w7,w144,w0,w190,w3,w17,w57,w197],[w144,w0,w190,w3,w17,w57,w185,w197],[w176,w144,w0,w8,w3,w17,w57,w197],[w144,w0,w8,w3,w17,w57,w309,w197],[w0,w8,w219,w3,w17,w57,w197],[w330,w0,w8,w3,w17,w57,w197],[w0,w8,w190,w135,w3,w17,w57,w197],[w0,w8,w190,w289,w3,w17,w57],[w144,w0,w8,w156,w3,w17,w57,w197],[w144,w0,w8,w3,w17,w57,w160,w197],[w295,w144,w0,w8,w3,w17,w57,w197]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 585) (nx := stop_x_6) (decHints stop_P 1270 [16168298703861453792,3315777416191107215,923385863068322740,6773955700699203086,605762704453394619,2162269677971512816,9656282637179848326,792077767269146728,16207200913623553473,9693248390945267777,7999604627418844848,10042054148457138273,1653630753573167339,5124515869915281504,6198079074595782624,7999519229295976549,1466790157138398721,5047125635292468976,12772490410120437857,5998889632870440453,5776417722452587525,5887806585535009054,6174546510693293749,361613591629381296,16935317382661227856,6119084635760747781,7302101842532193135,17294842757751577856,8205284009922500381,6946199648536432059,6946240399185826528,11522211129978369435,5801163047594741765,7309061126940332318,5827383475201695573,7130700619992813659,4629775419757231797,16098667634329203470,18180826449843672705,9940577241333270557,17295301299098482000,1289442945428444825,11504997031658917457,1059845925118210123,13046348013587996144,1147099580690533455,18267127052198170869,18355721557457981296,8727401096590349785,2188853551544796752,364236382322774496,6824165895609151055,16183999656755207776,2159035177391638258,1012833849987211112,13339093175772250598,2189001140878479839,136970590744522496,3396279328246137342,5714701653695824118,5796971026074165324,7052895763815186181,16197746975398954270,16177772843565899856,11523562849499668583,17792420588919962103,13046348587702064653,11483618189660669152,18353259647505985539,136865071595904810,4059875382996782,6069432845330850271,680570407402996736,61348657589257758,17608513680654806788,2188910982266661405,2191529413261784032,1005461631001296608,16161999889489327221,18354666847341043777,12710660347718590594,4674759179507730958,4632812816002909296,103559704448458816,11389243092838116142,7560242962408517611,7759959572359473928,13022352801360709256,3164705811936970932,3105778274573101899,13423856286802354655,8064625504981791412,3327011573788226236,17356997072520130784,741686771946886941,2161361547519983280,6552984361282240650,5428291059451972352,7471477642222044336,1517155692008113749,13096102542565529525,6967033888098881205,5827376567411410568,1059180382668623373,136882609681720894,14113538491233502,1225828128857006231,12745644978009248016,12760862752311415047,10055134099132624926,16396216667525546241,10031965238961421168,5404372542815557187,3463269449637495987,5405505193141863169,3761844769916858443,3536222977929511744,3602941046735466801,343611013061412617,12754220189668308019,13048019226891857409,5971459]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := [[w148,w0,w8,w3,w17,w57,w191,w197],[w136,w148,w144,w0,w8,w17,w57,w197],[w148,w0,w8,w156,w3,w17,w57,w197],[w176,w148,w0,w8,w3,w17,w57,w197],[w148,w0,w8,w3,w17,w57,w160,w197],[w0,w8,w3,w17,w57,w160,w197],[w295,w148,w0,w8,w3,w17,w57,w197],[w295,w0,w8,w3,w17,w57,w197],[w148,w0,w8,w3,w17,w57,w185,w197],[w148,w0,w313,w8,w3,w17,w57],[w336,w148,w0,w8,w3,w17,w57],[w136,w148,w0,w8,w17,w57,w197],[w148,w0,w8,w289,w17,w57],[w344,w148,w0,w8,w3,w17,w57],[w144,w0,w6,w3,w17,w57,w191,w197],[w7,w144,w0,w3,w17,w57,w191,w197],[w201,w144,w0,w8,w3,w17,w57,w197],[w144,w0,w8,w203,w3,w17,w57,w197],[w179,w144,w0,w8,w3,w57,w191,w197],[w179,w144,w0,w8,w3,w57,w197],[w0,w6,w3,w17,w57,w191,w197],[w7,w0,w3,w17,w57,w191,w197],[w0,w313,w8,w3,w17,w57,w191],[w0,w8,w203,w3,w17,w57,w197],[w0,w8,w289,w3,w17,w57,w191],[w179,w0,w8,w3,w57,w191,w197],[w179,w0,w8,w3,w57,w197],[w136,w144,w0,w6,w17,w57,w197],[w344,w144,w0,w6,w3,w17,w57],[w157,w144,w0,w8,w3,w17,w57,w197],[w7,w144,w0,w3,w17,w57,w185,w197],[w7,w144,w0,w313,w3,w17,w57],[w7,w336,w144,w0,w3,w17,w57],[w344,w7,w144,w0,w8,w3,w17,w57],[w176,w7,w144,w0,w3,w17,w57,w197],[w157,w7,w144,w0,w3,w17,w57,w197],[w435,w7,w144,w0,w3,w17,w57],[w7,w144,w0,w317,w3,w17,w57],[w344,w7,w144,w0,w3,w17,w57],[w436,w0,w8,w3,w17,w57,w185,w197],[w196,w144,w0,w8,w3,w17,w57,w197],[w196,w0,w8,w3,w17,w57,w185,w197],[w196,w0,w8,w3,w17,w57,w197],[w255,w144,w8,w3,w17,w57,w185,w197],[w355,w144,w8,w3,w17,w57,w185,w197],[w144,w0,w8,w246,w3,w17,w57,w197],[w144,w0,w8,w289,w3,w17,w57,w185],[w344,w144,w0,w8,w3,w17,w57,w185]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 585) (nx := stop_x_6) (decHints stop_P 1178 [17559570165583372315,8480524461977502370,13020433326275015860,12640184115233525812,169744811375140343,13177703062586307039,12804942398905609729,16148506821829287425,122125211254423336,4921203056160911118,13099596879700695883,11664352840855435361,66179554589213108,15853034796120995586,13065246443581278473,16815079336735445425,16791979006958669824,2307165260800073200,2811978340677132800,2167559285682672816,1216177443226460700,10024432739991819744,6565155290074313952,1288073432477183835,539057517194342656,2157289458760786462,2386944090702458779,6561183906704130306,554769841743663649,267119895372648785,16149935913564832430,4468039282474507105,4313050657466306050,76581949279551967,414858085270675291,15798909056644619777,342800628725244027,15396588028162685726,13067962550016076467,12974390775749761722,1993866457683506362,13453583273660464299,13096994640664114132,12370048132290657610,12961550711357389885,13023764369116027649,14467405372045787373,16180041516741041652,12889317643763581364,7268946266627039345,74522557831071771,12761813421566853390,703088352661556129,17600557389729345968,13969914621467536413,1945630580173308187,123209906663464432,12834698326391678294,14320886935873949709,10092791193969976712,15112586914998958107,12805074980814801747,13957135464200948548,12806743905935869123,5412002897652789690,14216549332698901419,12338925213113769811,6536054247042796363,13022680271317284267,4950700766302745556,2158548356785816031,1953221157243800508,12958180750651271996,16144364572104768186,14050157057119383667,6589576332652072454,13117960261224947904,14462659893142499173,627842426960099509,10019955776722350219,1215987687786285232,13204891730556404191,143022210184147143,10466613422623678331,5264726660403530545,10384489236190532017,5904326067174333201,12903218927420637441,1256803371269882136,16213363696599789824,4709358116955821168,16214243134479079313,2157507082987706289,1243410264793313549,6969064310162985184,1780066930822415892,10056979151590606606,1274880502876143841,97691128248197377,10448717401458558608,7009322879826911297,1215991553434851073,3460088411376099552,12754276900160596739,7336890461924405252,17632916354415396437,12785965063542435101,13245613466453933758,8865252909688730702,12994367595207659844,16071001748635368286,3386844011165724881,1184472528139144219,13092299859823691540,416407312]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := [[w144,w0,w8,w3,w17,w57,w437,w185],[w340,w144,w8,w3,w17,w57],[w232,w144,w0,w8,w3,w17,w57],[w144,w0,w313,w8,w135,w3,w17,w57],[w136,w144,w0,w313,w8,w3,w17,w57],[w336,w144,w0,w8,w135,w3,w17,w57],[w136,w336,w144,w0,w8,w3,w17,w57],[w144,w0,w8,w3,w346,w17,w57,w197],[w0,w8,w3,w346,w17,w57,w197],[w438,w144,w8,w3,w17,w57],[w439,w144,w8,w3,w17,w57],[w144,w0,w8,w440,w3,w17,w57],[w144,w0,w8,w441,w3,w17,w57],[w234,w144,w0,w8,w3,w17,w57],[w148,w218,w0,w8,w3,w17,w57],[w218,w0,w8,w3,w17,w57,w191],[w7,w218,w144,w0,w3,w17,w57],[w218,w144,w0,w8,w135,w3,w17,w57],[w136,w218,w144,w0,w8,w3,w17,w57],[w188,w0,w8,w190,w3,w17,w57],[w148,w144,w0,w8,w190,w3,w17,w57],[w148,w0,w8,w190,w3,w17,w57],[w144,w0,w8,w190,w3,w17,w57,w191],[w425,w144,w0,w8,w190,w3,w17,w57],[w144,w0,w6,w190,w3,w17,w57],[w7,w144,w0,w190,w3,w17,w57],[w144,w0,w190,w3,w17,w57,w185],[w144,w0,w8,w219,w3,w17,w57],[w176,w144,w0,w8,w3,w17,w57],[w144,w0,w8,w3,w17,w57,w309],[w330,w144,w0,w8,w3,w17,w57],[w144,w0,w8,w190,w135,w3,w17,w57],[w136,w144,w0,w8,w190,w3,w17,w57],[w144,w0,w8,w190,w3,w17,w57],[w144,w0,w8,w165,w3,w17,w57],[w144,w0,w8,w3,w17,w57,w222],[w223,w166,w0,w3,w17,w57],[w223,w148,w0,w8,w3,w17,w57],[w223,w144,w0,w6,w3,w17,w57],[w223,w7,w144,w0,w3,w17,w57],[w223,w144,w0,w8,w135,w3,w17,w57],[w136,w223,w144,w0,w8,w3,w17,w57],[w144,w0,w153,w8,w3,w17,w57],[w166,w188,w0,w8,w3,w17,w57],[w166,w148,w144,w0,w8,w3,w17,w57],[w166,w148,w0,w8,w3,w17,w57],[w166,w144,w0,w8,w3,w17,w57,w191],[w166,w0,w8,w3,w17,w57,w191]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 585) (nx := stop_x_6) (decHints stop_P 1521 [1270297752378217476,95158080288134421,5846113371118699797,15122968323423281489,17966433085586756913,114161852834773466,1369252861476671497,2861949954334020961,10618126256117249257,17355449977298522891,5904238154042432797,8074018576090128128,866662897207935280,12991686481718065911,7302127224563556164,221543759695884000,7302144800703206942,5764978406782410720,10451876431643217,1563312163210199061,6557341327776941333,5808521308941931355,4629716118005371872,1243631218216084512,456380889960301660,4827909242549831107,113681141453619267,1369252861476671497,16801417633789793633,1234234646037866768,2159919174226735769,4891436175274400798,16801218222364775697,13157675389710405632,10839928531129040643,2158028025292250894,1305056659109847566,18281851739245522706,6133035151529034836,1015862699193197023,5015830816928532,17310536349524115817,1807437775207727441,17301952216574162673,5904238757165803277,2157414565625638672,3514744908771548958,13839577145814487827,2158726992204788533,2157335643364013038,232254256415245310,4121341074354335971,3675501217406191296,7791904783266180204,17781133879024934686,462864050279169821,2159124586127749599,13849698070661684079,1216819830090646351,12721300137331254035,17668762870138231816,1026028873180337933,4031248359238298624,4624656139162613440,5166929623519539248,4697047707480255561,7225533230003123907,16087056309541789504,6849483831496277729,3473628940165333317,17428654513111236656,217170282662810957,10055199990961332995,9358255020965954305,16099258404593402632,6215878920231045873,17428767847099527269,456380013327948111,7800587805737878239,17430175484783890796,16140371035005089549,1450986892396721393,17358138630354243620,17606351827425566765,3521868798367051821,6215017994637094945,6643758457535284069,235097515571584819,8006819871078957108,1374496183555781087,1455577542270829027,456380889270932529,10475423281313882164,72581039436709904,4629942350819548177,9236317430367060703,207042634863433233,3326755910245456906,1016972248394948571,2456835720386560016,207130595795857424,3310147022996374607,1237915287728971936,2425769706805924575,1522529284859490841,806519344640044530,3509312719191669049,5914670091128099083,4696684132527365969,1020511260331027961,3310254424990941804,16071999149881492176,15900506237748459282,12937612375444610830,206891303503249416,4452002515282233534,2175585651423665291,16231269929898401756,5080110947561902449,1359827611046244449,8363551473816776986,17299472817652313584,16118433577075515437,768165962597659922,10597778689461848329,16112139137288580601,11029598070259973650,16357232249451444415,3510890513140438368,4116903557145161961,456386386788941843,10602338920894124255,8138911697623768884,7800238077063943571,10604065221519683056,8604780528406025,10484105713571520409,5197962416559699120,11106685449978266425,16077449689887773490,4615397704166120226,11322857873511490051,1014118998308954847,1004900910083660763,4039501881971629959,18384502762734140123,5601827244069324557,3687869970191166964,3665723968548643551,861089268]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 : List (List Nat) := [[w332,w166,w0,w8,w3,w17,w57],[w166,w425,w144,w0,w8,w3,w17,w57],[w7,w166,w144,w0,w3,w17,w57],[w166,w144,w0,w3,w17,w57,w185],[w166,w144,w0,w8,w135,w3,w17,w57],[w136,w166,w144,w0,w8,w3,w17,w57],[w144,w0,w8,w293,w3,w17,w57],[w144,w0,w8,w3,w17,w57,w184],[w188,w0,w8,w3,w17,w57,w191],[w188,w144,w0,w8,w3,w17,w57,w185],[w155,w148,w144,w0,w8,w3,w17,w57],[w148,w144,w0,w8,w156,w3,w17,w57],[w144,w0,w8,w156,w3,w17,w57],[w176,w148,w144,w0,w8,w3,w17,w57],[w148,w192,w144,w0,w8,w3,w17,w57],[w148,w144,w0,w8,w3,w17,w57,w160],[w144,w0,w8,w3,w17,w57,w160],[w295,w148,w144,w0,w8,w3,w17,w57],[w295,w144,w0,w8,w3,w17,w57],[w148,w144,w0,w8,w3,w17,w57,w191],[w148,w0,w8,w3,w17,w57,w191],[w332,w148,w0,w8,w3,w17,w57],[w148,w144,w0,w8,w3,w17,w57,w185],[w136,w148,w144,w0,w8,w17,w57],[w155,w148,w0,w8,w3,w17,w57],[w148,w0,w8,w156,w3,w17,w57],[w176,w148,w0,w8,w3,w17,w57],[w148,w192,w0,w8,w3,w17,w57],[w148,w0,w8,w3,w17,w57,w160],[w295,w148,w0,w8,w3,w17,w57],[w148,w0,w8,w3,w17,w57,w185],[w136,w148,w0,w8,w17,w57],[w442,w144,w0,w3,w17,w57],[w423,w144,w0,w8,w17,w57],[w144,w0,w8,w3,w443,w57],[w144,w250,w8,w3,w17,w57,w191],[w144,w0,w6,w8,w3,w17,w57,w191],[w144,w0,w6,w3,w17,w57,w191],[w7,w144,w0,w8,w3,w17,w57,w191],[w7,w144,w0,w3,w17,w57,w191],[w144,w0,w8,w3,w17,w57,w191,w185],[w144,w0,w361,w8,w3,w17,w57,w191],[w144,w0,w8,w3,w17,w57,w191,w309],[w201,w144,w0,w8,w3,w17,w57,w191],[w201,w144,w0,w8,w3,w17,w57],[w144,w0,w8,w203,w3,w17,w57,w191],[w144,w0,w8,w203,w3,w17,w57],[w295,w144,w0,w8,w3,w17,w57,w191]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 585) (nx := stop_x_6) (decHints stop_P 1266 [3774911434955362787,1225244278299434419,17678654796642333532,1004357077751268141,2564533900415971479,17966322424024746387,5084573943646688045,16088152724454109284,15707218053679677218,3310339245043813188,4950069467013950115,17456305662331990751,2206594468744767245,16112123743981744863,3310202168751815986,17587364832727794659,5904275835349889837,3665705044589862704,919347804543844553,7786213789295259955,6143773296996450529,145030416988898100,1156667549315902962,17645140783596054240,14268879182169637933,2607005028834497464,2513048037819023888,3759929536673959426,4912852583670637024,301161407884640991,16135867458436142096,3310706605659649058,16123218658481930612,10634175129345832768,2158149198002131679,8867851689057771279,4720385886811713764,17600085063955922960,7302041447908304043,4818644425121128256,3770628973466099195,4116041509669389023,955572228161023472,6561995543033126702,16072794165511855600,16077294526737026882,23326474230237585,7304947507172229955,1526141990897639173,3742706991986004703,16083553974857102560,7290753117974824018,17319450273335961797,17429084687290261482,16069441742807561261,13668432921583354194,16180481341029023789,17428812773504396786,18037724708951220116,14306875590372799789,2306420608759836152,16149935950500173232,4467908440590785633,3310151421043359234,16082105712651486453,3310795666118277922,16150189811209929238,1027628859320819749,16100120139061462448,7097435478532421650,1011505381356597984,17984792157212978473,9158062161624921101,16110047527858866577,16088597268767806306,16080376880240235874,3312844352301996689,7124574088883633014,206058309848280563,13339094469347966210,14276411840033644396,748406324205743565,3310708854771343324,4548062560701635718,7124666220504598214,8277482172146547471,11672221449527312272,1039426744647356012,14731519671777104095,16111967114761809398,3311116455721013362,7608426954074622279,10880062939504121840,17609882685527683305,464678963030996781,6557433600939188030,7124571977069944923,680851813770125209,6945410375490920238,8277341447106474207,3312728528102837766,16072628949932498887,17811165666894375762,17356986410945907852,16068900595450205741,7362811310593934962,17327368603937370847,16138136863857641517,2895234981625201026,16162625255737885407,18303224859671809379,8277534948670496518,27724357331004914,17748125928380789471,86436871297621799,1541603962621613694,3544616696671288838,456381851219550550,438366353287610990,2310311859714917086,16077288825800225499,5201079089359825456,9430316080455582431,16096032391298559479,3313742008049072688,2310024594129608616,17513706807863668787,16086157341685052370,13799838080110114801,16077297279833987853,16072785009199284370,16072646540216284290,10583230602767024530,14103240202777714483,17919884445177842792,2512820546748709165,17623884427220699391,10583346071999645997,3316260424899898874,16072790231879523841,3313403438377649538,3311381832945295561,17438832695463567321,14171985804586383661,17648256580509057615,16138981251206845394,14182662215700446513,16082920731014302799,14615385318145519922,1027102264120066383,12687210064052936448,17452257028404612679,17598084139710362669,743902082469521453,52123381791584719,17319500761104929503,5971612590934040093,4828013067366489857,18199854272074416195,3310812057365923117,16098380816372960330,11736253104148908418,5]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 : List (List Nat) := [[w179,w144,w0,w8,w3,w57,w191],[w179,w144,w0,w8,w3,w57],[w144,w0,w8,w357,w3,w17,w57],[w144,w0,w8,w245,w3,w17,w57],[w144,w0,w8,w3,w17,w57,w191],[w332,w144,w0,w6,w3,w17,w57],[w332,w7,w144,w0,w8,w3,w17,w57],[w332,w7,w144,w0,w3,w17,w57],[w332,w144,w0,w8,w3,w17,w57,w185],[w144,w0,w8,w226,w3,w17,w57],[w27,w144,w8,w3,w17,w57],[w131,w144,w0,w8,w3,w17],[w7,w144,w0,w6,w17,w57],[w144,w0,w6,w3,w17,w57,w185],[w136,w144,w0,w6,w8,w17,w57],[w144,w0,w6,w226,w3,w17,w57],[w333,w144,w0,w6,w3,w17,w57],[w144,w6,w2,w3,w17,w57],[w27,w144,w0,w6,w3,w17,w57],[w27,w144,w6,w3,w17,w57],[w144,w0,w6,w3,w205,w57],[w144,w0,w6,w3,w17,w57,w130],[w144,w0,w6,w3,w17,w130],[w131,w144,w0,w6,w3,w17],[w136,w144,w0,w6,w17,w57],[w144,w0,w195,w8,w3,w17,w57],[w144,w0,w8,w3,w17,w57,w240],[w157,w144,w0,w8,w3,w17,w57],[w7,w144,w0,w3,w17,w57,w185],[w370,w7,w144,w0,w3,w17,w57],[w7,w144,w0,w195,w3,w17,w57],[w176,w7,w144,w0,w3,w17,w57],[w7,w263,w144,w0,w3,w17,w57],[w444,w7,w144,w0,w3,w17,w57],[w7,w445,w144,w0,w3,w17,w57],[w7,w144,w0,w3,w17,w57,w240],[w157,w7,w144,w0,w3,w17,w57],[w144,w0,w8,w446,w3,w17,w57],[w436,w144,w0,w8,w3,w17,w57,w185],[w196,w144,w0,w8,w3,w17,w57,w185],[w196,w144,w0,w8,w3,w17,w57],[w255,w144,w8,w3,w17,w57,w185],[w255,w144,w8,w3,w17,w57],[w355,w144,w8,w3,w17,w57,w185],[w144,w0,w8,w246,w3,w17,w57,w185],[w144,w0,w8,w246,w3,w17,w57],[w144,w0,w8,w3,w346,w17,w57],[w447,w144,w8,w3,w17,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 585) (nx := stop_x_6) (decHints stop_P 1777 [4290959001362277087,16087752849452121405,4371654571738395714,13434144874058197774,17702343377966083578,18271912212311781286,4192275671863790125,13065200576837639996,13376499401727277754,15396168807421858906,2160236693766261433,13056744432227497150,17821552602003025402,13090623449664836909,6355106476250737498,14139050492712646059,5201903051934457667,3472328300539616828,3692969347268140814,6153043211101417748,5622237118716720134,1154104785319625217,2165582718535357792,5621091431893573121,15376761976849974083,12937534447422605785,10018458080752295992,12721277002928109744,12977422355741552648,3665668250474714133,7052737076319588663,16145459545986045460,1448703717461254161,3467669317165965229,1781374596487526579,3510260371772608560,12889079786358116400,275546845252420400,1009264954927406956,658043355745227313,2306425961418064160,968045298927670303,649374905513811856,16359902881602354697,8133393201563581953,3695539809047432718,4264338208706134784,17335272936259471348,216369641990379565,2445471575118409951,12685394452006760672,3310322283644465328,17922059184556215051,3310392347445975853,795734354905194347,324052328842657968,4818925131936916694,13889860871729841279,864912211352428016,864903067387228896,10030393806416967168,16084803480549472435,3873275496985311410,16094799381802986227,13487712105197877682,3310254974629314787,11666782311141868345,471572212433335179,12732571746188505823,11664194990582218184,2179375944234316086,15488688991438692512,12683184594521950976,209611171064155648,10018452948473067086,16180035667802914955,12734131016202858546,10034565364876086184,16069016572870983023,13308945283397762994,2252345189161700152,10018589357439830196,15490465965319064464,17357031914991562928,3503078131159134273,14641399448976962474,17490069742924016427,12732532851668621613,14041996876202062562,11272243972962169522,804802085559262987,12745953492174287627,14041989627857728188,1009011593939921812,10032100191075734239,13109983806860149471,16099293279075299808,3458958783968839618,17573199874927941088,5575619959834254381,4301746007084041430,3874025097581637811,12698957838320590649,3480496155838647088,837039368845443807,652459791401694495,10442772165531028745,3506298650945182029,50067788234219550,834855537080328046,13177611606070135651,930888311338109957,877627846643663606,3313575536151950048,631312092149189692,4702903761970978638,8731903849495977793,8717158051928187615,6210473988058059695,3310683454997237861,1805954029582317837,10583504264578061023,6939167695115595248,17383944237130077113,288265847751064877,662837563211670870,3311236750625473550,1216107611833779213,3311287036447743764,5052483334715072605,3314017595669168198,1441570991995176576,5602725924389311199,16802389856359629841,16088152288217869810,10347302726595901842,10404518623584067064,14127793766513955551,13631815960593636854,3311349433887899908,5503192502133830861,1463421495351184921,4278733912504625408,16074632266066505200,207448049723185810,16145719150560677633,63364860443951888,3311296012896764686,89510271016899069,16657535072395152,1021738295790865924,328201896769675408,289042776000314262,16070019953333559056,316455308558877922,12683267394161464031,4098331749388656135,2163510567037362944,1459571861556867195,16347800844725418833,3310323757954772469,69011882407690350,16934569266557477599,4906159384068834539,17397651626138768095,17704458598141073165,4939936368470281517,9430258323139019488,3777163246576800786,4656209598625144880,13820938759118400,16347811620556193793,3540691329598243354,6707007197871604242,3311272155076034848,16159017731549774685,17592219049008323907,16171913843381945133,11398034535418880065,17326478957982269664,2009413700261240605,17314335390052602591,346888591416257837,3314053248804249773,16159833684210934003,3312043492817392995,16573877761603002574,953514622465]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_9 : List (List Nat) := [[w0,w8,w406,w3,w17,w57,w185],[w286,w136,w0,w6,w17,w57],[w286,w157,w0,w8,w3,w17,w57],[w286,w7,w0,w3,w17,w57,w185],[w286,w444,w7,w0,w3,w17,w57],[w286,w157,w7,w0,w3,w17,w57],[w286,w0,w8,w246,w3,w17,w57,w185],[w286,w0,w8,w246,w3,w17,w57],[w0,w8,w448,w3,w17,w57,w197],[w449,w0,w8,w3,w17,w57,w197],[w0,w8,w450,w289,w3,w17,w57],[w451,w0,w8,w289,w17,w57],[w0,w452,w8,w3,w17,w57],[w131,w0,w452,w8,w3,w17],[w0,w6,w17,w57,w240,w197],[w157,w0,w6,w17,w57,w197],[w255,w0,w6,w3,w17,w57,w185,w197],[w255,w0,w6,w3,w17,w57,w197],[w136,w0,w6,w17,w57,w185,w197],[w157,w136,w0,w6,w17,w57,w197],[w0,w6,w453,w3,w17,w57],[w27,w0,w6,w3,w17,w57,w364,w197],[w0,w6,w3,w17,w57,w364,w197],[w136,w27,w0,w6,w17,w57,w197],[w0,w6,w3,w205,w365,w57,w197],[w271,w0,w6,w3,w205,w57,w197],[w136,w0,w6,w205,w57,w197],[w0,w6,w3,w205,w57,w366,w197],[w454,w0,w6,w3,w205,w57,w197],[w272,w0,w6,w3,w17,w57,w130,w197],[w272,w0,w6,w3,w17,w57,w197],[w136,w0,w6,w17,w57,w130,w197],[w136,w0,w6,w17,w130,w197],[w157,w0,w6,w17,w57,w130,w197],[w272,w0,w6,w3,w17,w130,w197],[w0,w6,w3,w17,w130,w455,w197],[w431,w0,w6,w3,w17,w130,w197],[w267,w0,w6,w3,w17,w130,w197],[w157,w0,w6,w17,w130,w197],[w0,w6,w452,w3,w17,w57],[w136,w131,w0,w6,w17,w197],[w131,w0,w6,w456,w17,w197],[w131,w0,w6,w452,w3,w17],[w457,w0,w6,w17,w57,w197],[w0,w8,w3,w373,w57,w197],[w0,w8,w3,w17,w57,w458,w197],[w369,w0,w8,w3,w57,w197],[w0,w8,w3,w17,w57,w342,w197]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9 : LevelN true stop_T 7 stop_d_7_9 := levelStep_fast (nl := 585) (nx := stop_x_6) (decHints stop_P 1530 [8463678804326394336,6570199923966587872,410873594021355120,8124708889261247646,5428162325255294011,6054032001899300789,1010974416223601733,5611555523692599220,5626123913760989919,4751561558654521568,555094703101763649,5612293294970614798,721770027199512622,8574946828138004592,4252524902398053088,12700273959739865941,12762645357770881211,17162643253135152308,2162092081881309621,7052664645987970564,211117975025878613,4275377512426519342,11610575599484342752,6153852918749815776,14252222654043192838,7531775624602706085,517359530564162016,8755128533377839131,1949503392646367113,8681823512487885177,12715545999738116123,16158919978923793153,539103420818857536,12702385993798402060,12803851955500220615,594606781746643382,16347855657114814536,13005558664240234639,15615685447937388040,12817392473389084151,626247235955635384,1022369925037001486,16171091319226123744,12720001660990030020,9828226693858440625,12817344712926495158,1946037784825835009,10017973704341897440,4292787595813882675,16183882866879367936,3311200926014418975,7701171696592871471,3311485484783683660,3317099813844594751,16084621419602182156,16172645548990423936,10380247385479442625,2030549224390204971,8951767435933133611,3114488421230370603,17708965953953299470,2176006401985040173,3310395004990698299,4017742255114859359,4675629414006467371,12933334473122198451,3133426780076733410,8264324611663459039,3310910722887825195,8265164004392840047,3130213683446688524,3133536868251068172,12876005426609288972,9286224716890319666,13166570961911710790,12877676682379472374,13099160294627448502,16336445577757050036,13164786424883325808,17500808018007470562,3326889527997489849,9803764379559013244,5449509424369446384,9009102369967000576,9081717499414508255,3312354327404605579,1011630620562656239,10019955775290166155,16357918804886991584,12804543465968590336,9502624960830275078,12803763434684843528,15042024618898190773,8070926073174864314,866663309170993947,13842672116916727936,894949741879373296,7746675274936249223,12745217120569571448,12617709262137749937,14538427745460760053,17500707508874293440,13007669721501708303,8870697203047383473,15206126171588342555,3531912261608160759,9015701454744218499,4378307197949182845,15133184900862278926,990141124142481463,12719256179215109552,229751684548390918,3677834510151318960,9486847953659244768,1023654135321637632,1009734420761948955,278957125383008491,11866988351208873733,17357131374953229056,14042200568812845069,4463314534589706253,4463551032468373616,13164508591603780752,14342869088491124401,12804300947390689472,14375141323855379953,13890990997974511808,12804216090808757744,16148625892929140406,9655911714910679119,10053844167383607307,7768147234845138950,7054755228974870496,13902577608555366504,7485016083180324352,792081579768678504,7497233342205306314,18302850851297181192,1009017458868913681,16180140855846991755,1669448642897980179,2382987704973570347,3117253141040641841,3326843704587660084,6130165807620238113,388822839015420689,4806795642335349521,5959699555853448517,3255527959179736094,3131175106645816619,13209588451559780788,1158879874806151090,10497973214934170400,207541987268631303,16]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_10 : List (List Nat) := [[w7,w255,w0,w3,w17,w57,w197],[w7,w0,w246,w17,w57,w197],[w7,w0,w3,w17,w57,w437,w197],[w340,w7,w0,w3,w17,w57,w197],[w344,w7,w0,w313,w3,w17,w57],[w7,w0,w3,w17,w57,w401,w197],[w7,w0,w459,w3,w17,w57,w197],[w7,w0,w460,w3,w17,w57],[w7,w0,w461,w3,w17,w57,w197],[w7,w0,w461,w3,w17,w57],[w7,w0,w3,w373,w57,w197],[w7,w0,w3,w17,w57,w458,w197],[w7,w374,w0,w3,w17,w57,w197],[w369,w7,w0,w3,w57,w197],[w7,w274,w0,w3,w17,w57,w197],[w7,w0,w3,w17,w57,w462,w197],[w341,w7,w0,w3,w17,w57,w197],[w7,w0,w3,w17,w57,w342,w197],[w344,w7,w0,w317,w3,w17,w57],[w0,w8,w3,w149,w57,w185,w197],[w255,w0,w8,w246,w3,w17,w57,w197],[w255,w0,w8,w289,w3,w17,w57,w185],[w290,w255,w0,w8,w3,w17,w57,w185],[w378,w0,w8,w3,w17,w57,w197],[w0,w8,w3,w149,w57,w197],[w0,w343,w8,w3,w17,w57,w185,w197],[w0,w343,w8,w3,w17,w57,w185],[w136,w0,w8,w246,w17,w57,w197],[w0,w8,w387,w3,w17,w57,w185,w197],[w0,w8,w246,w3,w17,w57,w437,w197],[w386,w0,w8,w246,w3,w17,w57,w197],[w0,w8,w387,w246,w3,w17,w57,w197],[w0,w8,w289,w3,w17,w57,w437,w185],[w188,w0,w8,w289,w3,w17,w57,w185],[w463,w0,w8,w3,w17,w57,w185],[w0,w8,w387,w289,w3,w17,w57,w185],[w308,w0,w8,w3,w17,w57,w185],[w464,w0,w8,w3,w17,w57,w197],[w0,w8,w465,w3,w17,w57,w197],[w0,w8,w466,w3,w17,w57,w197],[w340,w0,w8,w135,w3,w17,w57,w197],[w136,w340,w0,w8,w3,w17,w57,w197],[w232,w0,w8,w289,w17,w57],[w344,w232,w0,w8,w3,w17,w57],[w0,w8,w3,w347,w17,w57,w197],[w0,w313,w8,w441,w3,w17,w57],[w0,w8,w3,w376,w57,w197],[w0,w8,w467,w3,w17,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_10 : LevelN true stop_T 7 stop_d_7_10 := levelStep_fast (nl := 585) (nx := stop_x_6) (decHints stop_P 1279 [16087248058427904480,1009335310613551619,18542564293545473,320230692664643076,342467351875451719,7867208908269290500,1947882159111796656,14391177859105299307,12803763446831154180,1013327594529556663,1945908413492955056,3958349248928528,4522296073393255,1284052633984381329,1157779015899314958,12804045018658967568,16158917318716886552,16076520570339999791,648935177497677059,12682383945107606321,5165876167458559079,16431103178828681649,654175197217226241,11385461668102574558,10474811518877720902,4686837646306816020,13004022063648596113,13191405128232645698,12766318120853252882,3133539355794267922,1691993849845215924,1348741335446426667,7269056355281798148,221485724104459364,16149364969199513089,4912094714249010962,4734049753380432683,13220671516424049707,17824732292320018866,13218877133959147053,16148548284555425714,279013594842017809,76000310095012127,628166249983897870,553958216318587145,1950088330857441201,1470143863759372513,3571636048486275846,1475788783282635147,1946030144471806331,13227555567806906625,8894638958118518257,77720147688769094,1950535487738413313,12775162935537361291,16088140096954706706,9011187401167359970,1431910771965812605,1382942821514626994,16347803318948414176,1153467421053367305,98519542660273119,1009170577302250838,3103507974034829316,3104034759906562737,16347822636055335601,3110614249842483482,12917084779431607796,16336010782568428306,1431954128521835026,12800376601193026229,2162869122449402644,7862705785940295156,4612817713434214880,8575328686966850016,12688804311336466609,16069125462730601479,8625725911142710019,8984584161353996144,8652504589339511599,5870176064431523585,376987038726479953,1431871663559964595,1431891879176175801,1431878632722168587,920647916064268323,6152221312190316563,1155085445229124358,12831351802170947506,505001361613421335,6996108612270867460,1154893067654465109,1225265733790997275,6201827115012213589,8436664891859906661,77646342944479061,1536022885581205765,6165893741645633913,1526180504091203513,10761653204918015253,6422451176750159801,8897721021465918297,79510569482696482,15933155008613234592,121720657443010427,1174061841876760473,34756692685234432,13065249788281684082,3310711966044107953,1382919573131026638,4686274694228217824,1542448123240907131,56838]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_11 : List (List Nat) := [[w457,w0,w8,w289,w17,w57],[w0,w8,w441,w289,w17,w57],[w0,w8,w293,w289,w3,w17,w57],[w0,w8,w289,w3,w17,w57,w184],[w0,w8,w468,w289,w3,w17,w57],[w469,w0,w8,w289,w3,w17],[w308,w0,w8,w335,w3,w17,w57],[w308,w0,w8,w3,w17,w57,w394],[w0,w8,w3,w348,w57,w197]]
set_option maxHeartbeats 0 in
theorem stop_l_7_11 : LevelN true stop_T 7 stop_d_7_11 := levelStep_fast (nl := 585) (nx := stop_x_6) (decHints stop_P 354 [6152236020225059296,94014842877648390,3314931904544833793,13872591062076978375,8412870717370130548,1190359880398345488,6300871440513110030,8072430967441574645,2657179875722421590,10721105610707967490,10115185780988062895,9079551603245864536,456378552370135057,4468012909185760030,3683388234120848726,3463885151738409265,2265085742779769616,14514919081536561,2322190406466193004,2368930650253220640,1431921343775769088,14103240065481432890,1220825135458520168,1519144316795179345,2387223164223624469,4846793848296523187,1361148484234457889,6134278404340822834,20123995]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (((stop_d_7_0 ++ (stop_d_7_1 ++ stop_d_7_2)) ++ (stop_d_7_3 ++ (stop_d_7_4 ++ stop_d_7_5))) ++ ((stop_d_7_6 ++ (stop_d_7_7 ++ stop_d_7_8)) ++ (stop_d_7_9 ++ (stop_d_7_10 ++ stop_d_7_11))))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 (LevelN_append stop_l_7_1 stop_l_7_2)) (LevelN_append stop_l_7_3 (LevelN_append stop_l_7_4 stop_l_7_5))) (LevelN_append (LevelN_append stop_l_7_6 (LevelN_append stop_l_7_7 stop_l_7_8)) (LevelN_append stop_l_7_9 (LevelN_append stop_l_7_10 stop_l_7_11))))
def stop_x_7 := toC16 stop_d_7
set_option maxHeartbeats 0 in
theorem stop_n_7 : 537 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w60,w0,w8,w3,w17,w57,w197],[w69,w0,w8,w3,w17,w57,w197],[w20,w144,w0,w8,w3,w17,w57],[w7,w20,w0,w3,w17,w57,w197],[w20,w0,w8,w135,w3,w17,w57,w197],[w136,w20,w0,w8,w3,w17,w57,w197],[w20,w0,w8,w289,w3,w17,w57],[w0,w6,w4,w3,w17,w57,w197],[w7,w0,w4,w3,w17,w57,w197],[w0,w8,w31,w3,w17,w57,w197],[w470,w0,w8,w3,w17,w57,w197],[w0,w8,w282,w3,w17,w57,w197],[w0,w8,w282,w3,w17,w57],[w0,w8,w4,w289,w3,w17,w57,w197],[w0,w8,w4,w289,w3,w17,w57],[w290,w0,w8,w4,w3,w17,w57],[w344,w0,w8,w4,w3,w17,w57,w197],[w444,w0,w8,w3,w17,w57,w197],[w29,w0,w8,w22,w3,w17,w57,w197],[w0,w8,w22,w3,w17,w57,w197],[w29,w0,w8,w3,w17,w57,w288,w197],[w0,w8,w3,w17,w57,w288,w197],[w404,w0,w8,w3,w17,w57,w197],[w29,w0,w8,w471,w3,w17,w57,w197],[w223,w0,w8,w3,w17,w57,w197],[w0,w8,w405,w3,w17,w57,w197],[w29,w144,w0,w8,w3,w17,w57],[w286,w29,w0,w8,w3,w17,w57],[w29,w0,w6,w3,w17,w57,w197],[w29,w7,w0,w3,w17,w57,w197],[w29,w0,w8,w135,w3,w17,w57,w197],[w136,w29,w0,w8,w3,w17,w57,w197],[w29,w0,w8,w289,w3,w17,w57],[w290,w29,w0,w8,w3,w17,w57],[w0,w1,w8,w3,w17,w57,w197],[w0,w472,w8,w3,w17,w57,w197],[w0,w409,w8,w3,w17,w57],[w7,w5,w0,w3,w17,w57,w197],[w5,w0,w8,w289,w3,w17,w57],[w0,w8,w24,w3,w17,w57,w197],[w473,w0,w8,w3,w17,w57,w197],[w0,w8,w3,w17,w57,w124,w197],[w474,w0,w8,w3,w17,w57,w197],[w415,w0,w8,w3,w17,w57,w197],[w188,w30,w0,w8,w3,w17,w57],[w188,w0,w8,w3,w17,w57,w197],[w188,w0,w8,w3,w17,w57],[w475,w30,w0,w8,w3,w17,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 537) (nx := stop_x_7) (decHints stop_P 3144 [5095669244348194852,10378624250369321626,4799230344917036871,5170202878438933504,8831693040279281788,5262808138348363787,4613832755523094857,484383390675061001,13424676395604118030,4927166555754733056,6931004961220861446,2387225703656326244,4257906340495691266,15254327586635881252,2529511162660077568,654167702046380593,11169276729446424594,4611883496963702817,16159074016088569375,16477141744742172995,512204267504814337,1193699626876761118,32056209975248711,1711387514074394993,4652342686178795644,10669190247008899808,5418094526045686273,8581905922784551072,8952600806351298694,12745345566658740448,16353729176451023108,1009942172239443168,16103876444977908481,12682672141828059792,2404360077575700481,16150226164900761090,2393960034696959889,2162315300186798121,13840371037236101655,8719102027427086871,2346693227544248809,864138951320471809,12948705702457311243,607425074445725699,11664324068800215822,9080298308291780619,49657274750971911,8061578880887947748,11386138761287975152,3450017288408071951,7713001492566460336,4266051289980347104,1011091109798871987,52387349256593467,16188998355403867390,161577291917877280,7654469491624462,3724494347089010875,11601308928303827379,148621067795043296,12682333507726031376,2378880301218918647,17848293231138910387,17847774471847772564,2390853965624385819,6030605452184695552,2377912904072803612,4264346661684380162,1083996125833069488,4254700137290117120,17978088529309252528,12694256483221388192,16185941156891212547,2379439163703578649,2395357572149760480,7926868629021741536,647963359289082037,267211784926491906,9862932051546862142,16149433324354646240,12727205773336162383,12898503890244939264,49592237769653047,12745339642203059022,4468135108608065027,122125154462489349,361728337754587454,1154361889350754622,1005570831534841890,148688172908552553,4467852383075570192,847523423175180545,1382890135120755520,4613606874147733563,4468170077093695515,266372032143360545,1157450393775516239,4952866692926288417,12803798904849152955,10927062975197441,2306421361457373186,17441120993131824048,3317951943997550737,13551257317017324487,16318547490410036147,18230716091678557105,8823149856415676959,2237093709214888490,4276150304586318349,9484417403417520,16076557582739636251,2427968109439621696,2310362077971198491,89864185992433906,4734579649536663579,121633693102538523,9572348768420398,12686906241765607963,12807601887398351869,2165017679031370173,16076684204572785179,233989466207750720,18280345023356727728,17916460542484742372,17762058076189059943,1958429989288157031,12518347947525648418,17446384277982941723,9521059372453719821,81523981691646491,148655269172293121,3748178220906734579,3468103783031059216,1166453404691857517,17734619525190574107,2428004377569241357,16159161979599172123,12254295698706640963,8428860469218083,17433909251030500737,5859553999091407649,12903394717165769041,2396833391727821632,1947237039917304627,5887783683396605723,117464473944528209,5859553999884189985,3466136411274613025,4014206091175099147,225497949392057211,109530171561136897,11265081713051702995,13910268092946018335,806462443358624857,16150491082525905427,11187981290032726544,1153504516889621537,2157787313786204450,2162308440648663392,2421530332812476427,31558129507238400,4628296616594576884,1304374945227949024,2734248066089627938,16188769480073744961,11187981139708871184,1153503211219563553,12911258286028365322,12696777871847276544,16188904658561795075,14450851345492330672,18234793982037638091,12155418460431551315,4470016181536340619,504930422107975819,3508501725653765003,4084958585194285883,9154622736855972019,4304315391921654540,5454293468869507248,12734798146191144891,5196045373356576267,12817510277852148156,84426487578169355,12690651927712697863,16145424318237184065,289269105150746386,122723899364065582,16086302684767943489,7268845107533515777,141705467113422012,1009844547031956999,13975146694896910595,1009934075626009824,7863005355072750337,12101655000816950204,2404372990691303451,16150226164900761090,37069054246239265,2409953707960685810,1306375948763791888,4309043500423318471,266030184690862832,269305445565575186,49578127028958115,8876843484892307635,15208104686923745203,15257205443356597766,30749283313551286,3665983087459819683,12716819217911578635,267880479569719351,7742216258937620478,8354913997415285728,3314843530744799712,18303667553297105385,16171043067732273410,16187028329827197088,16864324768049127456,2441098908252962305,266521758696972301,8354773943627496347,13403452061399431680,793682518665555968,16777714278087434,10706215207636196871,1064993594328464352,864132258197927710,16153411171009972553,16177176407905353505,16166081177914695803,18303162192495203731,2175766674493276703,2157960910153484000,4012759907301449745,17892249425031979075,2369073588268556363,1382919572643950560,7712975118764347360,16712867267129384928,1971199136403333600,16171027812007841760,6774460830281827250,4467775468476506114,4468149208867802634,590449903135231490,86430478220079390,9286572929991097294,18304809362684355808,1010796290850194956,6980720228097701298,13844077357791316072,4258173097187939090,4268851755986322353,4242455754495471840,13491115570409747259,5913724944312869665,85007749663891464,1009369408688172545,8071227887522423131,3607439784700891948,2390853965610926892,6030605452184830720,2377949187956520220,1287795374209286850,266306371102899388,14628732690310901631,13118719668133088059,13599942597952933052,4252436077643120387,147686539344524256,2571846689630532043,2369074686513623985,12718130416960386016,3905719572344323]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w476,w0,w8,w3,w17,w57,w197],[w30,w112,w8,w3,w17,w57,w197],[w164,w30,w8,w3,w17,w57,w197],[w30,w144,w0,w8,w3,w17,w57],[w286,w30,w0,w8,w3,w17,w57],[w30,w0,w8,w3,w17,w57,w185,w197],[w0,w8,w32,w3,w17,w57,w197],[w0,w8,w3,w17,w57,w417,w197],[w0,w418,w8,w3,w17,w57,w197],[w0,w299,w8,w3,w17,w57,w197],[w0,w299,w8,w3,w17,w57],[w15,w112,w8,w3,w17,w57,w197],[w15,w0,w8,w3,w17,w57,w185,w197],[w15,w0,w313,w8,w3,w17,w57,w197],[w336,w15,w0,w8,w3,w17,w57,w197],[w344,w15,w0,w8,w3,w17,w57,w197],[w128,w112,w8,w3,w17,w57,w197],[w112,w0,w8,w303,w3,w17,w57,w197],[w304,w112,w0,w8,w3,w17,w57,w197],[w305,w0,w8,w3,w17,w57,w197],[w112,w0,w8,w3,w154,w57,w197],[w0,w8,w3,w154,w57,w197],[w477,w0,w8,w3,w17,w57,w197],[w478,w0,w8,w3,w17,w57,w197],[w112,w8,w3,w17,w57,w426,w197],[w112,w144,w0,w8,w3,w17,w57],[w112,w144,w8,w3,w17,w57,w197],[w112,w144,w8,w3,w17,w57],[w286,w112,w0,w8,w3,w17,w57],[w422,w112,w8,w3,w17,w57,w197],[w112,w0,w6,w8,w3,w17,w57,w197],[w112,w0,w6,w3,w17,w57,w197],[w7,w112,w0,w8,w3,w17,w57,w197],[w7,w112,w0,w3,w17,w57,w197],[w112,w0,w8,w3,w17,w57,w185,w197],[w112,w0,w8,w289,w3,w17,w57],[w290,w112,w0,w8,w3,w17,w57],[w0,w6,w8,w3,w17,w57,w426,w197],[w0,w6,w3,w17,w57,w426,w197],[w7,w0,w8,w3,w17,w57,w426,w197],[w7,w0,w3,w17,w57,w426,w197],[w0,w8,w3,w17,w57,w426,w185,w197],[w427,w0,w8,w3,w17,w57,w197],[w0,w313,w8,w3,w17,w57,w426,w197],[w336,w0,w8,w3,w17,w57,w426,w197],[w0,w8,w314,w3,w17,w57,w197],[w0,w8,w289,w3,w17,w57,w426,w197],[w0,w8,w289,w3,w17,w57,w426]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 537) (nx := stop_x_7) (decHints stop_P 2608 [16157664261958252768,18303677685696028800,16146303094034354945,9214482889093484559,16160595529624469280,1143935407030155374,1008252171227063136,2441065925152477019,16178766050194774875,16150999027098372899,2945419087678005280,1734412532237669136,4242455728725668155,2513020733643535163,17303920695167814832,747038658496016648,18303667787676910094,18303670377536043783,9159763124759562752,16152792313114856974,8863246740147274305,16150241476015808523,3680299377056342072,4468204193072808001,700222449449305092,12970899894688270110,2163275638360013569,12970512729351947300,12086045646056190395,14389208011023334180,1946816486758367243,1984363861217509808,723869940078086299,12722633880442184432,11206565560078515721,842489652779722720,738036245301430798,630222921783968270,6980720228097219342,72234615965616232,1009369408688172545,1995834606804279643,2042403124668406306,8277653068770739489,10305279743440125996,266296021877919857,13046368271507467781,2306427627752370435,144310904670978093,17296553454000090626,3080222860307914931,266306371116007627,13599938543503811215,3822988456527247795,18303677492776076208,17153295683943657994,18303292282555623558,4674807077779441152,16180290931422978112,13236094419937049409,1009982844423434240,379789871715249140,18155505755881829460,1246186155629301840,5450680553863049957,16511701555826676245,6598018653335061873,96639864678085968,5766015220662817968,2184341484930598213,6580237227472409675,6134273371052591953,5827786922885844562,6076957155085260208,16185967013920054791,16150190130976542800,12889391058069479506,7171434841240567302,1600467808518607328,55156167754660320,4242443835470843384,448215778485732239,7485188202250318110,16155221186364442168,338016797381320582,230774859673857539,9286567432872135310,2157400008631003360,2163566629245218963,16161437458677216690,6849425550114056290,148058303173787143,448223475697583614,100029238032412958,14695492175093957150,17897255569764254216,2297954421416337436,1007503989567385602,6566359367368509525,6559650237223305819,6557951032867949663,52387369062817824,9358660474211691310,157070424852500703,86432473320655614,2162312624259596542,2162319573506040097,11745534206495167923,16145425417674874913,6582855671981605394,1563648540829320531,9583760269317637384,215610932477383952,2729296301036093919,605840595815717659,16150154717030052462,2157463777791839187,3531418046712373459,2440986208485236785,13249626251928281312,12835802123539463689,947495362078317056,11677840095873992799,2306426931795507712,144701992820876891,7191234536020488974,7067752394491180464,6980679684175618144,6570754151552345606,4102815203708641536,17353934393978330608,10315980587258662940,14967977279776001833,3269355072825462115,17595283132232184560,5827399465489716965,11538750450031789575,2395355432229019872,17946271532611418898,12817359961271083232,16157574896556050867,16183115408454001023,3539270427919966374,17545462517106466835,11592038806780502232,16072791877015510528,16171159685687150897,3593927425844774064,218533646731019104,3521836010281541855,12914267508785477104,7723121466313506312,2162325413761446624,6908621944245847736,17897575346967475632,12745289131461170461,627748584544580408,9656683022493616462,843367205097824360,7746208123473393950,4824965849536770272,16170321857019314944,16193544779313404689,13092278605149435380,484169989843902485,17703685183654201150,310186972140265701,1010697478560038410,6559405145677078751,9934997815496653024,7274404196167747206,9934976924975657184,9507782738470373519,7531775601411117024,6557801834560365280,2314347521296949408,1010109098190321760,9358560233660296714,9659374605615107167,1005951435681030243,11591999016438838618,14919778917891644934,9596893789224164183,12961535972059134779,7712517724248641293,10159470814713363200,13260056410710493952,16185075059629165043,13826084784875692193,13268994539106250880,2161850678524263299,4746870234401341626,16164786129319365552,4746827271238774857,5022864865791041648,481955559441813248,7052633652981461056,2179833427043790863,1870220106538922720,483257449926696928,9326677420111759502,16160918714931086468,328202705956826225,12703494267759233796,4674829133886275590,17613329662713269056,2620448814082490425,13483227202351415776,597769954582426079,5366922963971469744,16158990093431089082,16788769167737731506,10167926467779605504,11470109714918623152,56046470024338932,1946030336017891764,17295471004681831685,11910619253065504541,6189949152290713605,1032585778049109979,2184744300520494495,12832252534270755295,12683620135544179540,21151375273500253,3337478577382010881,6265990684899325147,7417961971118200661,2296864720804779281,16072730510546362529,13087212062864277873,265959226434057653,5755613113661715102,15800035958683351936,6150610135107543045,8094059383658389072,17316347921567667936,527449065026348406,6162015373898354174,2092891655207595528,8277724898623757904,12889419815705248448,235314947]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[w290,w0,w8,w3,w17,w57,w426],[w311,w0,w8,w3,w57,w197],[w344,w0,w8,w3,w17,w57,w426,w197],[w0,w8,w3,w17,w57,w312,w197],[w0,w8,w3,w17,w57,w312],[w0,w8,w479,w3,w17,w57,w197],[w0,w8,w480,w3,w17,w57,w197],[w332,w0,w8,w3,w17,w57,w197],[w0,w8,w3,w17,w57,w481,w197],[w128,w164,w8,w3,w17,w57,w197],[w128,w144,w0,w8,w3,w17,w57],[w286,w128,w0,w8,w3,w17,w57],[w128,w0,w6,w8,w3,w17,w57,w197],[w128,w0,w6,w3,w17,w57,w197],[w128,w7,w0,w8,w3,w17,w57,w197],[w128,w7,w0,w3,w17,w57,w197],[w128,w0,w8,w3,w17,w57,w185,w197],[w128,w0,w8,w289,w3,w17,w57],[w290,w128,w0,w8,w3,w17,w57],[w327,w0,w8,w3,w17,w57,w197],[w0,w212,w8,w3,w17,w57,w197],[w0,w212,w8,w3,w17,w57],[w164,w144,w8,w3,w17,w57,w197],[w164,w144,w8,w3,w17,w57],[w164,w0,w6,w8,w3,w17,w57,w197],[w164,w0,w6,w3,w17,w57,w197],[w7,w164,w0,w8,w3,w17,w57,w197],[w7,w164,w0,w3,w17,w57,w197],[w164,w0,w8,w3,w17,w57,w185,w197],[w164,w0,w313,w8,w3,w17,w57,w197],[w336,w164,w0,w8,w3,w17,w57,w197],[w164,w0,w8,w289,w3,w17,w57],[w290,w164,w0,w8,w3,w17,w57],[w144,w0,w8,w190,w3,w17,w57,w197],[w0,w8,w190,w3,w17,w57,w197],[w148,w144,w0,w8,w3,w17,w57,w197],[w148,w0,w8,w3,w17,w57,w197],[w144,w0,w8,w3,w17,w57,w191,w197],[w0,w8,w3,w17,w57,w191,w197],[w425,w144,w0,w8,w3,w17,w57,w197],[w425,w0,w8,w3,w17,w57,w197],[w144,w0,w6,w3,w17,w57,w197],[w7,w144,w0,w8,w3,w17,w57,w197],[w7,w144,w0,w3,w17,w57,w197],[w144,w0,w8,w3,w17,w57,w185,w197],[w144,w0,w313,w8,w3,w17,w57],[w336,w144,w0,w8,w3,w17,w57],[w144,w0,w8,w135,w3,w17,w57,w197]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 537) (nx := stop_x_7) (decHints stop_P 3328 [4268145933938439136,15195157280829067272,12950112814651006721,16196947513849340035,8786587941866602559,4315871158185734368,699096134625999771,7929062799722757019,2666006776260893595,6980358352253406976,16169879603182165760,14990124969178920689,4997593906767060739,4468134892250464693,1968548033597561605,9808259789900240352,1178623697290809568,6561183906418319376,9288815975923745,6031005983152263131,3148756169719219125,266294922097857050,2378052275728887301,14231660373626442240,2394597534418999377,8197967555187200,4252439148849324065,12826483302148001536,18402234743622520576,266100366489896733,18050954110648054687,445613234591085209,12698914002229393519,18437772788705243587,136020601527918624,17482419191017244782,4012759907301449913,17896753014555795523,6566776609102072333,580410889010545243,9635454692738599566,11754882360500362754,2042400649712361505,72354469997413665,150220639242879278,5995682742271946785,13937852638660592053,13042544574347478281,5755617928851837185,1155749125864314161,5836805975020798259,16191599480694235157,16170321856728248335,7521028832914774817,2309552770270768648,4468149189454340320,16626900200927490,16157574899525930498,4468436215261225134,16187309388757406241,936188031754887200,16187256611628858563,7202133258654319153,17151027004899865824,11205863660940178179,3521836010281947184,12817389305898172656,909461087442219832,1098327045178263694,17512263690916335111,47866105877735949,3449910368058347167,12817284319629490352,16193609317376843809,3810074978831843460,16146303094108179584,11592014206211256375,13478712225574281355,13406636512961917152,9292298706574701536,6562272979858808704,4467999300952916251,12817315478938640411,121626936920367265,13266370865454521150,16150436111761591425,16179428093132333088,14428971501964222496,17151979041354452172,3467804921232698890,10234096866520236909,11592037635256552968,16193552321387300924,545462400841736323,16073240460373572126,16551256845095668113,1288177403561904129,1158234413780832258,6569080607517840096,13078834993912980001,16946484759071576597,13092110731302338651,362576445361496334,1190373094133342510,1154524593122532184,9430572941711510818,2157887388925166512,9393253806933475449,905750986242401712,9610927463780554480,4469831453653313264,16207053937987768456,6579761393756576610,16958074967052779706,6559023802639975861,6557342122830574939,9436464767736043099,434235579013225451,7353821558097687854,13740493137818375776,11171512696042115077,11170786391752575408,14336824443650813709,2158261062602367455,11664295480153192106,11664042565437796108,16138350651606719231,13033529738185280336,18352696954474989566,16172673259850959373,46357473967274480,337747767265976299,7520343834005734430,16956580611973245704,470742911224251883,16162044638203407134,689577606738272416,2161932665443190798,16094464282029317979,9705123100307099297,16149603759288156294,12702126007216791599,16956580797866077707,3316692084051927124,10877794021160125444,3387833893933922528,6576858408157580810,6963397219915869700,10079156320987907652,17704178916347904224,6908621839654707210,301182641615692896,827255137175342596,1112208298602355456,16953027111869613118,5799261884620931301,13084447132461189968,2401749333937561173,6354391200829670661,6559023802544941838,6191075460419114245,338422692375959019,7302282232475222096,8451941807298731696,6105275055600457141,6176393670201266721,7274405124486026475,16078378626183098592,6588212161255704465,16165026226593728015,456376881978430819,12727325507651830270,2228044993553718784,17789318585425200560,9286572929991068173,3545421451309928416,4866970025273271058,63388610356527043,1372223733828385537,2392443797862735665,6142542513119039715,3509203591899574331,3621793652080128179,262056653018571555,8643326066024465219,13493700046649232179,4662275936781318979,873121234617049267,8643458028767806212,3477273551830254468,5746656944420663995,13969927566509408196,3709630963649655603,16082635816796107556,13065981643039044801,15339379206756884227,2410141522081221426,2157289237713649922,2331494736035971708,13991889244629511438,12830804825302900210,2164579966382223811,12402345724088395554,4260066064007866299,2160815087908941832,7755998307259899868,144150381081603250,1010407260016128059,200128902252507739,13969888657050119280,2510525279862988927,198404927673979359,8071663442857218527,8337201106048385069,12789573784124205,3292608175853608434,2312811834836639488,6562344035936117169,2093646453514764833,4264687647166635504,10168549740529570271,2034221650096692720,14027901389734393116,2455026748594661569,16148503354190011681,2715705784137687074,15157709665288106450,12685463534801375753,12689977286419357169,1991078882280407473,1953958726068990651,1067880104946352268,18239000151695684016,15603848671605677488,16113208222295373497,1957040202985631969,12245887376600203298,720607980309035442,12705463998699559694,17438537119876464131,2163453805789622938,6567057634737652225,7329078439063527648,724529478715391490,12834707318311356558,16943070012674735625,2657271690248979179,11748636933269203595,6667775797868113035,6709782938005507019,626810073971937759,10073154555900300043,10061047824782131403,13097571675191425547,12731729682002295600,265915447072469176,10016816869165555771,12698966835302957100,3462345295483581368,8728332190217863179,1153239932386533191,16275850978475586304,2418630090369930244,1996443864399969147,12719370893600062388,6591997723829731761,3461987214537764955,1803668493296251824,17388054696086135263,17325428344493669917,8195317798474068308,4308664671226236929,14392974380229582704,3177133192212769918,14635780387822027232,2076686562941208635,12685709735856309071,1065079420430781957,14339509673130656688,13747021328480407054,16073363317959889843,13023084865765490145,5259111381547813792,17504961722588442756,2161694694660879538,13094136408177762063,4548055150810488597,12613175970325049499,17830889197139931198,6853898426228166429,5747996460884623536,9159748735830372403,11610632452066456609,2526539326500770330,945177686561726731,2440139498678459473,112341441482592786,1522529284610150737,1194035208839450962,5913724643343196048,4110432007959478587,806341787230543353,11237008401842017625,3030940908613884249,802497433888137505,1280494611965477665,12254349633379187538,17443040640608838561,5859501017167633693,5859769297115631953,6016279086895938415,17428820974454915909,529671707111317372,17230192596138048247,13598141895422189040,14989588343182385260,16094558501018329147,807235302321949937,16198152318703768032,1]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := [[w136,w144,w0,w8,w3,w17,w57,w197],[w144,w0,w8,w289,w3,w17,w57],[w144,w0,w8,w3,w17,w482,w57],[w344,w144,w0,w8,w3,w17,w57],[w218,w144,w0,w8,w3,w17,w57],[w144,w0,w8,w190,w3,w17,w57],[w223,w144,w0,w8,w3,w17,w57],[w166,w144,w0,w8,w3,w17,w57],[w188,w144,w0,w8,w3,w17,w57],[w148,w144,w0,w8,w3,w17,w57],[w148,w0,w8,w3,w17,w57],[w477,w144,w0,w8,w3,w17,w57],[w144,w0,w8,w3,w17,w57,w191],[w332,w144,w0,w8,w3,w17,w57],[w425,w144,w0,w8,w3,w17,w57],[w144,w0,w6,w8,w3,w17,w57],[w144,w0,w6,w3,w17,w57],[w7,w144,w0,w8,w3,w17,w57],[w7,w144,w0,w3,w17,w57],[w144,w0,w98,w8,w3,w17,w57],[w144,w0,w8,w3,w17,w57,w185],[w144,w0,w8,w135,w3,w17,w57],[w136,w144,w0,w8,w3,w17,w57],[w0,w8,w406,w3,w17,w57],[w286,w0,w6,w3,w17,w57],[w286,w7,w0,w8,w3,w17,w57],[w286,w7,w0,w3,w17,w57],[w286,w0,w8,w3,w17,w57,w185],[w286,w0,w8,w135,w3,w17,w57],[w286,w136,w0,w8,w3,w17,w57],[w0,w8,w450,w3,w17,w57,w197],[w451,w0,w8,w3,w17,w57,w197],[w0,w8,w3,w17,w57,w483,w197],[w484,w0,w8,w3,w17,w57,w197],[w422,w0,w6,w3,w17,w57,w197],[w7,w422,w0,w8,w3,w17,w57,w197],[w7,w422,w0,w3,w17,w57,w197],[w422,w0,w8,w3,w17,w57,w185,w197],[w422,w0,w8,w289,w3,w17,w57],[w27,w0,w8,w3,w17,w57,w197],[w131,w0,w8,w3,w17,w57,w197],[w131,w0,w8,w3,w17,w197],[w7,w0,w6,w17,w57,w197],[w0,w6,w3,w17,w57,w185,w197],[w136,w0,w6,w8,w17,w57,w197],[w0,w6,w2,w3,w17,w57,w197],[w27,w0,w6,w3,w17,w57,w197],[w0,w6,w3,w205,w57,w197]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 537) (nx := stop_x_7) (decHints stop_P 3617 [17014026279808008720,5628919207057273824,3593908915458519264,3316649455246172171,14684939663501214175,54143744484265478,6583065415633789407,16198152318704546271,8223920493869212177,149709963371786785,2042404761287921154,9566979287450913,16153323424178045185,1562995498775855123,14339510081965665314,2339041521631056818,16697259902832818,13059881482816983746,7013861648290029571,17150320917267620064,7302232753085312514,126241389801099488,1360257658100572219,1165854102116827650,148814643046773281,2385873923082154526,12831354718524679093,366221836324700688,13840370964457591328,2158848959859130897,6169049809841750078,363032748213792924,17428686544206153022,207042508726776376,5917308656149674772,11601872686230328242,16078292751536403002,206920744251495682,2040501515874017814,4110433713959081249,806341787230678521,11025620681732625753,3616586422971226457,3947971180961510155,4594590537532244703,2536157722219184863,17596747025648464435,12629018659486430071,3311329832191861298,4847404677945312001,2390834490033378015,9170370290062197508,4696678281133915959,16139851013783891443,14194339358923212306,1693110515637821775,14211980617941258274,2423268591928037905,3310341654775472386,5859676993264689585,2040501515874017569,16084221099714417953,3770988513768721682,15920556708512515124,807723617700815583,12907934664545679231,17959001964919402640,13621985052277860365,2525167243495520979,17551129039980388107,11592085344868053549,16091974942926626623,2558658077765088802,16091628997604225587,1128419573580644256,16110379393845890869,12939039615993067810,16077446808361643504,18018332133174516514,2390322958116195833,2067751132655136243,3310708930850702651,206939161326789090,2453901055161741850,4274498535125168075,72339214811656704,16072786319710617902,13066011016684058785,4468982260492852995,3310745922599519157,16083249212528986899,2356845914182513714,16672027070642958,17884602756027003615,206922396744061741,1359854003343601141,18208655975604432380,3220570385068122114,3313016409247398859,2306408161464939187,17297397891815113216,14627915663427035320,16069889384648489931,12745251832483806514,3243643620975369996,3314423787546148875,3443886119794695940,4818574235464350896,6925955826226310643,12698757524490411776,2157470773840491452,14644522686077455274,1726359557773934815,4818584080125461424,16072786379347374086,17343890745506791426,4818620758385259565,4259852480354721288,6214407916227780621,456388448339632225,3311837733345940190,16079577862124729040,3112796184409804578,2315659595089494556,2157787846475260640,16078667538670378773,11233930212440459842,4818570968894751455,17333402365841387005,17343453282956211245,16117770587159336237,3317112833978528338,5971491996759773919,10090536864081718774,11329803896153283899,63759777206034333,3311026504421482766,3310741670289678741,15142145525963534757,2410039272617878041,2450047608898318848,149111449981030432,14208280448835051552,14218960434225143552,4468988926535851785,3314843804498790853,17933345871145132187,2331490233295571725,14284864013932036831,49785534354949665,16071955047797436190,3311029365136974000,17306756172441920262,14627914999735070195,3475445063146128331,1598198091049119746,4469543213283193600,17356927870960913155,834208040647450698,15253895395848282059,12730897536931377152,833412268952837888,809725696936173515,50461183956747193,388117763507392656,16097604434962455728,13599938543503849314,3313596951445683379,10821578583173017797,12951420396632695519,14693589654650286092,13127426337750082271,7124631036139092747,16157512204359237821,269283657865170096,2968204155529591076,4661429084147015716,16109379942144062523,17946404720937484658,16225893318388903981,14684831885265350137,960075772980139081,12701241759007531508,11664056971044113228,796577907287460767,4271735574369680192,648608477155816448,8277412902765608452,9740713641818664437,14642941801908068096,16115900301387221819,14627915662688521074,16442061954212379595,12951420396632953567,12698843564913061900,16077298715878702595,6657411094442806386,15483405265582153827,16157523543576251914,4747003876715411814,3312998817246286559,4818802320563846915,3314441376577638341,4905228422330839285,16159002817806675442,12118766344073282,589393549234929999,2895234027923538655,8277405027713092507,14042414596693696067,9430340808425210895,16151929114587573747,12982485693442882624,17319437800540528451,16136729474747039789,6773982849164774178,9082828543052528822,2814183202367779005,143556296342994438,16184615487301160450,8277350079739211250,6574706459823259138,157053222460075504,16072840054531957471,16198284605538395714,7124965287666265589,17325382815095775179,644017800648769573,3346984017159269376,13203162072894341164,4254506850650873603,265777273746207431,14630799924970708798,11578959341989966570,3314843529765718843,841822073348403259,795460426068638219,9812763235114528827,13221341466899570432,13206603029300540583,8883147643195718519,1009441697417377543,12995996493280919786,522428014471376899,12262743251643760448,12744979911023657143,8838364794713753413,2193318181240584960,4263906155996900588,16070913914266184940,16101407365817961346,12889522233277658544,17573110633071655683,5168954454627277581,13223377128054568884,12716858031450884935,16158986620853335207,11529848374477996098,721108826332594187,8072436267691991210,3311272623228158687,1005493767106519192,12686260478939477099,13105651228585617157,17356838171353396659,8867011203845650701,4255347154156913591,8096071020959506400,6573977504341811230,12961527050654493408,866096341642579459,10019932695565970928,11745440617658713015,11183247322347741952,4302063592127073072,17708732293494080564,5454849513206380589,661450508757664667,16158980487260611328,1963570206359084834,751540044053034928,11386138761254451982,16157752208595487922,135985414991982623,12912865630481150590,12905972791581408771,18303159952446541313,6774033118023162635,16193693024617369090,16187028329827197088,16365524935123132448,16150718080740294145,9286487912878047411,13177544733375903712,12901470635062636035,10030513687341564851,310194990178381792,16160415211596787783,8367138026463245073,4819075295535448800,136249284847186656,5623782567134576926,13691302484283113483,6777001304960065595,1419777442905251899,5035095039374542048,291556057061384379,10233055796780868622,3311236524081697876,2441068791278395417,265958845484359883,16157629043007424526,16157601801053479444,3317642050451869730,6337160619983774497,2308159823156212353,1880835654344417503,13550770570778380818,1159164472056480001,12955795953923338754,265777331627559683,1169752828792545582,11664441361255563571,580410258348302443,16156995656077064782,18081964658759590127,16173823604241260704,16186183929147981963,52371590149440944,13404973154321855728,3314843546629921536,13403384151110274824,9947192977229134336,52362383439462890,1039055786156800168,9204048317426400183,16099137973869258611,5980603746475703216,13448701622370891791,837870440856395952,12745023249770920459,795917138837501627,482029058898135978,5476527977402654510,837746693816452671,484313666580843376,1013220858680227504,17324058524157772266,1038924600403073325,30294205809262523,9707148935574356104,795813365009771402,864720944129950186,864704438559579021,576522259633725211,54166456823672840,16071096129024950471,14340977298552786096,12682356937271549440,1983869102443311297,16076443879154168031,6564854557011196306,902831571927676343,794320228205658544,3461860786849735391,1008999846477237051,13393770223256863203,5755613113667366384,16188904771564024752,17909615859312871600,5192079399567968269,13660226674920261691,12158183025733061112,16193829484259642251,3312594203406023616,12685385652143852438,809294093530958704,13309043655331328176,1050146904704301827,13006640915126729867,840115053044927235,17955279760904927755,17338811415087063775,840684588886306777,13406770827361302283,8968850393883451568,13218525464198086583,17853010953599236783,840496425183427117]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := [[w0,w6,w3,w17,w57,w130,w197],[w0,w6,w3,w17,w130,w197],[w131,w0,w6,w3,w17,w57,w197],[w131,w0,w6,w3,w17,w197],[w136,w0,w6,w17,w57,w197],[w0,w6,w3,w17,w482,w57,w197],[w344,w0,w6,w3,w17,w57,w197],[w445,w0,w8,w3,w17,w57,w197],[w0,w8,w3,w17,w57,w240,w197],[w157,w0,w8,w3,w17,w57,w197],[w435,w0,w8,w3,w17,w57,w197],[w0,w8,w317,w3,w17,w57,w197],[w7,w0,w98,w3,w17,w57,w197],[w7,w0,w3,w17,w57,w185,w197],[w7,w0,w313,w3,w17,w57,w197],[w7,w336,w0,w3,w17,w57,w197],[w7,w0,w8,w3,w17,w482,w57,w197],[w344,w7,w0,w8,w3,w17,w57,w197],[w444,w7,w0,w3,w17,w57,w197],[w7,w0,w35,w3,w17,w57,w197],[w45,w7,w0,w3,w17,w57,w197],[w7,w445,w0,w3,w17,w57,w197],[w7,w0,w3,w17,w57,w240,w197],[w157,w7,w0,w3,w17,w57,w197],[w7,w0,w485,w3,w17,w57,w197],[w435,w7,w0,w3,w17,w57,w197],[w7,w0,w317,w3,w17,w57,w197],[w7,w0,w3,w17,w482,w57,w197],[w344,w7,w0,w3,w17,w57,w197],[w104,w0,w8,w3,w17,w57,w197],[w486,w0,w8,w3,w17,w57,w197],[w0,w98,w8,w289,w3,w17,w57],[w255,w0,w8,w3,w17,w57,w185,w197],[w255,w0,w8,w3,w17,w57,w197],[w355,w0,w8,w3,w17,w57,w185,w197],[w0,w8,w135,w3,w17,w57,w185,w197],[w136,w0,w8,w3,w17,w57,w185,w197],[w0,w8,w246,w3,w17,w57,w185,w197],[w0,w8,w246,w3,w17,w57,w197],[w0,w8,w289,w3,w17,w57,w185,w197],[w0,w8,w289,w3,w17,w57,w185],[w290,w0,w8,w3,w17,w57,w185],[w0,w8,w3,w17,w482,w57,w185,w197],[w344,w0,w8,w3,w17,w57,w185,w197],[w0,w8,w3,w17,w57,w437,w185,w197],[w0,w8,w3,w17,w57,w437,w197],[w487,w0,w8,w3,w17,w57,w197],[w340,w0,w8,w3,w17,w57,w197]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 537) (nx := stop_x_7) (decHints stop_P 3801 [6696860001079659274,11736234329086401776,12685689399168085492,7713381982046399984,12729998320699750072,36171639277203200,7651042579549220971,16622793606449046239,11559456028903484913,9705375423347228779,7749154228182365880,1011986794206134506,8555162586712424938,18060243308997961399,15433256191045646893,822934634840656810,12820335200927397562,11736217263248206710,12262856993058240381,3316540348501199723,16177176195303137387,3311748676827013248,7497233342209712362,2206940817041067528,16211320321254684384,16186183929147981960,17295722177489667504,13404973089962262644,3314843534281890560,13406761850830802696,13303827605534848768,837798135031406240,11591984798562486912,12684397161608719856,10583178475504776886,16275778210382153742,9261703166946586098,1006567823297523935,56192600808222923,9800050173304349407,6558842818494225280,605746820046446560,10019946984923728654,12889036080558410666,627836799045660162,508778244049230638,13309744155289422622,10041703485981375136,16900016046947546568,12721312187294617088,6596370347867188744,51968098325695344,6605104496647998284,10017606851279456395,13306079197234176091,8230911204601274376,2630511329727930475,30261042817982332,2423395237610211316,103829223233384449,517950249937936764,10462724174906668864,1194580295116054592,589410459090878771,17798262767207243900,6426064342515455789,8192057144144672512,7743688465608372251,504526338063569337,33503700015841401,9735493184909248456,1979464369237884056,12079131876939990891,13164268156530868763,8194377262708573883,16158988561816203847,8277420530666061890,17775926572895664898,12970400215850483767,8133571864779272193,594482536821520128,72375468890802248,9593077878432932897,1518312315543821057,1302970847485826325,4734502872950481185,6168825894891820059,1692081468579362716,1707340438866867612,5859465831450235217,11606358024483066193,8136167247737959033,10554099396150662489,2042408338533782034,12832640861149955361,10527579165988888839,12763578825847674747,9658532844236012407,1440598944818389096,18304614634738945544,825284914655430144,4469546041519236203,555204197716805300,34671948902695966,8864054797640141748,8072436267562468063,7728186524918573931,9511720589144320768,13007669733626693696,11181865792366643057,8615803427978967924,12209706887668472489,1923845251040126843,12811880647099881744,1195443403503034133,8863516662156498832,10889307460744977967,1709533398272930199,16075519134229698427,1160367859718101938,12761866205670580548,8142791504320678519,8395003801694677617,124888516526623665,1446803456761534321,9206571230496809439,5747006230435928859,16147570363125208091,12702131229862224035,49724176862367243,8114272946327422478,12817390010063328480,12786196196234394369,1951659534924913441,13194170024381333943,72087399035334657,1953164026877509648,1158007509143395088,13259072341154419952,12889040106624321649,12689744558493381051,13905932281533500935,16076443864903959681,1663829034372111538,14679325815499240159,16146665873781825099,17368258265374265361,847008799699023917,106750491744058491,16431102263171223579,18303678784292003329,12889154662528059394,5280755328261496334,4255343161423672288,3310674507355685088,842181024480944123,3449892862460559844,8133625506927691697,1245544677695059856,8967935093721471927,17582171174011519711,8174439528806820909,3316832388925939824,3315785151599291889,8077558914650435697,9625001058405194512,10498700460250137017,16101178441119697179,12046556159565366210,8720939684597335920,14411649681413577472,10990783564018598023,7717894844498966396,1949620721398323975,6642233435323895303,7730508693471214443,5150916514353268404,13526350393569572791,4643336216578897910,16081795735116821627,14424457519897115361,12712385216960807040,121676664152262327,16170321826704187419,582088091931619442,71502400916949006,12787762099527224840,1677609217467355163,1160727036889760955,12978017607487865207,1446803469700134833,13938952978612622356,13238075034871776335,12760866067628147063,10914886638636177329,8609608641432615710,8183323630767243633,2157605827728971697,9329489243138363854,10101001874960750537,1835623570669075313,8624810652966812567,11253916556460129305,12713908487596323552,9259998831153593867,504503411415737312,17391524560074682654,5484827655479091252,9870498338583576923,6560461527292344091,13093952150206684024,3314932029245808401,16177070990128193009,9732428329863109394,1011654081719152641,1009525405960932866,590449894545296906,86430478220079390,1011126314907601598,722825584354430472,10500492203969929227,1368540581150580763,1011214255821098503,470735976822017544,2183648133874597383,5387113425304960768,17158136100183632654,4619319108109748148,9430307950431453627,15051082956601685056,14712679718514980823,2383302723430630111,17590499470363802130,3310357790740048941,11604439262453572092,2430537667853754624,868614317997425152,16078431349994741793,38612594048696706,3531737190427733492,491739064408538131,1009091095194303552,10183693946455044,2102601389527010171,2157430126004985920,6092812010255474495,16187254301121658964,12715639771637211252,8482257667687992327,9430608950985622727,7728705420599025728,16069323820053410016,3310627175226280338,1971198984829853741,847484891403907511,7759001628261085260,557156920509465707,12805616672669179399,8880304552825352630,7728301990047337595,7748082980434457707,842301530325573495,593914726302733023,325067654021963883,3315184489153965559,12889139111346767543,2193261174681201544,38314044031744875,8245297003490647659,483870912624773754,30241429368525535,3887943967400493192,11560844825646338160,8871652426036769956,8102458533095950459,1040966432264629745,827386554468067072,13866770631485654400,5510848653746318836,10662503973231986465,16171027880830230384,16645344629860609522,506785492527744690,606710975960375415,5509919754291268727,13165992520443791218,13294775693821259782,827270859587094198,824695000668244736,554141493170255979,827439333991152395,16081799774078008074,7755206081772969410,11574400265484991232,7741695516295573002,9802226290336137323,12538279109954399099,6221169065833062564,1155086031138758880,6575732324837732778,4937282205080727988,2601464002333749688,17428650186759674651,12745216639548835254,6362543943704146145,2385635674802559832,8867273064597560091,8866316077302617360,8897713958719019899,3310280982470293316,5222905829245287245,1946030321576541000,12746497252767414202,5859553999078273207,81347510879211857,16103649270071169313,1709814968772704690,12733841092079826874,1683068326493405719,12830787030396635058,14231755002729248695,8863402176724211793,2412534648733203211,1563384657407513121,2042415222536278050,1519140385104561441,2382990333124613397,4734502891914791841,14220609553455780891,827390340124226761,8870702948160330177,369758205668076049,2021541746138019073,369693252598727969,1558563279894221345,2400789486063669669,8866235344594345458,8878764561343051699,17822182029265147827,12912408431292841261,1302960111085755408,2175155]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5 : List (List Nat) := [[w232,w0,w8,w3,w17,w57,w197],[w488,w0,w8,w3,w17,w57,w197],[w0,w313,w8,w135,w3,w17,w57,w197],[w136,w0,w313,w8,w3,w17,w57,w197],[w0,w313,w8,w289,w3,w17,w57],[w344,w0,w313,w8,w3,w17,w57],[w336,w0,w8,w135,w3,w17,w57,w197],[w136,w336,w0,w8,w3,w17,w57,w197],[w336,w0,w8,w289,w3,w17,w57],[w489,w0,w8,w3,w17,w57,w197],[w0,w8,w135,w3,w490,w17,w57,w197],[w491,w0,w8,w135,w3,w17,w57,w197],[w136,w0,w8,w135,w17,w57,w197],[w0,w8,w492,w3,w17,w57,w197],[w493,w0,w8,w3,w17,w57,w197],[w447,w0,w8,w3,w17,w57,w197],[w0,w8,w494,w3,w17,w57,w197],[w157,w136,w0,w8,w3,w17,w57,w197],[w495,w0,w8,w3,w17,w57,w197],[w0,w8,w3,w17,w57,w496,w197],[w0,w8,w289,w3,w17,w482,w57],[w344,w0,w8,w289,w3,w17,w57],[w188,w0,w8,w289,w3,w17,w57],[w463,w0,w8,w3,w17,w57],[w497,w0,w8,w289,w3,w17,w57],[w0,w498,w8,w289,w3,w17,w57],[w435,w0,w8,w289,w3,w17,w57],[w0,w8,w492,w289,w3,w17,w57],[w495,w0,w8,w289,w3,w17,w57],[w308,w0,w8,w3,w17,w57],[w438,w0,w8,w3,w17,w57,w197],[w0,w8,w3,w17,w482,w57,w499,w197],[w457,w0,w8,w3,w17,w57,w197],[w344,w0,w8,w3,w17,w482,w57],[w439,w0,w8,w3,w17,w57,w197],[w0,w8,w440,w3,w17,w57,w197],[w0,w8,w441,w3,w17,w57,w197]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_5 : LevelN true stop_T 8 stop_d_8_5 := levelStep_fast (nl := 537) (nx := stop_x_7) (decHints stop_P 2489 [10419773905004696187,8977812172225211255,8865866895020030857,13238658121980381479,2157953986810450583,8626568059733521111,8876198605842250386,2204366304246994873,8626959743894853527,14391665722765326633,10232990751411108647,16177176740003635307,9827047765897765028,6931004773064384006,1224185184447760488,12683456959704069397,34805363742995655,8576907606013407239,6446256248438094667,10526518416271019669,1536109517805688247,16354735943355878171,10906393916329362608,11867465169991952725,16699098860180336753,12689766089639751681,12805829098136367537,81376073129818517,5841750501448810785,1303556046380421457,72781150552156962,5913724944061953833,10552514615471710232,10923856478437085714,2456468758216117927,16222345574095492441,2427722917742776608,16347821602594562315,1234454807193961748,5859553999884210450,3327581859379620433,837706991848739153,16264005389294615067,11272986736348977602,12682433899857400245,7422055351380089460,5870165892149284343,16664642757489450833,5410927365830324659,149094769318654283,12778137181402280011,1989558711751062596,16264468695583338779,12709641249701432833,8194263366816694705,8582578522981014284,3031510968883544353,12250084152637981035,1702387400004079799,1518030910947397794,3072064165856482581,8825538311481882529,14220610681317953770,16186465211918327417,16152406495374925856,1288174406447653024,9142328344753078579,554065933896415712,8600500926801240140,7531740440902754380,55978846559564256,486072582702761992,6565692489549485054,18304995502273026843,2163510567046789907,2513150293846266401,16150257914443993056,16150368002874413585,2308185062220323617,72389650864275994,6588772538414801198,1562997631003690328,9583760200598160648,13492222633697170704,2163384645740175584,359727279566096056,2163478694090780146,18303019624844759857,451595676569070353,6775895301073173310,16171913831990693384,2162964085864401825,7120999159231979547,16166545462592124552,123582925259014577,9082233085049757723,12832358125987291169,13281702120372511393,72389650862180129,12803740024186085678,2428020857709811077,410392796140175707,72087281209509968,723871040988910334,6919789675053916688,1306339652023484773,506178929780155360,481921308206432846,7928555120407752194,2455044401201547272,3316534030969741659,10245114872742289441,72464586516051329,2390849556758794273,6162532877288430350,22888924968340488,1190425867839471906,16173026175100264738,5913724944712385056,1157427418732896264,2017962289606500576,2504601017732169761,6141551376444367148,12766616459517227067,2390320702522727507,3179606568355248896,4263906095509172939,144778205460573228,265777438414520322,13897892037132470062,12698751945963223923,16090802589211246083,17357096302303644642,18304896094462552365,81650696547336704,1517751420887317310,5859465831450271237,5859553999880065313,2174665951127480657,9390589685960287617,1018205999814803819,10921812466527514096,5840790036300535566,10922734474208825879,1018096095128541591,9593077878379110935,1234357181246173697,2400789486063669522,2196003282649294622,14220610681317955362,17365845364335976057,6153007884385939556,1011026089008578054,2333240649048395272,1563348446772076256,1793241184153241378,1157450541264100184,16290329161793282306,9608530341685302704,2307273567024215232,801787235090825730,57175372876083723,16347789238826945483,14627757502447493166,57205163399360736,914434897958799055,16069882219903892656,14645147093694462930,16179428093140852795,5755613113657974816,16178429105749024544,16146901103710122769,16145771944191877167,1948546674172758088,751540017742459616,3017553452111805198,16069055263355412960,8584389104277258930,7413063722460907522,7196781967346370664,6971537178031687189,2454690358083061333,13050871082236229025,2297644277656868885,5623330951865795154,1009369335506975265,2454497372365979995,12683740876132909791,3607442332029629877,12898893037372642739,13512263740379141,16439300008727162433,13237240586458739746,2181348212535862341,4759032970511496219,12972342042098424699,1982810950953814085,10170737301197535808,13818257243979348900,2717842891152142773,12804375531055330556,4468168973805953463,6566301230600946184,6590373442270579312,5478759517452089088,9359143543600181767,38381045045654728,2790643476652841804,6566348336706650242,612525126424866290,137556404344]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := ((stop_d_8_0 ++ (stop_d_8_1 ++ stop_d_8_2)) ++ (stop_d_8_3 ++ (stop_d_8_4 ++ stop_d_8_5)))
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append stop_l_8_0 (LevelN_append stop_l_8_1 stop_l_8_2)) (LevelN_append stop_l_8_3 (LevelN_append stop_l_8_4 stop_l_8_5)))
def stop_x_8 := toC16 stop_d_8
set_option maxHeartbeats 0 in
theorem stop_n_8 : 277 = stop_d_8.length := by decide +kernel
def stop_d_9 : List (List Nat) := [[w20,w0,w8,w3,w17,w57,w197],[w0,w8,w4,w3,w17,w57,w197],[w29,w0,w8,w3,w17,w57,w197],[w5,w0,w8,w3,w17,w57,w197],[w30,w0,w8,w3,w17,w57,w197],[w15,w0,w8,w3,w17,w57,w197],[w112,w0,w8,w3,w17,w57,w197],[w0,w8,w3,w17,w57,w426,w197],[w128,w0,w8,w3,w17,w57,w197],[w164,w0,w8,w3,w17,w57,w197],[w144,w0,w8,w3,w17,w57,w197],[w144,w0,w8,w3,w17,w57],[w286,w0,w8,w3,w17,w57],[w422,w0,w8,w3,w17,w57,w197],[w0,w6,w8,w3,w17,w57,w197],[w0,w6,w3,w17,w57,w197],[w7,w0,w8,w3,w17,w57,w197],[w7,w0,w3,w17,w57,w197],[w0,w98,w8,w3,w17,w57,w197],[w0,w8,w3,w17,w57,w185,w197],[w0,w313,w8,w3,w17,w57,w197],[w336,w0,w8,w3,w17,w57,w197],[w0,w8,w135,w3,w17,w57,w197],[w136,w0,w8,w3,w17,w57,w197],[w0,w8,w289,w3,w17,w57,w197],[w0,w8,w289,w3,w17,w57],[w290,w0,w8,w3,w17,w57],[w0,w8,w3,w17,w482,w57,w197],[w344,w0,w8,w3,w17,w57,w197]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 277) (nx := stop_x_8) (decHints stop_P 2872 [837863845682606258,12733569995081754295,1012088087612493296,795920870990871403,12734503681287497999,11179940583393245616,8983570692617140658,11676613517374073266,13405985438166394635,3528425686864366496,8944354073749422327,3072207071811911903,12725970830585703074,16157512150624701184,1007593121599044018,9582446210884279164,792839899996470075,13380312169388961822,15926611313008772787,13806800112683256240,774823304437471217,12752521985157774235,12947914465604661424,12732506209321071536,2791035771601664944,8939072082801217387,2790463483138261215,15970327034278256525,12880842538863473138,12869916342047325104,2245522268710148905,845291279575216685,12734966691490463675,14684463820520009915,4551944121713162683,8939075382073667765,802215826164866971,792827849928802827,12949731515673806512,12744343278241647369,774813449003552512,792839026870630923,4295030732130851595,13402917041836581019,793682518676041728,5724884620411005450,12266402106130348559,50220653171744779,13380206588605690079,482161395161805753,6849727643145668159,17441045522532187936,175673304983232541,268439626526076930,6849413590827088891,1134820003926474530,16069898725463408560,12838685156832050177,1131178641277860611,3171162148776951728,134996985503985696,7714588852469078797,17337458559477127995,11181763905255485499,16129635166379355147,482055587032051985,17296553454000106395,12725814654009401419,13382925403844251583,3268470632181825283,12881104428303040301,15253757474826300687,2157360492988445618,15569470625348116337,450079282629152013,2159593683547500651,1004515051459108785,13380470933589719260,3422490182297857801,2343207773012951072,11170917050329570048,315005721852731634,3391755900247276095,13765280908452093826,9260064230766939640,9223811132999803616,12725800747321899016,9509825618057571849,11177091953405397424,12866691707808232432,7642040940537428403,14697973131461573040,265778262575275455,4569756900212588350,4295027176196028668,13164192202646533040,4259626256892017075,16069354312996614299,793916720216127793,1287758672856587037,18241143098897599991,16070726294179872944,1005090027097238833,12719839472712593612,157065245103229728,10347875222230528002,4549181960429854502,14703682941593448463,15134583557122007263,2513232952316077782,14703672294365792399,12691263607895040155,13382675942938970553,11825872539009194752,17991998750462805680,774823326063320077,11181588235197045515,12720893099240327600,11198475010367401987,11171660121023025051,15416193017689471887,261454188264405432,3316910784767177503,612505352034070363,12732339176525759928,12822475044912302880,17776388515940141835,1005126373170175960,2158577732981300441,13380877245875614421,11180663929262218025,11180671230725247725,3080667487702559119,10327581546161048475,862703974875058638,17486364286728860349,17494741950072101897,12397225647992351916,2021323286412119218,13887921675926576300,14767561290367549626,9220590271629950415,15046933033049177274,5124518509957668574,13256834921586029215,17121539658583100315,17994518905610440461,17554973946442641320,17356451713175623453,13596609012357521225,13650938011848667356,13752527401745567964,16653733906533237472,12397192181183196171,14407223082681609227,16427359436707409051,584888177238412187,836275333000901999,16081399863416239727,12882387495546372032,797067725695094265,12734403390573948939,7502416896733518592,12712319910252099248,12864565254814146313,11169968176491322057,12869895797310790459,38826713629723401,4254664953270272479,266287470378452720,12397017250712969275,12692183628893625088,12294558268277891584,11619018693097339403,7781089222411680523,8001692513007300911,12733764581414976163,12159965263215422383,15051235543667665675,656957781219978717,12733659256357363898,13166960704054848422,17343567135523975088,11581580446725618228,18119871821156235787,840760771141943223,12734674238678480567,12735511010948987552,17780140645503383231,8033563909798911829,8142429645857403060,13814423239779904507,11033239367932517872,13813075183775945183,18098959445311602614,18116850364819639147,12735214237478751083,11221733802931623664,7713271391301602039,10212874776347653995,9437255048149837559,13502345523034288311,8645752362922391631,12389718598522465275,8591167346752485983,18424428008257389023,13526200201235576688,13344014747940478847,12645597287716166395,8554202523513646194,18120228118487611243,18426326966186522295,11664106399454951366,18118262486546245370,16089952098363112299,18360830090442309281,18157225050257488886,10364466503590489963,11093896320469376510,18098959730087763563,18116850364819696747,18360824386747624555,12703280093158486178,58792021380346016,12734491695284947758,12712237240671013632,794524741808480134,13405985393768181901,795881541311885312,16177072703721749213,12108068338794999666,845475012508516536,13793373330566021599,17838683326075571184,11221715857349664562,16138923840630685115,17345736452732926833,13526193899175635764,15830347019503842992,17430814986516093880,2159113979998989194,7742527471571611595,16072058111723167595,12736015970355032257,17347702397161158326,17357067300067044107,4331895145823411229,6637738167211704799,11581688267616755898,3246517383127540235,12163979735369458114,12013083315821748410,1004802696128886635,15927837317700565644,11578959752930046138,13410770511847728907,13887425185738001312,12402341198737931377,16076760755923443495,3029693488727966416,14708178730193440991,837874706122715634,2358315168963949067,15162403408203266667,837874435493071784,16079749694504352267,17494499847713858512,2159378214752594441,13405985437003070058,15050873552108129184,17473616769875828595,4399438226732547101,17485826617360047900,17337458058147917872,16211560208754806045,445674997141183730,12885326149652967600,13329523503779253504,724508545715342847,991318976470195696,13329264806877705295,818332548280838918,12684397546516623536,12752887285021609910,12752933795292778421,17337461846070811397,17857299191784500509,18105860332092099869,13164139426076100280,16069043240943941046,12718974660998396625,17703886658955324943,833693677334278262,17330573607746727856,17705262851910676378,481960957846285341,9227793933241416555,17463558237751457800,12838682482240025248,14119465634356799273,16078627114476053938,9435616756888186241,17828483974571127495,3205368723958917917,12829360606836368071,16079741662442695798,7719952454446249169,13166121466014906126,13814429785512422512,3436927606353241526,15122844312573563359,2161533568274088188,16135585968425697245,13814439698476548049,17595432848827610815,13813069880757063197,1008725776225711807,7275089878141856569,16099237461169581100,2191894288947921633,18116850364819663867,13033944726610160651,12734709423117877728,1117438867452641462,13814439698476544190,13717900656236885695,13814439737130663856,11591996112544773808,13165921352285284020,9151098379024063,2164455619033759791,14492003817540861170,814322466560962304,49748326511217416,6582890512420565133,17323945691046772866,13627314258268159517,9570394977734411696,9635460752249581675,12419709878242315010,11180290688793227275,16094469967849662898,12619285948138466017,3162053997123515837,13659663023325797227,3081956521827219125,16080031163171417903,2716395282083096016,13094619485309116527,6705281270907805173,16079452364743580683,16094488663369825473,13095572572779951568,2716169551172283077,14245085411694238555,186]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 29 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w0,w8,w3,w17,w57,w197]]
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 29) (nx := stop_x_9) (decHints stop_P 64 [12902639149710898975,1006221227171315647,4897752491070847853,11599442694868040015,288001660477897487,5763354139754029051,18071477593481000186,18427075992483724224,18157337197748690865,12464676300570153183,4588232133877751724,1]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 13811045340866555952
def wit : Circuit := ⟨[⟨.or, [0, 3]⟩, ⟨.and, [6, 4]⟩, ⟨.and, [1, 2]⟩, ⟨.not, [8]⟩, ⟨.or, [8, 3]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [11, 9]⟩, ⟨.or, [11, 4]⟩, ⟨.not, [13]⟩, ⟨.or, [10, 14]⟩, ⟨.and, [15, 2]⟩, ⟨.or, [16, 7]⟩, ⟨.and, [17, 12]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 4) (p1 := 20) (p2 := 28) (p3 := 30) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127181__k13

theorem PEqualNP.Outside.V_meta_127181__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13811045340866555952 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13811045340866555952 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127181__k13.upper, PEqualNP.Outside.V_meta_127181__k13.lower⟩

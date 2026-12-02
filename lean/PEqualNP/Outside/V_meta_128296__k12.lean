import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128296__k12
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
def plainOf (T : Nat) : Nat := if T.testBit 0 then T ^^^ full else T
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
def KWOwn (S : Finset Sig) (T : Sig) (owns : Sig → Row → Row → Prop) : Prop :=
  (∀ p n, bit p T = true → bit n T = false → ∃ v, owns v p n) ∧
  (∀ v p n, owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false) ∧
  (∀ v w p n, owns v p n → owns w p n → v = w) ∧
  (∀ v p n p' n', owns v p n → owns v p' n' → owns v p n')
abbrev KWRooms (S : Finset Sig) (T : Sig) := {o : Sig → Row → Row → Prop // KWOwn S T o}
def KWRooms.owns {S T} (H : KWRooms S T) : Sig → Row → Row → Prop := H.1
theorem KWRooms.total {S T} (H : KWRooms S T) : ∀ p n, bit p T = true → bit n T = false → ∃ v, H.owns v p n := H.2.1
theorem KWRooms.valid {S T} (H : KWRooms S T) {v p n} : H.owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false := H.2.2.1 v p n
theorem KWRooms.unique {S T} (H : KWRooms S T) {v w p n} : H.owns v p n → H.owns w p n → v = w := H.2.2.2.1 v w p n
theorem KWRooms.rect {S T} (H : KWRooms S T) {v p n p' n'} : H.owns v p n → H.owns v p' n' → H.owns v p n' := H.2.2.2.2 v p n p' n'
theorem kwLeaf (T : Sig) : Nonempty (KWRooms {T} T) := by
  refine ⟨⟨fun v p n => v = T ∧ bit p T = true ∧ bit n T = false, ?_, ?_, ?_, ?_⟩⟩
  · intro p n hp hn; exact ⟨T, rfl, hp, hn⟩
  · rintro v p n ⟨rfl, hp, hn⟩; exact ⟨Finset.mem_singleton_self _, hp, hn⟩
  · rintro v w p n ⟨rfl, _⟩ ⟨rfl, _⟩; rfl
  · rintro v p n p' n' ⟨rfl, hp, _⟩ ⟨_, _, hn⟩; exact ⟨rfl, hp, hn⟩
theorem kwFork {T : Sig} {U : Finset Sig} {a b : Sig} {d : Nat} (d01 : d = 0 ∨ d = 1) (_hab : a ≠ b) (ha : a ∉ U) (hb : b ∉ U)
    (hz : bin d a b ∉ U) (H : KWRooms (insert (bin d a b) U) T) : Nonempty (KWRooms (insert a (insert b U)) T) := by
  classical
  let z := bin d a b
  let own : Sig → Row → Row → Prop := fun v p n => (v ∈ U ∧ H.owns v p n) ∨
    (H.owns z p n ∧ v = (if d = 0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)))
  have pickU : ∀ (p n : Row), (if d = 0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)) ∉ U := by
    intro p n; split <;> split <;> assumption
  refine ⟨⟨own, ?_, ?_, ?_, ?_⟩⟩
  · intro p n hp hn
    obtain ⟨v, hv⟩ := H.total p n hp hn
    rcases Finset.mem_insert.mp (H.valid hv).1 with e | hm
    · refine ⟨_, Or.inr ⟨?_, rfl⟩⟩; rw [show v = z from e] at hv; exact hv
    · exact ⟨v, Or.inl ⟨hm, hv⟩⟩
  · intro v p n h
    rcases h with ⟨hm, hv⟩ | ⟨hv, rfl⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm), (H.valid hv).2⟩
    · obtain ⟨_, hp, hn⟩ := H.valid hv
      change bit p (bin d a b) = true at hp
      change bit n (bin d a b) = false at hn
      rw [bit_bin] at hp hn
      rcases d01 with rfl | rfl
      · simp only [ite_true, Bool.and_eq_true] at hp hn ⊢
        cases hna : bit n a
        · simp only [ite_true]; exact ⟨Finset.mem_insert_self .., hp.1, hna⟩
        · rw [hna] at hn; simp only [Bool.true_and, Bool.true_eq_false, ite_false] at hn ⊢; exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.2, hn⟩
      · simp only [Nat.reduceEqDiff, ite_false, ite_true, Bool.or_eq_true, Bool.or_eq_false_iff] at hp hn ⊢
        cases hpa : bit p a
        · rw [hpa] at hp; simp only [Bool.false_eq_true, ite_false] at hp ⊢; exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.elim False.elim id, hn.2⟩
        · simp only [ite_true]; exact ⟨Finset.mem_insert_self .., hpa, hn.1⟩
  · intro v w p n h1 h2
    rcases h1 with ⟨vU, hv⟩ | ⟨hv, rfl⟩ <;> rcases h2 with ⟨wU, hw⟩ | ⟨hw, rfl⟩
    · exact H.unique hv hw
    · exact absurd (show z ∈ U by rw [← H.unique hv hw]; exact vU) hz
    · exact absurd (show z ∈ U by rw [← H.unique hw hv]; exact wU) hz
    · rfl
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨vU, hv⟩ | ⟨hv, e1⟩ <;> rcases h2 with ⟨wU, hw⟩ | ⟨hw, e2⟩
    · exact Or.inl ⟨vU, H.rect hv hw⟩
    · exact absurd (e2 ▸ vU) (pickU p' n')
    · exact absurd (e1 ▸ wU) (pickU p n)
    · refine Or.inr ⟨H.rect hv hw, ?_⟩
      by_cases h : d = 0
      · simp only [h, ite_true] at e2 ⊢; exact e2
      · simp only [h, ite_false] at e1 ⊢; exact e1
theorem kwTight {T : Sig} {k : Nat} {S : Finset Sig} (run : Live false T k S) (tight : S.card = k + 1) :
    Nonempty (KWRooms S T) := by
  induction k generalizing S with
  | zero => obtain ⟨rfl, _⟩ := run; exact kwLeaf T
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, _, _, hab, hfresh, tail⟩ := run
    have fresh : bin d a b ∉ U := fun h => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have li := live_size tail
    rw [Finset.card_insert_of_notMem fresh] at li
    have le1 := Finset.card_insert_le a (insert b U)
    have le2 := Finset.card_insert_le b U
    have ha : a ∉ U := by intro h; rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h : a ∈ insert b U)] at tight; omega
    have hb : b ∉ U := by intro h; rw [Finset.insert_eq_of_mem h] at tight le1; omega
    have eq : (insert (bin d a b) U).card = k + 1 := by rw [Finset.card_insert_of_notMem fresh]; omega
    obtain ⟨H⟩ := ih tail eq
    have d01 : d = 0 ∨ d = 1 := by
      rcases hd with h | ⟨h, _⟩
      · omega
      · exact Bool.noConfusion h
    exact kwFork d01 hab ha hb fresh H
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD := Nat × Nat × Nat × Nat × Nat × Nat
abbrev KwM := Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Bool
def mkKwM (q : KwD) : KwM :=
  let ep0 := Nat.pow 2 q.1
  let en0 := Nat.pow 2 q.2.1
  (Nat.lor ep0 (Nat.pow 2 q.2.2.1), ep0,
   Nat.lor (Nat.pow 2 q.2.2.2.1) en0, Nat.pow 2 q.2.2.2.1,
   Nat.lor ep0 (Nat.pow 2 q.2.2.2.2.1),
   Nat.lor (Nat.pow 2 q.2.2.2.2.2) en0, Nat.pow 2 q.2.2.2.2.2,
   Nat.lor ep0 en0,
   Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
def kwScan (m1 e1 m2 e2 : Nat) : Nat → List Nat → Bool × Nat
  | a, [] => (true, a)
  | a, w :: ws =>
    if Nat.beq (Nat.land w m1) e1 || Nat.beq (Nat.land w m2) e2 then
      if Nat.beq a 0 then kwScan m1 e1 m2 e2 w ws
      else if Nat.beq a w then kwScan m1 e1 m2 e2 a ws
      else (false, 0)
    else kwScan m1 e1 m2 e2 a ws
def kwOK (T : Nat) (q : KwD) : Bool :=
  Nat.blt q.1 64 && Nat.blt q.2.1 64 && Nat.blt q.2.2.1 64 &&
  Nat.blt q.2.2.2.1 64 && Nat.blt q.2.2.2.2.1 64 && Nat.blt q.2.2.2.2.2 64 &&
  tbF T q.1 && tbF T q.2.2.2.1 && tbF T q.2.2.2.2.2 &&
  !(tbF T q.2.1) && !(tbF T q.2.2.1) && !(tbF T q.2.2.2.2.1)
def kwFast (l : List Nat) (q : KwM) : Bool :=
  let r1 := kwScan q.1 q.2.1 q.2.2.1 q.2.2.2.1 0 l
  r1.1 && (bif q.2.2.2.2.2.2.2.2 then !(Nat.beq (Nat.land r1.2 q.2.2.2.2.2.2.2.1) q.2.1)
    else let r2 := kwScan q.2.2.2.2.1 q.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2.1 0 l
      r2.1 && !(Nat.beq r1.2 r2.2))
theorem only_own {l : List Nat} {T p n a : Nat} (H : KWRooms ((l.map W).toFinset) (W T))
    (h : only l p n a = true) (tp : T.testBit p = true) (tn : T.testBit n = false) :
    ∃ (hp : p < 64) (hn : n < 64), H.owns (W a) ⟨p, hp⟩ ⟨n, hn⟩ := by
  simp only [only, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨hp, hn⟩, hl⟩ := h
  refine ⟨hp, hn, ?_⟩
  obtain ⟨v, hv⟩ := H.total ⟨p, hp⟩ ⟨n, hn⟩ (by rw [bit_W]; exact tp) (by rw [bit_W]; exact tn)
  obtain ⟨hm, h1, h2⟩ := H.valid hv
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  rw [bit_W] at h1 h2
  rcases hl x hx with (h | h) | h
  · rw [h] at h1; exact Bool.noConfusion h1
  · rw [h] at h2; exact Bool.noConfusion h2
  · rw [Nat.eq_of_beq_eq_true h] at hv; exact hv
theorem shl1_tb_self (p : Nat) : (Nat.pow 2 p).testBit p = true := by
  change (2 ^ p).testBit p = true; rw [Nat.testBit_two_pow]; simp only [decide_true]
theorem shl1_tb_ne {p i : Nat} (h : i ≠ p) : (Nat.pow 2 p).testBit i = false := by
  change (2 ^ p).testBit i = false; rw [Nat.testBit_two_pow]; simp only [decide_eq_false_iff_not, Ne.symm h, not_false_eq_true]
theorem shl1_ne_zero (p : Nat) : Nat.pow 2 p ≠ 0 :=
  Nat.ne_of_gt (Nat.two_pow_pos p)
theorem bitPair_eq {p q : Nat} (hpq : p ≠ q) (w : Nat) :
    Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q))) (Nat.pow 2 p) = (w.testBit p && !(w.testBit q)) := by
  cases hwp : w.testBit p <;> cases hwq : w.testBit q
  · simp only [Bool.false_and]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit p) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, hwp, Bool.false_and, shl1_tb_self] at e; exact Bool.noConfusion e
  · simp only [Bool.false_and]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit p) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, hwp, Bool.false_and, shl1_tb_self] at e; exact Bool.noConfusion e
  · simp only [Bool.true_and, Bool.not_false]
    have heq : Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q)) = Nat.pow 2 p := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [tb_land, tb_lor]
      by_cases hip : i = p
      · subst hip; rw [hwp, shl1_tb_self]; rfl
      · by_cases hiq : i = q
        · subst hiq; rw [hwq, shl1_tb_ne hip]; rfl
        · rw [shl1_tb_ne hip, shl1_tb_ne hiq, Bool.or_false, Bool.and_false]
    rw [heq, Nat.beq_refl]
  · simp only [Bool.true_and, Bool.not_true]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit q) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, tb_lor, hwq, shl1_tb_self, Bool.or_true, Bool.true_and, shl1_tb_ne hpq.symm] at e
    exact Bool.noConfusion e
theorem kwScan_ok {m1 e1 m2 e2 : Nat} (he1 : e1 ≠ 0) (he2 : e2 ≠ 0) :
    ∀ (ws : List Nat) (a : Nat),
    (kwScan m1 e1 m2 e2 a ws).1 = true →
    (a ≠ 0 → (kwScan m1 e1 m2 e2 a ws).2 = a) ∧
    (∀ w ∈ ws, (Nat.beq (Nat.land w m1) e1 = true ∨ Nat.beq (Nat.land w m2) e2 = true) → w = (kwScan m1 e1 m2 e2 a ws).2) ∧
    ((kwScan m1 e1 m2 e2 a ws).2 = 0 ∨ (kwScan m1 e1 m2 e2 a ws).2 = a ∨ (kwScan m1 e1 m2 e2 a ws).2 ∈ ws) := by
  intro ws
  induction ws with
  | nil =>
    intro a _
    exact ⟨fun _ => rfl, fun _ hw => False.elim (by cases hw), Or.inr (Or.inl rfl)⟩
  | cons w ws ih =>
    intro a h
    unfold kwScan at h ⊢
    cases hc : (Nat.beq (Nat.land w m1) e1 || Nat.beq (Nat.land w m2) e2)
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
      have hc' : Nat.beq (Nat.land w m1) e1 = false ∧ Nat.beq (Nat.land w m2) e2 = false := Bool.or_eq_false_iff.mp hc
      obtain ⟨ih1, ih2, ih3⟩ := ih a h
      refine ⟨ih1, fun x hx hcx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · rcases hcx with hcx | hcx <;> [rw [hc'.1] at hcx; rw [hc'.2] at hcx] <;> exact Bool.noConfusion hcx
        · exact ih2 x hx hcx
      · rcases ih3 with h3 | h3 | h3
        · exact Or.inl h3
        · exact Or.inr (Or.inl h3)
        · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h3))
    · simp only [hc, ↓reduceIte] at h ⊢
      have hw0 : w ≠ 0 := by
        intro hw
        rcases Bool.or_eq_true _ _ |>.mp hc with h1 | h2
        · have e := Nat.eq_of_beq_eq_true h1; rw [hw] at e; change (0 &&& m1) = e1 at e; rw [Nat.zero_and] at e; exact he1 e.symm
        · have e := Nat.eq_of_beq_eq_true h2; rw [hw] at e; change (0 &&& m2) = e2 at e; rw [Nat.zero_and] at e; exact he2 e.symm
      cases ha0 : Nat.beq a 0
      · simp only [ha0, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases haw : Nat.beq a w
        · simp only [haw, Bool.false_eq_true, ↓reduceIte] at h
        · simp only [haw, ↓reduceIte] at h ⊢
          have eaw : a = w := Nat.eq_of_beq_eq_true haw
          obtain ⟨ih1, ih2, ih3⟩ := ih a h
          refine ⟨ih1, fun x hx hcx => ?_, ?_⟩
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact eaw.symm.trans (ih1 (fun h0 => by rw [h0, Nat.beq_refl] at ha0; exact Bool.noConfusion ha0)).symm
            · exact ih2 x hx hcx
          · rcases ih3 with h3 | h3 | h3
            · exact Or.inl h3
            · exact Or.inr (Or.inl h3)
            · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h3))
      · simp only [ha0, ↓reduceIte] at h ⊢
        have ea0 : a = 0 := Nat.eq_of_beq_eq_true ha0
        obtain ⟨ih1, ih2, _⟩ := ih w h
        have hrw : (kwScan m1 e1 m2 e2 w ws).2 = w := ih1 hw0
        refine ⟨fun ha => absurd ea0 ha, fun x hx hcx => ?_, Or.inr (Or.inr (by rw [hrw]; exact List.mem_cons_self ..))⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hrw.symm
        · exact ih2 x hx hcx
theorem only_of_cov {p n a : Nat} (hp : p < 64) (hn : n < 64) (hpn : p ≠ n) (l : List Nat)
    (h : ∀ w ∈ l, Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 n))) (Nat.pow 2 p) = true → w = a) :
    only l p n a = true := by
  simp only [only, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  refine ⟨⟨hp, hn⟩, fun w hw => ?_⟩
  cases hwp : w.testBit p
  · left; left; rfl
  · cases hwn : w.testBit n
    · right; rw [h w hw (by rw [bitPair_eq hpn, hwp, hwn]; rfl), Nat.beq_refl]
    · left; right; rfl
theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k + 1) (lt : ∀ x ∈ l, x < 2 ^ 64) (q : KwD)
    (hT : kwOK T q = true) (h : kwFast l (mkKwM q) = true) : Impossible false (W T) k (l.map W).toFinset := by
  intro k' hk run
  have lb := live_size run
  rw [List.toFinset_card_of_nodup nd, List.length_map] at lb
  obtain ⟨H⟩ := kwTight run (by rw [List.toFinset_card_of_nodup nd, List.length_map]; omega)
  simp only [kwOK, tbF_eq, Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq] at hT
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp, hn⟩, hq1⟩, hp1⟩, hq2⟩, hp2⟩, t1⟩, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩ := hT
  have ne_T : ∀ x y, T.testBit x = true → T.testBit y = false → x ≠ y := fun x y hx hy e => by
    subst e; rw [hx] at hy; exact Bool.noConfusion hy
  have pq1 : q.1 ≠ q.2.2.1 := ne_T _ _ t1 t5
  have p1n : q.2.2.2.1 ≠ q.2.1 := ne_T _ _ t2 t4
  have pq2 : q.1 ≠ q.2.2.2.2.1 := ne_T _ _ t1 t6
  have p2n : q.2.2.2.2.2 ≠ q.2.1 := ne_T _ _ t3 t4
  have pn : q.1 ≠ q.2.1 := ne_T _ _ t1 t4
  unfold kwFast mkKwM at h
  dsimp only at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hr1, hrest⟩ := h
  obtain ⟨_, cov1, mem1_r⟩ := kwScan_ok (shl1_ne_zero q.1) (shl1_ne_zero q.2.2.2.1) l 0 hr1
  have ho1 := only_of_cov hp hq1 pq1 l (fun w hw hc => cov1 w hw (Or.inl hc))
  have ho2 := only_of_cov hp1 hn p1n l (fun w hw hc => cov1 w hw (Or.inr hc))
  obtain ⟨_, _, o1⟩ := only_own H ho1 t1 t5
  obtain ⟨_, _, o2⟩ := only_own H ho2 t2 t4
  have own := H.rect o1 o2
  have r1_lt : (kwScan (Nat.lor (Nat.pow 2 q.1) (Nat.pow 2 q.2.2.1)) (Nat.pow 2 q.1)
      (Nat.lor (Nat.pow 2 q.2.2.2.1) (Nat.pow 2 q.2.1)) (Nat.pow 2 q.2.2.2.1) 0 l).2 < 2 ^ 64 := by
    rcases mem1_r with h0 | h0 | hm
    · rw [h0]; exact Nat.two_pow_pos 64
    · rw [h0]; exact Nat.two_pow_pos 64
    · exact lt _ hm
  cases hc : (Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
  · rw [hc, Bool.cond_false, Bool.and_eq_true, Bool.not_eq_true'] at hrest
    obtain ⟨hr2, hneq⟩ := hrest
    obtain ⟨_, cov2, mem2_r⟩ := kwScan_ok (shl1_ne_zero q.1) (shl1_ne_zero q.2.2.2.2.2) l 0 hr2
    have ho3 := only_of_cov hp hq2 pq2 l (fun w hw hc => cov2 w hw (Or.inl hc))
    have ho4 := only_of_cov hp2 hn p2n l (fun w hw hc => cov2 w hw (Or.inr hc))
    obtain ⟨_, _, o3⟩ := only_own H ho3 t1 t6
    obtain ⟨_, _, o4⟩ := only_own H ho4 t3 t4
    have ee := H.unique own (H.rect o3 o4)
    have r2_lt : (kwScan (Nat.lor (Nat.pow 2 q.1) (Nat.pow 2 q.2.2.2.2.1)) (Nat.pow 2 q.1)
        (Nat.lor (Nat.pow 2 q.2.2.2.2.2) (Nat.pow 2 q.2.1)) (Nat.pow 2 q.2.2.2.2.2) 0 l).2 < 2 ^ 64 := by
      rcases mem2_r with h0 | h0 | hm
      · rw [h0]; exact Nat.two_pow_pos 64
      · rw [h0]; exact Nat.two_pow_pos 64
      · exact lt _ hm
    have := W_inj r1_lt r2_lt ee
    rw [this, Nat.beq_refl] at hneq
    exact Bool.noConfusion hneq
  · rw [hc, Bool.cond_true, Bool.not_eq_true', bitPair_eq pn] at hrest
    have v := (H.valid own).2
    rw [bit_W, bit_W] at v
    rw [v.1, v.2] at hrest
    exact Bool.noConfusion hrest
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
private lemma countP_split (gs : List Gate) :
    gs.countP isNot + gs.countP (fun q => !isNot q) = gs.length := by
  induction gs with
  | nil => exact rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons]
    cases isNot g <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ite_true, ite_false, List.length_cons] <;> omega
def nmOK (T p q : Nat) : Bool :=
  Nat.blt p 64 && Nat.blt q 64 && Nat.beq (Nat.land p q) p && T.testBit p && !(T.testBit q)
private lemma nm1_has_not {T p q : Nat} (hnm : nmOK T p q = true)
    (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (correct : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x) :
    ∃ g ∈ C.gates, isNot g = true := by
  simp only [nmOK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨hp, hq⟩, hle'⟩, htp⟩, htq⟩ := hnm
  have hle : p &&& q = p := Nat.eq_of_beq_eq_true hle'
  by_contra hm
  push Not at hm
  have hgs : ∀ g ∈ C.gates, g.op = GateOp.and ∨ g.op = GateOp.or := by
    intro g hg
    have h1 := (legal g hg).1
    rcases h1 with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · simp only [Set.mem_singleton_iff] at h; have := hm g hg; simp [isNot, h] at this
  have hp0 : C.eval (List.ofFn fun i : Fin 6 => p.testBit i) = true := by
    rw [correct]; unfold fOf; have := ti_row ⟨p, hp⟩; rw [this, htp]
  have hq0 : C.eval (List.ofFn fun i : Fin 6 => q.testBit i) = false := by
    rw [correct]; unfold fOf; have := ti_row ⟨q, hq⟩; rw [this, htq]
  have hw : (C.wires (List.ofFn fun i : Fin 6 => q.testBit i)).getD C.output false = true :=
    wires_mono C.gates hgs _ _ (by simp only [List.length_ofFn]) (fun i hi => by
      have hi6 : i < 6 := by by_contra hge; rw [List.getD_eq_default _ _ (by simp only [List.length_ofFn]; omega)] at hi; exact Bool.false_ne_true hi
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn, hi6]), List.getElem_ofFn] at hi
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn, hi6]), List.getElem_ofFn]
      have he : (p &&& q).testBit i = p.testBit i := congrArg (fun z => z.testBit i) hle
      rw [Nat.testBit_and, hi, Bool.true_and] at he; exact he) C.output hp0
  simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
theorem tooSmall_nonmono {T Tp V p q : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hnm : nmOK T p q = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 1))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  obtain ⟨g, hg, hop⟩ := nm1_has_not hnm C legal correct
  have lt : C.gates.countP (fun q => !isNot q) < C.gates.length := by
    rcases Nat.lt_or_ge (C.gates.countP (fun q => !isNot q)) C.gates.length with h | h
    · exact h
    · have eq := List.countP_eq_length.mp (Nat.le_antisymm List.countP_le_length h) g hg; simp only [hop, Bool.not_true, Bool.false_eq_true] at eq
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)
def w0 : Nat := 9838263505978427528
def w1 : Nat := 17361641481138401520
def w2 : Nat := 12297829382473034410
def w3 : Nat := 2459565876494606882
def w4 : Nat := 14757395258967641292
def w5 : Nat := 11574427654092267680
def w6 : Nat := 13889313184910721216
def w7 : Nat := 3472328296227680304
def w8 : Nat := 5787213827046133840
def w9 : Nat := 17506321826814554866
def w10 : Nat := 12153149036796881064
def w11 : Nat := 18229723555195321596
def w12 : Nat := 868082074056920076
def w13 : Nat := 17294086455919964160
def w14 : Nat := 18374966859414961920
def w15 : Nat := 1080880403494997760
def w16 : Nat := 11577242446809702570
def w17 : Nat := 17940362863843014904
def w18 : Nat := 14178673876263027908
def w19 : Nat := 4919131752989213764
def w20 : Nat := 18085043209519168250
def w21 : Nat := 723401728380766730
def w22 : Nat := 17216961135462248174
def w23 : Nat := 12731870419501494448
def w24 : Nat := 17072280789786094828
def w25 : Nat := 3038287259199220266
def w26 : Nat := 3617008641903833650
def w27 : Nat := 8102099357864587376
def w28 : Nat := 13474975696904305408
def w29 : Nat := 18442521884633399280
def w30 : Nat := 13524516048731159472
def w31 : Nat := 8606510212828919664
def w32 : Nat := 14699973487531969536
def w33 : Nat := 17330115802703130752
def w34 : Nat := 17908837185407744136
def w35 : Nat := 4391076639198428400
def w36 : Nat := 18226345803934399728
def w37 : Nat := 3526372316402430192
def w38 : Nat := 17582321230185296896
def w39 : Nat := 18394107449893519172
def w40 : Nat := 17601461820663854148
def w41 : Nat := 4593741714853740480
def w42 : Nat := 18429010879589711808
def w43 : Nat := 4539697694678990592
def w44 : Nat := 597861973183170636
def w45 : Nat := 5497853135693827148
def w46 : Nat := 9857404096456984780
def w47 : Nat := 14159533285784470656
def w48 : Nat := 17699416607230588320
def w49 : Nat := 3539883321446117664
def w50 : Nat := 14738254668489084040
def w51 : Nat := 14450019894223751304
def w52 : Nat := 18162168529976884236
def w53 : Nat := 14142644529479861316
def w54 : Nat := 17351508227355635916
def w55 : Nat := 67555025218437360
def w56 : Nat := 6124988953138320640
def w57 : Nat := 14754017507706719424
def w58 : Nat := 4968672104816067828
def w59 : Nat := 10342674360942759816
def w60 : Nat := 18014673391583296000
def w61 : Nat := 17339123139398922400
def w62 : Nat := 17917844522103535784
def w63 : Nat := 5479838462302243852
def w64 : Nat := 18413248040372076424
def w65 : Nat := 17870556004450629632
def w66 : Nat := 14703351238792891404
def w67 : Nat := 8070573679429316608
def w68 : Nat := 8574984534393648896
def w69 : Nat := 9291067801709084912
def w70 : Nat := 13835269164735971328
def w71 : Nat := 8390334132129920112
def w72 : Nat := 864704322795998208
def w73 : Nat := 614750729487779976
def w74 : Nat := 9869789184413698296
def w75 : Nat := 4918005835902239808
def w76 : Nat := 9280934547926319308
def w77 : Nat := 17654379923751630080
def w78 : Nat := 17673520514230187332
def w79 : Nat := 17316604797659443280
def w80 : Nat := 17651002172490708212
def w81 : Nat := 12682330067674640384
def w82 : Nat := 5692636791740321536
def w83 : Nat := 13892690936171643084
def w84 : Nat := 17312101129311547456
def w85 : Nat := 13511005043687472000
def w86 : Nat := 54044020174749888
def w87 : Nat := 307375364743889988
def w88 : Nat := 5711777382218878788
def w89 : Nat := 9836011671804479616
def w90 : Nat := 3508357643010846896
def w91 : Nat := 14429753386658220096
def w92 : Nat := 14468034567615334600
def w93 : Nat := 14719114078010526788
def w94 : Nat := 327641872309421196
def w95 : Nat := 47851476196393130
def w96 : Nat := 3963228146148325120
def w97 : Nat := 18422818335611355050
def w98 : Nat := 17307597460963651632
def w99 : Nat := 57421771435671756
def w100 : Nat := 14123503939001304064
def w101 : Nat := 55169937261723844
def w102 : Nat := 18062524867779689130
def w103 : Nat := 14846905667382070794
def w104 : Nat := 4957412933946328268
def w105 : Nat := 10127624197330734220
def w106 : Nat := 4551519824092217130
def w107 : Nat := 17510262536618963712
def w108 : Nat := 13871298511519137920
def w109 : Nat := 866956156969946120
def w110 : Nat := 768438411859724970
def w111 : Nat := 7668058320836127338
def w112 : Nat := 18392981532806545216
def w113 : Nat := 3074316605982386858
def w114 : Nat := 922126094231669964
def w115 : Nat := 16909585770718358186
def w116 : Nat := 6143003626529903936
def w117 : Nat := 17197820544983690922
def w118 : Nat := 17938111029669066992
def w119 : Nat := 7397838219962377898
def w120 : Nat := 12150897202622933152
def w121 : Nat := 6533133897166379690
def w122 : Nat := 10304393179985645312
def w123 : Nat := 12610271374108307200
def w124 : Nat := 1083695196212432650
def w125 : Nat := 11596945995831746800
def w126 : Nat := 4899991162510656512
def w127 : Nat := 1083132237668945672
def w128 : Nat := 12249977906276641280
def w129 : Nat := 4679311413463761136
def w130 : Nat := 6845575888801652480
def w131 : Nat := 18377781652132396810
def w132 : Nat := 5832250510525092080
def w133 : Nat := 9259542123273814144
def w134 : Nat := 68680942305411316
def w135 : Nat := 5476460711041321984
def w136 : Nat := 12898506148373639936
def w137 : Nat := 17050888365133589664
def w138 : Nat := 11595820078744772844
def w139 : Nat := 18037191733322775120
def w140 : Nat := 14411738713266636800
def w141 : Nat := 3673304496252531450
def w142 : Nat := 18028747355170470450
def w143 : Nat := 345656545701004492
def w144 : Nat := 4251462920413657856
def w145 : Nat := 18430136796676685764
def w146 : Nat := 633891319966337228
def w147 : Nat := 778571665642490574
def w148 : Nat := 18017488184300730890
def w149 : Nat := 10088217099286645760
def w150 : Nat := 8286749760128316160
def w151 : Nat := 4669178159680995532
def w152 : Nat := 15875430926332779600
def w153 : Nat := 5826620925090222300
def w154 : Nat := 4665800408420073664
def w155 : Nat := 12695841072718327856
def w156 : Nat := 10091594850547567628
def w157 : Nat := 16915778314696714944
def w158 : Nat := 12541590431802895884
def w159 : Nat := 17555862178641408930
def w160 : Nat := 3490342969619263600
def w161 : Nat := 18228597638108347640
def w162 : Nat := 1128731879691390890
def w163 : Nat := 886096747448503372
def w164 : Nat := 13853283838127554624
def w165 : Nat := 904111420840086668
def w166 : Nat := 13901135314323947754
def w167 : Nat := 913681716079365294
def w168 : Nat := 9277556796665397440
def w169 : Nat := 8084084684473004080
def w170 : Nat := 15402545749803718080
def w171 : Nat := 6704836252929907980
def w172 : Nat := 16927600444109941482
def w173 : Nat := 4629771061636907072
def w174 : Nat := 13763210471169638144
def w175 : Nat := 12286007253059807872
def w176 : Nat := 18134583561346022314
def w177 : Nat := 624321024727058602
def w178 : Nat := 8138128704647753968
def w179 : Nat := 9799982325021313024
def w180 : Nat := 2497847057451721386
def w181 : Nat := 6075448601311466576
def w182 : Nat := 18067028536127584954
def w183 : Nat := 759431075163933322
def w184 : Nat := 11529390970613309440
def w185 : Nat := 5764695485306654720
def w186 : Nat := 4921383587163161676
def w187 : Nat := 9839389423065401484
def w188 : Nat := 17215835218375274218
def w189 : Nat := 2461817710668554794
def w190 : Nat := 12295014589755599520
def w191 : Nat := 6147507294877799760
def w192 : Nat := 18446462603027742720
def w193 : Nat := 70369817935872250
def w194 : Nat := 66992066674950382
def w195 : Nat := 17216910360358863040
def w196 : Nat := 17361376567555522560
def w197 : Nat := 17216698429492559872
def w198 : Nat := 18377782339327164330
def w199 : Nat := 18446674533894045888
def w200 : Nat := 17149969068787297792
def w201 : Nat := 18084954904991541930
def w202 : Nat := 723578337436019370
def w203 : Nat := 16203986784862871584
def w204 : Nat := 1157654696275529936
def w205 : Nat := 17361429550272098352
def w206 : Nat := 18377782201888210826
def w207 : Nat := 1083906852200828810
def w208 : Nat := 1012974350599376590
def w209 : Nat := 16204198715729174752
def w210 : Nat := 868294004923223244
def w211 : Nat := 18379470527762857744
def w212 : Nat := 18229670572478745804
def w213 : Nat := 16204163393918124224
def w214 : Nat := 2170436984527319280
def w215 : Nat := 1881003441939720874
def w216 : Nat := 2025719109426924748
def w217 : Nat := 18379470459043380992
def w218 : Nat := 17361588498421825728
def w219 : Nat := 13524515842572729216
def w220 : Nat := 66429108131463404
def w221 : Nat := 1880915137412094554
def w222 : Nat := 3472540227093983472
def w223 : Nat := 17216886076613765802
def w224 : Nat := 17289249429390344384
def w225 : Nat := 17149931685391944704
def w226 : Nat := 66991920646062284
def w227 : Nat := 1012972142986185932
def w228 : Nat := 1083959766197927850
def w229 : Nat := 17216923606038006988
def w230 : Nat := 18229458641612442636
def w231 : Nat := 11140315973441706586
def w232 : Nat := 6510686199049001626
def w233 : Nat := 66428970692509900
def w234 : Nat := 17005816497282534400
def w235 : Nat := 16927529800487840426
def w236 : Nat := 12587260717447442158
def w237 : Nat := 4340569318434327756
def w238 : Nat := 18158738002157816832
def w239 : Nat := 70932570320928972
def w240 : Nat := 881804803808480460
def w241 : Nat := 3327647950551526958
def w242 : Nat := 211930866303168
def w243 : Nat := 1013009672410427118
def w244 : Nat := 18374386239965949678
def w245 : Nat := 18374176516712837168
def w246 : Nat := 264913582878960
def w247 : Nat := 17216713882784894478
def w248 : Nat := 15046544019453644816
def w249 : Nat := 17216735958916801058
def w250 : Nat := 18084972565897067194
def w251 : Nat := 723543015624968842
def w252 : Nat := 1012762419733073422
def w253 : Nat := 225176545447116
def w254 : Nat := 16203951463051821056
def w255 : Nat := 1157690018086580464
def w256 : Nat := 17361394228461047824
def w257 : Nat := 262705969688302
def w258 : Nat := 17072245467975044300
def w259 : Nat := 17433715636587003904
def w260 : Nat := 17289037498524041216
def w261 : Nat := 1157442765409226768
def w262 : Nat := 14757382013288497344
def w263 : Nat := 18374388447579140336
def w264 : Nat := 71495674893304048
def w265 : Nat := 1012746966440738816
def w266 : Nat := 1085086035472220160
def w267 : Nat := 16204216376634700016
def w268 : Nat := 18379751934020157184
def w269 : Nat := 1157425104503701504
def w270 : Nat := 16348667130539024930
def w271 : Nat := 71495666303369454
def w272 : Nat := 15046755950319947984
def w273 : Nat := 15046526358548119552
def w274 : Nat := 17506092235042726434
def w275 : Nat := 2459795468266435314
def w276 : Nat := 12731676149540716544
def w277 : Nat := 17650807902529930308
def w278 : Nat := 18442521678474969024
def w279 : Nat := 67554819060007104
def w280 : Nat := 68680186391167044
def w281 : Nat := 17582127716138763264
def w282 : Nat := 17072020291429597184
def w283 : Nat := 17072033537108741132
def w284 : Nat := 6872211557990727680
def w285 : Nat := 6148820867675914240
def w286 : Nat := 16927342153366634496
def w287 : Nat := 13455066839855529984
def w288 : Nat := 13455272147882261178
def w289 : Nat := 13455342791504362234
def w290 : Nat := 18420003542893920160
def w291 : Nat := 14757170082422194176
def w292 : Nat := 18374178724326027826
def w293 : Nat := 2459715994191571626
def w294 : Nat := 18084767257870336000
def w295 : Nat := 289581452671372492
def w296 : Nat := 6148895926524396612
def w297 : Nat := 17723071912712929280
def w298 : Nat := 4195941955474750202
def w299 : Nat := 1157513409031327824
def w300 : Nat := 15914595186925895680
def w301 : Nat := 15914838024376868060
def w302 : Nat := 15914608432605039628
def w303 : Nat := 4557361348983324672
def w304 : Nat := 12659337080509235200
def w305 : Nat := 16927554084232937664
def w306 : Nat := 12297641735351828480
def w307 : Nat := 16204176639597268172
def w308 : Nat := 2242511139975921664
def w309 : Nat := 1012760212119882764
def w310 : Nat := 5787390436101386480
def w311 : Nat := 13816762185012936704
def w312 : Nat := 18422817605466914560
def w313 : Nat := 13455119822572105776
def w314 : Nat := 16204128072107073696
def w315 : Nat := 15046738289414422720
def w316 : Nat := 15046751535093566668
def w317 : Nat := 11574515958619894000
def w318 : Nat := 11574251045037015040
def w319 : Nat := 14902110926454845166
def w320 : Nat := 15914820363471342796
def w321 : Nat := 6076556857492915268
def w322 : Nat := 4340357387568024588
def w323 : Nat := 18442520853841248000
def w324 : Nat := 67553994426286080
def w325 : Nat := 18229445395933298688
def w326 : Nat := 18375530539512954794
def w327 : Nat := 12442333119093935116
def w328 : Nat := 6655207596575427596
def w329 : Nat := 4919281870686178508
def w330 : Nat := 13455077877921483274
def w331 : Nat := 14974187289516638208
def w332 : Nat := 18229498378649874480
def w333 : Nat := 14974452203099517168
def w334 : Nat := 15046614663075745872
def w335 : Nat := 2315026818062655648
def w336 : Nat := 9982802564410378762
def w337 : Nat := 68962417282187508
def w338 : Nat := 18377781789571350314
def w339 : Nat := 18420003405454966656
def w340 : Nat := 11574286366848065568
def w341 : Nat := 5787143183424032784
def w342 : Nat := 13889101254044418048
def w343 : Nat := 18420002855699152640
def w344 : Nat := 6510703859954526890
def w345 : Nat := 6655419527441730764
def w346 : Nat := 13455254486976735914
def w347 : Nat := 17338858569413427200
def w348 : Nat := 18422537230001766400
def w349 : Nat := 4195853650947123882
def w350 : Nat := 3616990980998308386
def w351 : Nat := 3689067266750690082
def w352 : Nat := 3472275313511104512
def w353 : Nat := 17294087143114731680
def w354 : Nat := 281105609588650
def w355 : Nat := 5787125522518507520
def w356 : Nat := 17339123482996306160
def w357 : Nat := 18429010054955990784
def w358 : Nat := 14770906057852898508
def w359 : Nat := 17347865768670265344
def w360 : Nat := 17348130476094714048
def w361 : Nat := 18388477658300219136
def w362 : Nat := 13510798885257216
def w363 : Nat := 3688504170768249600
def w364 : Nat := 17348130682253144304
def w365 : Nat := 66992049495081194
def w366 : Nat := 10344486871501832192
def w367 : Nat := 7378697629483820646
def w368 : Nat := 17940239237504338056
def w369 : Nat := 8101975731525910528
def w370 : Nat := 1229764173535182848
def w371 : Nat := 16348879061405328098
def w372 : Nat := 2459791053040053998
def w373 : Nat := 247252677353696
def w374 : Nat := 18446727516610621680
def w375 : Nat := 17216945682169913568
def w376 : Nat := 71777149870080240
def w377 : Nat := 13889326430589865164
def w378 : Nat := 16204214169021509358
def w379 : Nat := 229591771828432
def w380 : Nat := 3399936244479623168
def w381 : Nat := 15986934255957377024
def w382 : Nat := 940407897409257472
def w383 : Nat := 2315115122590281968
def w384 : Nat := 15987163847729205456
def w385 : Nat := 3399973773903864354
def w386 : Nat := 5714786453487026176
def w387 : Nat := 12731941063123595504
def w388 : Nat := 13527405908887011328
def w389 : Nat := 5714861512335508548
def w390 : Nat := 3689292520605548544
def w391 : Nat := 17723248521768181920
def w392 : Nat := 17072196900484849824
def w393 : Nat := 18229710309516177648
def w394 : Nat := 6872295447291972684
def w395 : Nat := 11574511543393512684
def w396 : Nat := 12297904441321516782
def w397 : Nat := 13889366167627297008
def w398 : Nat := 12297917687000660730
def w399 : Nat := 14757183328101338124
def w400 : Nat := 14829509151453675520
def w401 : Nat := 3617229403222899450
def w402 : Nat := 18084822448200102450
def w403 : Nat := 14467813806296268800
def w404 : Nat := 14902075604643794638
def w405 : Nat := 14901848220485156864
def w406 : Nat := 227384158637774
def w407 : Nat := 18446687779573189836
def w408 : Nat := 14178457530170343424
def w409 : Nat := 3544614382542585856
def w410 : Nat := 14901859258551110154
def w411 : Nat := 17723288258805613764
def w412 : Nat := 723618074473451214
def w413 : Nat := 71776462675312720
def w414 : Nat := 4629925594560253132
def w415 : Nat := 18084855562397962320
def w416 : Nat := 15914683491453522000
def w417 : Nat := 5787368359969479900
def w418 : Nat := 12731729132257292336
def w419 : Nat := 17651011002943470844
def w420 : Nat := 4629912348881109184
def w421 : Nat := 1157478087220277296
def w422 : Nat := 6076759957906455804
def w423 : Nat := 6076574518398440532
def w424 : Nat := 12587011257156897804
def w425 : Nat := 12587190073825341102
def w426 : Nat := 12659524727630441130
def w427 : Nat := 3472469583471882416
def w428 : Nat := 14757245141270676548
def w429 : Nat := 3472292974416629776
def w430 : Nat := 17361464872083148880
def w431 : Nat := 18374967589559402410
def w432 : Nat := 18229538115687306324
def w433 : Nat := 187647121205930
def w434 : Nat := 3472480621537835706
def w435 : Nat := 15987159432502824140
def w436 : Nat := 14178669461036646592
def w437 : Nat := 68962400102318320
def w438 : Nat := 15408433634571829440
def w439 : Nat := 6727546665606908940
def w440 : Nat := 4340410370284600380
def w441 : Nat := 12369980804383309824
def w442 : Nat := 3472553472773127420
def w443 : Nat := 70932776479359228
def w444 : Nat := 12152963597288865792
def w445 : Nat := 144865785184168618
def w446 : Nat := 12586998011477753856
def w447 : Nat := 18446515585744318512
def w448 : Nat := 9982791526344425472
def w449 : Nat := 2315037856128608938
def w450 : Nat := 70932724939751664
def w451 : Nat := 3689517697150995660
def w452 : Nat := 14974412466062085324
def w453 : Nat := 11574445314997792944
def w454 : Nat := 17723341241522189556
def w455 : Nat := 11574392332281217152
def w456 : Nat := 723437050191817258
def w457 : Nat := 11574498297714368736
def w458 : Nat := 12731852758595969184
def w459 : Nat := 5497994422938029260
def w460 : Nat := 18445336333753450410
def w461 : Nat := 70369474338488490
def w462 : Nat := 18397484857557057280
def w463 : Nat := 22517998142095360
def w464 : Nat := 3038428546443422378
def w465 : Nat := 18432388630850633676
def w466 : Nat := 18445899429735890892
def w467 : Nat := 18378345435309604812
def w468 : Nat := 17216956720235866858
def w469 : Nat := 2459574706947369514
def w470 : Nat := 8608349214746279936
def w471 : Nat := 4919056694140731392
def w472 : Nat := 18446550907555369040
def w473 : Nat := 14757320200119158920
def w474 : Nat := 3689330050029789730
def w475 : Nat := 17361553176610775200
def w476 : Nat := 14757432788391882478
def w477 : Nat := 9838338564826909900
def w478 : Nat := 17723336826295808240
def w479 : Nat := 17578393774649966592
def w480 : Nat := 12297791853048793224
def w481 : Nat := 1085099281151364108
def w482 : Nat := 71776995251257548
def w483 : Nat := 13527593556008217258
def w484 : Nat := 12297818344407081120
def w485 : Nat := 6148909172203540560
def w486 : Nat := 3689345503322124336
def w487 : Nat := 14757448241684217084
def w488 : Nat := 18446650250148948650
def w489 : Nat := 18446744069414584320

def s0_T : Nat := 8680820740569200760
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[],[0]],[3,5,6],[1,2,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [8,32,64]
def s0_QM : List Nat := [2,4,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 7 3 3 8 73 511 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,3,1,2,5]]
def s0_d_1 : List (List Nat) := [[w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 1 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w0,w2,w1],[w0,w1],[w3,w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 1) (nx := s0_x_1) (decHints s0_P 1 [0]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 3 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w2,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 3) (nx := s0_x_2) (decHints s0_P 5 [274960]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 6944656592455360608
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[],[0]],[5,6],[1,2,4,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [32,64]
def s1_QM : List Nat := [2,4,16,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 15 2 4 16 17 255 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,1,3,2]]
def s1_d_1 : List (List Nat) := [[w5,w6],[w7,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 2 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w5,w4,w1],[w7,w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 2) (nx := s1_x_1) (decHints s1_P 2 [16]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 2 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w2,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 2) (nx := s1_x_2) (decHints s1_P 4 [4896]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 6365935209750747224
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[3,4,6],[0,1,2,5,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [8,16,64]
def s2_QM : List Nat := [1,2,4,32,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 31 3 5 32 1057 32767 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,1,2,3]]
def s2_d_1 : List (List Nat) := [[w2,w9],[w10,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 2 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w0,w2,w1],[w3,w2,w1],[w2,w1,w11],[w12,w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 2) (nx := s2_x_1) (decHints s2_P 2 [16]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 4 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w2,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 4) (nx := s2_x_2) (decHints s2_P 4 [12816]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 8391460049216894068
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[],[2,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [4,16,32,64]
def s3_QM : List Nat := [1,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 3 4 2 4 85 255 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := []
def s3_d_2 : List (List Nat) := [[w2,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 3 := lowSearch s3_B s3_l_2 (by decide +kernel)

def s4_T : Nat := 6674436491581611168
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s4_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_1 : SliceProp true s4_R s4_T (3689348814741910323,4,[0,3,2],false) := mkSlice (w := 0) s4_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_2 : SliceProp true s4_R s4_T (12297829382473034410,4,[3,1,2],false) := mkSlice (w := 1) s4_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_3 : SliceProp true s4_R s4_T (18374966859414961920,3,[0,2,1],false) := mkSlice (w := 8) s4_B s3_B s3_L (by decide +kernel)
def s4_Z : List SliceD := [(14757395258967641292,4,[0,2,3],false),(3689348814741910323,4,[0,3,2],false),(12297829382473034410,4,[3,1,2],false),(18374966859414961920,3,[0,2,1],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_3
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1)]),(1,[(0,0,2),(0,1,2)]),(1,[(0,0,2)]),(2,[]),(0,[]),(1,[]),(1,[(0,1,2)]),(3,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[5,7,10,11,12],[0,1,2,3,4,6,8,9,13,15])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [32,128,1024,2048,4096]
def s4_QM : List Nat := [1,2,4,8,16,64,256,512,8192,32768]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 8 8 1023 5 10 1024 1100586419201 1125899906842623 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[5,3,0,4,2,8,9,10,7,1,6]]
def s4_d_3 : List (List Nat) := [[w5,w4,w13,w14],[w15,w5,w4,w14],[w16,w4,w1,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 3 [658]) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
theorem s4_n_3 : 3 = s4_d_3.length := rfl
def s4_d_4 : List (List Nat) := [[w5,w4,w1,w14],[w2,w4,w13,w1,w14],[w15,w2,w4,w1,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelN true s4_T 4 s4_d_4 := levelStep_fast (nl := 3) (nx := s4_x_3) (decHints s4_P 22 [240470074641748290,6489882]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
def s4_x_4 := toC16 s4_d_4
theorem s4_n_4 : 3 = s4_d_4.length := rfl
def s4_d_5 : List (List Nat) := [[w2,w4,w1,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_5 : LevelN true s4_T 5 s4_d_5 := levelStep_fast (nl := 3) (nx := s4_x_4) (decHints s4_P 16 [7160163757678989792,1928]) s4_cfg s4_l_4 s4_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 6 := lowSearch s4_B s4_l_5 (by decide +kernel)

def s5_T : Nat := 3761688987579986996
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[2,4,5],[0,1,3,6,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide)) (by decide +kernel)
def s5_PM : List Nat := [4,16,32]
def s5_QM : List Nat := [1,2,8,64,128]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 31 3 5 32 1057 32767 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,1,2,3]]
def s5_d_1 : List (List Nat) := [[w4,w17],[w18,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 2 = s5_d_1.length := rfl
def s5_d_2 : List (List Nat) := [[w0,w4,w1],[w19,w4,w1],[w4,w1,w20],[w21,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 2) (nx := s5_x_1) (decHints s5_P 2 [16]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 4 = s5_d_2.length := rfl
def s5_d_3 : List (List Nat) := [[w2,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 4) (nx := s5_x_2) (decHints s5_P 4 [12816]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 1736164148113840152
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide)) (by decide +kernel)
def s6_PM : List Nat := [8,16]
def s6_QM : List Nat := [1,2,4,32,64,128]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 63 2 6 64 65 4095 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,1,10,3,12,13,6,7,15,2,9,4,5,11]]
def s6_d_2 : List (List Nat) := [[w0,w22,w1],[w2,w4,w9],[w2,w23,w4],[w2,w24,w1],[w25,w4,w1],[w10,w4,w1],[w26,w2,w1],[w21,w8,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 8 = s6_d_2.length := rfl
def s6_d_3 : List (List Nat) := [[w0,w2,w4,w1],[w2,w4,w22,w1],[w3,w2,w4,w1],[w5,w2,w4,w1],[w2,w4,w1,w20],[w21,w2,w4,w1],[w7,w2,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 8) (nx := s6_x_2) (decHints s6_P 10 [581519483136]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
theorem s6_n_3 : 7 = s6_d_3.length := rfl
def s6_d_4 : List (List Nat) := [[w2,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 7) (nx := s6_x_3) (decHints s6_P 12 [451118976617130256]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 5 := lowSearch s6_B s6_l_4 (by decide +kernel)

def s7_T : Nat := 3783081412232492160
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s7_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (12297829382473034410,4,[1,3,2],false) := mkSlice (w := 1) s7_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_2 : SliceProp true s7_R s7_T (17361641481138401520,4,[1,0,3],false) := mkSlice (w := 4) s7_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_3 : SliceProp true s7_R s7_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s7_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_4 : SliceProp true s7_R s7_T (14757395258967641292,5,[0,2,3],false) := mkSlice (w := 2) s7_B s6_B s6_L (by decide +kernel)
def s7_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(12297829382473034410,4,[1,3,2],false),(17361641481138401520,4,[1,0,3],false),(18374966859414961920,4,[0,1,2],false),(14757395258967641292,5,[0,2,3],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_4
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(3,0,2),(3,1,2)]),(1,[(3,0,2),(3,1,2)]),(0,[(0,0,2),(0,1,2)]),(1,[(0,0,2),(0,1,2)]),(2,[(1,1,2),(0,3,0)]),(3,[(0,0,1),(1,3,2)]),(0,[(3,1,2)]),(1,[(3,1,2)]),(4,[(0,1,2),(1,3,0)]),(3,[(0,0,1)]),(3,[(3,0,1)]),(3,[(2,0,2),(3,3,1)]),(4,[(0,1,2),(3,3,0)]),(2,[(0,0,1)]),(2,[(2,0,1)]),(2,[(2,0,1),(1,3,2)]),(0,[(0,0,2)]),(1,[(0,0,2)]),(3,[(1,0,2)]),(2,[(2,1,2)]),(0,[(0,1,2)]),(1,[(0,1,2)]),(1,[]),(4,[]),(0,[]),(1,[(3,0,2)]),(0,[(3,0,2)]),(4,[(3,0,1),(3,3,2)]),(2,[(1,1,2)]),(4,[(0,0,2)]),(4,[(2,0,2)]),(4,[(1,0,2),(0,3,1)]),(4,[(3,1,2)]),(4,[(0,1,2)]),(4,[(1,1,2)]),(3,[(2,0,2)]),(4,[(0,0,2),(3,3,1)]),(4,[(3,0,1)]),(4,[(1,0,1)]),(4,[(2,0,1),(3,3,2)]),(4,[(2,1,2)]),(4,[(2,0,1)]),(4,[(1,0,2)]),(4,[(2,1,2),(3,1,2)]),(2,[]),(3,[]),(4,[(3,0,2)]),(4,[(0,0,1)])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[7,10,12,13],[0,1,2,3,4,5,6,8,9,11,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [128,1024,4096,8192]
def s7_QM : List Nat := [1,2,4,8,16,32,64,256,512,2048,16384,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 48 48 4095 4 12 4096 68736258049 281474976710655 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[24,22,23,9,13,44,45,33,21,20,14,10,16,32,17,7],[6,8,12,40,4,28,34,11,2,3,29,37,46,47,35,61],[18,19,38,50,63,25,26,41,42,60,65,67,30,51,52,53],[54,56,57,58,59,62,68,48,49,55,64,66,70,71,99,120],[141,5,69,110,138,145,180,0,15,72,73,74,75,76,78,79],[85,87,91,92,95,96,97,98,109,114,115,116,123,125,128,130],[140,143,147,148,150,152,154,162,183,186,187,1,77,31,80,82],[83,86,88,93,101,39,111,112,113,117,124,127,135,136,139,142],[144,146,149,151,159,160,161,168,170,171,172,175,178,179,182,185],[188,193,197,203,205,89,94,102,103,104,105,106,107,108,118,119],[121,126,129,131,132,133,134,153,156,164,165,166,173,174,176,177],[184,189,196,200,204,27,81,84,90,36,137,155,157,158,163,167],[169,181,190,191,192,194,195,198,202,207,338,341,342,396,398,404],[100,122,199,201,211,212,213,214,215,217,220,225,235,246,254,255],[257,260,262,263,266,269,275,278,280,285,288,293,302,307,316,318],[322,325,328,336,347,351,355,356,357,358,359,376,381,384,43,206],[208,209,210,219,221,222,223,224,227,228,230]]
def s7_d_2_0 : List (List Nat) := [[w27,w28,w29],[w27,w30,w14],[w31,w28,w1],[w32,w33,w17],[w32,w33,w34],[w35,w0,w14],[w32,w34,w36],[w37,w32,w34],[w6,w38,w39],[w6,w38,w40],[w41,w19,w1],[w6,w40,w42],[w43,w6,w40],[w44,w4,w13],[w45,w46,w13],[w47,w4,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_2_0 : LevelN true s7_T 2 s7_d_2_0 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 6 [436739126172318735]) s7_cfg (LevelN_nil true s7_T 1) rfl rfl (by decide +kernel)
def s7_d_2_1 : List (List Nat) := [[w47,w13,w48],[w47,w13],[w49,w13,w48],[w18,w50,w13],[w47,w18,w13],[w47,w50,w13],[w51,w52,w14],[w53,w54,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_2_1 : LevelN true s7_T 2 s7_d_2_1 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 3 [163319707]) s7_cfg (LevelN_nil true s7_T 1) rfl rfl (by decide +kernel)
def s7_d_2 : List (List Nat) := (s7_d_2_0 ++ s7_d_2_1)
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := (LevelN_append s7_l_2_0 s7_l_2_1)
def s7_x_2 := toC16 s7_d_2
theorem s7_n_2 : 24 = s7_d_2.length := rfl
def s7_d_3_0 : List (List Nat) := [[w27,w28,w1,w14],[w19,w27,w14,w29],[w55,w19,w27,w14],[w55,w56,w27,w4],[w55,w27,w2,w32],[w27,w2,w57,w14],[w0,w28,w1,w29],[w15,w0,w28,w1],[w0,w30,w1,w14],[w19,w31,w1,w14],[w58,w0,w1,w14],[w19,w59,w1,w14],[w0,w32,w1,w60],[w0,w50,w13,w1],[w4,w61,w62,w14],[w63,w0,w1,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3_0 : LevelN true s7_T 3 s7_d_3_0 := levelStep_fast (nl := 24) (nx := s7_x_2) (decHints s7_P 14 [14758542541621939661,43746874150155448]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
def s7_d_3_1 : List (List Nat) := [[w2,w32,w1,w34],[w32,w1,w17,w64],[w4,w33,w17,w14],[w55,w0,w32,w17],[w0,w32,w1,w65],[w0,w66,w17,w14],[w67,w0,w32,w1],[w27,w68,w32,w1],[w55,w27,w68,w4],[w55,w27,w0,w32],[w27,w0,w57,w14],[w27,w0,w66,w14],[w0,w32,w33,w1],[w0,w32,w33],[w4,w33,w34,w14],[w69,w0,w32,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3_1 : LevelN true s7_T 3 s7_d_3_1 := levelStep_fast (nl := 24) (nx := s7_x_2) (decHints s7_P 21 [13671166719663723483,3272713884605833462,4250739454939]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
def s7_d_3_2 : List (List Nat) := [[w68,w32,w50,w1],[w68,w0,w66,w1],[w51,w32,w1,w14],[w0,w70,w36,w14],[w71,w32,w1,w14],[w0,w32,w13,w36],[w72,w37,w0,w14],[w37,w0,w32,w13],[w32,w1,w34,w14],[w0,w32,w1,w34],[w32,w13,w1,w34],[w32,w1,w34],[w73,w32,w13,w1],[w0,w74,w32,w1],[w75,w31,w1,w14],[w15,w5,w28,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3_2 : LevelN true s7_T 3 s7_d_3_2 := levelStep_fast (nl := 24) (nx := s7_x_2) (decHints s7_P 17 [6989257675994143643,17926223947030189019,192]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
def s7_d_3_3 : List (List Nat) := [[w15,w2,w28,w6],[w2,w28,w57,w1],[w19,w76,w1,w14],[w19,w18,w13,w14],[w4,w1,w77,w78],[w19,w6,w79,w14],[w2,w6,w40,w14],[w6,w80,w14,w39],[w4,w1,w38,w39],[w19,w6,w38,w14],[w19,w6,w38],[w4,w1,w38,w40],[w23,w28,w6,w14],[w15,w23,w28,w4],[w19,w81,w6,w14],[w19,w82,w6,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3_3 : LevelN true s7_T 3 s7_d_3_3 := levelStep_fast (nl := 24) (nx := s7_x_2) (decHints s7_P 18 [7889019357127031823,1116307206018133371,1980]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
def s7_d_3_4 : List (List Nat) := [[w23,w6,w18,w14],[w19,w23,w83,w14],[w15,w19,w6,w39],[w19,w6,w84,w14],[w19,w83,w1,w39],[w15,w19,w28,w6],[w19,w28,w57,w1],[w19,w28,w83,w1],[w6,w53,w1,w14],[w19,w70,w1,w42],[w85,w6,w1,w14],[w19,w6,w13,w42],[w86,w43,w19,w1],[w43,w19,w6,w13],[w6,w1,w40,w14],[w19,w6,w40,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3_4 : LevelN true s7_T 3 s7_d_3_4 := levelStep_fast (nl := 24) (nx := s7_x_2) (decHints s7_P 16 [14682013030044912619,16992361532683554251,10]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
def s7_d_3_5 : List (List Nat) := [[w6,w13,w40,w14],[w6,w40,w14],[w87,w6,w13,w14],[w19,w88,w6,w14],[w89,w30,w1,w14],[w44,w4,w1,w14],[w45,w46,w1,w14],[w45,w56,w4,w13],[w47,w4,w1,w14],[w47,w1,w48,w14],[w47,w1,w14],[w49,w1,w48,w14],[w4,w13,w48],[w46,w5,w4,w13],[w90,w4,w20,w14],[w91,w4,w1,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3_5 : LevelN true s7_T 3 s7_d_3_5 := levelStep_fast (nl := 24) (nx := s7_x_2) (decHints s7_P 31 [5484220495555325085,11176805332723518637,15690557713008032971,12487438725316661199]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
def s7_d_3_6 : List (List Nat) := [[w92,w93,w1,w14],[w94,w4,w1,w14],[w95,w96,w4,w1],[w18,w50,w1,w14],[w18,w4,w13,w97],[w18,w4,w61,w14],[w2,w18,w32,w13],[w2,w18,w98,w14],[w99,w2,w18,w13],[w47,w18,w1,w14],[w18,w13,w97],[w18,w61,w14],[w2,w100,w18,w13],[w101,w2,w18,w13],[w18,w13,w102,w14],[w50,w4,w1,w77]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3_6 : LevelN true s7_T 3 s7_d_3_6 := levelStep_fast (nl := 24) (nx := s7_x_2) (decHints s7_P 19 [13676283950779862299,16959268444350237629,642011]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
def s7_d_3_7 : List (List Nat) := [[w50,w1,w77],[w4,w61,w77],[w21,w50,w4,w13],[w47,w50,w1,w14],[w21,w50,w13],[w2,w4,w103,w13],[w104,w105,w1,w14],[w37,w105,w2,w14],[w43,w104,w2,w1],[w106,w2,w4,w13],[w2,w6,w50,w13],[w2,w50,w1,w107],[w12,w2,w50,w13],[w2,w108,w50,w13],[w109,w2,w50,w13],[w110,w50,w13,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3_7 : LevelN true s7_T 3 s7_d_3_7 := levelStep_fast (nl := 24) (nx := s7_x_2) (decHints s7_P 16 [8138261499099323292,11235315157852507132,8]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
def s7_d_3_8 : List (List Nat) := [[w111,w4,w1,w14],[w25,w4,w1,w112],[w113,w4,w1,w42],[w113,w43,w4,w1],[w114,w43,w2,w1],[w41,w2,w4,w1],[w37,w4,w115,w14],[w114,w37,w2,w14],[w116,w6,w4,w13],[w110,w43,w4,w1],[w6,w32,w13,w102],[w110,w6,w32,w13],[w6,w53,w13,w14],[w51,w1,w107,w14],[w4,w102,w52,w14],[w12,w51,w13,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3_8 : LevelN true s7_T 3 s7_d_3_8 := levelStep_fast (nl := 24) (nx := s7_x_2) (decHints s7_P 10 [17851345018431589179,69392]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
def s7_d_3_9 : List (List Nat) := [[w4,w117,w118,w14],[w119,w4,w1,w14],[w4,w115,w36,w14],[w35,w2,w4,w14],[w120,w32,w4,w13],[w37,w4,w102,w14],[w51,w32,w13,w1],[w53,w98,w1,w14],[w110,w4,w54,w1],[w99,w53,w13,w1],[w121,w4,w1,w14],[w114,w51,w1,w14],[w114,w53,w1,w14],[w75,w89,w1,w14],[w27,w89,w57,w14],[w75,w28,w57,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3_9 : LevelN true s7_T 3 s7_d_3_9 := levelStep_fast (nl := 24) (nx := s7_x_2) (decHints s7_P 8 [1090145672911231771,2]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s7_d_3 : List (List Nat) := (((s7_d_3_0 ++ s7_d_3_1) ++ (s7_d_3_2 ++ (s7_d_3_3 ++ s7_d_3_4))) ++ ((s7_d_3_5 ++ s7_d_3_6) ++ (s7_d_3_7 ++ (s7_d_3_8 ++ s7_d_3_9))))
set_option maxRecDepth 16384 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := (LevelN_append (LevelN_append (LevelN_append s7_l_3_0 s7_l_3_1) (LevelN_append s7_l_3_2 (LevelN_append s7_l_3_3 s7_l_3_4))) (LevelN_append (LevelN_append s7_l_3_5 s7_l_3_6) (LevelN_append s7_l_3_7 (LevelN_append s7_l_3_8 s7_l_3_9))))
def s7_x_3 := toC16 s7_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_3 : 160 = s7_d_3.length := by decide +kernel
def s7_d_4_0 : List (List Nat) := [[w67,w2,w4,w1,w14],[w122,w2,w4,w1,w14],[w19,w27,w1,w14],[w56,w27,w4,w1,w14],[w27,w2,w32,w1,w14],[w27,w2,w4,w14,w29],[w55,w27,w2,w4,w14],[w69,w2,w4,w1,w14],[w8,w68,w4,w1,w14],[w68,w2,w4,w13,w1],[w55,w68,w2,w4,w1],[w0,w28,w1,w14],[w19,w0,w13,w1,w14],[w19,w0,w1,w14,w29],[w55,w19,w0,w1,w14],[w15,w19,w0,w1,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_0 : LevelN true s7_T 4 s7_d_4_0 := levelStep_fast (nl := 160) (nx := s7_x_3) (decHints s7_P 59 [14830367664362364961,15950410315048266824,648574684191524048,17103846462142135330,12794019614821539224,394818869444]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_1 : List (List Nat) := [[w0,w32,w1,w20,w14],[w0,w4,w1,w60,w14],[w0,w123,w4,w1,w14],[w8,w0,w32,w1,w14],[w0,w50,w1,w14],[w0,w4,w13,w1,w97],[w0,w4,w61,w1,w14],[w0,w4,w61,w14],[w124,w0,w4,w14],[w0,w125,w4,w1,w14],[w56,w0,w32,w1,w14],[w56,w0,w4,w13,w1],[w55,w56,w0,w4,w1],[w0,w32,w117,w1,w14],[w126,w0,w32,w1,w14],[w0,w2,w32,w13,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_1 : LevelN true s7_T 4 s7_d_4_1 := levelStep_fast (nl := 160) (nx := s7_x_3) (decHints s7_P 55 [12761653147496007105,12991920980257518009,5022414744574859958,3263861247570621201,990150748081795579]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_2 : List (List Nat) := [[w55,w0,w2,w32,w1],[w2,w4,w1,w34,w14],[w31,w2,w4,w1,w14],[w0,w2,w57,w1,w14],[w74,w2,w4,w1,w14],[w0,w2,w66,w1,w14],[w59,w2,w4,w1,w14],[w4,w1,w17,w14,w64],[w0,w32,w1,w17,w14],[w55,w0,w4,w17,w14],[w0,w4,w1,w65,w14],[w67,w0,w4,w1,w14],[w0,w122,w4,w1,w14],[w27,w68,w4,w1,w14],[w27,w0,w32,w1,w14],[w27,w0,w4,w14,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_2 : LevelN true s7_T 4 s7_d_4_2 := levelStep_fast (nl := 160) (nx := s7_x_3) (decHints s7_P 63 [2422885101067293875,15398391044312930258,13382076922875985865,6987740473940041665,9151612870228097293,14056013777954587450,8740935962665210]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_3 : List (List Nat) := [[w55,w27,w0,w4,w14],[w0,w32,w1,w64],[w0,w4,w13,w1,w64],[w0,w4,w33,w1,w14],[w0,w4,w33,w14],[w127,w0,w4,w14],[w126,w68,w0,w1,w14],[w69,w0,w4,w1,w14],[w68,w0,w32,w1,w14],[w68,w0,w32,w1],[w68,w0,w4,w13,w1],[w55,w68,w0,w4,w1],[w0,w32,w50,w1,w14],[w0,w70,w32,w1,w14],[w0,w32,w1,w36,w14],[w72,w0,w32,w1,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_3 : LevelN true s7_T 4 s7_d_4_3 := levelStep_fast (nl := 160) (nx := s7_x_3) (decHints s7_P 90 [800498332761592304,17519560835336969212,17942612169683120915,17520114814694766881,14061136018553910035,3581261190700736955,12804647717994177051,1102176777658704113,12804929054494888382,2674949047610725362,409459]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_4 : List (List Nat) := [[w37,w0,w32,w1,w14],[w0,w32,w13,w1,w14],[w0,w32,w13,w1],[w55,w0,w32,w1],[w15,w0,w32,w1,w14],[w0,w4,w1,w34,w14],[w4,w13,w1,w34,w14],[w4,w1,w34,w14],[w73,w4,w13,w1,w14],[w31,w0,w4,w1,w14],[w31,w4,w1,w14],[w0,w57,w1,w14],[w0,w74,w4,w1,w14],[w0,w66,w1,w14],[w0,w59,w4,w1,w14],[w128,w23,w4,w1,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_4 : LevelN true s7_T 4 s7_d_4_4 := levelStep_fast (nl := 160) (nx := s7_x_3) (decHints s7_P 96 [14065224594109120306,1117445898704150404,17525229436774759857,17361610430719144835,7711868832199342487,7740405691301171563,1738226045377549087,1239408201023485906,4544751272972121099,3615122974852575512,178633171]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_5 : List (List Nat) := [[w2,w81,w4,w1,w14],[w82,w2,w4,w1,w14],[w2,w23,w4,w13,w14],[w15,w2,w23,w4,w14],[w5,w28,w4,w1,w14],[w129,w2,w4,w1,w14],[w2,w28,w6,w1,w14],[w2,w28,w4,w1,w29],[w15,w2,w28,w4,w1],[w19,w130,w4,w1,w14],[w19,w5,w6,w1,w14],[w19,w5,w4,w13,w14],[w15,w19,w5,w4,w14],[w19,w18,w1,w14],[w19,w4,w1,w131],[w19,w4,w1,w77,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_5 : LevelN true s7_T 4 s7_d_4_5 := levelStep_fast (nl := 160) (nx := s7_x_3) (decHints s7_P 50 [13986245010275795202,17085284018709733195,17408668809717479711,17447996889403251601,9495757010472274480]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_6 : List (List Nat) := [[w19,w4,w1,w77],[w21,w19,w4,w13,w14],[w19,w132,w4,w1,w14],[w19,w128,w6,w1,w14],[w19,w4,w79,w1,w14],[w95,w19,w6,w1,w14],[w19,w133,w6,w1,w14],[w25,w19,w6,w1,w14],[w19,w2,w6,w13,w14],[w15,w19,w2,w6,w14],[w2,w4,w1,w40,w14],[w2,w30,w4,w1,w14],[w19,w2,w57,w1,w14],[w58,w2,w4,w1,w14],[w88,w2,w4,w1,w14],[w19,w2,w83,w1,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_6 : LevelN true s7_T 4 s7_d_4_6 := levelStep_fast (nl := 160) (nx := s7_x_3) (decHints s7_P 52 [9273773282746673152,486551464189607551,13036772613351772356,2345354544216252917,183885763588588141,4]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_7 : List (List Nat) := [[w4,w1,w80,w14,w39],[w19,w6,w80,w14],[w19,w4,w13,w80,w14],[w19,w4,w1,w38,w14],[w19,w4,w1,w38],[w134,w19,w4,w1],[w23,w28,w4,w1,w14],[w19,w133,w23,w1,w14],[w19,w81,w4,w1,w14],[w19,w82,w4,w1,w14],[w19,w23,w6,w1,w14],[w19,w23,w6,w14],[w19,w23,w4,w13,w14],[w15,w19,w23,w4,w14],[w19,w6,w1,w14,w39],[w15,w19,w4,w1,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_7 : LevelN true s7_T 4 s7_d_4_7 := levelStep_fast (nl := 160) (nx := s7_x_3) (decHints s7_P 91 [4879578040016616799,17724668933049809467,6880105160687394927,11815218887628119950,13448675424144590586,12403963209586813888,4299446689714409339,2481267047581498144,18248323560118386930,2297385279617194961,3975632048550319]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_8 : List (List Nat) := [[w19,w4,w84,w1,w14],[w129,w19,w4,w1,w14],[w19,w28,w6,w1,w14],[w19,w28,w4,w1,w29],[w15,w19,w28,w4,w1],[w19,w6,w18,w1,w14],[w19,w70,w6,w1,w14],[w19,w6,w1,w14,w42],[w86,w19,w6,w1,w14],[w43,w19,w6,w1,w14],[w19,w6,w13,w1,w14],[w19,w6,w13,w14],[w55,w19,w6,w1,w14],[w15,w19,w6,w14],[w19,w4,w1,w40,w14],[w4,w13,w1,w40,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_8 : LevelN true s7_T 4 s7_d_4_8 := levelStep_fast (nl := 160) (nx := s7_x_3) (decHints s7_P 78 [2809065837752875131,1400420566430623759,4540682030634947695,4275878346938590140,17579567091992163999,12266511200446313138,4825447790321570575,11686580389425362959,17706599831398971179,17380226612209795041,208]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_9 : List (List Nat) := [[w4,w1,w40,w14],[w87,w4,w13,w1,w14],[w19,w30,w4,w1,w14],[w30,w4,w1,w14],[w19,w57,w1,w14],[w19,w58,w4,w1,w14],[w19,w88,w4,w1,w14],[w19,w83,w1,w14],[w135,w2,w4,w1,w14],[w2,w136,w4,w1,w14],[w45,w56,w4,w1,w14],[w45,w2,w6,w1,w14],[w45,w2,w4,w13,w14],[w15,w45,w2,w4,w14],[w76,w2,w4,w1,w14],[w130,w2,w4,w13,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_9 : LevelN true s7_T 4 s7_d_4_9 := levelStep_fast (nl := 160) (nx := s7_x_3) (decHints s7_P 67 [8863219836872191867,3421470659165622139,840485038904706772,16193293029525880846,15274521665735014608,13547421046617337903,1511276623472573039,46265779]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_10 : List (List Nat) := [[w55,w130,w2,w4,w1],[w4,w1,w48,w14],[w46,w5,w4,w1,w14],[w56,w5,w4,w13,w1],[w56,w5,w4,w13,w14],[w56,w5,w4,w13],[w55,w56,w5,w4,w1],[w15,w56,w5,w4,w14],[w2,w4,w137,w1,w14],[w5,w2,w32,w4,w13],[w138,w2,w4,w1,w14],[w5,w2,w4,w98,w14],[w99,w5,w2,w4,w13],[w5,w4,w13,w102,w14],[w93,w4,w1,w20,w14],[w4,w1,w139,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_10 : LevelN true s7_T 4 s7_d_4_10 := levelStep_fast (nl := 160) (nx := s7_x_3) (decHints s7_P 53 [1391514398525747791,7998581690529467057,10465381107388608330,9317833920030781336,2141702532005145481,17739490873567410200,160]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_11 : List (List Nat) := [[w95,w92,w4,w1,w14],[w2,w140,w4,w1,w14],[w96,w2,w4,w1,w14],[w2,w92,w32,w1,w14],[w37,w2,w4,w20,w14],[w141,w2,w4,w1,w14],[w2,w32,w4,w1,w60],[w2,w4,w1,w142,w14],[w99,w2,w4,w1,w60],[w143,w2,w4,w1,w14],[w18,w4,w1,w14,w97],[w2,w100,w4,w1,w14],[w144,w2,w4,w1,w14],[w2,w18,w32,w1,w14],[w99,w2,w18,w1,w14],[w2,w18,w4,w13,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_11 : LevelN true s7_T 4 s7_d_4_11 := levelStep_fast (nl := 160) (nx := s7_x_3) (decHints s7_P 40 [2760460376793740847,17561557107664415809,16813740855349122,17988212880934897967,179191122767664]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_12 : List (List Nat) := [[w18,w1,w14,w97],[w2,w100,w18,w1,w14],[w2,w18,w1,w14,w145],[w101,w2,w18,w1,w14],[w144,w2,w18,w1,w14],[w2,w18,w13,w14],[w4,w1,w77,w97],[w146,w2,w4,w1,w14],[w2,w32,w4,w1,w77],[w99,w2,w4,w1,w77],[w2,w100,w4,w1,w77],[w146,w2,w4,w1,w77],[w21,w50,w4,w1,w14],[w21,w50,w1,w14],[w21,w4,w13,w97],[w21,w4,w61,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_12 : LevelN true s7_T 4 s7_d_4_12 := levelStep_fast (nl := 160) (nx := s7_x_3) (decHints s7_P 118 [14675888937737895023,4253917831407385391,14101006766829142075,13851692533668884556,11182380258461683611,5731199254166230777,584914396032710794,1955960824325997083,4103027458902914863,11215356981805127951,17883681530836840252,17925159051404790706,10337161481781283046,12434947019024]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_13 : List (List Nat) := [[w2,w4,w103,w1,w14],[w21,w2,w32,w4,w13],[w147,w2,w4,w1,w14],[w21,w2,w4,w98,w14],[w99,w21,w2,w4,w13],[w2,w4,w13,w148,w14],[w21,w4,w13,w102,w14],[w149,w2,w4,w1,w14],[w150,w2,w4,w1,w14],[w105,w128,w4,w1,w14],[w105,w2,w6,w1,w14],[w105,w2,w32,w1,w14],[w151,w2,w4,w1,w14],[w2,w123,w4,w13,w1],[w55,w2,w123,w4,w1],[w104,w8,w4,w1,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_13 : LevelN true s7_T 4 s7_d_4_13 := levelStep_fast (nl := 160) (nx := s7_x_3) (decHints s7_P 37 [2367636868213731074,17968406142154671344,2452203465012173864,2245267726856497]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_14 : List (List Nat) := [[w2,w4,w152,w1,w14],[w37,w8,w2,w4,w14],[w153,w2,w4,w1,w14],[w154,w2,w4,w1,w14],[w2,w155,w4,w1,w14],[w104,w2,w6,w1,w14],[w104,w2,w32,w1,w14],[w156,w2,w4,w1,w14],[w132,w2,w4,w13,w14],[w15,w132,w2,w4,w14],[w2,w4,w157,w1,w14],[w43,w128,w2,w4,w1],[w2,w158,w4,w1,w14],[w2,w108,w4,w1,w14],[w106,w2,w4,w1,w14],[w2,w6,w50,w1,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_14 : LevelN true s7_T 4 s7_d_4_14 := levelStep_fast (nl := 160) (nx := s7_x_3) (decHints s7_P 26 [3192775067500318465,1553480441553424416,13955355]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_15 : List (List Nat) := [[w2,w6,w4,w13,w97],[w2,w6,w4,w61,w14],[w2,w4,w1,w107,w97],[w2,w4,w1,w159,w14],[w12,w2,w50,w1,w14],[w12,w2,w4,w13,w97],[w12,w2,w4,w61,w14],[w160,w2,w4,w1,w14],[w2,w50,w4,w13,w1],[w2,w108,w50,w1,w14],[w2,w50,w1,w161,w14],[w109,w2,w50,w1,w14],[w160,w2,w50,w1,w14],[w2,w50,w13,w1],[w110,w4,w13,w1,w97],[w162,w2,w4,w13,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_15 : LevelN true s7_T 4 s7_d_4_15 := levelStep_fast (nl := 160) (nx := s7_x_3) (decHints s7_P 69 [17303877728824000185,5756993478480499940,17891864613381010591,9167951287740069058,18324895171639775665,9801513413262815527,9562030352024140216,29134078047]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_16 : List (List Nat) := [[w163,w2,w4,w1,w14],[w2,w108,w4,w61,w14],[w163,w2,w4,w61,w14],[w2,w164,w4,w1,w14],[w90,w2,w4,w1,w14],[w2,w6,w93,w1,w14],[w165,w2,w4,w1,w14],[w2,w6,w4,w79,w14],[w12,w2,w4,w79,w14],[w2,w166,w4,w1,w14],[w95,w43,w2,w4,w1],[w167,w2,w4,w1,w14],[w168,w2,w4,w1,w14],[w169,w2,w4,w1,w14],[w46,w2,w32,w1,w14],[w46,w2,w4,w13,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_16 : LevelN true s7_T 4 s7_d_4_16 := levelStep_fast (nl := 160) (nx := s7_x_3) (decHints s7_P 26 [163521637448913169,9379522563768139523,1295]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_17 : List (List Nat) := [[w55,w46,w2,w4,w1],[w63,w2,w4,w1,w14],[w125,w2,w4,w13,w14],[w15,w125,w2,w4,w14],[w2,w4,w170,w1,w14],[w56,w2,w6,w4,w13],[w171,w2,w4,w1,w14],[w56,w2,w4,w1,w107],[w12,w56,w2,w4,w13],[w110,w56,w4,w13,w1],[w133,w4,w172,w1,w14],[w25,w173,w4,w1,w14],[w2,w6,w4,w1,w112],[w2,w174,w6,w4,w1],[w6,w4,w115,w1,w14],[w113,w6,w4,w1,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_17 : LevelN true s7_T 4 s7_d_4_17 := levelStep_fast (nl := 160) (nx := s7_x_3) (decHints s7_P 24 [11028956957538632884,5184003758094235632,667497847000635]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_18 : List (List Nat) := [[w114,w2,w6,w1,w14],[w2,w70,w4,w1,w42],[w43,w2,w70,w4,w1],[w70,w4,w115,w1,w14],[w113,w70,w4,w1,w14],[w114,w2,w70,w1,w14],[w37,w2,w70,w4,w14],[w175,w6,w4,w1,w14],[w116,w6,w4,w1,w14],[w2,w6,w32,w1,w42],[w2,w6,w4,w13,w42],[w2,w6,w66,w1,w14],[w86,w43,w2,w4,w1],[w43,w2,w6,w32,w1],[w43,w2,w6,w4,w13],[w43,w2,w4,w13,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_18 : LevelN true s7_T 4 s7_d_4_18 := levelStep_fast (nl := 160) (nx := s7_x_3) (decHints s7_P 37 [2778535089803424315,6850923928134677087,18243859931968909090,6160663647333104188,5040129365141055730,2831]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_19 : List (List Nat) := [[w55,w43,w2,w4,w1],[w2,w6,w32,w36,w14],[w37,w2,w6,w32,w14],[w2,w6,w32,w13,w1],[w2,w6,w32,w13,w14],[w2,w6,w32,w13],[w55,w2,w6,w32,w1],[w15,w2,w6,w32,w14],[w6,w4,w1,w102,w14],[w110,w6,w4,w1,w14],[w6,w4,w13,w102,w14],[w110,w6,w4,w13,w14],[w114,w2,w6,w13,w14],[w4,w1,w107,w176,w14],[w177,w4,w1,w107,w14],[w2,w4,w13,w52,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_19 : LevelN true s7_T 4 s7_d_4_19 := levelStep_fast (nl := 160) (nx := s7_x_3) (decHints s7_P 49 [16999922952926667810,8224542978307456559,5040587977654744868,13237592108089437051,8714753897613226743,4]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_20 : List (List Nat) := [[w12,w4,w13,w102,w14],[w110,w12,w4,w13,w14],[w2,w32,w4,w118,w14],[w178,w2,w32,w4,w14],[w179,w4,w117,w1,w14],[w180,w126,w4,w1,w14],[w32,w4,w115,w1,w14],[w113,w32,w4,w1,w14],[w114,w2,w32,w1,w14],[w2,w70,w4,w36,w14],[w120,w32,w4,w1,w14],[w181,w32,w4,w1,w14],[w2,w32,w4,w13,w36],[w2,w83,w32,w1,w14],[w72,w37,w2,w4,w14],[w37,w2,w32,w4,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_20 : LevelN true s7_T 4 s7_d_4_20 := levelStep_fast (nl := 160) (nx := s7_x_3) (decHints s7_P 31 [6853100985851115407,17536921250115066102,6051307185493449539,7457769614080064399,6731123898610]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_21 : List (List Nat) := [[w37,w2,w4,w13,w14],[w15,w37,w2,w4,w14],[w32,w4,w1,w102,w14],[w110,w32,w4,w1,w14],[w32,w4,w13,w1,w102],[w110,w32,w4,w13,w1],[w114,w2,w32,w13,w1],[w4,w98,w1,w182,w14],[w183,w4,w98,w1,w14],[w2,w4,w13,w54,w1],[w99,w4,w13,w1,w102],[w99,w110,w4,w13,w1],[w110,w4,w13,w1,w14],[w184,w4,w1,w102,w14],[w110,w4,w1,w102,w14],[w70,w4,w1,w102,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_21 : LevelN true s7_T 4 s7_d_4_21 := levelStep_fast (nl := 160) (nx := s7_x_3) (decHints s7_P 32 [12988229570136077810,9366519529988338102,9157963204695895931,685067150250508088,505695]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_22 : List (List Nat) := [[w114,w4,w1,w102,w14],[w51,w4,w13,w1,w14],[w4,w13,w61,w102,w14],[w51,w4,w1,w14],[w4,w13,w1,w102,w14],[w110,w185,w4,w1,w14],[w53,w4,w13,w1,w14],[w110,w4,w13,w1,w77],[w110,w70,w4,w1,w14],[w110,w114,w4,w1,w14],[w53,w4,w1,w14],[w4,w115,w13,w1,w14],[w113,w4,w13,w1,w14],[w73,w114,w4,w1,w14],[w87,w114,w4,w1,w14],[w186,w4,w1,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_22 : LevelN true s7_T 4 s7_d_4_22 := levelStep_fast (nl := 160) (nx := s7_x_3) (decHints s7_P 52 [9869743496661327632,7729295961433349263,17681017752170256624,42767722566359177,9155835758055502863,194315595308809]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_23 : List (List Nat) := [[w187,w4,w1,w14],[w89,w57,w4,w1,w14],[w75,w57,w4,w1,w14],[w89,w2,w57,w1,w14],[w89,w57,w1,w14],[w2,w57,w188,w1,w14],[w189,w2,w57,w1,w14],[w75,w2,w57,w1,w14],[w75,w57,w1,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_23 : LevelN true s7_T 4 s7_d_4_23 := levelStep_fast (nl := 160) (nx := s7_x_3) (decHints s7_P 37 [6867218677061923601,3799942202919720441,4134187888742173491,3953477730340619]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s7_d_4 : List (List Nat) := ((((s7_d_4_0 ++ (s7_d_4_1 ++ s7_d_4_2)) ++ (s7_d_4_3 ++ (s7_d_4_4 ++ s7_d_4_5))) ++ ((s7_d_4_6 ++ (s7_d_4_7 ++ s7_d_4_8)) ++ (s7_d_4_9 ++ (s7_d_4_10 ++ s7_d_4_11)))) ++ (((s7_d_4_12 ++ (s7_d_4_13 ++ s7_d_4_14)) ++ (s7_d_4_15 ++ (s7_d_4_16 ++ s7_d_4_17))) ++ ((s7_d_4_18 ++ (s7_d_4_19 ++ s7_d_4_20)) ++ (s7_d_4_21 ++ (s7_d_4_22 ++ s7_d_4_23)))))
set_option maxRecDepth 16384 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s7_l_4_0 (LevelN_append s7_l_4_1 s7_l_4_2)) (LevelN_append s7_l_4_3 (LevelN_append s7_l_4_4 s7_l_4_5))) (LevelN_append (LevelN_append s7_l_4_6 (LevelN_append s7_l_4_7 s7_l_4_8)) (LevelN_append s7_l_4_9 (LevelN_append s7_l_4_10 s7_l_4_11)))) (LevelN_append (LevelN_append (LevelN_append s7_l_4_12 (LevelN_append s7_l_4_13 s7_l_4_14)) (LevelN_append s7_l_4_15 (LevelN_append s7_l_4_16 s7_l_4_17))) (LevelN_append (LevelN_append s7_l_4_18 (LevelN_append s7_l_4_19 s7_l_4_20)) (LevelN_append s7_l_4_21 (LevelN_append s7_l_4_22 s7_l_4_23)))))
def s7_x_4 := toC16 s7_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_4 : 377 = s7_d_4.length := by decide +kernel
def s7_d_5_0 : List (List Nat) := [[w27,w2,w4,w1,w14],[w68,w2,w4,w1,w14],[w19,w0,w1,w14],[w0,w4,w1,w20,w14],[w8,w0,w4,w1,w14],[w0,w4,w1,w14,w97],[w56,w0,w4,w1,w14],[w0,w2,w32,w1,w14],[w0,w2,w4,w13,w1,w14],[w0,w2,w4,w1,w14,w29],[w55,w0,w2,w4,w1,w14],[w15,w0,w2,w4,w1,w14],[w0,w4,w1,w17,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_0 : LevelN true s7_T 5 s7_d_5_0 := levelStep_fast (nl := 377) (nx := s7_x_4) (decHints s7_P 292 [4382003683276095554,14988050530129939923,226821349355602114,66785217043571200,15114572931477078464,10101021832743364823,288522617886786016,13837256881279337921,1373598720125375263,1156313966134231055,1350268187459125419,1234251353005552146,13984258553625317140,228840255830037521,1590371135255592991,1216453698953261339,2016797977071431999,17590816061277805325,17040892687277355059,4908661871673413648,4544149943760203853,5904783229730680869,233943036119037397,13386305235232769599,441141940188874165,17582189782678769276,1128103845]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_1 : List (List Nat) := [[w27,w0,w4,w1,w14],[w0,w4,w1,w14,w64],[w68,w0,w4,w1,w14],[w0,w32,w1,w14],[w0,w4,w13,w1,w14],[w0,w4,w1,w14,w29],[w55,w0,w4,w1,w14],[w15,w0,w4,w1,w14],[w2,w23,w4,w1,w14],[w2,w28,w4,w1,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_1 : LevelN true s7_T 5 s7_d_5_1 := levelStep_fast (nl := 377) (nx := s7_x_4) (decHints s7_P 298 [2248265914606821636,901828234277817352,795482995854892812,4260191680295994911,17564586318598323651,3461367282043319088,8210557045918778864,3495901738820263748,17420432844432457728,2241593214508297990,17517795225353788179,9294620347357666225,4476529591548377919,8062552185104232947,2276976363308074739,2293448726391752444,814099523990402942,7634541382923751924,3693569835044944691,2464317767343616691,17346409148789525298,4548416483393937317,3108093990745945118,3110680414761284659,3027001704769040431,1162492774560424236,4824132312687129329,11383712321597737071,17303393865354014481,1079657682332238898,2421071]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_2 : List (List Nat) := [[w19,w5,w4,w1,w14],[w21,w19,w4,w1,w14],[w19,w128,w4,w1,w14],[w95,w19,w4,w1,w14],[w19,w2,w6,w1,w14],[w19,w2,w4,w13,w1,w14],[w19,w2,w4,w1,w14,w29],[w55,w19,w2,w4,w1,w14],[w15,w19,w2,w4,w1,w14],[w19,w4,w1,w80,w14],[w19,w23,w4,w1,w14],[w19,w4,w1,w14,w39],[w19,w28,w4,w1,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_2 : LevelN true s7_T 5 s7_d_5_2 := levelStep_fast (nl := 377) (nx := s7_x_4) (decHints s7_P 305 [2314850856758149121,3211347455252631596,14700349517359936335,3386782720318309647,11599761072017396982,18096027559724580890,76481131454984352,7782238310665035042,289640095404722961,10588163881756283963,13419478891124163504,11741486448723587827,9524923198696529007,17909143588248293064,1174323434840454050,76582191511727888,1452676185521474379,2663464614665257232,1878304631954943900,12450952478508295418,18062863956243916047,11650652856762920760,20530627079705281,795946298841899714,17492770744930846095,1203272149030240244,2315361145593167627,1232309590850297611,1228093461469573387,17371650034101105184,194555023391509]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_3 : List (List Nat) := [[w19,w6,w1,w14],[w19,w4,w13,w1,w14],[w19,w4,w1,w14,w29],[w55,w19,w4,w1,w14],[w15,w19,w4,w1,w14],[w45,w2,w4,w1,w14],[w130,w2,w4,w1,w14],[w56,w5,w4,w1,w14],[w5,w2,w6,w4,w1,w14],[w5,w2,w32,w4,w1,w14],[w99,w5,w2,w4,w1,w14],[w5,w2,w4,w13,w1,w14],[w5,w2,w4,w13,w14],[w55,w5,w2,w4,w1,w14],[w15,w5,w2,w4,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_3 : LevelN true s7_T 5 s7_d_5_3 := levelStep_fast (nl := 377) (nx := s7_x_4) (decHints s7_P 308 [4253983254836055867,9168173243049948410,18243859929571390386,11916435759251611479,11022717837599753855,9868789965573416433,801217627366565671,807492381994826251,17346334216623428191,2356077430893689528,17369833092361724427,824361807000963957,10055225102526819595,12876262540089888267,8794135315762258466,3148280430746807196,3272946192443386,4070992521109578434,18270822912302811635,9795857599248149637,17865779802092654370,14922342020100820736,216469164922049559,15707605221483977200,200708157611315744,1950095714940408031,14938457808786362015,10737119130157119992,10489272312478128543,9840815775442508179,411509812971043487,6583311976880934929,12940513973766275419,14978083124661]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_4 : List (List Nat) := [[w95,w4,w1,w20,w14],[w2,w92,w4,w1,w14],[w2,w32,w4,w1,w20,w14],[w99,w2,w4,w1,w20,w14],[w2,w4,w1,w60,w14],[w2,w18,w4,w1,w14],[w2,w18,w1,w14],[w2,w4,w1,w131],[w2,w4,w1,w77,w14],[w2,w4,w1,w77],[w21,w4,w1,w14,w97],[w21,w2,w32,w4,w1,w14],[w99,w21,w2,w4,w1,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_4 : LevelN true s7_T 5 s7_d_5_4 := levelStep_fast (nl := 377) (nx := s7_x_4) (decHints s7_P 284 [14920633308864883952,13912202523245805596,2306425531082808855,15921487119905927343,17370577195025367420,1373720821965479437,1295973331249270257,1567553232154198293,1008752620327608495,13979736267466934158,16203758293070635052,1005201770077618186,16126508517363566030,1093818348212113120,5764624075570097669,16082088127142808644,6079593369217922032,7297051717964849236,5792456315204163123,17428977784375491584,4579894681223950874,6075691773422669306,3093978639219248644,4588901913768251392,2344546406960634,13835075712127262943,17424160837006797555,16912053700809318157,526666087837456,1797181914337976751,1153801242495611312,1005408885498977780,438175]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_5 : List (List Nat) := [[w21,w2,w4,w13,w14],[w105,w2,w4,w1,w14],[w2,w123,w4,w1,w14],[w8,w128,w4,w1,w14],[w8,w2,w6,w4,w1,w14],[w8,w2,w32,w4,w1,w14],[w99,w8,w2,w4,w1,w14],[w8,w2,w4,w13,w1,w14],[w55,w8,w2,w4,w1,w14],[w104,w2,w4,w1,w14],[w132,w2,w4,w1,w14],[w128,w2,w6,w4,w1,w14],[w12,w128,w2,w4,w1,w14],[w128,w2,w32,w4,w1,w14],[w128,w2,w4,w13,w1,w14],[w15,w128,w2,w4,w1,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_5 : LevelN true s7_T 5 s7_d_5_5 := levelStep_fast (nl := 377) (nx := s7_x_4) (decHints s7_P 228 [16111048086818517737,8859038935895217409,12635685017725206929,2310664441287170886,16216477224377298690,2157445975386480450,12623044462446120112,17370431251149615656,17302268878561902503,2157245114649276860,115670831409923312,2157939939174379835,2157524516850176176,1922871018943222561,5467402877159866752,17603355983079256576,16073261171043549469,14627609203083099905,509433573127872763,18338409220120064784,11609699920495095783,7435179450392820464,4587239267570143,5836948447955984674,16086875534318996911,375057]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_6 : List (List Nat) := [[w2,w6,w4,w1,w14,w97],[w12,w2,w4,w1,w14,w97],[w2,w50,w4,w1,w14],[w2,w50,w1,w14],[w2,w4,w13,w1,w97],[w2,w4,w61,w1,w14],[w2,w4,w61,w14],[w124,w2,w4,w14],[w2,w93,w4,w1,w14],[w2,w4,w79,w1,w14],[w95,w2,w6,w4,w1,w14],[w95,w12,w2,w4,w1,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_6 : LevelN true s7_T 5 s7_d_5_6 := levelStep_fast (nl := 377) (nx := s7_x_4) (decHints s7_P 263 [16132208261656951553,3532249402795044625,2158105888391569887,3297274988478591554,17356659778314637601,2819780328803078508,14132823245696397824,2004497803855541101,2157753503717580638,2440865364878417810,7150909026837050220,13296879819796541686,2440682715847604986,2440752229316157320,76843840992217231,16929419448923972011,17455690600534973938,3903213987684114973,1590134563342971235,17451975376500809502,4747191163477505571,16276274402223670597,2162322794904695653,17600840302049546013,3590831112300151581,16171350968507051779,3593633023303794530,230441243300273655,6138933107409629663,11753818286076670431,1189827661450649072]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_7 : List (List Nat) := [[w46,w2,w4,w1,w14],[w125,w2,w4,w1,w14],[w56,w2,w6,w4,w1,w14],[w12,w56,w2,w4,w1,w14],[w56,w2,w32,w4,w1,w14],[w56,w2,w4,w13,w1,w14],[w56,w2,w4,w13,w1],[w55,w56,w2,w4,w1],[w15,w56,w2,w4,w1,w14],[w133,w2,w6,w4,w1,w14],[w2,w6,w4,w172,w1,w14],[w25,w2,w6,w4,w1,w14],[w173,w2,w6,w4,w1,w14],[w2,w70,w6,w4,w1,w14],[w2,w70,w4,w1,w14],[w2,w6,w4,w1,w14,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_7 : LevelN true s7_T 5 s7_d_5_7 := levelStep_fast (nl := 377) (nx := s7_x_4) (decHints s7_P 206 [17601121848984150556,9003224640501371677,2161501180483334929,1449580890425462788,17707891084937605137,4268270346726093853,1469332301165080834,2315439269476169217,17654393234072278207,2159625995317870939,581519074882769139,9852180123447582472,5405246873705117375,17632722967704418400,9228157200522758945,17350222145274519028,4258788826130981917,598895316142527520,2108212133995137455,4746763349566112223,17388925426695615999,4980400728710254840,17940284413977786128,17893328488626990891,16079422000454636829,2828881]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_8 : List (List Nat) := [[w86,w2,w6,w4,w1,w14],[w43,w2,w6,w4,w1,w14],[w43,w2,w4,w1,w14],[w2,w6,w32,w1,w14],[w2,w6,w4,w13,w1,w14],[w2,w6,w4,w13,w14],[w55,w2,w6,w4,w1,w14],[w15,w2,w6,w4,w14],[w2,w4,w1,w107,w14],[w12,w2,w4,w13,w14],[w179,w2,w32,w4,w1,w14],[w2,w32,w4,w117,w1,w14],[w180,w2,w32,w4,w1,w14],[w126,w2,w32,w4,w1,w14],[w2,w70,w32,w4,w1,w14],[w2,w32,w4,w1,w36,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_8 : LevelN true s7_T 5 s7_d_5_8 := levelStep_fast (nl := 377) (nx := s7_x_4) (decHints s7_P 241 [4883342301943274487,18181559431016164130,2499516546391463197,3110720220368675506,13775151864825450975,7294489009060191738,5899490752424191029,17447615517934624253,3457637238919970747,7075851425821367806,11048943923790555839,16115601298442301303,2533036568960760673,16101183534600442335,3123103129318927457,2158163168402240035,13209668093793451782,5079827038172526005,2157513885911823147,2458386015687999958,3636501060079010271,7052508878682670146,8205284871379305295,17378062142757866481,16076785371566956490,89812996877649009,17301518179568300326,2158103105465613131,12740450051654016871,8205418821345287666,16108049245654162938,2448368084345185]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_9 : List (List Nat) := [[w72,w2,w32,w4,w1,w14],[w37,w2,w32,w4,w1,w14],[w37,w2,w4,w1,w14],[w2,w32,w4,w13,w1,w14],[w2,w32,w4,w13,w1],[w55,w2,w32,w4,w1],[w15,w2,w32,w4,w1,w14],[w2,w4,w98,w1,w14],[w99,w2,w4,w13,w1],[w184,w2,w4,w13,w1,w14],[w2,w4,w13,w1,w102,w14],[w4,w13,w1,w102,w14],[w4,w1,w102,w14],[w110,w2,w4,w13,w1,w14],[w110,w4,w13,w1,w14],[w110,w4,w1,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_9 : LevelN true s7_T 5 s7_d_5_9 := levelStep_fast (nl := 377) (nx := s7_x_4) (decHints s7_P 284 [13539823741541227767,16653732665575911971,2522315919849578975,17922270649889978546,16081501841561608172,4043654680068485505,14695473332524034855,17833726158039443047,7327332359410239517,2158434173376014119,13815908026648851191,13214179488705505149,4087226804039054516,14926937060369232963,8645769449766399857,1191235018463239952,8536334667968542927,17489562590617151283,18050954484800264221,3708470661113427997,973305186270253727,9777205875918602719,2159123635892688392,16070846756515965705,12114107411332460945,18066946618080320604,9995112422474459421,2157624080474709496,7736176079960924473,10583929013796467681,13806164117857174921,11486745258655751665,17839284910235404787,2159398582518253853,9358295436327247798,487448417958872011,13358203702193807150,8880108046218933959,29054386847]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_10 : List (List Nat) := [[w185,w2,w4,w13,w1,w14],[w2,w70,w4,w13,w1,w14],[w114,w2,w4,w13,w1,w14],[w114,w2,w4,w1,w14],[w190,w4,w1,w14],[w191,w4,w1,w14],[w2,w57,w4,w1,w14],[w2,w57,w1,w14],[w2,w66,w4,w1,w14],[w2,w4,w13,w1,w14],[w2,w83,w4,w1,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_10 : LevelN true s7_T 5 s7_d_5_10 := levelStep_fast (nl := 377) (nx := s7_x_4) (decHints s7_P 236 [6421554360269866143,18411242806551744991,17338712051911133469,17334882131966844736,2160709533526104349,2202786952801017704,8584471608942436097,10511170663123225591,3703475353575317007,4924089201167884628,11664046315336512357,13498397671352762625,3999121526149067055,13023093127042022179,17555558380338885483,16098712758809217565,7148994116143937441,5996074216400335941,10025849177274060884,11237100270123430795,17299626961708397451,3595885878227570729,3110597629662473027,2534157373861443919,383564422015267367]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s7_d_5 : List (List Nat) := (((s7_d_5_0 ++ s7_d_5_1) ++ (s7_d_5_2 ++ (s7_d_5_3 ++ s7_d_5_4))) ++ ((s7_d_5_5 ++ (s7_d_5_6 ++ s7_d_5_7)) ++ (s7_d_5_8 ++ (s7_d_5_9 ++ s7_d_5_10))))
set_option maxRecDepth 16384 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := (LevelN_append (LevelN_append (LevelN_append s7_l_5_0 s7_l_5_1) (LevelN_append s7_l_5_2 (LevelN_append s7_l_5_3 s7_l_5_4))) (LevelN_append (LevelN_append s7_l_5_5 (LevelN_append s7_l_5_6 s7_l_5_7)) (LevelN_append s7_l_5_8 (LevelN_append s7_l_5_9 s7_l_5_10))))
def s7_x_5 := toC16 s7_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_5 : 151 = s7_d_5.length := by decide +kernel
def s7_d_6_0 : List (List Nat) := [[w0,w2,w4,w1,w14],[w0,w4,w1,w14],[w19,w2,w4,w1,w14],[w19,w4,w1,w14],[w5,w2,w4,w1,w14],[w2,w4,w1,w20,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6_0 : LevelN true s7_T 6 s7_d_6_0 := levelStep_fast (nl := 151) (nx := s7_x_5) (decHints s7_P 230 [57702391700652514,39441948168159328,1354599348830928,10195425107838689885,779206361772245661,14992478891121238684,17370754371739855824,13979754820876177776,1288293449785683496,1293114743029100784,2602854021859505634,1458915036889027212,7202697668382893375,11957092349130307103,3318448138519314688,14420369837002850831,2246370368497331282,1355796748835332601,17298610809102926096,1303122591623172400,2195035321004561,4891803835778373]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_1 : List (List Nat) := [[w21,w2,w4,w1,w14],[w8,w2,w4,w1,w14],[w128,w2,w4,w1,w14],[w2,w4,w1,w14,w97],[w95,w2,w4,w1,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6_1 : LevelN true s7_T 6 s7_d_6_1 := levelStep_fast (nl := 151) (nx := s7_x_5) (decHints s7_P 230 [1107856852345038048,17397156872773034000,2233877640487559206,4597191142751404045,1314511528614911179,17370771963387920146,5764906594761691361,887420434973323760,1104629906864655935,5764703112365596756,1085136617056366592,18091788599087275822,7421851900670099263,76579890949803878,14064510807656373535,1454413928940205821,4138634412312107119,1526187487723984483,649820002713935,140420897985986565,5700872091402964736,109084069290451]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_2 : List (List Nat) := [[w56,w2,w4,w1,w14],[w2,w6,w4,w1,w14],[w12,w2,w4,w1,w14],[w2,w32,w4,w1,w14],[w99,w2,w4,w1,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6_2 : LevelN true s7_T 6 s7_d_6_2 := levelStep_fast (nl := 151) (nx := s7_x_5) (decHints s7_P 224 [1247797619688809441,2234084576053973233,14145630512273756183,1088852709980529393,526783679589410042,17573637485258283311,3387539628575158801,17429583964067017457,1798861453382070214,2173355303253189263,304263192542247503,5068029395969840149,18392512059577102165,8022848629682425718,14191204096584009039,4552628856286173424,17753805337213768696,17718563016837063252,2976631012225185268,5185441418175456862,7144433460682174815,6896689855547724630,2751178424523404284,438953899566]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_3 : List (List Nat) := [[w2,w4,w13,w1,w14],[w2,w4,w1,w14,w29],[w55,w2,w4,w1,w14],[w15,w2,w4,w1,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6_3 : LevelN true s7_T 6 s7_d_6_3 := levelStep_fast (nl := 151) (nx := s7_x_5) (decHints s7_P 227 [472686586249084013,3387937651203969887,6170486876372202238,1110541268867808319,17838520298631030010,9182654600036951944,6225798840972734559,13527406970173548078,388213728453325119,13071122964107466997,10329726319339158347,4987267255494849083,3486121875843798341,3990020460290189494,7058019725213535573,8283868171240561439,13128916462940503087,365940578347988584,2185592674356177748,4558191147345368927,3415422819134873431,3104654378463891288,435222303414]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6 : List (List Nat) := ((s7_d_6_0 ++ s7_d_6_1) ++ (s7_d_6_2 ++ s7_d_6_3))
theorem s7_l_6 : LevelN true s7_T 6 s7_d_6 := (LevelN_append (LevelN_append s7_l_6_0 s7_l_6_1) (LevelN_append s7_l_6_2 s7_l_6_3))
def s7_x_6 := toC16 s7_d_6
theorem s7_n_6 : 20 = s7_d_6.length := rfl
def s7_d_7 : List (List Nat) := [[w2,w4,w1,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_7 : LevelN true s7_T 7 s7_d_7 := levelStep_fast (nl := 20) (nx := s7_x_6) (decHints s7_P 26 [6723097084567936461,2648939692275101165,58564374409364141]) s7_cfg s7_l_6 s7_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 8 := lowSearch s7_B s7_l_7 (by decide +kernel)

def s8_T : Nat := 4555461667767992384
def s8_R : List Nat := [0,1,2,3,4]
def s8_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,16,24),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (6148914691236517205,6,[1,3,2,4],false) := mkSlice (w := 0) s8_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (71777214294589695,8,[0,1,4,2],false) := mkSlice (w := 0) s8_B s7_B s7_L (by decide +kernel)
def s8_Z : List SliceD := [(6148914691236517205,6,[1,3,2,4],false),(71777214294589695,8,[0,1,4,2],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_1
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[],[6,14,19,20,21,24,25,26],[2,4,5,7,8,10,12,15,16,17,18,22,23])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [64,16384,524288,1048576,2097152,16777216,33554432,67108864]
def s8_QM : List Nat := [4,16,32,128,256,1024,4096,32768,65536,131072,262144,4194304,8388608]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 2 2 8191 8 13 8192 (ofL [4504149450301441,2147745824]) (ofL [1152921504606846975,17592186044415]) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[1,0]]
def s8_d_8 : List (List Nat) := [[w2,w4,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_8 : LevelN true s8_T 8 s8_d_8 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 19 [72340172838014977,785921]) s8_cfg (LevelN_nil true s8_T 7) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 9 := lowSearch s8_B s8_l_8 (by decide +kernel)

def s9_T : Nat := 15625477333024561368
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[],[3,4,7],[1,2,5])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide)) (by decide +kernel)
def s9_PM : List Nat := [8,16,128]
def s9_QM : List Nat := [2,4,32]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 7 3 3 8 73 511 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := []
def s9_d_2 : List (List Nat) := [[w2,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 3 := lowSearch s9_B s9_l_2 (by decide +kernel)

def s10_T : Nat := 13599952493558414524
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[1],[]],[2,3,4,5,7],[0,1,6])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide)) (by decide +kernel)
def s10_PM : List Nat := [4,8,16,32,128]
def s10_QM : List Nat := [1,2,64]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 7 5 3 8 4681 32767 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,2,3,1]]
def s10_d_1 : List (List Nat) := [[w45,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_1 : LevelN true s10_T 1 s10_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 0) rfl rfl (by decide +kernel)
def s10_x_1 := toC16 s10_d_1
theorem s10_n_1 : 1 = s10_d_1.length := rfl
def s10_d_2 : List (List Nat) := [[w0,w4,w1],[w19,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_2 : LevelN true s10_T 2 s10_d_2 := levelStep_fast (nl := 1) (nx := s10_x_1) (decHints s10_P 1 [0]) s10_cfg s10_l_1 s10_n_1 rfl (by decide +kernel)
def s10_x_2 := toC16 s10_d_2
theorem s10_n_2 : 2 = s10_d_2.length := rfl
def s10_d_3 : List (List Nat) := [[w2,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 2) (nx := s10_x_2) (decHints s10_P 4 [12321]) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 18317545087979290164
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (1085102592571150095,3,[0,3,1],false) := mkSlice (w := 0) s11_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (6148914691236517205,4,[3,1,2],false) := mkSlice (w := 0) s11_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_2 : SliceProp true s11_R s11_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s11_B s5_B s5_L (by decide +kernel)
def s11_Z : List SliceD := [(1085102592571150095,3,[0,3,1],false),(6148914691236517205,4,[3,1,2],false),(71777214294589695,4,[0,1,2],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_2
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[(1,0,2)]),(2,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[2,5,9,10,11,12,14,15],[1,3,6,7,8])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [4,32,512,1024,2048,4096,16384,32768]
def s11_QM : List Nat := [2,8,64,128,256]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 4 4 31 8 5 32 35468117025 1099511627775 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[1,0,3,4,2,5,6]]
def s11_d_3 : List (List Nat) := [[w4,w20,w11,w14],[w193,w4,w1,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
def s11_x_3 := toC16 s11_d_3
theorem s11_n_3 : 2 = s11_d_3.length := rfl
def s11_d_4 : List (List Nat) := [[w4,w1,w20,w14],[w2,w4,w1,w11,w14],[w12,w2,w4,w1,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 2) (nx := s11_x_3) (decHints s11_P 9 [14295498771]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_x_4 := toC16 s11_d_4
theorem s11_n_4 : 3 = s11_d_4.length := rfl
def s11_d_5 : List (List Nat) := [[w2,w4,w1,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 3) (nx := s11_x_4) (decHints s11_P 15 [2386381570578592736,33]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 6 := lowSearch s11_B s11_l_5 (by decide +kernel)

def s12_T : Nat := 16782920098433788136
def s12_R : List Nat := [0,1,2]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceD := []
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[],[3,5,6],[1,2,4])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide)) (by decide +kernel)
def s12_PM : List Nat := [8,32,64]
def s12_QM : List Nat := [2,4,16]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 0 0 7 3 3 8 73 511 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := []
def s12_d_3 : List (List Nat) := [[w2,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 15600707157111134336
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s13_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (18374966859414961920,3,[0,1,2],false) := mkSlice (w := 8) s13_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_2 : SliceProp true s13_R s13_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s13_B s9_B s9_L (by decide +kernel)
def s13_Z : List SliceD := [(14757395258967641292,4,[0,2,3],false),(18374966859414961920,3,[0,1,2],false),(17361641481138401520,3,[0,1,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_2
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[],[2]],[7,11,12,14,15],[3,4,5,6,8,9,10,13])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [128,2048,4096,16384,32768]
def s13_QM : List Nat := [8,16,32,64,256,512,1024,8192]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 3 3 255 5 8 256 4311810305 1099511627775 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0,2,4,3,1,8,9,7,10,5,6]]
def s13_d_2 : List (List Nat) := [[w132,w0,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_2 : LevelN true s13_T 2 s13_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 1) rfl rfl (by decide +kernel)
def s13_x_2 := toC16 s13_d_2
theorem s13_n_2 : 1 = s13_d_2.length := rfl
def s13_d_3 : List (List Nat) := [[w0,w5,w1,w14],[w8,w0,w1,w14],[w132,w2,w4,w14],[w46,w2,w1,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 1) (nx := s13_x_2) (decHints s13_P 2 [50]) s13_cfg s13_l_2 s13_n_2 rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
theorem s13_n_3 : 4 = s13_d_3.length := rfl
def s13_d_4 : List (List Nat) := [[w0,w2,w1,w14],[w5,w2,w4,w1,w14],[w8,w2,w4,w1,w14],[w2,w4,w13,w1,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 4) (nx := s13_x_3) (decHints s13_P 13 [325470010155776]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_x_4 := toC16 s13_d_4
theorem s13_n_4 : 4 = s13_d_4.length := rfl
def s13_d_5 : List (List Nat) := [[w2,w4,w1,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 4) (nx := s13_x_4) (decHints s13_P 18 [6775177838755700784,5146]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 6 := lowSearch s13_B s13_l_5 (by decide +kernel)

def s14_T : Nat := 18165546281237806104
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (71777214294589695,5,[0,1,2],false) := mkSlice (w := 0) s14_B s6_B s6_L (by decide +kernel)
def s14_Z : List SliceD := [(71777214294589695,5,[0,1,2],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[],[3,4,10,12,13,15],[1,2,5,6,7,8])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [8,16,1024,4096,8192,32768]
def s14_QM : List Nat := [2,4,32,64,128,256]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 63 6 6 64 1090785345 68719476735 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_5 : List (List Nat) := [[w2,w4,w1,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 2 [36832]) s14_cfg (LevelN_nil true s14_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 6 := lowSearch s14_B s14_l_5 (by decide +kernel)

def s15_T : Nat := 13547034390470638592
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,14,15),(1,8,10),(2,8,12),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s15_B s10_B s10_L (by decide +kernel)
def s15_Z : List SliceD := [(18374966859414961920,4,[0,1,2],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[],[10,11,12,13,15],[2,4,7,8,9,14])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [1024,2048,4096,8192,32768]
def s15_QM : List Nat := [4,16,128,256,512,16384]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 63 5 6 64 17043521 1073741823 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_4 : List (List Nat) := [[w2,w4,w1,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 2 [2016]) s15_cfg (LevelN_nil true s15_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 5 := lowSearch s15_B s15_l_4 (by decide +kernel)

def s16_T : Nat := 18356952186023378624
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s16_B s12_B s12_L (by decide +kernel)
def s16_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[],[6,7,9,10,12],[1,2,3,4,5,8])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [64,128,512,1024,4096]
def s16_QM : List Nat := [2,4,8,16,32,256]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 63 5 6 64 17043521 1073741823 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_4 : List (List Nat) := [[w2,w4,w1,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 2 [992]) s16_cfg (LevelN_nil true s16_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 5 := lowSearch s16_B s16_l_4 (by decide +kernel)

def s17_T : Nat := 18310158895279685760
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,6,14),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (6148820867675914240,3,[1,3,2],false) := mkSlice (w := 16) s17_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (9838263505978427528,4,[3,2,4],false) := mkSlice (w := 3) s17_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_2 : SliceProp true s17_R s17_T (71776119077928960,4,[1,2,0],false) := mkSlice (w := 16) s17_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_3 : SliceProp true s17_R s17_T (18446462603027742720,6,[1,2,0,3],false) := mkSlice (w := 16) s17_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_4 : SliceProp true s17_R s17_T (3689292520605548544,4,[3,0,2],false) := mkSlice (w := 16) s17_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_5 : SliceProp true s17_R s17_T (6148914691236517205,6,[1,3,2,4],false) := mkSlice (w := 0) s17_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_6 : SliceProp true s17_R s17_T (67555025218437360,5,[0,1,4],false) := mkSlice (w := 4) s17_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_7 : SliceProp true s17_R s17_T (17361641481138401520,6,[0,1,4,3],false) := mkSlice (w := 4) s17_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_8 : SliceProp true s17_R s17_T (3689348814741910323,5,[3,0,2,4],false) := mkSlice (w := 0) s17_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_9 : SliceProp true s17_R s17_T (71777214294589695,8,[1,2,0,4],false) := mkSlice (w := 0) s17_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_10 : SliceProp true s17_R s17_T (6124988953138320640,4,[1,2,4],false) := mkSlice (w := 8) s17_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_11 : SliceProp true s17_R s17_T (5787213827046133840,3,[1,3,4],false) := mkSlice (w := 4) s17_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_12 : SliceProp true s17_R s17_T (14355442858917939,4,[0,2,4],false) := mkSlice (w := 0) s17_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_13 : SliceProp true s17_R s17_T (18374966859414961920,5,[0,1,2,4],false) := mkSlice (w := 8) s17_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_14 : SliceProp true s17_R s17_T (11574427654092267680,3,[4,3,1],false) := mkSlice (w := 5) s17_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_15 : SliceProp true s17_R s17_T (47851476196393130,4,[2,1,4],false) := mkSlice (w := 1) s17_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_16 : SliceProp true s17_R s17_T (57421771435671756,4,[2,4,0],false) := mkSlice (w := 2) s17_B s1_B s1_L (by decide +kernel)
def s17_Z : List SliceD := [(6148820867675914240,3,[1,3,2],false),(9838263505978427528,4,[3,2,4],false),(71776119077928960,4,[1,2,0],false),(18446462603027742720,6,[1,2,0,3],false),(3689292520605548544,4,[3,0,2],false),(6148914691236517205,6,[1,3,2,4],false),(67555025218437360,5,[0,1,4],false),(17361641481138401520,6,[0,1,4,3],false),(3689348814741910323,5,[3,0,2,4],false),(71777214294589695,8,[1,2,0,4],false),(6124988953138320640,4,[1,2,4],false),(5787213827046133840,3,[1,3,4],false),(14355442858917939,4,[0,2,4],false),(18374966859414961920,5,[0,1,2,4],false),(11574427654092267680,3,[4,3,1],false),(47851476196393130,4,[2,1,4],false),(57421771435671756,4,[2,4,0],false)]
set_option maxRecDepth 16384 in
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_16
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[(1,0,2)]),(3,[(1,2,3),(1,0,2)]),(3,[(1,1,2),(1,0,2)]),(3,[(3,1,2),(1,0,2)]),(4,[]),(5,[]),(6,[(1,0,1)]),(3,[(1,0,2)]),(7,[]),(4,[(0,0,1)]),(8,[]),(9,[]),(10,[]),(8,[(3,0,1)]),(3,[(1,0,2),(2,4,3)]),(11,[]),(4,[(3,0,1)]),(12,[]),(9,[(3,0,1)]),(13,[]),(14,[]),(5,[(0,0,3),(3,4,2)]),(6,[(0,0,2),(1,3,1)]),(7,[(0,1,2)]),(6,[(2,0,2)]),(5,[(0,0,2),(3,4,3)]),(15,[]),(12,[(0,1,2)]),(3,[(1,0,1),(2,4,3)]),(6,[(2,0,1)]),(9,[(0,0,1),(1,0,2)]),(9,[(1,0,2),(0,4,1)]),(9,[(0,0,1)]),(15,[(0,0,1)]),(5,[(0,0,2)]),(7,[(1,0,1)]),(6,[]),(16,[]),(5,[(3,0,2)]),(6,[(0,1,2)]),(7,[(2,1,2)]),(5,[(0,0,3)]),(9,[(1,0,2),(0,1,3)]),(2,[]),(5,[(3,0,3)]),(5,[(0,2,3)]),(6,[(3,0,1)]),(7,[(3,0,1)]),(4,[(3,0,2)]),(3,[(1,1,2)]),(6,[(2,1,2)]),(1,[(3,0,1)]),(7,[(3,1,2)]),(7,[(1,1,2)]),(6,[(3,1,2)]),(3,[(3,1,2)]),(6,[(1,1,2)]),(3,[(2,1,2)]),(6,[(0,0,2)]),(6,[(0,0,2),(3,3,1)]),(1,[(3,0,2)]),(9,[(0,1,3),(3,4,2)]),(9,[(0,1,3),(0,0,2)]),(6,[(0,0,1)]),(9,[(0,0,1),(0,0,3)]),(9,[(2,0,3),(1,0,2)]),(9,[(1,0,2),(0,4,3)]),(3,[]),(9,[(2,1,3),(1,0,2)]),(9,[(3,0,2),(3,4,3)]),(9,[(0,0,1),(3,0,2)]),(9,[(0,1,3),(3,0,2)]),(9,[(2,1,3),(3,0,2)]),(9,[(2,0,2),(3,4,1)]),(9,[(2,0,2),(3,4,3)]),(9,[(3,0,1),(2,0,2)]),(9,[(2,0,2),(1,0,3)]),(9,[(0,1,3),(2,0,2)]),(9,[(3,2,3),(3,4,1)]),(6,[(3,0,2)]),(9,[(3,2,3),(0,1,2)]),(9,[(0,0,3),(0,1,2)]),(9,[(1,0,3),(0,1,2)]),(9,[(2,0,3),(0,1,2)]),(9,[(3,0,3),(0,1,2)]),(9,[(3,0,3),(0,0,1)]),(9,[(2,1,2),(3,4,3)]),(9,[(0,0,3),(2,1,2)]),(9,[(2,0,3),(2,1,2)]),(9,[(0,2,3),(1,4,0)]),(9,[(0,0,1),(0,2,3)]),(9,[(3,0,1),(0,2,3)]),(9,[(0,0,3),(0,2,3)]),(9,[(3,0,3),(0,2,3)]),(9,[(0,1,3),(0,2,3)]),(9,[(1,2,3),(0,4,1)]),(9,[(3,0,1),(2,2,3)]),(9,[(0,0,1),(3,2,3)]),(9,[(0,0,3),(3,2,3)]),(9,[(0,1,3),(3,2,3)]),(9,[(0,0,1),(1,4,2)]),(9,[(0,0,1),(0,4,3)]),(9,[(0,0,3),(3,4,1)]),(9,[(0,0,1),(3,4,3)]),(9,[(0,0,3),(3,0,1)]),(9,[(0,0,1),(0,1,3)]),(9,[(3,0,1),(3,4,3)]),(9,[(0,1,3),(0,0,3)]),(9,[(1,0,3),(2,4,2)]),(9,[(1,0,3),(0,4,1)]),(9,[(2,0,3),(3,4,1)]),(9,[(3,0,3),(3,4,1)]),(9,[(0,1,3),(3,0,3)]),(9,[(2,0,2)]),(9,[(0,0,2)]),(9,[(1,0,2)]),(9,[(3,0,2)]),(9,[(2,1,2)]),(9,[(0,1,2)]),(9,[(0,2,3)]),(9,[(3,2,3)]),(9,[(1,2,3)]),(9,[(2,2,3)]),(9,[(0,0,3)]),(9,[(3,0,3)]),(9,[(1,0,3)]),(9,[(2,0,3)]),(9,[(0,1,3)]),(9,[(2,1,3)])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[7,14,15,17,19,20,25,26,27,28,29,30,31],[1,3,4,5,6,8,9,10,11,12,13,16,18,21,22,23,24])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [128,16384,32768,131072,524288,1048576,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s17_QM : List Nat := [2,8,16,32,64,256,512,1024,2048,4096,8192,65536,262144,2097152,4194304,8388608,16777216]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 131 131 131071 13 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,16777344]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2199023255551]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[1,6,12,7,10,28,8,0,13,69,17,22,14,38,21,47],[25,19,41,37,9,59,33,39,34,20,54,2,57,36,49,56],[43,182,40,42,16,31,23,58,15,51,60,104,24,45,32,55],[137,178,26,327,106,145,194,46,66,68,136,27,102,108,132,135],[138,141,148,149,152,44,48,117,129,131,142,153,18,155,156,175],[199,249,50,92,122,134,143,144,146,147,157,158,159,163,171,190],[235,261,296,75,81,88,476,125,133,139,140,150,151,154,162,165],[166,167,169,172,177,180,189,193,230,53,312,111,126,160,164,168],[170,173,30,181,183,184,192,210,214,216,223,233,252,260,273,277],[288,293,295,299,304,52,311,321,322,387,462,72,80,115,119,5],[161,35,185,186,188,191,195,196,200,201,208,209,211,212,217,218],[219,220,221,237,254,256,258,259,266,271,272,274,278,287,289,297],[298,306,307,308,309,313,317,324,356,360,379,386,395,87,174,176],[179,197,198,202,203,205,207,213,215,222,224,227,231,232,234,236],[239,241,242,243,244,245,253,255,257,262,264,268,275,280,284,285],[286,290,291,294,300,301,303,305,310,315,316,320,325,326,328,329],[330,334,335,338,347,349,362,364,375,376,380]]
def s17_d_3 : List (List Nat) := [[w194,w2,w195,w196],[w6,w197,w196,w198]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 1 [7]) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
def s17_x_3 := toC16 s17_d_3
theorem s17_n_3 : 2 = s17_d_3.length := rfl
def s17_d_4_0 : List (List Nat) := [[w194,w2,w197,w1,w199],[w194,w2,w195,w1,w192],[w194,w2,w22,w196,w199],[w194,w2,w6,w197,w196],[w2,w6,w200,w197,w196],[w6,w197,w196,w14,w97],[w95,w6,w197,w196,w14],[w6,w197,w196,w201,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_0 : LevelN true s17_T 4 s17_d_4_0 := levelStep_fast (nl := 2) (nx := s17_x_3) (decHints s17_P 9 [17811751853915824368,16397]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_1 : List (List Nat) := [[w202,w6,w197,w196,w14],[w6,w22,w196,w198,w192],[w2,w203,w200,w1,w192],[w204,w2,w200,w1,w192],[w22,w205,w1,w206,w192],[w207,w22,w1,w14,w192],[w194,w208,w2,w1,w192],[w2,w209,w200,w205,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_1 : LevelN true s17_T 4 s17_d_4_1 := levelStep_fast (nl := 2) (nx := s17_x_3) (decHints s17_P 5 [3364960531215]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_2 : List (List Nat) := [[w210,w209,w201,w14,w192],[w210,w2,w1,w211,w192],[w194,w210,w1,w201,w192],[w194,w202,w1,w212,w192],[w194,w202,w210,w1,w192],[w2,w213,w197,w196,w14],[w214,w2,w4,w14,w192],[w4,w197,w196,w1,w198]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_2 : LevelN true s17_T 4 s17_d_4_2 := levelStep_fast (nl := 2) (nx := s17_x_3) (decHints s17_P 2 [12529]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_3 : List (List Nat) := [[w215,w4,w1,w14,w192],[w22,w1,w212,w198,w192],[w210,w22,w1,w198,w192],[w216,w2,w1,w14,w192],[w210,w2,w1,w217,w192],[w2,w30,w218,w14,w192],[w2,w219,w218,w14,w192],[w220,w210,w2,w1,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_3 : LevelN true s17_T 4 s17_d_4_3 := levelStep_fast (nl := 2) (nx := s17_x_3) (decHints s17_P 1 [7]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_4 : List (List Nat) := [[w221,w222,w4,w14,w192],[w222,w4,w223,w131,w192],[w2,w4,w224,w196,w14],[w2,w213,w225,w196,w192],[w226,w227,w2,w1,w192],[w228,w229,w1,w14,w192],[w2,w4,w230,w198,w192],[w231,w4,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_4 : LevelN true s17_T 4 s17_d_4_4 := levelStep_fast (nl := 2) (nx := s17_x_3) (decHints s17_P 2 [48]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_5 : List (List Nat) := [[w232,w4,w1,w14,w192],[w233,w210,w2,w1,w192],[w2,w213,w234,w196,w192],[w4,w235,w1,w198,w192],[w236,w4,w1,w198,w192],[w237,w2,w1,w238,w192],[w239,w237,w2,w1,w192],[w240,w2,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_5 : LevelN true s17_T 4 s17_d_4_5 := levelStep_fast (nl := 2) (nx := s17_x_3) (decHints s17_P 1 [0]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4 : List (List Nat) := ((s17_d_4_0 ++ (s17_d_4_1 ++ s17_d_4_2)) ++ (s17_d_4_3 ++ (s17_d_4_4 ++ s17_d_4_5)))
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := (LevelN_append (LevelN_append s17_l_4_0 (LevelN_append s17_l_4_1 s17_l_4_2)) (LevelN_append s17_l_4_3 (LevelN_append s17_l_4_4 s17_l_4_5)))
def s17_x_4 := toC16 s17_d_4
theorem s17_n_4 : 48 = s17_d_4.length := rfl
def s17_d_5_0 : List (List Nat) := [[w194,w241,w2,w6,w1,w192],[w241,w2,w22,w196,w14,w192],[w194,w2,w22,w1,w192,w199],[w242,w194,w2,w22,w1,w192],[w194,w2,w6,w197,w1,w192],[w194,w2,w6,w22,w196,w192],[w2,w6,w200,w197,w1,w192],[w2,w6,w197,w22,w196,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_0 : LevelN true s17_T 5 s17_d_5_0 := levelStep_fast (nl := 48) (nx := s17_x_4) (decHints s17_P 19 [1094639498262733041,1084419719077208574,11129349774100]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_1 : List (List Nat) := [[w6,w197,w1,w14,w97,w192],[w95,w6,w197,w1,w14,w192],[w2,w6,w197,w196,w1,w14],[w2,w6,w197,w196,w14],[w243,w2,w6,w1,w14,w192],[w6,w22,w196,w201,w14,w192],[w202,w6,w22,w196,w14,w192],[w6,w22,w196,w14,w97,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_1 : LevelN true s17_T 5 s17_d_5_1 := levelStep_fast (nl := 48) (nx := s17_x_4) (decHints s17_P 33 [1100175034864042207,1232220144499811061,17658403092552749467,62784516023152626,64787]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_2 : List (List Nat) := [[w95,w6,w22,w196,w14,w192],[w2,w6,w196,w244,w14,w192],[w243,w2,w6,w196,w14,w192],[w2,w6,w200,w22,w196,w192],[w2,w197,w1,w245,w14,w192],[w7,w2,w197,w196,w1,w14],[w246,w7,w2,w197,w1,w14],[w243,w7,w2,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_2 : LevelN true s17_T 5 s17_d_5_2 := levelStep_fast (nl := 48) (nx := s17_x_4) (decHints s17_P 14 [16087122577539323504,4463360]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_3 : List (List Nat) := [[w7,w2,w247,w1,w14,w192],[w2,w4,w248,w1,w14,w192],[w222,w2,w4,w209,w14,w192],[w194,w222,w2,w4,w1,w192],[w2,w4,w203,w1,w14,w192],[w204,w2,w4,w1,w14,w192],[w2,w4,w209,w205,w14,w192],[w194,w2,w4,w205,w1,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_3 : LevelN true s17_T 5 s17_d_5_3 := levelStep_fast (nl := 48) (nx := s17_x_4) (decHints s17_P 8 [945346314882]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_4 : List (List Nat) := [[w2,w203,w22,w1,w14,w192],[w204,w2,w22,w1,w14,w192],[w2,w209,w249,w1,w14,w192],[w2,w200,w249,w1,w192],[w22,w205,w1,w250,w14,w192],[w251,w22,w205,w1,w14,w192],[w22,w205,w1,w14,w97,w192],[w95,w22,w205,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_4 : LevelN true s17_T 5 s17_d_5_4 := levelStep_fast (nl := 48) (nx := s17_x_4) (decHints s17_P 8 [18379015191467718159,794545]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_5 : List (List Nat) := [[w208,w2,w22,w1,w14,w192],[w2,w209,w22,w205,w14,w192],[w252,w2,w22,w205,w14,w192],[w2,w200,w22,w205,w1,w192],[w194,w2,w22,w205,w1,w192],[w253,w2,w209,w200,w1,w192],[w253,w194,w252,w2,w1,w192],[w243,w2,w4,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_5 : LevelN true s17_T 5 s17_d_5_5 := levelStep_fast (nl := 48) (nx := s17_x_4) (decHints s17_P 8 [6988140898659671981,711967]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_6 : List (List Nat) := [[w2,w4,w254,w200,w1,w192],[w194,w2,w4,w254,w1,w192],[w194,w2,w4,w209,w196,w192],[w2,w4,w254,w1,w14,w192],[w255,w2,w4,w209,w14,w192],[w2,w4,w209,w197,w196,w14],[w2,w4,w209,w256,w14,w192],[w257,w2,w4,w209,w196,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_6 : LevelN true s17_T 5 s17_d_5_6 := levelStep_fast (nl := 48) (nx := s17_x_4) (decHints s17_P 19 [1261887508657057792,67584]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_7 : List (List Nat) := [[w2,w4,w209,w200,w196,w192],[w210,w2,w209,w1,w14,w192],[w4,w254,w235,w1,w14,w192],[w202,w4,w254,w1,w14,w192],[w2,w254,w258,w1,w14,w192],[w210,w2,w254,w1,w14,w192],[w255,w2,w4,w254,w14,w192],[w255,w2,w4,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_7 : LevelN true s17_T 5 s17_d_5_7 := levelStep_fast (nl := 48) (nx := s17_x_4) (decHints s17_P 12 [143155607502944]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_8 : List (List Nat) := [[w4,w209,w196,w201,w14,w192],[w202,w4,w209,w196,w14,w192],[w2,w209,w196,w212,w14,w192],[w210,w2,w209,w196,w14,w192],[w2,w4,w209,w196,w14,w192],[w194,w2,w4,w1,w259,w192],[w2,w4,w197,w1,w259,w14],[w257,w2,w4,w1,w259,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_8 : LevelN true s17_T 5 s17_d_5_8 := levelStep_fast (nl := 48) (nx := s17_x_4) (decHints s17_P 10 [10214640104060805616]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_9 : List (List Nat) := [[w194,w252,w2,w4,w196,w192],[w252,w255,w2,w4,w14,w192],[w252,w2,w4,w197,w196,w14],[w252,w2,w4,w256,w14,w192],[w257,w252,w2,w4,w196,w14],[w2,w4,w196,w1,w211,w192],[w246,w2,w4,w1,w211,w192],[w2,w4,w260,w196,w1,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_9 : LevelN true s17_T 5 s17_d_5_9 := levelStep_fast (nl := 48) (nx := s17_x_4) (decHints s17_P 9 [148498522587392]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_10 : List (List Nat) := [[w246,w2,w4,w260,w1,w14],[w210,w261,w2,w1,w14,w192],[w194,w255,w2,w4,w1,w192],[w194,w2,w4,w197,w196,w1],[w246,w194,w2,w4,w197,w1],[w194,w2,w4,w256,w1,w192],[w257,w194,w2,w4,w196,w1],[w194,w210,w2,w22,w1,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_10 : LevelN true s17_T 5 s17_d_5_10 := levelStep_fast (nl := 48) (nx := s17_x_4) (decHints s17_P 10 [61954181860099855]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_11 : List (List Nat) := [[w194,w243,w2,w4,w1,w192],[w194,w2,w4,w247,w1,w192],[w194,w4,w196,w1,w201,w192],[w194,w202,w4,w196,w1,w192],[w194,w2,w196,w1,w212,w192],[w194,w210,w2,w196,w1,w192],[w194,w210,w2,w1,w192],[w194,w2,w262,w1,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_11 : LevelN true s17_T 5 s17_d_5_11 := levelStep_fast (nl := 48) (nx := s17_x_4) (decHints s17_P 17 [17311557382672800795,13924990344824614931,105]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_12 : List (List Nat) := [[w255,w2,w4,w200,w1,w192],[w2,w4,w200,w197,w196,w1],[w246,w2,w4,w200,w197,w1],[w2,w254,w229,w1,w14,w192],[w255,w2,w229,w1,w14,w192],[w2,w213,w197,w1,w14,w192],[w2,w197,w229,w196,w1,w14],[w2,w4,w254,w263,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_12 : LevelN true s17_T 5 s17_d_5_12 := levelStep_fast (nl := 48) (nx := s17_x_4) (decHints s17_P 11 [10446672245988278512,31]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_13 : List (List Nat) := [[w2,w4,w197,w196,w263,w14],[w264,w2,w4,w197,w1,w192],[w265,w255,w2,w4,w14,w192],[w255,w2,w4,w197,w196,w14],[w255,w2,w4,w14,w29,w192],[w55,w255,w2,w4,w14,w192],[w255,w2,w4,w196,w14,w192],[w266,w255,w2,w4,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_13 : LevelN true s17_T 5 s17_d_5_13 := levelStep_fast (nl := 48) (nx := s17_x_4) (decHints s17_P 7 [36524128794]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_14 : List (List Nat) := [[w4,w197,w196,w1,w201,w14],[w202,w4,w197,w196,w1,w14],[w4,w197,w196,w1,w14,w97],[w95,w4,w197,w196,w1,w14],[w2,w197,w196,w1,w212,w14],[w210,w2,w197,w196,w1,w14],[w2,w4,w197,w196,w1,w14],[w246,w4,w197,w1,w14,w97]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_14 : LevelN true s17_T 5 s17_d_5_14 := levelStep_fast (nl := 48) (nx := s17_x_4) (decHints s17_P 13 [419113916514128112,4266416]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_15 : List (List Nat) := [[w246,w95,w4,w197,w1,w14],[w2,w4,w267,w196,w14,w192],[w2,w4,w196,w1,w268,w192],[w210,w22,w1,w201,w14,w192],[w4,w254,w1,w201,w14,w192],[w4,w22,w196,w1,w198,w192],[w202,w22,w1,w212,w14,w192],[w202,w210,w22,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_15 : LevelN true s17_T 5 s17_d_5_15 := levelStep_fast (nl := 48) (nx := s17_x_4) (decHints s17_P 21 [9291737406942326912,2593844626601222640,1440904795320693535]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_16 : List (List Nat) := [[w202,w269,w4,w1,w14,w192],[w2,w254,w1,w212,w14,w192],[w210,w269,w2,w1,w14,w192],[w2,w270,w22,w1,w14,w192],[w271,w2,w4,w196,w1,w192],[w243,w2,w4,w200,w1,w192],[w243,w4,w1,w14,w97,w192],[w95,w243,w4,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_16 : LevelN true s17_T 5 s17_d_5_16 := levelStep_fast (nl := 48) (nx := s17_x_4) (decHints s17_P 8 [12767426699223740959,134]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_17 : List (List Nat) := [[w2,w4,w196,w1,w217,w192],[w2,w4,w200,w247,w1,w192],[w4,w247,w1,w14,w97,w192],[w95,w4,w247,w1,w14,w192],[w222,w2,w4,w272,w14,w192],[w2,w4,w272,w205,w14,w192],[w4,w273,w1,w201,w14,w192],[w4,w272,w196,w201,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_17 : LevelN true s17_T 5 s17_d_5_17 := levelStep_fast (nl := 48) (nx := s17_x_4) (decHints s17_P 10 [712702597988784]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_18 : List (List Nat) := [[w4,w1,w274,w14,w97,w192],[w275,w4,w1,w14,w97,w192],[w2,w276,w1,w212,w14,w192],[w7,w2,w1,w277,w14,w192],[w19,w2,w218,w14,w29,w192],[w55,w19,w2,w218,w14,w192],[w19,w2,w218,w14,w278,w192],[w279,w19,w2,w218,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_18 : LevelN true s17_T 5 s17_d_5_18 := levelStep_fast (nl := 48) (nx := s17_x_4) (decHints s17_P 7 [95593706941202]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_19 : List (List Nat) := [[w280,w2,w4,w196,w1,w192],[w2,w4,w1,w281,w277,w192],[w280,w2,w4,w1,w277,w192],[w2,w6,w282,w1,w14,w192],[w2,w6,w24,w196,w14,w192],[w2,w24,w205,w1,w14,w192],[w220,w2,w4,w196,w1,w192],[w246,w220,w2,w4,w1,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_19 : LevelN true s17_T 5 s17_d_5_19 := levelStep_fast (nl := 48) (nx := s17_x_4) (decHints s17_P 10 [14619222675060795]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_20 : List (List Nat) := [[w210,w2,w24,w1,w14,w192],[w2,w4,w283,w1,w14,w192],[w284,w2,w6,w4,w196,w14],[w222,w284,w2,w4,w14,w192],[w222,w285,w5,w4,w14,w192],[w5,w4,w286,w1,w14,w192],[w5,w287,w4,w1,w14,w192],[w246,w5,w288,w4,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_20 : LevelN true s17_T 5 s17_d_5_20 := levelStep_fast (nl := 48) (nx := s17_x_4) (decHints s17_P 6 [186069823]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_21 : List (List Nat) := [[w222,w5,w289,w4,w14,w192],[w222,w2,w4,w14,w290,w192],[w2,w4,w218,w14,w290,w192],[w2,w291,w1,w292,w14,w192],[w293,w291,w4,w1,w294,w14],[w295,w2,w291,w1,w294,w14],[w291,w4,w223,w1,w131,w192],[w4,w223,w1,w131,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_21 : LevelN true s17_T 5 s17_d_5_21 := levelStep_fast (nl := 48) (nx := s17_x_4) (decHints s17_P 10 [8120187280220955183,7]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_22 : List (List Nat) := [[w222,w2,w291,w4,w131,w192],[w222,w2,w4,w131,w192],[w296,w4,w1,w131,w192],[w2,w4,w218,w131,w192],[w4,w223,w1,w297,w14,w192],[w222,w2,w4,w297,w14,w192],[w21,w222,w4,w223,w14,w192],[w222,w298,w2,w4,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_22 : LevelN true s17_T 5 s17_d_5_22 := levelStep_fast (nl := 48) (nx := s17_x_4) (decHints s17_P 8 [9938631225259252]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_23 : List (List Nat) := [[w21,w299,w222,w4,w14,w192],[w2,w6,w300,w1,w14,w192],[w2,w6,w301,w196,w14,w192],[w2,w4,w302,w1,w14,w192],[w2,w4,w224,w1,w14,w192],[w303,w2,w304,w4,w1,w14],[w2,w304,w6,w4,w196,w14],[w304,w4,w196,w1,w201,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_23 : LevelN true s17_T 5 s17_d_5_23 := levelStep_fast (nl := 48) (nx := s17_x_4) (decHints s17_P 9 [306003153684410927]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_24 : List (List Nat) := [[w8,w4,w305,w1,w14,w192],[w303,w8,w306,w4,w1,w14],[w222,w2,w229,w1,w14,w192],[w2,w291,w213,w1,w14,w192],[w2,w4,w213,w196,w14,w192],[w266,w2,w4,w213,w14,w192],[w226,w2,w4,w196,w1,w192],[w226,w266,w2,w4,w1,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_24 : LevelN true s17_T 5 s17_d_5_24 := levelStep_fast (nl := 48) (nx := s17_x_4) (decHints s17_P 10 [315567086044977]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_25 : List (List Nat) := [[w2,w4,w307,w1,w14,w192],[w308,w2,w229,w1,w14,w192],[w2,w213,w225,w1,w192],[w2,w213,w229,w196,w14,w192],[w266,w2,w213,w229,w14,w192],[w2,w229,w1,w259,w14,w192],[w309,w2,w229,w196,w14,w192],[w226,w2,w229,w196,w1,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_25 : LevelN true s17_T 5 s17_d_5_25 := levelStep_fast (nl := 48) (nx := s17_x_4) (decHints s17_P 28 [2097833126465117443,2130472274963322175,2751248703947057]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_26 : List (List Nat) := [[w226,w266,w2,w229,w1,w192],[w229,w196,w1,w201,w14,w192],[w229,w196,w1,w14,w97,w192],[w227,w2,w229,w1,w14,w192],[w2,w225,w229,w196,w1,w192],[w2,w307,w229,w1,w14,w192],[w310,w2,w311,w4,w1,w14],[w310,w288,w4,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_26 : LevelN true s17_T 5 s17_d_5_26 := levelStep_fast (nl := 48) (nx := s17_x_4) (decHints s17_P 15 [16088247767834562035,888319291415409408,29]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_27 : List (List Nat) := [[w310,w4,w1,w201,w14,w192],[w303,w310,w2,w4,w1,w14],[w310,w4,w196,w201,w14,w192],[w4,w305,w1,w14,w97,w192],[w303,w2,w4,w1,w14,w312],[w303,w306,w4,w1,w14,w97],[w2,w313,w291,w1,w14,w192],[w306,w4,w314,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_27 : LevelN true s17_T 5 s17_d_5_27 := levelStep_fast (nl := 48) (nx := s17_x_4) (decHints s17_P 7 [185602323]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_28 : List (List Nat) := [[w2,w291,w315,w1,w14,w192],[w2,w4,w315,w196,w14,w192],[w266,w2,w4,w315,w14,w192],[w2,w4,w316,w1,w14,w192],[w222,w317,w2,w4,w14,w192],[w317,w4,w196,w201,w14,w192],[w285,w4,w196,w1,w198,w192],[w303,w2,w196,w1,w212,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_28 : LevelN true s17_T 5 s17_d_5_28 := levelStep_fast (nl := 48) (nx := s17_x_4) (decHints s17_P 3 [529]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_29 : List (List Nat) := [[w2,w6,w258,w196,w14,w192],[w318,w6,w4,w201,w14,w192],[w2,w6,w319,w196,w14,w192],[w2,w6,w4,w196,w198,w192],[w2,w6,w320,w196,w14,w192],[w321,w2,w6,w196,w14,w192],[w322,w2,w196,w212,w14,w192],[w2,w6,w212,w14,w323,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_29 : LevelN true s17_T 5 s17_d_5_29 := levelStep_fast (nl := 48) (nx := s17_x_4) (decHints s17_P 11 [6613765838603888]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_30 : List (List Nat) := [[w324,w2,w6,w212,w14,w192],[w2,w6,w196,w238,w212,w192],[w239,w2,w6,w196,w212,w192],[w2,w4,w1,w325,w326,w192],[w318,w2,w4,w230,w14,w192],[w202,w2,w4,w230,w14,w192],[w2,w327,w4,w196,w14,w192],[w12,w2,w258,w196,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_30 : LevelN true s17_T 5 s17_d_5_30 := levelStep_fast (nl := 48) (nx := s17_x_4) (decHints s17_P 6 [121576038]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_31 : List (List Nat) := [[w12,w318,w4,w201,w14,w192],[w12,w2,w4,w196,w198,w192],[w328,w2,w4,w196,w14,w192],[w329,w2,w287,w1,w14,w192],[w210,w2,w288,w1,w14,w192],[w2,w330,w4,w1,w14,w192],[w2,w331,w1,w332,w14,w192],[w222,w2,w4,w331,w196,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_31 : LevelN true s17_T 5 s17_d_5_31 := levelStep_fast (nl := 48) (nx := s17_x_4) (decHints s17_P 3 [160752]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_32 : List (List Nat) := [[w2,w331,w196,w1,w212,w14],[w210,w2,w331,w196,w1,w14],[w2,w4,w331,w333,w1,w14],[w222,w2,w1,w332,w14,w192],[w222,w2,w4,w314,w14,w192],[w222,w2,w4,w334,w14,w192],[w335,w289,w4,w1,w14,w192],[w299,w336,w4,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_32 : LevelN true s17_T 5 s17_d_5_32 := levelStep_fast (nl := 48) (nx := s17_x_4) (decHints s17_P 5 [22805803656]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_33 : List (List Nat) := [[w222,w2,w1,w212,w14,w192],[w222,w2,w196,w212,w14,w192],[w222,w2,w4,w14,w323,w192],[w324,w222,w2,w4,w14,w192],[w337,w296,w4,w1,w192],[w2,w4,w218,w1,w338,w192],[w2,w4,w218,w14,w339,w192],[w2,w4,w218,w14,w338,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_33 : LevelN true s17_T 5 s17_d_5_33 := levelStep_fast (nl := 48) (nx := s17_x_4) (decHints s17_P 1 [8]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_34 : List (List Nat) := [[w2,w4,w218,w338,w192],[w340,w4,w1,w250,w14,w192],[w2,w4,w205,w1,w206,w192],[w251,w341,w4,w1,w14,w192],[w2,w342,w258,w1,w14,w192],[w210,w2,w258,w1,w14,w192],[w233,w2,w4,w196,w1,w192],[w258,w196,w1,w201,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_34 : LevelN true s17_T 5 s17_d_5_34 := levelStep_fast (nl := 48) (nx := s17_x_4) (decHints s17_P 13 [4553195277413183975,15098452744]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_35 : List (List Nat) := [[w2,w213,w258,w196,w14,w192],[w2,w234,w258,w196,w1,w192],[w233,w2,w258,w196,w1,w192],[w4,w1,w201,w14,w343,w192],[w344,w4,w196,w1,w14,w192],[w344,w4,w1,w201,w14,w192],[w344,w4,w1,w14,w192],[w318,w4,w235,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_35 : LevelN true s17_T 5 s17_d_5_35 := levelStep_fast (nl := 48) (nx := s17_x_4) (decHints s17_P 13 [121708179148306176,133183]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_36 : List (List Nat) := [[w345,w2,w4,w1,w14,w192],[w318,w346,w4,w1,w14,w192],[w324,w4,w1,w201,w97,w192],[w4,w347,w1,w201,w14,w192],[w4,w61,w196,w201,w14,w192],[w4,w196,w1,w201,w14,w348],[w349,w2,w4,w1,w14,w192],[w210,w350,w2,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_36 : LevelN true s17_T 5 s17_d_5_36 := levelStep_fast (nl := 48) (nx := s17_x_4) (decHints s17_P 7 [2315118453234]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_37 : List (List Nat) := [[w351,w2,w196,w1,w14,w192],[w210,w2,w319,w1,w14,w192],[w2,w342,w4,w1,w198,w192],[w2,w4,w1,w212,w198,w192],[w210,w2,w4,w1,w198,w192],[w352,w2,w4,w1,w198,w192],[w2,w4,w353,w196,w198,w192],[w124,w2,w4,w196,w198,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_37 : LevelN true s17_T 5 s17_d_5_37 := levelStep_fast (nl := 48) (nx := s17_x_4) (decHints s17_P 13 [13166046942766838687,8624058614259]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_38 : List (List Nat) := [[w354,w2,w4,w196,w1,w198],[w355,w344,w4,w1,w14,w192],[w202,w4,w320,w1,w14,w192],[w202,w4,w235,w1,w14,w192],[w202,w321,w4,w1,w14,w192],[w202,w236,w4,w1,w14,w192],[w2,w342,w320,w1,w14,w192],[w317,w2,w304,w4,w196,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_38 : LevelN true s17_T 5 s17_d_5_38 := levelStep_fast (nl := 48) (nx := s17_x_4) (decHints s17_P 5 [201932624799]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_39 : List (List Nat) := [[w2,w4,w356,w196,w14,w192],[w235,w196,w1,w212,w14,w192],[w4,w235,w1,w14,w323,w192],[w324,w4,w235,w1,w14,w192],[w2,w1,w212,w14,w357,w192],[w237,w2,w196,w1,w14,w192],[w237,w2,w1,w212,w14,w192],[w237,w2,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_39 : LevelN true s17_T 5 s17_d_5_39 := levelStep_fast (nl := 48) (nx := s17_x_4) (decHints s17_P 7 [10167428128808]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_40 : List (List Nat) := [[w2,w342,w1,w238,w212,w192],[w239,w2,w342,w1,w212,w192],[w2,w342,w358,w1,w14,w192],[w2,w359,w1,w212,w14,w192],[w2,w360,w196,w212,w14,w192],[w99,w324,w2,w1,w212,w192],[w239,w2,w4,w196,w218,w192],[w239,w2,w4,w196,w1,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_40 : LevelN true s17_T 5 s17_d_5_40 := levelStep_fast (nl := 48) (nx := s17_x_4) (decHints s17_P 11 [7856880350274734576,1962325712]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_41 : List (List Nat) := [[w352,w237,w2,w1,w14,w192],[w210,w2,w346,w1,w14,w192],[w210,w2,w1,w14,w361,w192],[w362,w210,w2,w1,w14,w192],[w210,w352,w2,w331,w1,w14],[w210,w363,w2,w1,w14,w192],[w2,w4,w364,w196,w14,w192],[w365,w2,w262,w1,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_41 : LevelN true s17_T 5 s17_d_5_41 := levelStep_fast (nl := 48) (nx := s17_x_4) (decHints s17_P 4 [6932589]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s17_d_5 : List (List Nat) := (((((s17_d_5_0 ++ s17_d_5_1) ++ (s17_d_5_2 ++ (s17_d_5_3 ++ s17_d_5_4))) ++ ((s17_d_5_5 ++ s17_d_5_6) ++ (s17_d_5_7 ++ (s17_d_5_8 ++ s17_d_5_9)))) ++ (((s17_d_5_10 ++ s17_d_5_11) ++ (s17_d_5_12 ++ (s17_d_5_13 ++ s17_d_5_14))) ++ ((s17_d_5_15 ++ (s17_d_5_16 ++ s17_d_5_17)) ++ (s17_d_5_18 ++ (s17_d_5_19 ++ s17_d_5_20))))) ++ ((((s17_d_5_21 ++ s17_d_5_22) ++ (s17_d_5_23 ++ (s17_d_5_24 ++ s17_d_5_25))) ++ ((s17_d_5_26 ++ s17_d_5_27) ++ (s17_d_5_28 ++ (s17_d_5_29 ++ s17_d_5_30)))) ++ (((s17_d_5_31 ++ s17_d_5_32) ++ (s17_d_5_33 ++ (s17_d_5_34 ++ s17_d_5_35))) ++ ((s17_d_5_36 ++ (s17_d_5_37 ++ s17_d_5_38)) ++ (s17_d_5_39 ++ (s17_d_5_40 ++ s17_d_5_41))))))
set_option maxRecDepth 16384 in
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s17_l_5_0 s17_l_5_1) (LevelN_append s17_l_5_2 (LevelN_append s17_l_5_3 s17_l_5_4))) (LevelN_append (LevelN_append s17_l_5_5 s17_l_5_6) (LevelN_append s17_l_5_7 (LevelN_append s17_l_5_8 s17_l_5_9)))) (LevelN_append (LevelN_append (LevelN_append s17_l_5_10 s17_l_5_11) (LevelN_append s17_l_5_12 (LevelN_append s17_l_5_13 s17_l_5_14))) (LevelN_append (LevelN_append s17_l_5_15 (LevelN_append s17_l_5_16 s17_l_5_17)) (LevelN_append s17_l_5_18 (LevelN_append s17_l_5_19 s17_l_5_20))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s17_l_5_21 s17_l_5_22) (LevelN_append s17_l_5_23 (LevelN_append s17_l_5_24 s17_l_5_25))) (LevelN_append (LevelN_append s17_l_5_26 s17_l_5_27) (LevelN_append s17_l_5_28 (LevelN_append s17_l_5_29 s17_l_5_30)))) (LevelN_append (LevelN_append (LevelN_append s17_l_5_31 s17_l_5_32) (LevelN_append s17_l_5_33 (LevelN_append s17_l_5_34 s17_l_5_35))) (LevelN_append (LevelN_append s17_l_5_36 (LevelN_append s17_l_5_37 s17_l_5_38)) (LevelN_append s17_l_5_39 (LevelN_append s17_l_5_40 s17_l_5_41))))))
def s17_x_5 := toC16 s17_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_n_5 : 336 = s17_d_5.length := by decide +kernel
def s17_d_6_0 : List (List Nat) := [[w366,w2,w4,w1,w14,w192],[w27,w2,w4,w196,w1,w14,w192],[w367,w4,w1,w14,w192],[w2,w4,w196,w1,w368,w14,w192],[w369,w2,w4,w196,w1,w14,w192],[w241,w2,w4,w1,w14,w192],[w2,w6,w4,w209,w1,w14,w192],[w194,w2,w6,w4,w1,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_0 : LevelN true s17_T 6 s17_d_6_0 := levelStep_fast (nl := 336) (nx := s17_x_5) (decHints s17_P 101 [11797219090391774275,16292354470780789000,5886685878727826945,4836338432488908257,11538787523562752052,4304101076582335010,14541489879757381819,2238835317563986429,1]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_1 : List (List Nat) := [[w241,w2,w6,w22,w1,w14,w192],[w241,w2,w6,w1,w14,w192],[w241,w2,w22,w1,w14,w192],[w194,w2,w6,w22,w1,w192],[w2,w6,w197,w22,w1,w14,w192],[w2,w6,w197,w1,w14,w192],[w370,w2,w6,w1,w14,w192],[w2,w6,w22,w196,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_1 : LevelN true s17_T 6 s17_d_6_1 := levelStep_fast (nl := 336) (nx := s17_x_5) (decHints s17_P 123 [13669623346106444802,2459828524626870557,17293835105846038835,17429171376848046896,4680939994497417440,4680886748850470864,1161699880656506625,13669623203617676187,4684273512400089357,1616511949777931700,5413055937277599248,146149220]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_2 : List (List Nat) := [[w2,w6,w22,w196,w14,w192],[w266,w2,w6,w22,w14,w192],[w2,w4,w371,w1,w14,w192],[w194,w12,w2,w4,w1,w192],[w7,w2,w197,w1,w14,w192],[w7,w2,w22,w196,w1,w14,w192],[w246,w7,w2,w22,w1,w14,w192],[w372,w2,w4,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_2 : LevelN true s17_T 6 s17_d_6_2 := levelStep_fast (nl := 336) (nx := s17_x_5) (decHints s17_P 153 [1089343146587594513,17802467209940867859,17388669728492371840,1264178993256141296,1252201245897856609,9684994504396243938,27550167506576353,2295742921472121952,1157443796266385505,17297972900154617888,558616853715361680,4764529235988537919,13272658164196581217,605840085170291]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_3 : List (List Nat) := [[w222,w2,w4,w22,w1,w14,w192],[w2,w291,w4,w209,w1,w14,w192],[w194,w2,w291,w4,w1,w192],[w2,w22,w218,w1,w14,w192],[w2,w22,w218,w14,w192],[w2,w4,w249,w1,w14,w192],[w2,w4,w22,w205,w1,w14,w192],[w253,w2,w4,w209,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_3 : LevelN true s17_T 6 s17_d_6_3 := levelStep_fast (nl := 336) (nx := s17_x_5) (decHints s17_P 144 [17849382838650029826,4252227048718250498,7411814213095209915,3535567600274636847,1229493379332255235,1851289168965841090,11217904890270834705,1851204557640564753,12699623362668378545,3396296868821598758,1383031368491267137,6264661293263758082,10021338800258509708,1391]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_4 : List (List Nat) := [[w253,w194,w2,w4,w1,w192],[w2,w249,w22,w1,w14,w192],[w2,w22,w205,w1,w14,w192],[w253,w2,w209,w22,w1,w14,w192],[w253,w252,w2,w22,w1,w14,w192],[w253,w194,w2,w22,w1,w192],[w2,w4,w254,w22,w1,w14,w192],[w194,w2,w4,w209,w1,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_4 : LevelN true s17_T 6 s17_d_6_4 := levelStep_fast (nl := 336) (nx := s17_x_5) (decHints s17_P 111 [15856543031860378427,14825850024843493222,2518116648790196237,378034089001956175,8355390303086190864,17748549736981525839,17446401976898428729,17452280471964892962,297127666120212324,2349915772635843760,7763003163958235699,836556429717427643,47183]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_5 : List (List Nat) := [[w2,w4,w209,w197,w1,w14,w192],[w257,w2,w4,w209,w1,w14,w192],[w2,w4,w209,w22,w196,w14,w192],[w2,w4,w254,w209,w1,w14,w192],[w2,w4,w254,w1,w14,w192],[w373,w2,w4,w209,w1,w14,w192],[w308,w2,w4,w1,w14,w192],[w2,w4,w209,w196,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_5 : LevelN true s17_T 6 s17_d_6_5 := levelStep_fast (nl := 336) (nx := s17_x_5) (decHints s17_P 99 [5731687131578630145,1688721682479555833,12744905556398468875,7999167574121088251,3653530013664890649,17560927179811988527,7785329041123884483,4620695627478275951,2164942842541357060,12731958818933506752,2232]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_6 : List (List Nat) := [[w2,w4,w209,w196,w14,w192],[w246,w2,w4,w209,w1,w14,w192],[w266,w2,w4,w209,w14,w192],[w2,w4,w22,w1,w259,w14,w192],[w194,w252,w2,w4,w1,w192],[w252,w2,w4,w197,w1,w14,w192],[w257,w252,w2,w4,w1,w14,w192],[w252,w2,w4,w22,w196,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_6 : LevelN true s17_T 6 s17_d_6_6 := levelStep_fast (nl := 336) (nx := s17_x_5) (decHints s17_P 106 [17770927330889348848,10019120534976004217,2161922786728149387,220980143832370059,11522175351491729090,28957107697924968,17429038176230874208,8004800978151382931,4714506435110499342,17418226395899497972,837574945300144209]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_7 : List (List Nat) := [[w2,w4,w1,w211,w192],[w2,w4,w260,w1,w14,w192],[w261,w2,w4,w196,w1,w14,w192],[w246,w261,w2,w4,w1,w14,w192],[w194,w2,w4,w197,w1,w192],[w257,w194,w2,w4,w1,w192],[w194,w2,w4,w22,w196,w1,w192],[w246,w194,w2,w4,w22,w1,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_7 : LevelN true s17_T 6 s17_d_6_7 := levelStep_fast (nl := 336) (nx := s17_x_5) (decHints s17_P 123 [573917540406833120,565149027212886,18180750793437430892,17397246283378397207,9151803804931834052,6177632146901430624,17337765668250569440,6746344894293304995,1031155661469498299,121713478311216464,9579253098472264831,43920831634799007,42104481407]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_8 : List (List Nat) := [[w194,w2,w4,w196,w1,w192],[w194,w2,w4,w1,w192,w374],[w246,w194,w2,w4,w1,w192],[w194,w266,w2,w4,w1,w192],[w255,w2,w4,w22,w1,w14,w192],[w2,w4,w197,w22,w196,w1,w14],[w246,w2,w4,w197,w22,w1,w14],[w2,w197,w229,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_8 : LevelN true s17_T 6 s17_d_6_8 := levelStep_fast (nl := 336) (nx := s17_x_5) (decHints s17_P 159 [17415551632176035131,11519098779114413033,14537935234032078335,7366591251457271401,7908426911555040613,2191500422865412319,13956657116574103196,7393897529807323149,13836759001485498012,3008938990944347757,791719701019427856,11884999507076717727,1229497332535261855,13839582562172133599,12736654369415565317,77089143661838769,634975]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_9 : List (List Nat) := [[w2,w4,w254,w197,w1,w14,w192],[w2,w4,w197,w1,w263,w14,w192],[w265,w2,w4,w197,w1,w14,w192],[w255,w2,w4,w197,w1,w14,w192],[w255,w2,w4,w1,w14,w192],[w2,w4,w197,w196,w1,w14,w192],[w2,w4,w197,w196,w1,w14],[w246,w2,w4,w197,w1,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_9 : LevelN true s17_T 6 s17_d_6_9 := levelStep_fast (nl := 336) (nx := s17_x_5) (decHints s17_P 122 [4556218632479245761,6138332915525853212,9172397538567849135,17906246086239993880,14717517301037657613,18143806922220583814,6631461850170056538,17583256677379018907,12317515373737009514,9155238166124753119,1089606543882121439,17153635133702816777,16073736232965640209,4620431103328385776,4]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_10 : List (List Nat) := [[w266,w2,w4,w197,w1,w14,w192],[w2,w4,w22,w256,w1,w14,w192],[w257,w2,w4,w22,w196,w1,w14],[w2,w4,w267,w1,w14,w192],[w2,w4,w1,w268,w192],[w370,w2,w4,w196,w1,w14,w192],[w4,w22,w196,w1,w201,w14,w192],[w202,w4,w22,w196,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_10 : LevelN true s17_T 6 s17_d_6_10 := levelStep_fast (nl := 336) (nx := s17_x_5) (decHints s17_P 99 [12628545675177755664,17829476959199036167,72165338915925005,1374503827484411632,4930462305839350272,17430350018856967947,7801362537766456250,1210630606852920820,1976812710452100865,9212951411167000447,18347602194699844315,154]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_11 : List (List Nat) := [[w2,w22,w196,w1,w212,w14,w192],[w210,w2,w22,w196,w1,w14,w192],[w210,w2,w22,w1,w14,w192],[w2,w4,w254,w196,w1,w14,w192],[w2,w4,w196,w1,w244,w14,w192],[w243,w2,w4,w22,w1,w14,w192],[w243,w2,w4,w196,w1,w14,w192],[w243,w2,w4,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_11 : LevelN true s17_T 6 s17_d_6_11 := levelStep_fast (nl := 336) (nx := s17_x_5) (decHints s17_P 96 [17650933633627708144,13256766687441055967,17356866330835483471,2459417496330117672,9181550084757613419,3443829920899135156,17345243477971432628,2527768564849536368,17385038431694842930,13264298421934760832,15562472045736657843,2358047]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_12 : List (List Nat) := [[w269,w2,w4,w196,w1,w14,w192],[w2,w262,w22,w1,w14,w192],[w2,w4,w375,w1,w14,w192],[w376,w2,w4,w22,w1,w192],[w2,w4,w247,w22,w1,w14,w192],[w2,w4,w247,w1,w14,w192],[w2,w377,w22,w1,w14,w192],[w2,w4,w378,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_12 : LevelN true s17_T 6 s17_d_6_12 := levelStep_fast (nl := 336) (nx := s17_x_5) (decHints s17_P 179 [17349262900815028076,12854999720671768775,801192907241558048,3544626880444239350,12757345560095494706,4278620342848848152,4254606840073756184,1779215551545021158,860507684694411441,16127423191675115135,1305783385959116289,4906736920955209409,2378475812688175377,3612769883625252420,797537933547814962,35723]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_13 : List (List Nat) := [[w2,w6,w4,w272,w1,w14,w192],[w2,w291,w4,w272,w1,w14,w192],[w253,w2,w4,w272,w1,w14,w192],[w2,w4,w273,w272,w1,w14,w192],[w2,w4,w273,w1,w14,w192],[w379,w2,w4,w272,w1,w14,w192],[w380,w2,w4,w1,w14,w192],[w2,w4,w272,w196,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_13 : LevelN true s17_T 6 s17_d_6_13 := levelStep_fast (nl := 336) (nx := s17_x_5) (decHints s17_P 76 [209410944292495360,12281651500428685986,8575418849340645122,4873259060146975672,12151758754179711540,47871719627598411]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_14 : List (List Nat) := [[w2,w4,w272,w196,w14,w192],[w246,w2,w4,w272,w1,w14,w192],[w266,w2,w4,w272,w14,w192],[w2,w4,w273,w381,w1,w14,w192],[w382,w2,w4,w381,w1,w14,w192],[w383,w2,w4,w1,w14,w192],[w2,w4,w381,w196,w1,w14,w192],[w266,w2,w4,w381,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_14 : LevelN true s17_T 6 s17_d_6_14 := levelStep_fast (nl := 336) (nx := s17_x_5) (decHints s17_P 91 [3459965949467380555,1919010328945504561,12427401918501571379,11830975205043030954,2306459918792346487,3492317500685386935,32733780909441867]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_15 : List (List Nat) := [[w3,w222,w2,w4,w1,w14,w192],[w3,w2,w4,w205,w1,w14,w192],[w2,w4,w196,w1,w274,w14,w192],[w2,w4,w1,w274,w14,w192],[w2,w4,w273,w196,w1,w14,w192],[w3,w4,w196,w1,w201,w14,w192],[w2,w4,w384,w1,w14,w192],[w3,w2,w262,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_15 : LevelN true s17_T 6 s17_d_6_15 := levelStep_fast (nl := 336) (nx := s17_x_5) (decHints s17_P 108 [14095114501230638515,12773106809741451064,144760721394115764,17384796726840799537,1371613676057086773,1331592230624956683,4083771127976628754,14313643721443316497,78720780566664826]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_16 : List (List Nat) := [[w275,w2,w4,w1,w14,w192],[w385,w2,w4,w1,w14,w192],[w2,w311,w4,w1,w14],[w134,w19,w2,w4,w1,w192],[w306,w23,w4,w1,w14,w192],[w285,w23,w4,w1,w14,w192],[w2,w276,w23,w4,w1,w14,w192],[w2,w276,w4,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_16 : LevelN true s17_T 6 s17_d_6_16 := levelStep_fast (nl := 336) (nx := s17_x_5) (decHints s17_P 151 [4288749794522964242,1257649845707228039,12306143444694344770,2171263932919657384,7126205502167328224,4916986911030799119,12805235063435425084,1218160714032364625,16220588243590085756,1536030049856197969,220871072626595102,4287728253466440195,48285923387]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_17 : List (List Nat) := [[w386,w2,w4,w1,w14,w192],[w2,w23,w4,w196,w1,w14,w192],[w2,w387,w4,w1,w14,w192],[w2,w387,w4,w14,w192],[w7,w2,w388,w1,w14,w192],[w266,w2,w388,w4,w1,w14],[w19,w229,w1,w14,w192],[w7,w19,w306,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_17 : LevelN true s17_T 6 s17_d_6_17 := levelStep_fast (nl := 336) (nx := s17_x_5) (decHints s17_P 143 [9376850743870500867,2441244640934366011,2513061579386302753,2184775870877882430,2441265466448937441,2332325717935777054,2458600633831264530,12829385488625742001,814606935353528848,16248429870470533939,8939748737663745201,276573712]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_18 : List (List Nat) := [[w7,w19,w2,w196,w1,w14,w192],[w19,w2,w218,w1,w14,w192],[w19,w2,w218,w14,w192],[w19,w2,w205,w1,w14,w192],[w2,w4,w196,w1,w277,w14,w192],[w2,w4,w1,w277,w14,w192],[w2,w276,w4,w196,w1,w14,w192],[w19,w2,w196,w1,w212,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_18 : LevelN true s17_T 6 s17_d_6_18 := levelStep_fast (nl := 336) (nx := s17_x_5) (decHints s17_P 101 [3701413609508638994,17803256865516032480,16239430367405263659,2069986630640204979,1306346468661637726,3472586551255413310,1302122076258119184,4272776645300914961,1467904175821178939,4905177265]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_19 : List (List Nat) := [[w389,w2,w4,w1,w14,w192],[w2,w6,w24,w1,w14,w192],[w253,w2,w24,w1,w14,w192],[w220,w2,w4,w1,w192],[w2,w4,w282,w1,w14,w192],[w2,w4,w24,w196,w1,w14,w192],[w246,w2,w4,w24,w1,w14,w192],[w7,w45,w2,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_19 : LevelN true s17_T 6 s17_d_6_19 := levelStep_fast (nl := 336) (nx := s17_x_5) (decHints s17_P 135 [12751982211394318339,45637656249505803,6628648684877916016,24196983321995504,3331368754805669922,3618198055900164064,504409477087429410,3458909321742328428,4980700910160149488,4764228967551678710,2603099423204469750,17903282]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_20 : List (List Nat) := [[w284,w2,w6,w4,w1,w14,w192],[w7,w284,w2,w4,w1,w14,w192],[w284,w2,w291,w4,w1,w14,w192],[w390,w284,w2,w4,w1,w14,w192],[w284,w2,w4,w196,w1,w14,w192],[w284,w2,w4,w196,w1,w14],[w246,w284,w2,w4,w1,w14],[w285,w4,w1,w391,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_20 : LevelN true s17_T 6 s17_d_6_20 := levelStep_fast (nl := 336) (nx := s17_x_5) (decHints s17_P 81 [12754482625857588082,10083755287394648624,806345832765858592,3509160921525421111,8300335373007347531,1382696554179085323,3364126]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_21 : List (List Nat) := [[w285,w5,w6,w4,w1,w14,w192],[w285,w5,w291,w4,w1,w14,w192],[w285,w5,w4,w196,w1,w14,w192],[w5,w6,w4,w172,w1,w14,w192],[w5,w4,w172,w1,w14,w192],[w5,w2,w342,w4,w1,w14,w192],[w303,w5,w2,w4,w1,w14,w192],[w5,w2,w6,w291,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_21 : LevelN true s17_T 6 s17_d_6_21 := levelStep_fast (nl := 336) (nx := s17_x_5) (decHints s17_P 55 [4861056024591807495,1057885645837076,3468618367885316454,67836501035783100,4567563]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_22 : List (List Nat) := [[w390,w5,w2,w6,w1,w14,w192],[w5,w2,w6,w4,w196,w14,w192],[w5,w288,w4,w1,w14,w192],[w5,w2,w4,w331,w1,w14,w192],[w7,w5,w2,w291,w1,w14,w192],[w246,w7,w5,w2,w4,w14,w192],[w2,w291,w4,w392,w1,w14,w192],[w2,w4,w392,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_22 : LevelN true s17_T 6 s17_d_6_22 := levelStep_fast (nl := 336) (nx := s17_x_5) (decHints s17_P 74 [28694034663993345,229696209628825783,12851289558850995343,17369192032752382256,818541374736643928,13259195948590641714,53511088]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_23 : List (List Nat) := [[w5,w2,w291,w4,w393,w14,w192],[w222,w5,w2,w291,w4,w14,w192],[w222,w5,w2,w4,w1,w14,w192],[w222,w5,w2,w4,w14,w192],[w394,w2,w4,w1,w14,w192],[w296,w5,w4,w1,w14,w192],[w5,w2,w4,w218,w1,w14,w192],[w5,w2,w4,w218,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_23 : LevelN true s17_T 6 s17_d_6_23 := levelStep_fast (nl := 336) (nx := s17_x_5) (decHints s17_P 127 [6570787191604296738,6583061990765363714,6898542642796805922,4612249118989955255,12683018599711376448,5405216353552128,3544615142314364929,78564508270866432,1256723837433680144,30182678023]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_24 : List (List Nat) := [[w395,w2,w4,w1,w14,w192],[w5,w396,w4,w1,w14,w192],[w5,w2,w4,w205,w1,w14,w192],[w5,w2,w397,w4,w1,w14,w192],[w355,w2,w4,w196,w1,w14,w192],[w5,w4,w196,w1,w201,w14,w192],[w5,w4,w1,w201,w14,w192],[w210,w5,w2,w4,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_24 : LevelN true s17_T 6 s17_d_6_24 := levelStep_fast (nl := 336) (nx := s17_x_5) (decHints s17_P 79 [8122244265015390755,1248904617705804088,229685930970002244,793958105136246803,50864851196444851,699234099938096]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_25 : List (List Nat) := [[w5,w398,w4,w1,w14,w192],[w5,w2,w399,w4,w1,w14,w192],[w2,w4,w400,w1,w14,w192],[w26,w2,w291,w1,w14,w192],[w293,w291,w4,w1,w20,w14,w192],[w401,w2,w291,w4,w1,w14,w192],[w401,w2,w4,w1,w14,w192],[w2,w291,w4,w1,w294,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_25 : LevelN true s17_T 6 s17_d_6_25 := levelStep_fast (nl := 336) (nx := s17_x_5) (decHints s17_P 99 [152613404983496715,298407112214756387,16068852796904064032,4934537821026397729,1153567738843627622,13238369802919223298,2604400527358050439,15467008]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_26 : List (List Nat) := [[w2,w291,w4,w1,w294,w14],[w2,w4,w1,w402,w14,w192],[w253,w2,w4,w1,w294,w14],[w2,w403,w4,w1,w294,w14,w192],[w295,w2,w4,w1,w294,w14,w192],[w2,w291,w404,w1,w14,w192],[w253,w2,w404,w1,w14,w192],[w2,w4,w405,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_26 : LevelN true s17_T 6 s17_d_6_26 := levelStep_fast (nl := 336) (nx := s17_x_5) (decHints s17_P 158 [4678249354388815616,10804135898615399428,4802508469075230720,5204819228772854850,28710739929728017,2305925472759775372,8624396600349827136,2307667628991464880,13153963861398794514,158242224606283377,504409426538541691,6582855863234995266]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_27 : List (List Nat) := [[w2,w405,w404,w1,w14,w192],[w406,w2,w404,w1,w14,w192],[w2,w291,w4,w1,w131,w192],[w2,w4,w1,w131,w192,w407],[w253,w2,w4,w1,w131,w192],[w390,w2,w4,w1,w131,w192],[w2,w408,w4,w1,w297,w14,w192],[w409,w2,w4,w1,w297,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_27 : LevelN true s17_T 6 s17_d_6_27 := levelStep_fast (nl := 336) (nx := s17_x_5) (decHints s17_P 168 [7328559117863224067,6559211406716468091,1975044245944271707,4002574200770461799,6590828235197500405,8892515087277114459,9097090222937863803,11022370230897206263,5602324932457889343,8591587941648058183,8338005985783657811,18120010258465111670,13095974468470635332,4879078329814351807,1976587570057023]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_28 : List (List Nat) := [[w2,w291,w4,w1,w297,w14,w192],[w390,w2,w4,w1,w297,w14,w192],[w2,w291,w4,w410,w1,w14,w192],[w2,w4,w410,w1,w14,w192],[w21,w291,w4,w223,w1,w14,w192],[w21,w4,w223,w1,w14,w192],[w21,w222,w2,w291,w4,w14,w192],[w21,w222,w2,w4,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_28 : LevelN true s17_T 6 s17_d_6_28 := levelStep_fast (nl := 336) (nx := s17_x_5) (decHints s17_P 109 [2314852626332924767,8897744122571857955,4789397176057027378,17447511413357000740,2355429398971445195,816674309098438834,5899727911157545823,16094665127180694050,6566911653794134577,17347008080696086395,129478891]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_29 : List (List Nat) := [[w2,w4,w1,w411,w14,w192],[w21,w296,w4,w1,w14,w192],[w21,w2,w4,w218,w14,w192],[w412,w2,w4,w1,w14,w192],[w2,w6,w301,w1,w14,w192],[w2,w4,w300,w1,w14,w192],[w2,w4,w301,w196,w1,w14,w192],[w246,w2,w4,w301,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_29 : LevelN true s17_T 6 s17_d_6_29 := levelStep_fast (nl := 336) (nx := s17_x_5) (decHints s17_P 185 [2810528954350307072,293877537061216295,806746331815573639,17657294729541443600,792635463155443096,14370987609738512133,2022429366079183868,8228677959701890816,1407158839251465011,126601780200437553,13824884420219810880,2305878377077852687,13290725788673110048,3536657832931787699,15607360656459]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_30 : List (List Nat) := [[w413,w8,w2,w4,w1,w192],[w414,w2,w304,w4,w1,w14,w192],[w2,w304,w6,w4,w1,w14,w192],[w2,w304,w291,w4,w1,w14,w192],[w2,w304,w4,w196,w1,w14,w192],[w2,w304,w4,w196,w1,w14],[w246,w2,w304,w4,w1,w14],[w8,w4,w1,w415,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_30 : LevelN true s17_T 6 s17_d_6_30 := levelStep_fast (nl := 336) (nx := s17_x_5) (decHints s17_P 95 [1249556868965441733,2306405983521691051,58453612127269343,4630720772350946399,12702473164281613995,48320977834124362,2175243338762947339,1144233989]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_31 : List (List Nat) := [[w8,w306,w6,w4,w1,w14,w192],[w8,w306,w291,w4,w1,w14,w192],[w8,w306,w4,w196,w1,w14,w192],[w8,w285,w4,w196,w1,w14,w192],[w25,w8,w6,w4,w1,w14,w192],[w8,w2,w342,w4,w1,w14,w192],[w303,w8,w2,w4,w1,w14,w192],[w8,w2,w6,w291,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_31 : LevelN true s17_T 6 s17_d_6_31 := levelStep_fast (nl := 336) (nx := s17_x_5) (decHints s17_P 42 [777146583301878065,16286215893648883987,932530008318025777,4369551]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_32 : List (List Nat) := [[w8,w2,w6,w4,w196,w14,w192],[w2,w291,w4,w416,w1,w14,w192],[w2,w4,w416,w1,w14,w192],[w222,w8,w2,w4,w1,w14,w192],[w417,w2,w4,w1,w14,w192],[w8,w2,w4,w205,w1,w14,w192],[w8,w4,w196,w1,w201,w14,w192],[w202,w8,w4,w196,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_32 : LevelN true s17_T 6 s17_d_6_32 := levelStep_fast (nl := 336) (nx := s17_x_5) (decHints s17_P 83 [48145823465967435,721141134990000706,4794126922031872,9645078062760498,4467870463284159026,5405399222981952290,163]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_33 : List (List Nat) := [[w210,w8,w2,w4,w1,w14,w192],[w8,w2,w399,w4,w1,w14,w192],[w2,w6,w229,w1,w14,w192],[w12,w2,w229,w1,w14,w192],[w2,w291,w229,w1,w14,w192],[w2,w4,w213,w1,w14,w192],[w226,w2,w4,w1,w192],[w2,w4,w229,w196,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_33 : LevelN true s17_T 6 s17_d_6_33 := levelStep_fast (nl := 336) (nx := s17_x_5) (decHints s17_P 153 [1369974592477725346,13914733134911377953,16274616786790653456,1207278129938370609,1230330494752301118,13914735054884443584,3616392837243662608,2092485226562527234,2794548695519997168,496441458152755378,1251149441487799038,630623361092878640,1520230687885]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_34 : List (List Nat) := [[w266,w2,w4,w229,w1,w14,w192],[w2,w213,w229,w1,w14,w192],[w309,w2,w229,w1,w14,w192],[w226,w2,w229,w1,w192],[w2,w229,w196,w1,w14,w192],[w266,w2,w229,w1,w14,w192],[w2,w418,w4,w1,w14,w192],[w329,w2,w1,w11,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_34 : LevelN true s17_T 6 s17_d_6_34 := levelStep_fast (nl := 336) (nx := s17_x_5) (decHints s17_P 193 [17429410073641488385,3192490492425102396,2107416461190103050,2157734437868281329,251347048189591764,1270237321022671409,2158034192984723935,6781015531712088597,5899606233072029664,3797383660483844531,5899448602376609264,17821270482271784710,13957131063604043660,11745451710210612128,910238127460835072,17427379121735449018,2864342352621352221,11681801126126346914,3472321634212688418,1160551017594159648,30]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_35 : List (List Nat) := [[w7,w329,w2,w1,w14,w192],[w329,w2,w1,w419,w14,w192],[w329,w2,w418,w1,w14,w192],[w329,w2,w196,w1,w14,w192],[w266,w329,w2,w1,w14,w192],[w420,w310,w2,w4,w1,w14,w192],[w421,w310,w2,w4,w1,w14,w192],[w355,w310,w2,w4,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_35 : LevelN true s17_T 6 s17_d_6_35 := levelStep_fast (nl := 336) (nx := s17_x_5) (decHints s17_P 129 [16243078337041269536,11718966645021098497,13449638247456178947,2495735435156890033,12805618441791809202,217035976357058225,3034892246212897553,12013945334586683921,5899622585960866529,18166162150922330793,127726752]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_36 : List (List Nat) := [[w310,w2,w6,w4,w1,w14,w192],[w7,w310,w2,w4,w1,w14,w192],[w310,w2,w291,w4,w1,w14,w192],[w390,w310,w2,w4,w1,w14,w192],[w310,w2,w4,w196,w1,w14,w192],[w310,w2,w4,w196,w14,w192],[w266,w310,w2,w4,w14,w192],[w2,w4,w305,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_36 : LevelN true s17_T 6 s17_d_6_36 := levelStep_fast (nl := 336) (nx := s17_x_5) (decHints s17_P 114 [3606347422707490866,156458451699310066,4165728723586387984,4198668994660604587,3997712244829534927,1237386267473912243,17528536605079515441,3540722325591483677,4268146028413309210,17900056]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_37 : List (List Nat) := [[w303,w306,w2,w4,w1,w14],[w422,w2,w4,w1,w14,w192],[w423,w306,w4,w1,w14,w192],[w306,w2,w4,w1,w325,w14,w192],[w306,w2,w4,w1,w325,w14],[w2,w424,w4,w1,w14,w192],[w306,w425,w4,w1,w14,w192],[w2,w313,w4,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_37 : LevelN true s17_T 6 s17_d_6_37 := levelStep_fast (nl := 336) (nx := s17_x_5) (decHints s17_P 191 [1157179986173624850,1149858249405563122,1082585730997350672,3612766511034483760,2178054058123213736,720651402418851845,5332264025491456784,11532029839070741508,4191439553755808161,2456893608276730163,384004577770215953,13563648807219473,2461151501205112768,18014417236533150259,94991602445]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_38 : List (List Nat) := [[w306,w288,w4,w1,w14,w192],[w306,w2,w4,w331,w1,w14,w192],[w7,w306,w2,w291,w1,w14,w192],[w306,w4,w223,w1,w14,w192],[w222,w306,w2,w4,w1,w14,w192],[w306,w2,w291,w4,w196,w1,w14],[w266,w390,w306,w2,w4,w1,w14],[w306,w4,w196,w1,w201,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_38 : LevelN true s17_T 6 s17_d_6_38 := levelStep_fast (nl := 336) (nx := s17_x_5) (decHints s17_P 80 [6171371814426697852,217034873587708672,2454497118751153968,17370416818263100177,3728148381093078557,27579899418123504,14917246129485709594,60474]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_39 : List (List Nat) := [[w306,w4,w1,w201,w14,w192],[w306,w426,w4,w1,w14,w192],[w427,w2,w4,w1,w14,w192],[w7,w2,w428,w1,w14,w192],[w429,w2,w4,w430,w1,w14,w192],[w7,w2,w4,w430,w1,w14,w192],[w2,w4,w1,w11,w431,w192],[w7,w2,w4,w1,w431,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_39 : LevelN true s17_T 6 s17_d_6_39 := levelStep_fast (nl := 336) (nx := s17_x_5) (decHints s17_P 121 [382994658935222752,309060538901470736,4477422674469138704,2450857751908430776,1302361774616609042,3320618789139325200,4268192182325811738,12736480614387147020,1270544493091799987,300092913]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_40 : List (List Nat) := [[w2,w4,w1,w432,w14,w192],[w433,w2,w4,w1,w325,w14],[w434,w2,w4,w1,w14,w192],[w2,w291,w435,w1,w14,w192],[w2,w4,w315,w1,w14,w192],[w2,w4,w435,w196,w1,w14,w192],[w266,w2,w4,w435,w1,w14,w192],[w285,w2,w436,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_40 : LevelN true s17_T 6 s17_d_6_40 := levelStep_fast (nl := 336) (nx := s17_x_5) (decHints s17_P 147 [2531887284079379267,90376023412746378,216472949073462289,9490131301104370224,17373110650407028193,2305878331060401693,4287427077687214112,18271046288724506683,15632992683411199517,4999522348582252612,434316663234564625,85832505536785]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_41 : List (List Nat) := [[w437,w285,w2,w4,w1,w192],[w317,w2,w6,w4,w1,w14,w192],[w317,w2,w291,w4,w1,w14,w192],[w317,w2,w4,w196,w1,w14,w192],[w317,w2,w4,w196,w14,w192],[w266,w317,w2,w4,w14,w192],[w2,w4,w438,w1,w14,w192],[w439,w2,w4,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_41 : LevelN true s17_T 6 s17_d_6_41 := levelStep_fast (nl := 336) (nx := s17_x_5) (decHints s17_P 142 [811869864516347749,2314852896665720693,531951469380176672,4616483236783800387,35623080252452936,1459473090760270000,1184454471897391376,306277829032677905,2454779637955836792,3612872851700580881,31551505]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_42 : List (List Nat) := [[w222,w285,w2,w4,w1,w14,w192],[w285,w4,w196,w1,w201,w14,w192],[w202,w285,w4,w196,w1,w14,w192],[w2,w4,w286,w1,w14,w192],[w2,w4,w172,w196,w1,w14,w192],[w4,w235,w1,w14,w192],[w303,w2,w4,w196,w1,w14],[w440,w2,w4,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_42 : LevelN true s17_T 6 s17_d_6_42 := levelStep_fast (nl := 336) (nx := s17_x_5) (decHints s17_P 110 [8500370433617626992,5446573716868232368,32354311319261555,3705390619865125141,486954733643585725,5900100400556666908,1086565035194835230,5497819903126798576,2441340992710648288,8468310212599838]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_43 : List (List Nat) := [[w2,w6,w223,w1,w14,w192],[w352,w2,w4,w196,w1,w14,w192],[w2,w6,w196,w1,w212,w14,w192],[w2,w6,w1,w212,w14,w192],[w318,w2,w6,w4,w196,w14,w192],[w2,w6,w4,w196,w201,w14,w192],[w202,w2,w6,w4,w196,w14,w192],[w355,w2,w6,w4,w196,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_43 : LevelN true s17_T 6 s17_d_6_43 := levelStep_fast (nl := 336) (nx := s17_x_5) (decHints s17_P 86 [153704471095607778,410146295007364129,4614462442893329,14721442693675483393,17405643842475896849,13976777198778037789,2117218589985213647,15632488858442949087,3009113981591025]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_44 : List (List Nat) := [[w2,w6,w196,w212,w14,w192],[w2,w441,w4,w1,w14,w192],[w442,w2,w4,w1,w14,w192],[w443,w2,w291,w4,w1,w192],[w2,w4,w1,w332,w14,w192],[w253,w443,w2,w4,w1,w192],[w444,w2,w4,w1,w325,w14,w192],[w445,w2,w4,w1,w325,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_44 : LevelN true s17_T 6 s17_d_6_44 := levelStep_fast (nl := 336) (nx := s17_x_5) (decHints s17_P 137 [1665752492633093903,1500668304092426721,4928470570546524639,4914036322936570691,6783265672593429891,7472001833411000248,411030090011248251,2319408785472357808,9359062637992615970,267510852910332731,7718616450452187934,5073056422690820576,41009]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_45 : List (List Nat) := [[w2,w446,w4,w1,w14,w192],[w2,w4,w196,w230,w14,w192],[w12,w318,w2,w4,w196,w14,w192],[w12,w2,w4,w196,w201,w14,w192],[w202,w12,w2,w4,w196,w14,w192],[w12,w355,w2,w4,w196,w14,w192],[w2,w287,w4,w1,w14,w192],[w2,w288,w4,w196,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_45 : LevelN true s17_T 6 s17_d_6_45 := levelStep_fast (nl := 336) (nx := s17_x_5) (decHints s17_P 94 [1383451715194397475,11605794967225844786,3110654863786106097,12042060046693954020,17075113211784130737,5765890666050449887,3680054912122618368,8959079176099878273,271707954855952]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_46 : List (List Nat) := [[w246,w2,w288,w4,w1,w14,w192],[w7,w2,w4,w196,w1,w14,w447],[w7,w2,w4,w205,w1,w14,w192],[w7,w2,w291,w331,w1,w14,w192],[w7,w222,w2,w4,w1,w14,w192],[w7,w2,w4,w331,w196,w1,w14],[w246,w7,w2,w4,w331,w1,w14],[w448,w2,w4,w331,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_46 : LevelN true s17_T 6 s17_d_6_46 := levelStep_fast (nl := 336) (nx := s17_x_5) (decHints s17_P 43 [1250013337180182464,1231767424414778801,5664756939891204,50331905]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_47 : List (List Nat) := [[w449,w2,w4,w331,w1,w14,w192],[w222,w2,w4,w331,w1,w14,w192],[w2,w4,w331,w196,w1,w14,w192],[w2,w4,w331,w196,w1,w14],[w246,w2,w4,w331,w1,w14],[w7,w2,w291,w1,w332,w14,w192],[w7,w2,w1,w332,w14,w192],[w2,w291,w1,w332,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_47 : LevelN true s17_T 6 s17_d_6_47 := levelStep_fast (nl := 336) (nx := s17_x_5) (decHints s17_P 72 [1450441238192865328,1226247797187023124,16081809595614382145,12817807499186607489,16999720801263284236,2480078665999851588,70177]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_48 : List (List Nat) := [[w293,w7,w2,w291,w1,w14,w192],[w7,w222,w2,w291,w1,w14,w192],[w7,w2,w291,w196,w1,w14,w192],[w7,w390,w2,w196,w1,w14,w192],[w7,w2,w196,w1,w212,w14,w192],[w210,w7,w2,w196,w1,w14,w192],[w210,w7,w2,w1,w14,w192],[w7,w2,w399,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_48 : LevelN true s17_T 6 s17_d_6_48 := levelStep_fast (nl := 336) (nx := s17_x_5) (decHints s17_P 65 [4774115926951976736,3341460985847488020,6566609025119618637,9220871696657032224,1234594057627808290,5078393888]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_49 : List (List Nat) := [[w222,w2,w4,w223,w1,w14,w192],[w2,w291,w4,w314,w1,w14,w192],[w2,w4,w314,w1,w14,w192],[w2,w4,w223,w196,w1,w14,w192],[w2,w291,w4,w334,w1,w14,w192],[w293,w222,w2,w4,w1,w14,w192],[w450,w2,w291,w4,w1,w192],[w335,w222,w2,w4,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_49 : LevelN true s17_T 6 s17_d_6_49 := levelStep_fast (nl := 336) (nx := s17_x_5) (decHints s17_P 99 [16080823040554837440,2157421174519609217,17296918934290703224,14435584931568559645,722477134966207286,254486338559157791,7474782447857523459,5023403304530191995,8428123544880592308,4143838907868408683,188]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_50 : List (List Nat) := [[w222,w2,w289,w4,w1,w14,w192],[w299,w222,w2,w4,w1,w14,w192],[w222,w336,w2,w4,w1,w14,w192],[w352,w222,w2,w4,w1,w14,w192],[w222,w2,w4,w196,w1,w14,w192],[w222,w2,w4,w196,w14,w192],[w266,w222,w2,w4,w14,w192],[w451,w2,w4,w1,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_50 : LevelN true s17_T 6 s17_d_6_50 := levelStep_fast (nl := 336) (nx := s17_x_5) (decHints s17_P 81 [16083957932601475551,16082613730493269889,1269816932411226753,1250613224231150608,3155827754177546306,9358436173811057119,6591900671963895230,6778447532986011995,535143837991394]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_51 : List (List Nat) := [[w2,w291,w196,w1,w212,w14,w192],[w2,w291,w1,w212,w14,w192],[w2,w291,w452,w1,w14,w192],[w453,w2,w4,w1,w14,w192],[w296,w4,w1,w454,w14,w192],[w296,w453,w4,w1,w14,w192],[w455,w2,w4,w218,w1,w14,w192],[w456,w2,w4,w218,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_51 : LevelN true s17_T 6 s17_d_6_51 := levelStep_fast (nl := 336) (nx := s17_x_5) (decHints s17_P 125 [1269752316681117441,4900215607776910512,12758982664436912481,3536316745421685296,363384958908107520,17657240105331462321,12685234704157636637,1665856877400358912,72346778481000625,123406231133968]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_52 : List (List Nat) := [[w455,w2,w4,w218,w14,w192],[w456,w2,w4,w218,w14,w192],[w457,w2,w4,w1,w14,w192],[w340,w2,w4,w205,w1,w14,w192],[w2,w4,w205,w1,w250,w14,w192],[w251,w2,w4,w205,w1,w14,w192],[w341,w2,w4,w205,w1,w14,w192],[w2,w458,w4,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_52 : LevelN true s17_T 6 s17_d_6_52 := levelStep_fast (nl := 336) (nx := s17_x_5) (decHints s17_P 128 [10511243205291147527,8102100938423471217,16102339067611451504,2074765759533150865,2522516198084582417,3536316745421894194,2160232645832438240,2937196406540333897,10511177571014090224,1152974515540526902,1239361077973750049,70993]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_53 : List (List Nat) := [[w390,w2,w196,w1,w212,w14,w192],[w2,w4,w258,w196,w1,w14,w192],[w2,w258,w196,w1,w14,w192],[w459,w2,w196,w1,w14,w192],[w2,w4,w196,w1,w14,w343,w192],[w318,w4,w196,w1,w201,w14,w192],[w318,w4,w1,w201,w14,w192],[w318,w2,w342,w4,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_53 : LevelN true s17_T 6 s17_d_6_53 := levelStep_fast (nl := 336) (nx := s17_x_5) (decHints s17_P 111 [17327913970816925968,14587686641309092125,17310027031425909270,16071780280162101533,16115882757889919121,1953187263976176785,12903114278721727005,1903645072068528948,8053491406819162654,17950779456911171456,13389003002690712331,16797847862695828980,3945989988219030347,18141390032088931826,0]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_54 : List (List Nat) := [[w318,w2,w4,w1,w212,w14,w192],[w210,w318,w2,w4,w1,w14,w192],[w352,w318,w2,w4,w1,w14,w192],[w355,w4,w196,w1,w201,w14,w192],[w4,w196,w1,w201,w14,w97,w192],[w95,w4,w196,w1,w201,w14,w192],[w2,w342,w4,w1,w201,w14,w192],[w210,w2,w4,w1,w201,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_54 : LevelN true s17_T 6 s17_d_6_54 := levelStep_fast (nl := 336) (nx := s17_x_5) (decHints s17_P 45 [2157254992596164368,12755120062118048393,11664133145090124020,2159047340376858101,12725516633854266250,766138780951978020]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_55 : List (List Nat) := [[w350,w2,w4,w196,w1,w14,w192],[w2,w4,w1,w201,w14,w323,w192],[w324,w2,w4,w1,w201,w14,w192],[w2,w4,w196,w1,w14,w460,w192],[w461,w2,w4,w196,w1,w14,w192],[w2,w4,w196,w1,w201,w14,w192],[w2,w4,w319,w196,w1,w14,w192],[w2,w4,w196,w1,w14,w198,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_55 : LevelN true s17_T 6 s17_d_6_55 := levelStep_fast (nl := 336) (nx := s17_x_5) (decHints s17_P 63 [340762700990788785,11664179019136394166,1716915693929194421,17307416190929690948,4690164955287112221,9034370195828232539,91148]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_56 : List (List Nat) := [[w2,w4,w196,w1,w198,w192],[w202,w355,w4,w196,w1,w14,w192],[w202,w355,w4,w1,w14,w192],[w202,w4,w196,w1,w14,w97,w192],[w202,w2,w342,w4,w1,w14,w192],[w202,w2,w4,w1,w212,w14,w192],[w202,w210,w2,w4,w1,w14,w192],[w202,w352,w2,w4,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_56 : LevelN true s17_T 6 s17_d_6_56 := levelStep_fast (nl := 336) (nx := s17_x_5) (decHints s17_P 93 [2158548803571202687,11664298974443069334,8646065080951840255,2160231595716066173,2159434753712971547,2158555124762533691,6565672888687517515,13246787043544497279,1008578576359034353,3941176871959261427,16869904968214122428,13245587545841840076,11664090633657871649,11664243816551806655,219847766777337]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_57 : List (List Nat) := [[w2,w4,w320,w196,w1,w14,w192],[w355,w317,w2,w4,w196,w14,w192],[w2,w4,w196,w1,w14,w462,w192],[w463,w2,w4,w196,w1,w14,w192],[w355,w2,w304,w4,w196,w1,w14],[w355,w2,w342,w4,w1,w14,w192],[w210,w355,w2,w4,w1,w14,w192],[w355,w2,w4,w1,w14,w323,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_57 : LevelN true s17_T 6 s17_d_6_57 := levelStep_fast (nl := 336) (nx := s17_x_5) (decHints s17_P 48 [7052366201046638064,16134414279006885055,9468039013654858417,5575204618363854844,2157792334183051743,14280672121558074011,15]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_58 : List (List Nat) := [[w324,w355,w2,w4,w1,w14,w192],[w2,w4,w235,w196,w1,w14,w192],[w4,w235,w196,w1,w14,w192],[w464,w4,w196,w1,w14,w192],[w2,w4,w196,w1,w14,w357,w192],[w2,w342,w196,w1,w212,w14,w192],[w2,w342,w1,w212,w14,w192],[w2,w342,w4,w1,w14,w323,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_58 : LevelN true s17_T 6 s17_d_6_58 := levelStep_fast (nl := 336) (nx := s17_x_5) (decHints s17_P 93 [189678278652494688,17374940603347284447,17344471645806447389,2161078968903559965,5419153111963973099,1903645072070414866,7472518186082892318,2160744716221669248,1269752380630224652,2283851866627490271,12817046756047052590,83892927066557]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_59 : List (List Nat) := [[w324,w2,w342,w4,w1,w14,w192],[w321,w2,w4,w196,w1,w14,w192],[w352,w2,w196,w1,w212,w14,w192],[w2,w196,w1,w212,w14,w465,w192],[w99,w2,w196,w1,w212,w14,w192],[w2,w4,w1,w212,w14,w323,w192],[w324,w2,w4,w1,w212,w14,w192],[w2,w4,w196,w218,w212,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_59 : LevelN true s17_T 6 s17_d_6_59 := levelStep_fast (nl := 336) (nx := s17_x_5) (decHints s17_P 61 [13741009291343528034,225466705800338929,16569887651268112863,12783399230949678881,1329089006073269292,16098962950844015312,1158469835904906097,670517350721]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_60 : List (List Nat) := [[w2,w4,w196,w1,w238,w212,w192],[w2,w4,w196,w1,w14,w466,w192],[w239,w2,w4,w196,w1,w212,w192],[w239,w2,w4,w196,w1,w14,w192],[w239,w2,w4,w196,w1,w192],[w2,w4,w196,w1,w212,w14,w192],[w239,w2,w4,w1,w192],[w2,w236,w4,w196,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_60 : LevelN true s17_T 6 s17_d_6_60 := levelStep_fast (nl := 336) (nx := s17_x_5) (decHints s17_P 76 [7122078261898887647,17774614763515068895,2159229005372345373,14101822425967042460,17301424303723295676,8428239801872937073,2073713517104252751,4277868523841393168,5750160068828979294,5118006968474078407,282]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_61 : List (List Nat) := [[w2,w4,w196,w1,w14,w467,w192],[w210,w352,w2,w196,w1,w14,w192],[w210,w352,w2,w1,w14,w192],[w210,w2,w196,w1,w14,w465,w192],[w210,w2,w4,w1,w14,w323,w192],[w324,w210,w2,w4,w1,w14,w192],[w2,w346,w4,w196,w1,w14,w192],[w2,w4,w196,w1,w14,w361,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_61 : LevelN true s17_T 6 s17_d_6_61 := levelStep_fast (nl := 336) (nx := s17_x_5) (decHints s17_P 58 [13969955791328275259,18141026053196288512,16073737382785920029,17775742646777937345,17465531529362989045,8211107713083247901,14708175991193510367,36698654292844016]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_62 : List (List Nat) := [[w362,w2,w4,w196,w1,w14,w192],[w352,w2,w4,w331,w196,w1,w14],[w352,w2,w4,w1,w14,w323,w192],[w324,w352,w2,w4,w1,w14,w192],[w2,w262,w468,w1,w14,w192],[w469,w2,w262,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_62 : LevelN true s17_T 6 s17_d_6_62 := levelStep_fast (nl := 336) (nx := s17_x_5) (decHints s17_P 68 [16573069640399445883,585757887555301396,803437481887425457,6967603584343679234,5125292243122573791,13988376284908668580,4474]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s17_d_6 : List (List Nat) := (((((s17_d_6_0 ++ (s17_d_6_1 ++ s17_d_6_2)) ++ ((s17_d_6_3 ++ s17_d_6_4) ++ (s17_d_6_5 ++ s17_d_6_6))) ++ (((s17_d_6_7 ++ s17_d_6_8) ++ (s17_d_6_9 ++ s17_d_6_10)) ++ ((s17_d_6_11 ++ s17_d_6_12) ++ (s17_d_6_13 ++ s17_d_6_14)))) ++ ((((s17_d_6_15 ++ s17_d_6_16) ++ (s17_d_6_17 ++ s17_d_6_18)) ++ ((s17_d_6_19 ++ s17_d_6_20) ++ (s17_d_6_21 ++ s17_d_6_22))) ++ (((s17_d_6_23 ++ s17_d_6_24) ++ (s17_d_6_25 ++ s17_d_6_26)) ++ ((s17_d_6_27 ++ s17_d_6_28) ++ (s17_d_6_29 ++ s17_d_6_30))))) ++ (((((s17_d_6_31 ++ s17_d_6_32) ++ (s17_d_6_33 ++ s17_d_6_34)) ++ ((s17_d_6_35 ++ s17_d_6_36) ++ (s17_d_6_37 ++ s17_d_6_38))) ++ (((s17_d_6_39 ++ s17_d_6_40) ++ (s17_d_6_41 ++ s17_d_6_42)) ++ ((s17_d_6_43 ++ s17_d_6_44) ++ (s17_d_6_45 ++ s17_d_6_46)))) ++ ((((s17_d_6_47 ++ s17_d_6_48) ++ (s17_d_6_49 ++ s17_d_6_50)) ++ ((s17_d_6_51 ++ s17_d_6_52) ++ (s17_d_6_53 ++ s17_d_6_54))) ++ (((s17_d_6_55 ++ s17_d_6_56) ++ (s17_d_6_57 ++ s17_d_6_58)) ++ ((s17_d_6_59 ++ s17_d_6_60) ++ (s17_d_6_61 ++ s17_d_6_62))))))
set_option maxRecDepth 16384 in
theorem s17_l_6 : LevelN true s17_T 6 s17_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s17_l_6_0 (LevelN_append s17_l_6_1 s17_l_6_2)) (LevelN_append (LevelN_append s17_l_6_3 s17_l_6_4) (LevelN_append s17_l_6_5 s17_l_6_6))) (LevelN_append (LevelN_append (LevelN_append s17_l_6_7 s17_l_6_8) (LevelN_append s17_l_6_9 s17_l_6_10)) (LevelN_append (LevelN_append s17_l_6_11 s17_l_6_12) (LevelN_append s17_l_6_13 s17_l_6_14)))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s17_l_6_15 s17_l_6_16) (LevelN_append s17_l_6_17 s17_l_6_18)) (LevelN_append (LevelN_append s17_l_6_19 s17_l_6_20) (LevelN_append s17_l_6_21 s17_l_6_22))) (LevelN_append (LevelN_append (LevelN_append s17_l_6_23 s17_l_6_24) (LevelN_append s17_l_6_25 s17_l_6_26)) (LevelN_append (LevelN_append s17_l_6_27 s17_l_6_28) (LevelN_append s17_l_6_29 s17_l_6_30))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s17_l_6_31 s17_l_6_32) (LevelN_append s17_l_6_33 s17_l_6_34)) (LevelN_append (LevelN_append s17_l_6_35 s17_l_6_36) (LevelN_append s17_l_6_37 s17_l_6_38))) (LevelN_append (LevelN_append (LevelN_append s17_l_6_39 s17_l_6_40) (LevelN_append s17_l_6_41 s17_l_6_42)) (LevelN_append (LevelN_append s17_l_6_43 s17_l_6_44) (LevelN_append s17_l_6_45 s17_l_6_46)))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s17_l_6_47 s17_l_6_48) (LevelN_append s17_l_6_49 s17_l_6_50)) (LevelN_append (LevelN_append s17_l_6_51 s17_l_6_52) (LevelN_append s17_l_6_53 s17_l_6_54))) (LevelN_append (LevelN_append (LevelN_append s17_l_6_55 s17_l_6_56) (LevelN_append s17_l_6_57 s17_l_6_58)) (LevelN_append (LevelN_append s17_l_6_59 s17_l_6_60) (LevelN_append s17_l_6_61 s17_l_6_62))))))
def s17_x_6 := toC16 s17_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_n_6 : 502 = s17_d_6.length := by decide +kernel
def s17_d_7_0 : List (List Nat) := [[w27,w2,w4,w1,w14,w192],[w470,w2,w4,w1,w14,w192],[w0,w4,w22,w1,w14,w192],[w285,w0,w4,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_0 : LevelN true s17_T 7 s17_d_7_0 := levelStep_fast (nl := 502) (nx := s17_x_6) (decHints s17_P 161 [12718216079915230691,3666194108588228611,2314887601005146675,1238764894194573600,2441270260967478970,1157733040841297938,1302123850358791720,7717792533109088786,16286110073102411233,1953247091342565942,3329814056721931797,1383470276753239601,6465296381342]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_1 : List (List Nat) := [[w0,w2,w4,w196,w1,w14,w192],[w266,w0,w2,w4,w1,w14,w192],[w19,w4,w22,w1,w14,w192],[w2,w6,w4,w22,w1,w14,w192],[w2,w6,w22,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_1 : LevelN true s17_T 7 s17_d_7_1 := levelStep_fast (nl := 502) (nx := s17_x_6) (decHints s17_P 253 [2387085859521369265,4674475894521217265,1166486253833426448,16259431833859596577,225765007481250977,1271600268850565680,1590123470401048858,9452529027561622302,1432710802063905762,2729496194777481762,153752419875037744,149202332625797885,6706442594940887554,13046713719413473348,198688566181772829,1237368201383272587,4404520852166533872,10034032174780060258,17363187518181463556,13163178506176298416,1120008594643716968,4002151]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_2 : List (List Nat) := [[w12,w2,w4,w22,w1,w14,w192],[w7,w2,w22,w1,w14,w192],[w2,w291,w4,w22,w1,w14,w192],[w2,w22,w1,w14,w192,w407]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_2 : LevelN true s17_T 7 s17_d_7_2 := levelStep_fast (nl := 502) (nx := s17_x_6) (decHints s17_P 212 [2317118510572122626,6927134507553438502,7349949956213580290,3665983139794384384,4468643967457574960,18019200496558235,16146513981665623728,12691015729717611361,2450558737546922856,10025645000905353986,144698732962783730,15959350095411880466,14654155602178042624,11222410693053518080,12736183118561665041,13239980150279356,43647978807824687,162594833]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_3 : List (List Nat) := [[w253,w2,w4,w22,w1,w14,w192],[w253,w2,w22,w1,w14,w192],[w2,w4,w209,w22,w1,w14,w192],[w2,w4,w209,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_3 : LevelN true s17_T 7 s17_d_7_3 := levelStep_fast (nl := 502) (nx := s17_x_6) (decHints s17_P 246 [17477100501674897922,3323693988843729494,1306079214287464112,482096303945543968,11177989379834705584,11180671724968065459,8224135979902641215,3750925867613712496,866449270079822256,11212560438023897311,4674512172712833041,698367702550032579,4398657508321985310,13060208024885592867,797546091899782152,13474976497429688320,13136727704792401231,3179603665542192640,13847455807936957184,26230124194192642,4540506984389738635,17554893821441678851,13516411550909401921,5731855239353429278,125880]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_4 : List (List Nat) := [[w252,w2,w4,w22,w1,w14,w192],[w261,w2,w4,w1,w14,w192],[w194,w2,w4,w22,w1,w192],[w194,w2,w4,w1,w192],[w2,w4,w197,w22,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_4 : LevelN true s17_T 7 s17_d_7_4 := levelStep_fast (nl := 502) (nx := s17_x_6) (decHints s17_P 226 [10033220294971372035,1264310327889103792,7202065641730662508,10733767200474415243,16180174453604394224,2165018519048555445,12673295309226377352,12983749855820548960,16537423912909497704,310570318081359365,12029115244388308208,13533523859029159936,13059237154167390288,1946032091035941715,17294931224449188272,7637101899617071345,5769412595828197279,2233848884897001984,13310176566242385419,229402910616408568,46994230464219727,253976163385601]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_5 : List (List Nat) := [[w2,w4,w197,w1,w14,w192],[w257,w2,w4,w22,w1,w14,w192],[w370,w2,w4,w1,w14,w192],[w2,w4,w22,w196,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_5 : LevelN true s17_T 7 s17_d_7_5 := levelStep_fast (nl := 502) (nx := s17_x_6) (decHints s17_P 294 [13984538874531086353,1567513661802568709,11178278006468706320,72360990808863024,4754005710912204817,18356917592755323103,37502062001227193,17370524461432696144,2391978668819840964,17405039063910781851,5769410319137984807,17330960842358849793,16216142088341094518,4630791261800825089,9358719671974548720,386747786250342408,1157442700896698640,797670336603205889,9152177648318501141,5449630491504800515,540264769479705163,17994617260716577265,18010164222591147891,17296901399462928607,12967068869853146468,18018836112896387599,14551420664685196982,13524786575658864529,145821928]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_6 : List (List Nat) := [[w2,w4,w22,w1,w14,w192,w374],[w246,w2,w4,w22,w1,w14,w192],[w266,w2,w4,w22,w1,w14,w192],[w2,w4,w272,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_6 : LevelN true s17_T 7 s17_d_7_6 := levelStep_fast (nl := 502) (nx := s17_x_6) (decHints s17_P 262 [1166767888092171025,5624416634106088208,801192907241427233,6777338044314207990,10020817790342272065,3539054246202383281,135424721615459088,12799495307732655632,7209683635717389073,11813241023286886623,1005066207704133444,16642605979365522788,12839765942282077425,10036469707232182280,13479619965261972480,1202755361480358070,10022496585691850257,4939120922814290843,1260840354906760843,18316788609163243697,373517474486103810,9152632764517580960,11795406512833377032,1084788779189669368,18022187568682413985,13459763579681550202,113345]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_7 : List (List Nat) := [[w2,w4,w381,w1,w14,w192],[w3,w19,w4,w1,w14,w192],[w3,w2,w6,w4,w1,w14,w192],[w12,w3,w2,w4,w1,w14,w192],[w3,w2,w291,w4,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_7 : LevelN true s17_T 7 s17_d_7_7 := levelStep_fast (nl := 502) (nx := s17_x_6) (decHints s17_P 226 [16389740310816821987,1157442765174342166,8480118729014837520,10140119403547528692,2002750776848528311,14676965039733197595,12552150993022884625,1953242961262898721,275291388279676437,2170084139535249220,2315451367021486850,1297637034924593691,13979773791505285649,739718446964614442,2461782483342024876,409862909141852432,2522611828373783727,17356637815075512834,2455026954790902571]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_8 : List (List Nat) := [[w253,w3,w2,w4,w1,w14,w192],[w3,w2,w4,w196,w1,w14,w192],[w3,w2,w4,w1,w14,w192,w374],[w246,w3,w2,w4,w1,w14,w192],[w266,w3,w2,w4,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_8 : LevelN true s17_T 7 s17_d_7_8 := levelStep_fast (nl := 502) (nx := s17_x_6) (decHints s17_P 277 [6857330916883316482,13878722007380663073,152577855992659720,4183645115541254178,12919483176802628427,5423535394193918708,13135755525847971759,9152181634049634580,165388598914626314,1273011380526637314,1619825424862327066,15776517702397661982,72922993352839345,1878311111491288850,3535636984184729365,2526575680289240851,1665792077906776593,16242130961013863495,3754332456138772850,3459665720972278435,1246271874767331330,14315529948984150795,795759380997973674,112106515137]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_9 : List (List Nat) := [[w173,w2,w4,w1,w14,w192],[w19,w2,w4,w1,w80,w14,w192],[w19,w2,w23,w4,w1,w14,w192],[w2,w23,w4,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_9 : LevelN true s17_T 7 s17_d_7_9 := levelStep_fast (nl := 502) (nx := s17_x_6) (decHints s17_P 216 [2460416924483199010,2172475624114953768,1424611213878105568,2895599209763963486,3472277520871663141,2459247138347819280,12633656631985509317,14042861088632869838,2319407826522676771,2459000710320095746,1248940763637486053,801642933563425547,134962874844986368,3324786832342712599,10384729342162701189,156220669550271871,17565535124343234594,1248554694024182960,2095]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_10 : List (List Nat) := [[w471,w2,w4,w1,w14,w192],[w2,w388,w4,w1,w14,w192],[w19,w306,w4,w1,w14,w192],[w19,w285,w4,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_10 : LevelN true s17_T 7 s17_d_7_10 := levelStep_fast (nl := 502) (nx := s17_x_6) (decHints s17_P 179 [14996408288324493346,1308333234734367199,4476628752656105954,1373900724792271393,1175528344357310752,15560273241205514286,2887846474812571969,1306361850498257182,14127224961685852705,16362454947238718997,7931315131149921809,645107378666017587,16256180551270750177,12543952106624725809,16213769218550672912,98639447]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_11 : List (List Nat) := [[w19,w2,w6,w1,w14,w192],[w7,w19,w2,w1,w14,w192],[w19,w2,w1,w14,w192,w407],[w253,w19,w2,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_11 : LevelN true s17_T 7 s17_d_7_11 := levelStep_fast (nl := 502) (nx := s17_x_6) (decHints s17_P 170 [13178171197929700642,4324232048582667821,4476615679560909504,16230041718189138465,1360124621185293831,2372025097656590366,10335214133788552880,17567151524829724944,15280134209259966747,1301858193460240401,1238792346138959918,16243327229793197931,5633124924450217458,2395388950645804579,1184570330246425010,25251703614]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_12 : List (List Nat) := [[w19,w2,w4,w196,w1,w14,w192],[w266,w19,w2,w4,w1,w14,w192],[w2,w4,w24,w1,w14,w192],[w45,w2,w4,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_12 : LevelN true s17_T 7 s17_d_7_12 := levelStep_fast (nl := 502) (nx := s17_x_6) (decHints s17_P 218 [17803256070677831921,4744534587610370603,12961748903382813684,725606283671175956,12805174177068618258,17382806336154188881,13992687487140802845,4373263248735146003,17382843501962662853,1294768475642880432,16361880641195008267,342165835630830378,12817394201960647600,4521367647050739,10032041627843520694,16299127600123175350,2460006095086821955,16366958598449865256,17447529769581339162,103439104162992]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_13 : List (List Nat) := [[w284,w2,w4,w1,w14,w192],[w285,w5,w4,w1,w14,w192],[w5,w2,w6,w4,w1,w14,w192],[w7,w5,w2,w4,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_13 : LevelN true s17_T 7 s17_d_7_13 := levelStep_fast (nl := 502) (nx := s17_x_6) (decHints s17_P 246 [50225738521032163,13222763596448052235,13240305819896230067,17415904846642278576,12734261699565477778,13010741780574236849,3315591551835935472,3557339051272176651,3688780363433194243,702281923661858911,824364062680855815,13500995783343846773,3171588581166809859,1237604980380876834,3187352139180554175,5214935280153013251,13796660867991561220,9869514789378606156,2531023552966046468,12700225935028842499,12817284455832421890,14894163449801522976,8936342328509853975,17600824589185991680,243]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_14 : List (List Nat) := [[w5,w2,w291,w4,w1,w14,w192],[w5,w2,w4,w1,w14,w192,w407],[w253,w5,w2,w4,w1,w14,w192],[w390,w5,w2,w4,w1,w14,w192],[w5,w2,w4,w196,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_14 : LevelN true s17_T 7 s17_d_7_14 := levelStep_fast (nl := 502) (nx := s17_x_6) (decHints s17_P 309 [3593776779399224155,12682699647206251578,6850358193104948727,11238099943774236726,10375154743432011639,10304343363329138171,2818692645993362934,8148995744462761985,3593591796783973123,17294670305570528783,348449279148322828,512004838107669508,8217700710889517618,8486808582303544115,2433914566458068804,5827499597387579143,8104439148684184693,1152939857858199671,12694790005368816435,13835621146891650561,13768011265595477492,8205691496696885256,10426760237382234436,3110690241062646073,8284194540841120950,4917988737783418627,17319982793907718987,4806543853536703624,18206]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_15 : List (List Nat) := [[w246,w5,w2,w4,w1,w14,w192],[w2,w92,w4,w1,w14,w192],[w26,w2,w4,w1,w14,w192],[w2,w291,w4,w1,w20,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_15 : LevelN true s17_T 7 s17_d_7_15 := levelStep_fast (nl := 502) (nx := s17_x_6) (decHints s17_P 233 [3690436086716920625,16068970150707191559,17374401563667496001,1204539945046710072,17615676304113732369,135725923520759795,3738583702794289698,1306749924473455138,4696727050099233314,4845383014483616094,1153062242817147459,16149419946707644432,14928876428562662065,14274046344830470,14389810440852459312,4774943714063964942,13237791373027253746,14915957288204959847,34629876158742534,18696883796175]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_16 : List (List Nat) := [[w253,w2,w4,w1,w20,w14,w192],[w2,w4,w1,w294,w14,w192],[w2,w4,w404,w1,w14,w192],[w2,w404,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_16 : LevelN true s17_T 7 s17_d_7_16 := levelStep_fast (nl := 502) (nx := s17_x_6) (decHints s17_P 195 [2317317850805317635,13133936808887067712,3053209687544590017,6845682660095737888,16145687604187021322,432414558637473346,16429390926650193195,177080677020540401,13850009183509983328,4847073059373653502,13142704955396425342,9092836035589748322,2157224406194456036,16439265180261548165,11897930223850620931,3654155864274636816,17305932720175786878,7112976293756268700,43]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_17 : List (List Nat) := [[w2,w18,w4,w1,w14,w192],[w2,w18,w1,w14,w192],[w2,w4,w1,w131,w192],[w2,w4,w1,w297,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_17 : LevelN true s17_T 7 s17_d_7_17 := levelStep_fast (nl := 502) (nx := s17_x_6) (decHints s17_P 149 [16366699189942497826,2462105756944842281,2468573007028822658,2387512680512627266,11399229827436134690,6791746160726000194,3110687603237761302,16137837817884552438,5107974105334693985,1593695806562678755,3110685684456910962,18324459809735581174,2045535306881140224,694]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_18 : List (List Nat) := [[w21,w2,w291,w4,w1,w14,w192],[w21,w2,w4,w1,w14,w192,w407],[w253,w21,w2,w4,w1,w14,w192],[w21,w390,w2,w4,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_18 : LevelN true s17_T 7 s17_d_7_18 := levelStep_fast (nl := 502) (nx := s17_x_6) (decHints s17_P 264 [16093083259547901019,17319474337301608033,13093565014918333725,1250836843408895223,4507951622977184223,2052369685975597916,6599495238914104092,411428482862246863,5191757011622940,14749508124991802487,518249377722122513,217142415810322911,17315529135187881987,1945661021704476189,7052480620362056112,12809081985049959470,8072170286155579845,8071056403183109927,14317162565059192311,8817920529046552849,3544649235429064732,5342655882964992,14969877620807498747,216240466805074420,18112076943887909888,30915438100960]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_19 : List (List Nat) := [[w2,w4,w301,w1,w14,w192],[w105,w2,w4,w1,w14,w192],[w355,w2,w4,w1,w14,w192],[w8,w2,w4,w1,w14,w192,w472]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_19 : LevelN true s17_T 7 s17_d_7_19 := levelStep_fast (nl := 502) (nx := s17_x_6) (decHints s17_P 184 [2161129962499744992,36081712093651190,72339558087787440,8205454556542978640,3612522568312731042,9377060132348904418,16150506544409219618,6249401862129335829,1652823459872245217,18305495314594812032,2184451087452464394,1288117799835664640,772930329796872881,13420168355713299230,2160238418106528826,55]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_20 : List (List Nat) := [[w8,w2,w304,w4,w1,w14,w192],[w2,w304,w4,w1,w14,w192],[w8,w306,w4,w1,w14,w192],[w8,w285,w4,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_20 : LevelN true s17_T 7 s17_d_7_20 := levelStep_fast (nl := 502) (nx := s17_x_6) (decHints s17_P 223 [22606658611621888,18088356286040752,16169424819612158624,11664393655762004641,3026606968770941088,5353288616642474464,37501746291901754,17339685744407944688,6498594209606428445,12209785993194962383,1169372256823892661,367889671515213824,10306174686595187115,770393644456020495,6533504624839957413,1170953809908839851,1158516163420033024,6476232562057430752,2184451087546834718]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_21 : List (List Nat) := [[w8,w2,w6,w4,w1,w14,w192],[w8,w2,w291,w4,w1,w14,w192],[w253,w8,w2,w4,w1,w14,w192],[w8,w2,w4,w196,w1,w14,w192],[w246,w8,w2,w4,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_21 : LevelN true s17_T 7 s17_d_7_21 := levelStep_fast (nl := 502) (nx := s17_x_6) (decHints s17_P 299 [2463469224596742212,15798664880340201474,15043376643420203,10323448677232926512,9358307070400545807,433546334507285168,2449963582955454623,2458408501945834992,8865706260259938306,6565688619902562576,16087992693559070671,2797183805646465,2846801676504009392,771024496855351328,480507920914531499,13881516752763879966,12324866477385257216,122707086245380096,4950383089507971213,15923067034353709750,9358251980594626255,2161008599944704058,5647234240165830631,1489317388496889003,12335371144108682000,14419945510657503232,2157538983207986347,12349629624149618471,4934100072232194475,1201401863256756]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_22 : List (List Nat) := [[w2,w4,w229,w1,w14,w192],[w2,w229,w1,w14,w192],[w329,w2,w4,w1,w14,w192],[w329,w2,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_22 : LevelN true s17_T 7 s17_d_7_22 := levelStep_fast (nl := 502) (nx := s17_x_6) (decHints s17_P 208 [280087866344675043,9358216200898680803,16073348929819447310,656945010353119105,16085483515971387456,14627727950574256529,2157526114221366043,16372259077600955193,17314403180032101875,17415618830720325917,2002705113129445661,2159961694378380059,2464069448095222665,9410585822161527346,2387507183045714866,2157825234305229602,2428041327572820649,1975692799074528034,10511158689172384539,2388792482165022508,10511237819474353713,7618979809849630]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_23 : List (List Nat) := [[w310,w2,w4,w1,w14,w192],[w306,w2,w6,w4,w1,w14,w192],[w306,w2,w4,w1,w11,w14,w192],[w12,w306,w2,w4,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_23 : LevelN true s17_T 7 s17_d_7_23 := levelStep_fast (nl := 502) (nx := s17_x_6) (decHints s17_P 267 [1881924798055839203,4259063469580694176,18035426304335142794,16116758116754776994,6493627445114029217,1016599408556354475,12302348337494498810,3535812493706895839,2455327843214765090,4810443762601759426,987071307495120372,3175339836188930353,76843841914797967,2157525011245662705,16151000636892225978,217197847615763105,12666033231966192452,16068896453990354950,1152950160914517409,16068873273244513537,2531182428259483297,86466836202381217,1950077412776718815,2386487647769190737,12254594112739230882,310135563033340]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_24 : List (List Nat) := [[w7,w306,w2,w4,w1,w14,w192],[w306,w2,w291,w4,w1,w14,w192],[w390,w306,w2,w4,w1,w14,w192],[w306,w2,w4,w196,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_24 : LevelN true s17_T 7 s17_d_7_24 := levelStep_fast (nl := 502) (nx := s17_x_6) (decHints s17_P 276 [3683384508217557808,1225035174729609219,2383725674407199152,17602261495975494112,1060541984506858013,1187824934444924944,1178568648355283201,2459301017391211057,6583174215881322844,6693771778711478107,1374560087619866747,1251126644791270417,1274935538060693761,12816996143047053589,1239107823566270744,16213241237335126273,18428655806612246562,345896809837390365,1157443919681474833,12817795454845706030,1492019213708631540,3761707125613433311,2158548326831294672,7255405512343281530,12817151209591871819,1008087095451011899,17370401443824618246,11071285063098927901,167551377]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_25 : List (List Nat) := [[w266,w306,w2,w4,w1,w14,w192],[w2,w473,w4,w1,w14,w192],[w474,w2,w4,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_25 : LevelN true s17_T 7 s17_d_7_25 := levelStep_fast (nl := 502) (nx := s17_x_6) (decHints s17_P 185 [11759923391815656244,1229484019524771312,4115720585838174645,5381680467142021599,822747412566092356,10453049459008512281,2531060518155301343,4891540408953348126,3612592933687132706,2387473922194018850,76903010092365090,1261308342601638177,1157743074371272961,4472125078080184337,25255787701]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_26 : List (List Nat) := [[w2,w4,w475,w1,w14,w192],[w2,w4,w476,w1,w14,w192],[w2,w428,w4,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_26 : LevelN true s17_T 7 s17_d_7_26 := levelStep_fast (nl := 502) (nx := s17_x_6) (decHints s17_P 162 [792687066940641281,11029765209244830464,72356734217289761,1589194183864017153,816639383066740027,10455548407976124639,1490146316945402595,4472663841495846932,2531627592241060811,2469065625836928547,2891913160331828722,3364715785839845666,16243106285617291582,5]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_27 : List (List Nat) := [[w2,w4,w430,w1,w14,w192],[w2,w4,w1,w431,w192],[w433,w2,w4,w1,w11,w14,w192],[w433,w7,w2,w4,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_27 : LevelN true s17_T 7 s17_d_7_27 := levelStep_fast (nl := 502) (nx := s17_x_6) (decHints s17_P 200 [12816999391916236771,1274813492261163279,1962346974735884589,1991387708266220091,17410603421799670170,3248134559303277597,11029758400357650913,3547222500895103249,15065598342026507329,217036337115307511,204070526616735761,3320491989069312432,5369310917694227,4749923157496893953,2157893682643869172,1166435678996336940,1157724300598423569,285282561]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_28 : List (List Nat) := [[w2,w4,w435,w1,w14,w192],[w477,w2,w4,w1,w14,w192],[w285,w2,w4,w1,w478,w14,w192],[w285,w317,w2,w4,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_28 : LevelN true s17_T 7 s17_d_7_28 := levelStep_fast (nl := 502) (nx := s17_x_6) (decHints s17_P 229 [216473090791571473,1288048188537571593,1231384711923765264,576465167659949824,13055971677458938624,11249412532875517116,4477460014598762773,2461254717865468452,16239419651432587809,16167383263412858401,433754515548714055,662364166060814343,2157418835538347273,5814680431246708908,16159109187830006239,10606178354646089910,1239023160934871312,8072420879331536899,11]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_29 : List (List Nat) := [[w317,w2,w4,w1,w14,w192],[w285,w2,w6,w4,w1,w14,w192],[w12,w285,w2,w4,w1,w14,w192],[w285,w2,w291,w4,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_29 : LevelN true s17_T 7 s17_d_7_29 := levelStep_fast (nl := 502) (nx := s17_x_6) (decHints s17_P 256 [12817287629578502923,9600394233514033184,50067570668342071,2157347849196535984,16069247012700881100,17723233471113399745,5823681033396011487,15122823812234702679,3085248465570169089,243440514993353792,1229515765276938459,1170390777511020639,2441233645585912091,3459082422230909217,5844282606965821441,10587975110668395489,16215543610556354656,2463486799652249859,409865024314405122,1187547740847849951,17296565923948462339,4403941041226401293,33054354903473]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_30 : List (List Nat) := [[w285,w2,w4,w196,w1,w14,w192],[w266,w285,w2,w4,w1,w14,w192],[w2,w6,w4,w172,w1,w14,w192],[w2,w4,w172,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_30 : LevelN true s17_T 7 s17_d_7_30 := levelStep_fast (nl := 502) (nx := s17_x_6) (decHints s17_P 254 [635040874461262097,4920056375410950979,17681377808143611383,15122809447777719821,2160248992445625092,10469556376704180199,815628398982336529,3693849669094019481,86424912489807883,1232028414269264144,12989519367396508127,13117739925126377648,1806147062325776784,2314322589479144209,2454761895108927278,2387205912145175298,1297637038417052193,4475928282888422493,1107335473394745378,2522617233316646913,3511401576249958432,17329869989108252720,16077306342768995613,76298483278092241]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_31 : List (List Nat) := [[w25,w2,w6,w4,w1,w14,w192],[w7,w2,w6,w4,w1,w14,w192],[w7,w2,w6,w4,w14,w192],[w2,w342,w4,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_31 : LevelN true s17_T 7 s17_d_7_31 := levelStep_fast (nl := 502) (nx := s17_x_6) (decHints s17_P 181 [4620169653319114786,2441473456846099188,2158000623488737314,2428005494446386167,1237014501670392492,16274604692227759617,12844864563677626401,2314327124704684834,4764249940088799921,2323333907547832962,1360665302237569058,3617108610485723694,12718692406142563298,2168403372295982583,2461042232948478690,1564919196236780072,94]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_32 : List (List Nat) := [[w303,w2,w4,w1,w14,w192],[w2,w6,w4,w11,w14,w192],[w2,w6,w291,w1,w14,w192],[w390,w2,w6,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_32 : LevelN true s17_T 7 s17_d_7_32 := levelStep_fast (nl := 502) (nx := s17_x_6) (decHints s17_P 184 [1306572903881445681,6980316742510973968,18157330563203999769,6980462934132621791,1302136346292196553,5547111006785901074,10812569729250488827,4819447613363209698,1576825175291908575,2158317265217656036,12726991520133161661,16303560744933121495,15811615259729209811,12519467892908470562,15785430815293392097,342549581564809698,2382987021416202911,2218794281552913]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_33 : List (List Nat) := [[w2,w6,w4,w196,w1,w14,w192],[w2,w6,w4,w196,w14,w192],[w266,w2,w6,w4,w14,w192],[w423,w2,w4,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_33 : LevelN true s17_T 7 s17_d_7_33 := levelStep_fast (nl := 502) (nx := s17_x_6) (decHints s17_P 199 [198670692864826865,2388119873491890220,3104124403900819857,1341261185245319521,16434218799848083935,15792764738994266387,16232170718382795588,16276005883380621811,1005062350037720560,1460325244976816054,4476002854462658833,18113723078102136545,1433303653802554893,1231469851191809092,7845627075601019574,4914591439377418209,1153062243445781540,16158427143714238480,5035092836066401778,5658206]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_34 : List (List Nat) := [[w2,w291,w4,w1,w11,w14,w192],[w253,w2,w4,w1,w11,w14,w192],[w443,w2,w4,w1,w192],[w2,w4,w1,w325,w14,w192],[w2,w425,w4,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_34 : LevelN true s17_T 7 s17_d_7_34 := levelStep_fast (nl := 502) (nx := s17_x_6) (decHints s17_P 245 [169769139972349954,135691152956711391,62341217871109378,2314887458835259259,7721388434086700066,9044728144204386,17775715085438816738,195343819025190429,16437582473358074976,495922755004989873,2180023771464262111,16573896546968031,2279349083043801862,9357124203978225,16429430580841611297,4920290219286586404,280386460973183254,2449977005453608222,36084752727552048,2306372690852741200,6791746134913335876,20758]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_35 : List (List Nat) := [[w2,w4,w1,w479,w14,w192],[w12,w7,w2,w4,w14,w192],[w12,w2,w4,w196,w14,w192],[w2,w288,w4,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_35 : LevelN true s17_T 7 s17_d_7_35 := levelStep_fast (nl := 502) (nx := s17_x_6) (decHints s17_P 169 [6922895825800798482,2469138362097085227,1306362827922022929,2486315821703368676,928494817286168082,16149384763575255582,4905515237003894289,17429287079909319135,16140371095090880029,13114761486069883121,11022525032806245042,157067099489981920,144962946689270788,72605009229185032,14047254162941787649,2084069907955]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_36 : List (List Nat) := [[w352,w2,w4,w1,w14,w192],[w7,w2,w4,w1,w14,w192,w447],[w7,w2,w4,w331,w1,w14,w192],[w2,w4,w331,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_36 : LevelN true s17_T 7 s17_d_7_36 := levelStep_fast (nl := 502) (nx := s17_x_6) (decHints s17_P 233 [12718184108114763824,16145405905100865539,16213241237586641174,18091437989443908801,914249497134698828,72637105889611788,15069077407536254993,17428672112012378697,1432164245380481605,72339102034358334,1442318039258100302,2441073172414159632,12830510141781696324,7302816898871310,269967419356683761,17303094179524566000,1441736829804038941,1157707747711521025,9777557722412463122,2387293699813903,2161149337822518139,17372553923606286831,32]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_37 : List (List Nat) := [[w7,w2,w291,w4,w1,w14,w192],[w7,w2,w291,w1,w14,w192],[w253,w7,w2,w4,w1,w14,w192],[w7,w390,w2,w1,w14,w192],[w7,w2,w4,w196,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_37 : LevelN true s17_T 7 s17_d_7_37 := levelStep_fast (nl := 502) (nx := s17_x_6) (decHints s17_P 279 [11313642631157719776,2170737356890314672,2391044840230084388,16146004035938426914,2318774377799233010,2157753119631278626,819376063157109359,1250626240789327963,16046958988388227872,13237688646299777833,11317962969621474805,3013506423110885122,85201616234471204,2314305677130080814,1446799050358792706,1225311155738510337,1442296476658106369,7929097449199758081,6930476553636986897,17428732418487810833,2157420966518174706,3125851226916362591,16075903373948417579,10448054129369413873,8083380928510411199,4904578521315335968,12976562534460814948,71667144635070]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_38 : List (List Nat) := [[w246,w7,w2,w4,w1,w14,w192],[w2,w291,w4,w223,w1,w14,w192],[w2,w4,w223,w1,w14,w192],[w293,w2,w291,w4,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_38 : LevelN true s17_T 7 s17_d_7_38 := levelStep_fast (nl := 502) (nx := s17_x_6) (decHints s17_P 234 [5102891431752161,206920460773343489,17428776964275770394,1597418201669911283,144099653614427950,3116796693414474737,7052360910230406209,802488023916833543,3323978848113012210,8864685780999741728,16153884106954966704,1635333332195666161,15122844565817663489,1851543634292245003,36029072984255984,2184249199930933328,154548800480740063,17306759103841952258,2315450410743851899,2459271845510631214,2388792481938595626,9145877215]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_39 : List (List Nat) := [[w2,w291,w4,w1,w393,w14,w192],[w222,w2,w291,w4,w1,w14,w192],[w222,w2,w4,w1,w14,w192],[w390,w2,w291,w4,w1,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_39 : LevelN true s17_T 7 s17_d_7_39 := levelStep_fast (nl := 502) (nx := s17_x_6) (decHints s17_P 195 [409929115961041074,2749361867966494178,2389676045870243361,6619582658370034462,6637766751060720475,4624618346457553920,16247594432220768722,18154574344880316193,2364920160590586335,2455095312946172539,1359860669122415885,2464897120110567171,15599112468614214747,4702046164080898528,17356628812728431071,14941637219750481707,16103479244149497339,2475610066060908465,12763526464623079903,8155444640119575991,8903948471549563615,16222291455532666129,7718642949849898533,30]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_40 : List (List Nat) := [[w2,w291,w4,w1,w14,w407],[w2,w291,w4,w196,w1,w14,w192],[w266,w2,w291,w4,w1,w14,w192],[w480,w4,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_40 : LevelN true s17_T 7 s17_d_7_40 := levelStep_fast (nl := 502) (nx := s17_x_6) (decHints s17_P 154 [3310618670222149090,3313207996646417057,10024432623620803552,12894126946268553489,1359930054624428304,3310463579959910168,3310956208660340657,6980533302926238032,6629399098394261437,2459318623497728548,6562063591974760795,3321979844316322683,7024235612661814340,18316440242536952801,13596896144436297984,2552623913546161]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_41 : List (List Nat) := [[w296,w2,w4,w1,w14,w192],[w296,w4,w1,w14,w192],[w2,w4,w218,w1,w14,w192],[w2,w4,w218,w14,w192],[w481,w2,w4,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_41 : LevelN true s17_T 7 s17_d_7_41 := levelStep_fast (nl := 502) (nx := s17_x_6) (decHints s17_P 278 [289356284948390369,1411878504790627039,932263943430443537,22518341747666944,1157442765568729497,7056223540208926,360326311615586049,2166249081940808085,10455491780083584501,4692171369880850713,14112090011804383,964297317053496415,9448210796842176,72339142030196769,12704527834686755217,10525216450635564275,15010440404709194948,112899611086658740,16069726237734535471,1806383276446385186,18210605367590653968,5265157740295114500,1806383440011985374,623191658512]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_42 : List (List Nat) := [[w482,w2,w4,w1,w192],[w2,w396,w4,w1,w14,w192],[w2,w4,w205,w1,w14,w192],[w253,w390,w2,w4,w1,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_42 : LevelN true s17_T 7 s17_d_7_42 := levelStep_fast (nl := 502) (nx := s17_x_6) (decHints s17_P 206 [4308602408434073659,121626945498716619,2959306825729675545,10400466068108869678,3310183316478661089,9245890584751652946,2314885530876240185,17478779739783975201,2512754545125506902,16084644410446503734,9808269104611526946,1831565429906136939,2620846433985372817,7721054732767340738,8133367551696642450,1484053978484175792,10858302807026125086,11614204144823931361,135774370480921826,8165646942]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_43 : List (List Nat) := [[w2,w483,w4,w1,w14,w192],[w2,w397,w4,w1,w14,w192],[w390,w2,w4,w196,w1,w14,w192],[w266,w390,w2,w4,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_43 : LevelN true s17_T 7 s17_d_7_43 := levelStep_fast (nl := 502) (nx := s17_x_6) (decHints s17_P 205 [2513330617413067009,1261308342612143601,207483552996098385,16226752267609331681,1661248047040965875,12790505594302901776,5538886668147757331,2183987124300893435,17443079160540639006,2814170741380235698,12839183235884568849,17637188368917127456,3323573797233043213,12691058142928442619,1230064348432224271,1202920676185033979,1495583278051228433,12817802189891297041,4988447]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_44 : List (List Nat) := [[w318,w2,w4,w196,w1,w14,w192],[w2,w4,w196,w1,w201,w14,w192],[w2,w4,w1,w201,w14,w192],[w202,w2,w4,w196,w1,w14,w192],[w355,w2,w4,w196,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_44 : LevelN true s17_T 7 s17_d_7_44 := levelStep_fast (nl := 502) (nx := s17_x_6) (decHints s17_P 252 [2512940619730602827,636342504346924221,3311986437290843979,17633615049655733234,17632519640764580653,16087752816451330861,14374893937777046834,4033667991240552895,12768513098297686655,10961185138577432324,3665775262944124813,10605401879765261816,16275743100094328304,13749150131760877342,6715676023745492148,859321162005023499,4689495376294784502,12816963446239982816,218862196145417739,13745179863992390401,217021639534053376,5409999566752390740,5433949260979500209,13135675425637417695,5419153387544645954,16090046650059513675,15122888860908780161,10677463257665777141,14979499156055933663,2065647898174411201,16073420597294397980,4818628076978764610,18249394311145715196,17077034009708913709,4912851806946455627,1526139753785017055,6537732361959644656,12745386185467253471,47802]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_45 : List (List Nat) := [[w2,w342,w4,w196,w1,w14,w192],[w2,w4,w196,w1,w212,w14,w192],[w2,w4,w1,w212,w14,w192],[w210,w2,w4,w196,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_45 : LevelN true s17_T 7 s17_d_7_45 := levelStep_fast (nl := 502) (nx := s17_x_6) (decHints s17_P 234 [17387084442203663857,17956660006467233069,805881620130133037,5971518100253781489,9596592038110893591,3312312730948031199,6565709185618730917,16069743831450252671,14208281501930031170,3310173569845374449,17383364587681681621,5971726024381001773,12839194171188522494,1598197750238552545,4704333264663170508,3126451277535464769,17753998242279088863,16145404750312404525,16073629734234226739,914512280401546961,4652376749340962289,3311514364099502353,17560063296819499398,14717799940227110445,1230803925472496401,17407610207408251615,16075175837437113901,3312752529190548530,7124631036143735317,16277748446400552477,14317069521644287666,9182744]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_46 : List (List Nat) := [[w210,w2,w4,w1,w14,w192],[w352,w2,w4,w196,w1,w14,w192],[w484,w4,w1,w14,w192],[w485,w2,w4,w1,w14,w192],[w485,w4,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_46 : LevelN true s17_T 7 s17_d_7_46 := levelStep_fast (nl := 502) (nx := s17_x_6) (decHints s17_P 207 [10530053517528400418,2459284427287802498,10127571857079530020,3310957294847963551,16221520649572262544,3311465892078810293,16096165377039589333,16088878729315349106,16070306782712298993,3310441850673891906,8277418332356009926,18091257650605403637,16437599959485664739,4760832714591506837,1411878504789913155,6944059220481358110,2182435892558319616,112899358283858177,2182294830464492560,40841764245930241]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_47 : List (List Nat) := [[w2,w262,w4,w1,w14,w192],[w2,w262,w1,w14,w192],[w486,w2,w4,w1,w14,w192],[w486,w2,w1,w14,w192],[w376,w2,w4,w1,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_47 : LevelN true s17_T 7 s17_d_7_47 := levelStep_fast (nl := 502) (nx := s17_x_6) (decHints s17_P 219 [17459908142190166562,2167967735951401655,2459724619022746594,2460128822152995368,2455062551745733156,3310741738260456466,3110687600188514167,1324668674625835414,1376150479441159186,1157733046917730321,2180041355815964184,1229501483991306720,16433652761677291024,10388403692501008641,7112920563674138897,15272147348457859937,2166764207584723227,484]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_48 : List (List Nat) := [[w2,w398,w4,w1,w14,w192],[w2,w4,w487,w1,w14,w192],[w2,w399,w4,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_48 : LevelN true s17_T 7 s17_d_7_48 := levelStep_fast (nl := 502) (nx := s17_x_6) (decHints s17_P 165 [6776582490360382177,17303144237694327045,9245890584750600214,72340173781811513,16253800641139200481,1197418603032412466,1734185027049231534,2284679286224065554,14131719358585643614,13165912580924857179,2891542005381471767,16290120469594645051,13236679723597180402,2115352501]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_49 : List (List Nat) := [[w2,w426,w4,w1,w14,w192],[w2,w4,w452,w1,w14,w192],[w2,w377,w4,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_49 : LevelN true s17_T 7 s17_d_7_49 := levelStep_fast (nl := 502) (nx := s17_x_6) (decHints s17_P 168 [12817013658766672964,229194582561271308,217028404158201864,96359404934274624,136234094889533696,1180293026749092142,4761431882072977664,1301267624969142366,2459723056126362129,7053800438799147808,4765445994157845291,2459284427287736962,1577406533067751969,30]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s17_d_7 : List (List Nat) := (((((s17_d_7_0 ++ (s17_d_7_1 ++ s17_d_7_2)) ++ (s17_d_7_3 ++ (s17_d_7_4 ++ s17_d_7_5))) ++ ((s17_d_7_6 ++ (s17_d_7_7 ++ s17_d_7_8)) ++ (s17_d_7_9 ++ (s17_d_7_10 ++ s17_d_7_11)))) ++ (((s17_d_7_12 ++ (s17_d_7_13 ++ s17_d_7_14)) ++ (s17_d_7_15 ++ (s17_d_7_16 ++ s17_d_7_17))) ++ ((s17_d_7_18 ++ (s17_d_7_19 ++ s17_d_7_20)) ++ ((s17_d_7_21 ++ s17_d_7_22) ++ (s17_d_7_23 ++ s17_d_7_24))))) ++ ((((s17_d_7_25 ++ (s17_d_7_26 ++ s17_d_7_27)) ++ (s17_d_7_28 ++ (s17_d_7_29 ++ s17_d_7_30))) ++ ((s17_d_7_31 ++ (s17_d_7_32 ++ s17_d_7_33)) ++ (s17_d_7_34 ++ (s17_d_7_35 ++ s17_d_7_36)))) ++ (((s17_d_7_37 ++ (s17_d_7_38 ++ s17_d_7_39)) ++ (s17_d_7_40 ++ (s17_d_7_41 ++ s17_d_7_42))) ++ ((s17_d_7_43 ++ (s17_d_7_44 ++ s17_d_7_45)) ++ ((s17_d_7_46 ++ s17_d_7_47) ++ (s17_d_7_48 ++ s17_d_7_49))))))
set_option maxRecDepth 16384 in
theorem s17_l_7 : LevelN true s17_T 7 s17_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s17_l_7_0 (LevelN_append s17_l_7_1 s17_l_7_2)) (LevelN_append s17_l_7_3 (LevelN_append s17_l_7_4 s17_l_7_5))) (LevelN_append (LevelN_append s17_l_7_6 (LevelN_append s17_l_7_7 s17_l_7_8)) (LevelN_append s17_l_7_9 (LevelN_append s17_l_7_10 s17_l_7_11)))) (LevelN_append (LevelN_append (LevelN_append s17_l_7_12 (LevelN_append s17_l_7_13 s17_l_7_14)) (LevelN_append s17_l_7_15 (LevelN_append s17_l_7_16 s17_l_7_17))) (LevelN_append (LevelN_append s17_l_7_18 (LevelN_append s17_l_7_19 s17_l_7_20)) (LevelN_append (LevelN_append s17_l_7_21 s17_l_7_22) (LevelN_append s17_l_7_23 s17_l_7_24))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s17_l_7_25 (LevelN_append s17_l_7_26 s17_l_7_27)) (LevelN_append s17_l_7_28 (LevelN_append s17_l_7_29 s17_l_7_30))) (LevelN_append (LevelN_append s17_l_7_31 (LevelN_append s17_l_7_32 s17_l_7_33)) (LevelN_append s17_l_7_34 (LevelN_append s17_l_7_35 s17_l_7_36)))) (LevelN_append (LevelN_append (LevelN_append s17_l_7_37 (LevelN_append s17_l_7_38 s17_l_7_39)) (LevelN_append s17_l_7_40 (LevelN_append s17_l_7_41 s17_l_7_42))) (LevelN_append (LevelN_append s17_l_7_43 (LevelN_append s17_l_7_44 s17_l_7_45)) (LevelN_append (LevelN_append s17_l_7_46 s17_l_7_47) (LevelN_append s17_l_7_48 s17_l_7_49))))))
def s17_x_7 := toC16 s17_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_n_7 : 208 = s17_d_7.length := by decide +kernel
def s17_d_8_0 : List (List Nat) := [[w0,w2,w4,w1,w14,w192],[w2,w4,w22,w1,w14,w192],[w3,w2,w4,w1,w14,w192],[w19,w2,w4,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_8_0 : LevelN true s17_T 8 s17_d_8_0 := levelStep_fast (nl := 208) (nx := s17_x_7) (decHints s17_P 284 [17524142982732915507,3639808204603622112,2539237661817909907,1297601850293484515,15065683606151850770,15002566725653829311,13902665033312268037,17658388946002952435,914436749389918434,15127782196990906127,18138264010984001055,18162740176247359680,10538299991218159635,2286633424648872432,13551255493794591219,3693853023175688443,9454013352398497011,3743585677861950259,17303661975834588131,4540823600777064500,17743908692001058565,500375025828183876,17523263376014561307,8023201903661032579,1813002449046368034,3473189227469153439,17468621936609210416,5697618688940712025,10733528109598993448,2676055756561]) s17_cfg s17_l_7 s17_n_7 rfl (by decide +kernel)
def s17_d_8_1 : List (List Nat) := [[w5,w2,w4,w1,w14,w192],[w2,w4,w1,w20,w14,w192],[w21,w2,w4,w1,w14,w192],[w8,w2,w4,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_8_1 : LevelN true s17_T 8 s17_d_8_1 := levelStep_fast (nl := 208) (nx := s17_x_7) (decHints s17_P 246 [8012896541120852963,3690756212134983731,12552726487479825209,12804494805676849519,3151890798369764017,1957742503913276084,4918832611717225259,217020175587951471,3100299477612360420,9719950180629893616,5279430903045731396,11094792840234281828,9458468100405850595,3713251147639630643,3112910810846016403,18406038721785644259,13126697569230802695,9290969943865574466,7999359786941663728,16499229541710891091,235089068729316223,5079875593810998019,1053569079927833860,8022311666730675013,225107]) s17_cfg s17_l_7 s17_n_7 rfl (by decide +kernel)
def s17_d_8_2 : List (List Nat) := [[w306,w2,w4,w1,w14,w192],[w2,w4,w1,w14,w192,w488],[w433,w2,w4,w1,w14,w192],[w285,w2,w4,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_8_2 : LevelN true s17_T 8 s17_d_8_2 := levelStep_fast (nl := 208) (nx := s17_x_7) (decHints s17_P 260 [2176048818859930851,17524424462660661423,9454066128956644877,9164325235266756403,17429936489043456820,1982129602552770515,9364443335352655643,17906199190717799195,217020587235318145,115158009935115011,10515357516764872961,8133420722633240977,10466663561681770843,1006978453772245321,3709544645256471479,8133276092119331651,1144920601188866812,1274922275202331024,1266305006384046381,17356596020131729817,18252817645382541063,860433471774131297,2242291619901022040,6336618100597523210,3718059081642614531,17334900670250096121,14624755864113813911,10031321481113]) s17_cfg s17_l_7 s17_n_7 rfl (by decide +kernel)
def s17_d_8_3 : List (List Nat) := [[w2,w6,w4,w1,w14,w192],[w2,w4,w1,w11,w14,w192],[w12,w2,w4,w1,w14,w192],[w7,w2,w4,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_8_3 : LevelN true s17_T 8 s17_d_8_3 := levelStep_fast (nl := 208) (nx := s17_x_7) (decHints s17_P 266 [3671063165505744690,4564945929424031986,17374112339227833419,13271745465523913237,2962998194878492093,6864136396295233305,17499821766580790002,5599341957238329373,14996410701151142367,4847072964910259931,12610552857698894303,3100251928038929418,16467603631541118960,10683674062312829617,4763669527187863108,4767983951113044532,17456266565590991492,17738319256768172018,2613761121046171946,16436153901458285099,17325662158908494177,13670165558988124288,10456780812114127758,17296938446024997129,17199322031384887392,3397385853686777329,17563826251953554502,5671416391830073419,33995799610719]) s17_cfg s17_l_7 s17_n_7 rfl (by decide +kernel)
def s17_d_8_4 : List (List Nat) := [[w2,w291,w4,w1,w14,w192],[w2,w4,w1,w14,w192,w407],[w253,w2,w4,w1,w14,w192],[w390,w2,w4,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_8_4 : LevelN true s17_T 8 s17_d_8_4 := levelStep_fast (nl := 208) (nx := s17_x_7) (decHints s17_P 312 [17452611699708706610,5907156062732087873,15979611710373232495,18351932716149183407,17778002820368442469,1510727983852352194,5472928178614836722,3393789187472565938,1250028018731253207,801361195475785823,17350962535025575153,1855363857133926157,1161402998165836569,17406854102005059600,13794771910820411668,1448293877715374492,1772334754293585049,11031162252246882329,3183924237542422834,9286308256636216473,4588536843055175968,16860438889741904933,1831566529418813291,7721054719161397905,580391203996012946,653471721767076063,17336909209090768659,1509128869070782763,7933470072444144,94296999146228689,2949876275575067951,17985390718905024769,1293644283050544937,1439102007951]) s17_cfg s17_l_7 s17_n_7 rfl (by decide +kernel)
def s17_d_8_5 : List (List Nat) := [[w2,w4,w196,w1,w14,w192],[w2,w4,w1,w14,w192,w374],[w246,w2,w4,w1,w14,w192],[w266,w2,w4,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_8_5 : LevelN true s17_T 8 s17_d_8_5 := levelStep_fast (nl := 208) (nx := s17_x_7) (decHints s17_P 270 [3593754813008049167,3593656517259083578,1093236664642295038,16125975832742842621,18257529052454387505,18086982958510453789,18234841064371340299,13373988821734992848,4806542030432702338,1123977155640050731,12877513450191789853,3766167023568099682,1590528362044206324,6697666615019631646,1266888719046286836,2158397710800537673,11033047090628695236,17985071343591168275,4938638067607634384,11476516490781404948,10570652971330040511,1333310764802644241,2182438407961174315,4918020812437000601,5246487138247066691,15929025741902792734,3126031013513204479,134908425741530667,17985229989413789261,2996118742184]) s17_cfg s17_l_7 s17_n_7 rfl (by decide +kernel)
def s17_d_8 : List (List Nat) := ((s17_d_8_0 ++ (s17_d_8_1 ++ s17_d_8_2)) ++ (s17_d_8_3 ++ (s17_d_8_4 ++ s17_d_8_5)))
theorem s17_l_8 : LevelN true s17_T 8 s17_d_8 := (LevelN_append (LevelN_append s17_l_8_0 (LevelN_append s17_l_8_1 s17_l_8_2)) (LevelN_append s17_l_8_3 (LevelN_append s17_l_8_4 s17_l_8_5)))
def s17_x_8 := toC16 s17_d_8
theorem s17_n_8 : 24 = s17_d_8.length := rfl
def s17_d_9 : List (List Nat) := [[w2,w4,w1,w14,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_9 : LevelN true s17_T 9 s17_d_9 := levelStep_fast (nl := 24) (nx := s17_x_8) (decHints s17_P 32 [15280610169481920015,18388165332189640159,15130647926792982368,9241246758999290344,16727477459350535966,1]) s17_cfg s17_l_8 s17_n_8 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 10 := lowSearch s17_B s17_l_9 (by decide +kernel)

def stop_T : Nat := 13455834901344471232
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,2,6),(3,3,11),(4,4,20),(5,2,34)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (6148914691236517205,9,[3,5,1,4,2],false) := mkSlice (w := 0) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (281470681808895,10,[2,3,5,0,1],false) := mkSlice (w := 0) stop_B s17_B s17_L (by decide +kernel)
def stop_Z : List SliceD := [(6148914691236517205,9,[3,5,1,4,2],false),(281470681808895,10,[2,3,5,0,1],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  unfold stop_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_1
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[],[6,15,20,25,27,29,34,39,43,45,51,53,57,60],[2,4,9,13,16,19,26,32,37,38,42,49,56])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [64,32768,1048576,33554432,134217728,536870912,17179869184,549755813888,8796093022208,35184372088832,2251799813685248,9007199254740992,144115188075855872,1152921504606846976]
def stop_QM : List Nat := [4,16,512,8192,65536,524288,67108864,4294967296,137438953472,274877906944,4398046511104,562949953421312,72057594037927936]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 2 2 8191 14 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,3]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[1,0]]
def stop_d_10 : List (List Nat) := [[w2,w4,w1,w14,w192,w489]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 4 [107340640225]) stop_cfg (LevelN_nil true stop_T 9) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 13455834901344471232
def wit : Circuit := ⟨[⟨.or, [1, 4]⟩, ⟨.and, [1, 5]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [8, 6]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [0, 10]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [7, 10]⟩, ⟨.not, [13]⟩, ⟨.and, [14, 12]⟩, ⟨.or, [15, 11]⟩, ⟨.and, [16, 9]⟩], 17⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 12 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 12 ≤ t := by
  by_contra! hlt; exact tooSmall_nonmono (T := T_raw) (Tp := stop_T) (V := 12) (p := 6) (q := 38) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_128296__k12

theorem PEqualNP.Outside.V_meta_128296__k12 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13455834901344471232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13455834901344471232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128296__k12.upper, PEqualNP.Outside.V_meta_128296__k12.lower⟩

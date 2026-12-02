import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128289__k13

theorem engine_credit_bchase_V_meta_127349_k13_Apache2 : True := trivial

open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 128
def zero : Sig := 0
def one : Sig := BitVec.allOnes 128
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=
  if d=0 then a &&& b else if d=1 then a ||| b else if d=2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
def allowed (u : Bool) (d : Nat) : Prop := d<2 ∨ (u=true ∧ d<4)
def flipOp (d : Nat) := if d=2 then 3 else if d=3 then 2 else d
theorem allowed_four {u d} (h : allowed u d) : d=0 ∨ d=1 ∨ (u=true ∧ d=2) ∨ (u=true ∧ d=3) := by
  rcases h with h | ⟨h,j⟩
  · omega
  · have : d=0 ∨ d=1 ∨ d=2 ∨ d=3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h,h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h,h1⟩))
theorem bin_flip {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (flipOp d) b a := by
  rcases allowed_four h with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp [bin,flipOp,BitVec.and_comm,BitVec.or_comm]
theorem flip_flip {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d)=d := by
  rcases allowed_four h with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  all_goals simp_all [flipOp,allowed]
def Live (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0,S => S={target} ∧ proper target
  | k+1,S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S=insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live u target k (insert (bin d a b) U)
theorem Live.stop {u} {target : Sig} (hp : proper target) : Live u target 0 {target} := ⟨rfl,hp⟩
theorem Live.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)) :
    Live u target (k+1) (insert a (insert b U)) :=
  ⟨U,a,b,d,hd,rfl,ha,hb,hab,hfresh,tail⟩
theorem Live.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), Live u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (Live.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k+1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : Live u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,ha,hb,hab,hf,tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma live_proper {u target k S} (h : Live u target k S) : ∀ a ∈ S, proper a := by
  induction h using Live.ind with
  | stop hp => simpa using hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h => ih a (Finset.mem_insert_of_mem h)⟩
private lemma live_size {u target k S} (h : Live u target k S) : S.card ≤ k+1 := by
  induction h using Live.ind with
  | stop hp => simp
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega
def bit (i : Fin 128) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp [bit,zero]
private lemma bit_one (i) : bit i one = true := by unfold bit one; rw [BitVec.getLsbD_allOnes]; simp
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp [bit,neg,i.isLt]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d=0 then bit i a && bit i b else if d=1 then bit i a || bit i b else
      if d=2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp [bit]
theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a=b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j,hj⟩
def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
theorem nrm_false (a : Sig) : nrm false a = a := rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp [nrm,h,bit_neg]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp [nrm,h]
theorem neg_neg' (a : Sig) : neg (neg a) = a := by simp [neg]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp [nrm,h,bit_neg,neg_neg']
theorem proper_neg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_,?_⟩
  · rintro rfl
    exact h.2 (by simp [neg,zero,one])
  · rintro rfl
    exact h.1 (by simp [neg,zero,one])
theorem proper_nrm {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact proper_neg h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
theorem bit_prime (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> simp [prime,bit]
theorem nrm_prime (d : Bool) (a b : Sig) :
    ∃ e, e<4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)),?_,?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm,bit_prime,ha,hb,bit_bin,bit_neg,Bool.true_and,Bool.false_and,Bool.and_true,Bool.and_false,Bool.false_or,
        Bool.or_false,Bool.true_or,Bool.or_true,Bool.false_eq_true,ite_true,ite_false] <;>
      cases hx : bit i a <;> cases hy : bit i b <;> simp [hx,hy,bit_neg,bit_prime]
def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (prime false) one
  | .or => xs.foldr (prime true) zero
  | .not => neg (xs.headD zero)
  | _ => zero
def execute (gs : List Gate) (w : List Sig) : List Sig :=
  gs.foldl (fun l g => l ++ [gv l g]) w
def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def Repr (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)
private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply bit_ext <;> intro i <;>
    simp [bit_bin,bit_zero,bit_one]
private lemma neg_laws : neg zero = one ∧ neg one = zero := by simp [neg,zero,one]
private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz,ho⟩),hz,ho⟩)
def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b
private lemma bin_rep {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u=true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16⟩ := bin_laws a
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16⟩ := bin_laws b
  by_cases he : a=b
  · subst b
    left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases operand_cases ha with rfl | rfl | ⟨ham,hap⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases operand_cases hb with rfl | rfl | ⟨hbm,hbp⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d,a,b,hd,ham,hbm,hap,hbp,he,rfl⟩
theorem norm_ne_one (a : Sig) : nrm true a ≠ one := by
  intro h
  have := nrm_bit a
  rw [h,bit_one] at this
  exact Bool.noConfusion this
theorem prime_rep {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := bin_rep (u:=false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (by simp)
    unfold Repr
    simp only [nrm_false] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩ := nrm_prime d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl,he⟩) ha hb (fun _ => ⟨norm_ne_one a,norm_ne_one b⟩)
theorem repr_const {u w} {v : Sig} (h : v=zero ∨ v=one) : Repr u w v := by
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
    (h : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (mono : u=false → isNot g=false) :
    Repr u (w.map (nrm u)) (gv w g) ∨ (isNot g=false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  obtain ⟨ho,hl⟩ := h
  have prim (d : Bool) : Repr u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply bit_ext
      intro i
      cases d <;> simp [bit_prime,bit_zero,bit_one]
    cases l with
    | nil => exact Or.inl (repr_const (by cases d <;> simp))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
        exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons a l => simp at hl
        | nil =>
          simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
          exact prime_rep d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl,h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl,h⟩)
  · cases u
    · exact absurd (mono rfl) (by simp [isNot])
    left
    cases l with
    | nil => exact repr_const (Or.inr (by simp [gv,neg_laws]))
    | cons i l => exact repr_neg (get_rep w i)
private lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : represented w z ∨ (c=1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w++[z]) :
    ∃ k' S', k' ≤ k+c ∧ Live u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k,S,by omega,h,?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | ⟨rfl,d,a,b,hd,ha,hb,pa,pb,hab,eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live u target k (insert (bin d a b) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_,_,Nat.le_refl _,Live.binary hd pa pb hab hf ht,by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k,S,by omega,h,?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    simpa [hn] using sub a ha
private lemma extract {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (mono : u=false → ∀ g ∈ gs, isNot g=false)
    (hp : proper target) (hout : target ∈ (execute gs w).map (nrm u)) :
    ∃ k S, k ≤ gs.countP (fun g => !isNot g) ∧ Live u target k S ∧ ∀ a ∈ S, a ∈ w.map (nrm u) := by
  induction gs generalizing w with
  | nil => exact ⟨0,{target},by simp,Live.stop hp,by simpa [execute] using hout⟩
  | cons g gs ih =>
    obtain ⟨k,S,hk,ht,hs⟩ := ih (w++[gv w g]) (fun a ha => legal a (by simp [ha]))
      (fun hu a ha => mono hu a (by simp [ha])) hout
    have rep := gate_rep u w g (legal g (by simp)) (fun hu => mono hu g (by simp))
    rw [List.map_append] at hs
    have rep' : represented (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1)=1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h => ⟨by simp [h.1],h.2⟩)
    obtain ⟨l,T,hl,hu,hT⟩ := pull_gate ht rep' hs
    refine ⟨l,T,?_,hu,hT⟩
    rw [List.countP_cons]
    cases hn : isNot g <;> simp [hn] at hl ⊢ <;> omega
private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some a => rfl
private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
  simp only [b_read]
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
      rw [bit_neg,bit_zero]
    | cons a l => exact bit_neg _ _
private lemma execute_bits (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l++[g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w++[gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (by simp [ha]))]
    simp only [List.foldl_cons,List.map_append,List.map_singleton,run_bit i g w (hg g (by simp))]
abbrev Wire (R : Type) := R → Bool
def inv {R} (a : Wire R) : Wire R := fun r => !(a r)
def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d=0 then combine false a b else if d=1 then combine true a b else
    if d=2 then combine false a (inv b) else combine false (inv a) b
def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b
noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0
noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum
def Available {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ Constant v ∨ (u=true ∧ inv v ∈ pool)
def supply {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a ∈ xs, Available u pool a
def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0,b => b=roots
  | p+1,c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R), Reach u roots p bank ∧ Available u bank a ∧
      Available u bank b ∧ c=combine op a b :: bank
theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots := rfl
theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) : Reach u roots (p+1) (combine op a b :: bank) :=
  ⟨op,bank,a,b,h,ha,hb,rfl⟩
theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank, Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : Available u bank a)
      (hb : Available u bank b), motive p bank h →
      motive (p+1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h : Reach u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero =>
    obtain rfl := h
    exact start
  | succ p ih =>
    obtain ⟨op,bank,a,b,h,ha,hb,rfl⟩ := h
    exact two op h ha hb (ih h)
def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x::xs else xs
def Run {R} (u : Bool) (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0,zs => List.Perm [goal] zs
  | s+1,zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)), allowed u op ∧ (a::b::rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal : Wire R} : Run u goal 0 [goal] := List.Perm.refl _
theorem Run.perm {R u} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s =>
    obtain ⟨op,ka,kb,a,b,rest,hd,q,h⟩ := h
    exact ⟨op,ka,kb,a,b,rest,hd,q.trans p,h⟩
theorem Run.two {R u} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s+1) (a::b::rest) :=
  ⟨op,ka,kb,a,b,rest,hd,List.Perm.refl _,h⟩
theorem Run.ind {R u} {goal : Wire R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s+1) (a::b::rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih =>
    obtain ⟨op,ka,kb,a,b,rest,hd,p,h⟩ := h
    exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem mass_cons {R} (a : Wire R) (xs) : mass (a::xs)=cost a + mass xs := by
  simp [mass]
theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k <;> simp [kept,mass_cons]
theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by
  obtain ⟨v,rfl⟩ := h
  exact ⟨!v,rfl⟩
theorem inv_inv' {R} (a : Wire R) : inv (inv a)=a := by
  funext r
  simp [inv]
theorem cost_inv {R} (a : Wire R) : cost (inv a)=cost a := by
  have : Constant (inv a) ↔ Constant a := ⟨fun h => inv_inv' a ▸ inv_constant h,inv_constant⟩
  by_cases h : Constant a
  · simp only [cost,ite_eq_left h,ite_eq_left (this.mpr h)]
  · simp only [cost,ite_eq_right h,ite_eq_right (fun x => h (this.mp x))]
theorem avail_inv {R u} {bank : List (Wire R)} {a} (hu : u=true) (h : Available u bank a) : Available u bank (inv a) := by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (inv_constant h))
  · exact Or.inl h
theorem both_constant {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) :
    Constant (combine op a b) := by
  obtain ⟨v,rfl⟩ := h
  obtain ⟨w,rfl⟩ := g
  cases op <;> exact ⟨_,rfl⟩
theorem from_constant {R u} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : Available u bank a) (hb : Available u bank b) :
    Available u bank (combine op a b) := by
  rcases h with ⟨v,rfl⟩ | ⟨v,rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using hb
    · simpa [combine] using hb
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using ha
    · simpa [combine] using ha
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)
theorem available_cons {R u} {bank v} (w : Wire R) (h : Available u bank v) :
    Available u (w::bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem extend_two {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (combine op a b) ∧
        (∀ v, Available u bank v → Available u next v) ∧
        q+cost a+cost b ≤ p+1+cost (combine op a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p,bank,hp,from_constant op c ha hb,fun _ h => h,?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp [cost,ca,cb,both_constant op ca cb]
    · simp [cost,ca,cb]
    · simp [cost,ca,cb]
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    exact ⟨p+1,_,Reach.two op hp ha hb,Or.inl (by simp),fun _ h => available_cons _ h,
      by simp [cost,ca,cb]⟩
theorem comb_prime {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : Available u bank a) (hb : Available u bank b) :
    ∃ op x y, comb d a b=combine op x y ∧ Available u bank x ∧ Available u bank y ∧ cost x=cost a ∧ cost y=cost b := by
  rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,inv b,rfl,ha,avail_inv hu hb,rfl,cost_inv b⟩
  · exact ⟨false,inv a,b,rfl,avail_inv hu ha,hb,cost_inv a,rfl⟩
theorem extend_comb {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (comb d a b) ∧
        (∀ v, Available u bank v → Available u next v) ∧
        q+cost a+cost b ≤ p+1+cost (comb d a b) := by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩ := comb_prime hd ha hb
  rw [e,←cx,←cy]
  exact extend_two roots op hp hx hy
theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) :
    x=a ∨ x∈xs := by cases k <;> simp_all [kept]
theorem contraction {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next, Reach u roots q next ∧ Available u next goal ∧ q+mass ws ≤ p+s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop =>
    exact ⟨p,bank,hp,hs _ (by simp),by simp [mass,cost,nc]⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q,W,hW,hv,hl⟩ := ih hp hsub
    exact ⟨q,W,hW,hv,by simpa only [mass,←(eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r,T,hT,hz,inc,le⟩ := extend_comb roots op hd hp (hs a (by simp)) (hs b (by simp))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v
        apply hs
        rcases mem_kept hh with rfl | hh
        · simp
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q,W,hW,hv,hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q,W,hW,hv,?_⟩
    rw [mass_cons,mass_cons]
    omega
def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S :=
  fun r => a (rows r)
theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) =
    kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by
  cases k <;> simp [kept]
theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (comb d a b) = comb d (restrictRows rows a) (restrictRows rows b) := by
  unfold comb
  split_ifs <;> rfl
theorem restrict_run {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih =>
    simp only [List.map_cons,restrict_kept,restrict_comb] at ih ⊢
    exact Run.two op hd ka kb ih
theorem projected_bound {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, Reach u roots q bs → Available u bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p+s := by
  obtain ⟨q,bs,hq,ht,hle⟩ := contraction nc (restrict_run rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega
abbrev Row := Fin 128
def observe (a : Sig) : Wire Row := fun r => bit r a
def table (f : Wire Row) : Sig :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bit_table (f : Wire Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit,table,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]; simp [r.isLt]
theorem table_observe (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  exact bit_table (observe v) ⟨j,hj⟩
theorem observe_table (f : Wire Row) : observe (table f) = f := by
  funext r
  exact bit_table f r
theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by
  funext r
  exact bit_neg _ _
theorem obs_bin (d : Nat) (a b : Sig) :
    observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r
  simp only [observe,bit_bin,comb]
  split_ifs <;> rfl
theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k <;> simp [kept,hn,ha]
theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by
  cases k <;> simp [kept]
theorem list_run {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp) hv
      simp [eqv]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tail := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := by simp [rest]
    have ar : a ∉ rest := by simp [rest]
    have br : b ∉ rest := by simp [rest]
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := kept_nd kb b rest hr br
    have am : a ∉ mid := by cases h : kb <;> simp [mid,kept,h,hab,ar]
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin,kept_fin,er]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases aj : j=a <;>
        by_cases bj : j=b <;> simp_all [ka,kb]
    have hf : bin d a b ∉ tail := by
      intro hz
      exact fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b::tail) (List.nodup_cons.mpr ⟨hf,nd⟩) (by simp [ht])
    change Run _ _ _ ((bin d a b::kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons,map_kept,map_kept,obs_bin] at progress
    have perm : (a::b::rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp [hab,ar,br,hr]) hv
      ext j
      by_cases ja : j=a <;> by_cases jb : j=b <;> simp_all
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem table_inv (f : Wire Row) : table (inv f) = neg (table f) := by
  rw [←table_observe (neg (table f)),obs_neg,observe_table]
theorem table_prime (d : Bool) (f g : Wire Row) :
    table (combine d f g) = prime d (table f) (table g) := by
  apply bit_ext
  intro r
  rw [bit_table,bit_prime,bit_table,bit_table]
  cases d <;> rfl
theorem available_rep {u} {bank : List (Wire Row)} {a} (h : Available u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b,rfl⟩ | ⟨rfl,hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (bit_table _ i).trans (bit_one i).symm)
  · have := table_inv a
    refine Or.inl ?_
    rw [←nrm_neg,←this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem reach_live_sub {u} {roots : List (Wire Row)} {p bank}
    (h : Reach u roots p bank) {T k S} (run : Live u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p+k ∧ Live u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using Reach.ind generalizing k S with
  | start => exact ⟨k,S,by omega,run,sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons,List.map_cons,table_prime] at sub
    have rep := prime_rep d (available_rep ha) (available_rep hb)
    obtain ⟨k',S',hk,run',sub'⟩ := pull_gate (c:=1) run (rep.imp id (fun h => ⟨rfl,h⟩))
      (fun a hm => by simpa [or_comm] using sub a hm)
    obtain ⟨l,V,hl,hr,hs⟩ := ih run' sub'
    exact ⟨l,V,by omega,hr,hs⟩
def plainWord (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all plainWord=true) : w.map (nrm u)=w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by simpa [plainWord] using List.all_eq_true.mp h a ha)
  rw [e,List.map_id]
theorem reach_live {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true)
    (h : Reach u (roots.map observe) p bank) (hit : Available u bank (observe T)) :
    ∃ k S, k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := available_rep hit
  rw [table_observe] at hm
  unfold Repr at hm
  rw [nrm_id (by simpa [plainWord] using nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l,V,hl,hr,hs⟩ := reach_live_sub h (Live.stop hp) (by simpa using mem)
  refine ⟨l,V,by omega,hr,?_⟩
  have e : (roots.map observe).map table = roots := by simp [List.map_map,Function.comp_def,table_observe]
  rw [e,nrm_map nR] at hs
  exact hs
theorem live_row_difference {u T k S} (h : Live u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using Live.ind with
  | stop hp => exact ⟨_,by simp,diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b,by simp,?_⟩
        intro beq
        exact hd (by rw [bit_bin,bit_bin,aeq,beq])
      · exact ⟨a,by simp,aeq⟩
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hd⟩
theorem raw_required {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v,hv,hd⟩ := live_row_difference h diff
  by_cases veq : v=a
  · simpa [veq] using hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem mono_row_difference {u T k S} (h : Live u T k S) (none : u=false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) :
    ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using Live.ind with
  | stop hp => exact ⟨_,by simp,pos,negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hp,hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      subst none
      rcases allowed_four hd with rfl | rfl | ⟨h,_⟩ | ⟨h,_⟩
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hp,hn⟩
def Lower (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (observe T) → L ≤ p
def Impossible (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop :=
  ∀ k, k ≤ cap → ¬Live u T k S
def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v
theorem lower_impossible {u roots T L} (hp : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true)
    (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : Impossible u T L roots.toFinset) : Lower u roots T (L+1) := by
  intro p bank h ha
  obtain ⟨k,S,hk,run,hs⟩ := reach_live hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_,hs a⟩
    obtain ⟨r,s,hd,iso⟩ := essential _ hm
    exact raw_required run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b,h⟩
  have hr : Repr false [] v := by
    apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (congrFun h i).trans (bit_one i).symm)
  have hr' : represented [] v := hr
  exact (hr'.resolve_left (by simp)) hv
def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x
  simp [h.mem_erase_iff]
theorem enum_step {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible u T (cap-1) (childTwo ws a b d ka kb).toFinset) :
    Impossible u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp =>
    have mem : T ∈ ws.toFinset := he.symm ▸ Finset.mem_singleton_self _
    exact out (List.mem_toFinset.mp mem)
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := live_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest=(ws.erase a).erase b by rfl,erase_fin (hn.erase _) b,
        erase_fin hn a]
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kept_fin,kept_fin,er,he]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases ja : j=a <;>
        by_cases jb : j=b <;> simp_all [ka,kb]
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases kb <;> simp [kept,ar,hab]
    have nd : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_,kept_nd ka a _ nk ax⟩
      intro h
      exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b::kept ka a (kept kb b rest)).toFinset = _
      simp [ke]
    have sc := live_size tail
    have len : (childTwo ws a b d ka kb).length ≤ cap := by
      rw [←List.toFinset_card_of_nodup nd,eq]
      omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def column {n} (oriented : Bool) (s : BitVec n × BitVec n) : BitVec n :=
  if oriented then s.1 &&& ~~~s.2 else s.1 ^^^ s.2
def covered {n} (oriented : Bool) (sig : Sig → BitVec n × BitVec n) : List Sig → BitVec n
  | [] => 0
  | a::ws => column oriented (sig a) ||| covered oriented sig ws
def Slice (u : Bool) (raw : List Sig) (T d : Sig) (L : Nat) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) d = true) ∧
    (∀ a ∈ raw, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe T)) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe T)) → L ≤ p
def W (a : Nat) : Sig := BitVec.ofNat 128 a
def full : Nat := 0xffffffffffffffffffffffffffffffff
def xN : Nat → Nat
  | 0 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 1 => 0xcccccccccccccccccccccccccccccccc
  | 2 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
  | 3 => 0xff00ff00ff00ff00ff00ff00ff00ff00
  | 4 => 0xffff0000ffff0000ffff0000ffff0000
  | 5 => 0xffffffff00000000ffffffff00000000
  | _ => 0xffffffffffffffff0000000000000000
def nb (o a b : Nat) : Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else
    bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem bit_W (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W
  rw [BitVec.getLsbD_ofNat]
  simp [r.isLt]
theorem tb_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
theorem tb_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
theorem tb_xor (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem W_nb (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply bit_ext
  intro r
  rw [bit_bin,bit_W,bit_W,bit_W]
  by_cases h0 : o = 0
  · subst h0
    exact tb_land a b _
  by_cases h1 : o = 1
  · subst h1
    exact tb_lor a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [tb_xor,tb_land]
    cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb
    rw [nbeq h0,nbeq h1,nbeq h2,ite_eq_right h0,ite_eq_right h1,ite_eq_right h2]
    change (Nat.xor b (Nat.land a b)).testBit r.val = _
    rw [tb_xor,tb_land]
    cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem bin_four (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e, allowed u e ∧ ∀ a b, bin o a b = bin e a b := by
  cases u
  · refine ⟨o,Or.inl ?_,fun _ _ => rfl⟩
    simpa only [Bool.false_or,Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o,Or.inr ⟨rfl,h⟩,fun _ _ => rfl⟩
    · refine ⟨3,Or.inr ⟨rfl,by omega⟩,fun a b => ?_⟩
      have h0 : o ≠ 0 := by omega
      have h1 : o ≠ 1 := by omega
      have h2 : o ≠ 2 := by omega
      simp [bin,h0,h1,h2]
theorem W_full : W full = one := by
  apply bit_ext
  intro r
  rw [bit_W,bit_one]
  revert r
  decide +kernel
theorem W_inj {a b : Nat} (ha : a < 2^128) (hb : b < 2^128) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this
def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
abbrev SliceD := Nat × Nat × List Nat
def SliceN (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  Slice u (rootsW R) (W T) (W s.1) s.2.1 ∧ ∀ v ∈ s.2.2, v ∈ R
def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2^128) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 128) && decide (e.2.2 < 128) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2^128 ∧ plainWord (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all plainWord = true ∧
  (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)
theorem BaseP.lt {T R} (h : BaseP T R) : T < 2^128 := h.1
theorem BaseP.plain {T R} (h : BaseP T R) : plainWord (W T) = true := h.2.1
theorem BaseP.nodup {T R} (h : BaseP T R) : (rootsW R).Nodup := h.2.2.1
theorem BaseP.plainR {T R} (h : BaseP T R) : (rootsW R).all plainWord = true := h.2.2.2.1
theorem BaseP.ess {T R} (h : BaseP T R) : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := h.2.2.2.2.1
theorem BaseP.prop {T R} (h : BaseP T R) : proper (W T) := h.2.2.2.2.2
theorem baseOK_ok {T R E} (h : baseOK T R E = true) : BaseP T R := by
  simp only [baseOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT,h0⟩,hE⟩,hne⟩,nd⟩,pr⟩,he⟩ := h
  have ess : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rw [←hE] at hi
    obtain ⟨e,hem,rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := he e hem
    refine ⟨⟨e.2.1,h1⟩,⟨e.2.2,h2⟩,?_,?_⟩
    · rw [bit_W,bit_W]
      simpa using h3
    · intro v hv hne
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
      rw [bit_W,bit_W]
      have := h4 j hj
      simp only [Bool.or_eq_true,beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT,?_,nd,?_,ess,?_⟩
  · have : bit 0 (W T) = false := (bit_W 0 T).trans h0
    simp [plainWord,this]
  · rw [List.all_eq_true]
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (bit_W 0 _).trans (by simpa using pr i hi)
    simp [plainWord,this]
  · cases R with
    | nil => simp at hne
    | cons i R =>
      obtain ⟨r,s,hd,_⟩ := ess (W (xN i)) (by simp [rootsW])
      constructor
      · intro hh
        rw [hh,bit_zero,bit_zero] at hd
        exact hd rfl
      · intro hh
        rw [hh,bit_one,bit_one] at hd
        exact hd rfl
theorem lowOf {u T R E K} (hB : baseOK T R E = true) (h : Impossible u (W T) K (rootsW R).toFinset) :
    LowN u R T (K+1) := by
  have b := baseOK_ok hB
  exact lower_impossible b.prop b.plain b.plainR b.ess h
theorem lowCount {u T R E K} (hB : baseOK T R E = true) (h : K + 2 ≤ R.length) : LowN u R T (K+1) := by
  apply lowOf hB
  intro k hk run
  have b := baseOK_ok hB
  have := live_size run
  rw [List.toFinset_card_of_nodup b.nodup,rootsW,List.length_map] at this
  omega
def rowOf : List Nat → Nat → Nat → Nat
  | [],w,_ => w
  | v::vs,w,r => rowOf vs (w + ((r % 2) <<< v)) (r / 2)
def sliceChk (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) : Bool :=
  vs.all (fun v => R.contains v) &&
  (List.range 128).all (fun r => let q := rowOf vs w r
    Nat.blt q 128 && d.testBit q && (T.testBit q == G.testBit r)) &&
  R.all (fun i => (List.range 128).all (fun r => !((xN i).testBit (rowOf vs w r))) ||
    (List.range 128).all (fun r => (xN i).testBit (rowOf vs w r)) ||
    R'.any (fun j => (List.range 128).all (fun r => (xN i).testBit (rowOf vs w r) == (xN j).testBit r)))
theorem mkSlice {u R T E R' G E' d L vs w} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : sliceChk R T R' G d vs w = true) : SliceN u R T (d,L,vs) := by
  have b' := baseOK_ok hB'
  simp only [sliceChk,Bool.and_eq_true,List.all_eq_true,List.mem_range,Bool.or_eq_true,beq_iff_eq,
    Bool.not_eq_true',List.any_eq_true,Nat.blt_eq,List.contains_eq_mem,decide_eq_true_eq] at h
  obtain ⟨⟨hv,hr⟩,hR⟩ := h
  let f : Row → Row := fun r => ⟨rowOf vs w r.val,(hr r.val r.isLt).1.1⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (rowOf vs w r.val) := bit_W _ _
  have obs : restrictRows f (observe (W T)) = observe (W G) := by
    funext r
    change bit (f r) (W T) = bit r (W G)
    rw [fe,bit_W]
    exact (hr r.val r.isLt).2
  refine ⟨⟨f,rootsW R',?_,?_,?_,?_⟩,hv⟩
  · intro r
    rw [fe]
    exact (hr r.val r.isLt).1.2
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rcases hR i hi with (h | h) | ⟨j,hj,h⟩
    · refine Or.inr (Or.inl ⟨false,funext fun r => ?_⟩)
      exact (fe r _).trans (h r.val r.isLt)
    · refine Or.inr (Or.inl ⟨true,funext fun r => ?_⟩)
      exact (fe r _).trans (h r.val r.isLt)
    · have e : restrictRows f (observe (W (xN i))) = observe (W (xN j)) := by
        funext r
        exact (fe r _).trans ((h r.val r.isLt).trans (bit_W r _).symm)
      rw [e]
      exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj))
  · rw [obs]
    exact observe_proper b'.prop
  · rw [obs]
    exact hL
def opOK (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def av (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  let m := Nat.land v d
  Nat.beq m 0 || Nat.beq m d || (bif u then P.any (fun x => Nat.beq x m || Nat.beq x (Nat.xor d m)) else P.any (Nat.beq m))
def cn (d v : Nat) : Nat :=
  let m := Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def sumc (d : Nat) : List Nat → Nat
  | [] => 0
  | v::l => Nat.add (cn d v) (sumc d l)
def mkPool (u : Bool) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c::cs => mkPool u (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def initPool (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d
abbrev RF (f : Row → Row) (v : Nat) : Wire Row := restrictRows f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop :=
  ∀ v ∈ P, Available u bank (RF f v)
theorem rf_apply (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := bit_W _ _
theorem rf_land {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) :
    RF f (Nat.land v d) = RF f v := by
  funext r
  have h := dom r
  rw [bit_W] at h
  rw [rf_apply,rf_apply]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this,h,Bool.and_true]
theorem rf_zero {f : Row → Row} : RF f 0 = fun _ => false := by
  funext r
  rw [rf_apply]
  exact Nat.zero_testBit _
theorem rf_dom {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by
  funext r
  exact dom r
theorem rf_xor {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) :
    RF f (Nat.xor d m) = inv (RF f m) := by
  funext r
  have h := dom r
  rw [bit_W] at h
  change RF f (Nat.xor d m) r = !(RF f m r)
  rw [rf_apply,rf_apply]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this,h,Bool.true_xor]
theorem cn_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : Constant (RF f v) := by
      rw [←rf_land dom v]
      rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h,rf_zero]
        exact ⟨false,rfl⟩
      · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]
        exact ⟨true,rfl⟩
    rw [cost,ite_eq_left c]
    exact Nat.le_refl 1
theorem av_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Available u bank (RF f v) := by
  rw [←rf_land dom v]
  cases u
  · simp only [av,Bool.cond_false,Bool.or_eq_true,List.any_eq_true] at h
    rcases h with (h | h) | ⟨x,hx,h⟩
    · rw [Nat.eq_of_beq_eq_true h,rf_zero]; exact Or.inr (Or.inl ⟨false,rfl⟩)
    · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]; exact Or.inr (Or.inl ⟨true,rfl⟩)
    · rw [Nat.eq_of_beq_eq_true h]; exact hP x hx
  · simp only [av,Bool.cond_true,Bool.or_eq_true,List.any_eq_true] at h
    rcases h with (h | h) | ⟨x,hx,h | h⟩
    · rw [Nat.eq_of_beq_eq_true h,rf_zero]; exact Or.inr (Or.inl ⟨false,rfl⟩)
    · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]; exact Or.inr (Or.inl ⟨true,rfl⟩)
    · rw [←Nat.eq_of_beq_eq_true h]; exact hP x hx
    · have e := hP x hx
      rw [Nat.eq_of_beq_eq_true h,rf_xor dom] at e
      have e' := avail_inv rfl e
      rwa [inv_inv'] at e'
theorem pay_nb {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : opOK u o = true) (hr : Reach u roots p bank) (hP : PS u f bank P)
    (ha : Available u bank (RF f a)) (hb : Available u bank (RF f b)) :
    ∃ next, Reach u roots (p+1) next ∧ PS u f next P ∧ Available u next (RF f (nb o a b)) ∧
      ∀ v, Available u bank v → Available u next v := by
  obtain ⟨e,he,heq⟩ := bin_four u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by
    unfold RF
    rw [W_nb,heq,obs_bin,restrict_comb]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩ := comb_prime (d:=e) he ha hb
  refine ⟨_,Reach.two op hr hx hy,fun v hv => available_cons _ (hP v hv),?_,fun v hv => available_cons _ hv⟩
  rw [hn,e1]
  exact Or.inl (by simp)
theorem getD_ps {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : Available u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false,rf_zero⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
theorem mkPool_ok {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : Reach u roots p bank)
    (hP : PS u f bank P) : ∃ next, Reach u roots (p+cs.length) next ∧ PS u f next (mkPool u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank,hr,hP⟩
  | cons c cs ih =>
    have big : ∃ next, Reach u roots (p+1) next ∧ PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : opOK u c.1
      · refine ⟨_,Reach.two false hr (Or.inr (Or.inl ⟨false,rfl⟩)) (Or.inr (Or.inl ⟨false,rfl⟩)),fun v hv => available_cons _ (hP v hv)⟩
      · obtain ⟨next,h1,h2,h3,_⟩ := pay_nb c.1 _ _ ho hr hP (getD_ps hP c.2.1) (getD_ps hP c.2.2)
        refine ⟨next,h1,?_⟩
        intro v hv
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]
          exact h3
    obtain ⟨next,h1,this⟩ := big
    obtain ⟨out,o1,o2⟩ := ih h1 this
    exact ⟨out,by rw [List.length_cons,show p+(cs.length+1) = p+1+cs.length by omega]; exact o1,o2⟩
abbrev CutV := Nat × Nat × Nat × List Nat
def keepB (u : Bool) (d : Nat) (P : List Nat) (ka : Bool) (a : Nat) : Bool := bif ka then av u d P a else true
def keepC (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def cutEval (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) : CutV → Bool
  | (d, L, p, P) =>
    let kp := Nat.add k p
    Nat.blt kp (Nat.add L (Nat.add rest.length 3)) &&
    let sc := Nat.add L (Nat.add (Nat.add (sumc d rest) (cn d z)) (Nat.add (keepC d ka a) (keepC d kb b)))
    Nat.blt kp sc &&
    (bif av u d P z then true else Nat.blt (Nat.add kp 1) sc && av u d P a && av u d P b) &&
    keepB u d P ka a && keepB u d P kb b && rest.all (av u d P)
def same (u : Bool) (p : Nat × Nat) (v : Nat) : Bool :=
  bif u then Nat.testBit v p.1 == Nat.testBit v p.2 else !(Nat.testBit v p.1) || Nat.testBit v p.2
def sepEval (u : Bool) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (p : Nat × Nat) : Bool :=
  same u p z && (!ka || same u p a) && (!kb || same u p b) && rest.all (same u p)
def sepOK (T : Nat) (p : Nat × Nat) : Bool := Nat.blt p.1 128 && Nat.blt p.2 128 && T.testBit p.1 && !(T.testBit p.2)
def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig :=
  W z :: kept ka (W a) (kept kb (W b) (rest.map W))
theorem sumc_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => simp [sumc]
  | cons v l ih =>
    rw [List.map_cons,mass_cons]
    exact Nat.add_le_add (cn_ok dom v) ih
theorem mass_keep {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp [keepC,kept]
  · rw [kept,ite_eq_left rfl,mass_cons]
    exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (restrictRows f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp [kidW,kept,List.map_map,Function.comp_def,RF]
def CutP (u : Bool) (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → c.2.1 ≤ p
theorem cut_sound {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h : cutEval u k rest a b (nb o a b) ka kb c = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  rcases c with ⟨d,L,p,P⟩
  obtain ⟨f,roots,bank,dom,nc,hr,hP,lo⟩ := hc
  simp only [cutEval,Bool.and_eq_true,List.all_eq_true] at h
  obtain ⟨_,⟨⟨⟨⟨hkp,hzb⟩,h2⟩,h3⟩,h1⟩⟩ := h
  have key : ∃ q bank', Reach u (roots.map observe) q bank' ∧ PS u f bank' P ∧ Available u bank' (RF f (nb o a b)) ∧
      k + q < L + ((sumc d rest + cn d (nb o a b)) + (keepC d ka a + keepC d kb b)) := by
    cases hz : av u d P (nb o a b)
    · rw [hz,Bool.cond_false,Bool.and_eq_true,Bool.and_eq_true,Nat.blt_eq] at hzb
      obtain ⟨next,n1,n2,n3,_⟩ := pay_nb o a b ho hr hP (av_ok dom hP hzb.1.2) (av_ok dom hP hzb.2)
      exact ⟨_,next,n1,n2,n3,hzb.1.1⟩
    · exact ⟨_,bank,hr,hP,av_ok dom hP hz,Nat.blt_eq.mp hkp⟩
  obtain ⟨q,bank',r1,r2,r3,r4⟩ := key
  intro k' hk run
  have supp : supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (restrictRows f)) := by
    rw [kid_map]
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact r3
    have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), Available u bank' v := by
      intro v hv
      cases kb
      · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
        exact av_ok dom r2 (h1 x hx)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact av_ok dom r2 h3
        · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
          exact av_ok dom r2 (h1 x hx)
    cases ka
    · exact kb' v hv
    · rcases List.mem_cons.mp hv with rfl | hv
      · exact av_ok dom r2 h2
      · exact kb' v hv
  have bound := projected_bound f (list_run run _ nd rfl) nc r1 supp lo
  rw [kid_map,mass_cons] at bound
  have m1 := mass_keep dom ka a (kept kb (RF f b) (rest.map (RF f)))
  have m2 := mass_keep dom kb b (rest.map (RF f))
  have m3 := sumc_ok dom rest
  have m4 := cn_ok dom (nb o a b)
  dsimp at *; omega
theorem kid_mem {rest : List Nat} {a b z : Nat} {ka kb : Bool} {v : Sig} (hv : v ∈ kidW rest a b z ka kb) :
    ∃ x, v = W x ∧ (x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest) := by
  rcases List.mem_cons.mp hv with rfl | hv
  · exact ⟨z,rfl,Or.inl rfl⟩
  have low : ∀ v ∈ kept kb (W b) (rest.map W), ∃ x, v = W x ∧ ((kb = true ∧ x = b) ∨ x ∈ rest) := by
    intro v hv
    cases kb
    · obtain ⟨x,hx,e⟩ := List.mem_map.mp hv
      exact ⟨x,e.symm,Or.inr hx⟩
    · rcases List.mem_cons.mp hv with e | hv
      · exact ⟨b,e,Or.inl ⟨rfl,rfl⟩⟩
      · obtain ⟨x,hx,e⟩ := List.mem_map.mp hv
        exact ⟨x,e.symm,Or.inr hx⟩
  cases ka
  · obtain ⟨x,h1,h2⟩ := low v hv
    exact ⟨x,h1,Or.inr (Or.inr h2)⟩
  · rcases List.mem_cons.mp hv with e | hv
    · exact ⟨a,e,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
    · obtain ⟨x,h1,h2⟩ := low v hv
      exact ⟨x,h1,Or.inr (Or.inr h2)⟩
theorem sep_sound {u T k rest a b o ka kb p} (hT : sepOK T p = true)
    (h : sepEval u rest a b (nb o a b) ka kb p = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  simp only [sepOK,Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨p1,p2⟩,t1⟩,t2⟩ := hT
  simp only [sepEval,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := h
  have all : ∀ v ∈ kidW rest a b (nb o a b) ka kb, ∃ x, v = W x ∧ same u p x = true := by
    intro v hv
    obtain ⟨x,rfl,hx⟩ := kid_mem hv
    refine ⟨x,rfl,?_⟩
    rcases hx with rfl | ⟨q,rfl⟩ | ⟨q,rfl⟩ | hx
    · exact h1
    · subst q; exact h2.resolve_left (by simp)
    · subst q; exact h3.resolve_left (by simp)
    · exact h4 x hx
  intro k' _ run
  cases u
  · obtain ⟨v,hv,hp,hn⟩ := mono_row_difference run rfl (r:=⟨p.1,p1⟩) (s:=⟨p.2,p2⟩) (by rw [bit_W]; exact t1) (by rw [bit_W]; exact t2)
    obtain ⟨x,rfl,hx⟩ := all v (List.mem_toFinset.mp hv)
    rw [bit_W] at hp hn
    simp only [same,Bool.cond_false,Bool.or_eq_true,Bool.not_eq_true'] at hx
    rcases hx with hx | hx
    · rw [hx] at hp; exact Bool.noConfusion hp
    · rw [hx] at hn; exact Bool.noConfusion hn
  · obtain ⟨v,hv,hne⟩ := live_row_difference run (r:=⟨p.1,p1⟩) (s:=⟨p.2,p2⟩) (by rw [bit_W,bit_W,t1,t2]; simp)
    obtain ⟨x,rfl,hx⟩ := all v (List.mem_toFinset.mp hv)
    apply hne
    rw [bit_W,bit_W]
    simpa only [same,Bool.cond_true,beq_iff_eq] using hx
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
  refine ⟨⟨fun v p n => v = T ∧ bit p T = true ∧ bit n T = false,?_,?_,?_,?_⟩⟩
  · intro p n hp hn
    exact ⟨T,rfl,hp,hn⟩
  · rintro v p n ⟨rfl,hp,hn⟩
    exact ⟨by simp,hp,hn⟩
  · rintro v w p n ⟨rfl,_⟩ ⟨rfl,_⟩
    rfl
  · rintro v p n p' n' ⟨rfl,hp,_⟩ ⟨_,_,hn⟩
    exact ⟨rfl,hp,hn⟩
theorem kwFork {T : Sig} {U : Finset Sig} {a b : Sig} {d : Nat} (d01 : d=0 ∨ d=1) (hab : a ≠ b) (ha : a ∉ U) (hb : b ∉ U)
    (hz : bin d a b ∉ U) (H : KWRooms (insert (bin d a b) U) T) : Nonempty (KWRooms (insert a (insert b U)) T) := by
  classical
  let z := bin d a b
  let own : Sig → Row → Row → Prop := fun v p n => (v ∈ U ∧ H.owns v p n) ∨
    (H.owns z p n ∧ v = (if d=0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)))
  have pickU : ∀ (p n : Row), (if d=0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)) ∉ U := by
    intro p n
    split <;> split <;> assumption
  refine ⟨⟨own,?_,?_,?_,?_⟩⟩
  · intro p n hp hn
    obtain ⟨v,hv⟩ := H.total p n hp hn
    rcases Finset.mem_insert.mp (H.valid hv).1 with e | hm
    · refine ⟨_,Or.inr ⟨?_,rfl⟩⟩
      rw [show v = z from e] at hv
      exact hv
    · exact ⟨v,Or.inl ⟨hm,hv⟩⟩
  · intro v p n h
    rcases h with ⟨hm,hv⟩ | ⟨hv,rfl⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm),(H.valid hv).2⟩
    · obtain ⟨_,hp,hn⟩ := H.valid hv
      change bit p (bin d a b) = true at hp
      change bit n (bin d a b) = false at hn
      rw [bit_bin] at hp hn
      rcases d01 with rfl | rfl
      · cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;> simp_all
      · cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;> simp_all
  · intro v w p n h1 h2
    rcases h1 with ⟨vU,hv⟩ | ⟨hv,rfl⟩ <;> rcases h2 with ⟨wU,hw⟩ | ⟨hw,rfl⟩
    · exact H.unique hv hw
    · exact absurd (show z ∈ U by rw [←H.unique hv hw]; exact vU) hz
    · exact absurd (show z ∈ U by rw [←H.unique hw hv]; exact wU) hz
    · rfl
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨vU,hv⟩ | ⟨hv,e1⟩ <;> rcases h2 with ⟨wU,hw⟩ | ⟨hw,e2⟩
    · exact Or.inl ⟨vU,H.rect hv hw⟩
    · exact absurd (e2 ▸ vU) (pickU p' n')
    · exact absurd (e1 ▸ wU) (pickU p n)
    · refine Or.inr ⟨H.rect hv hw,?_⟩
      by_cases h : d=0
      · rw [ite_eq_left h] at e2 ⊢
        exact e2
      · rw [ite_eq_right h] at e1 ⊢
        exact e1
theorem kwTight {T : Sig} {k : Nat} {S : Finset Sig} (run : Live false T k S) (tight : S.card=k+1) :
    Nonempty (KWRooms S T) := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,_⟩ := run
    exact kwLeaf T
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,_,_,hab,hfresh,tail⟩ := run
    have fresh : bin d a b ∉ U := fun h => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have li := live_size tail
    rw [Finset.card_insert_of_notMem fresh] at li
    have le1 := Finset.card_insert_le a (insert b U)
    have le2 := Finset.card_insert_le b U
    have ha : a ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h : a ∈ insert b U)] at tight
      omega
    have hb : b ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem h] at tight le1
      omega
    have eq : (insert (bin d a b) U).card=k+1 := by
      rw [Finset.card_insert_of_notMem fresh]
      omega
    obtain ⟨H⟩ := ih tail eq
    have d01 : d=0 ∨ d=1 := by
      rcases hd with h | ⟨h,_⟩
      · omega
      · exact Bool.noConfusion h
    exact kwFork d01 hab ha hb fresh H
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 128 && Nat.blt n 128 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD := Nat × Nat × Nat × Nat × Nat × Nat
def findW (l : List Nat) (p n : Nat) : Nat := (l.find? (fun x => Nat.testBit x p && !(Nat.testBit x n))).getD 0
def kwOK (T : Nat) (q : KwD) : Bool :=
  T.testBit q.1 && T.testBit q.2.2.2.1 && T.testBit q.2.2.2.2.2 && !(T.testBit q.2.1) && !(T.testBit q.2.2.1) && !(T.testBit q.2.2.2.2.1)
def kwList (l : List Nat) (q : KwD) : Bool :=
  let a := findW l q.1 q.2.2.1
  let b := findW l q.1 q.2.2.2.2.1
  only l q.1 q.2.2.1 a && only l q.2.2.2.1 q.2.1 a &&
  (bif Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1 then !(Nat.testBit a q.1 && !(Nat.testBit a q.2.1))
   else only l q.1 q.2.2.2.2.1 b && only l q.2.2.2.2.2 q.2.1 b && !(Nat.beq a b))
theorem only_own {l : List Nat} {T p n a : Nat} (H : KWRooms ((l.map W).toFinset) (W T))
    (h : only l p n a = true) (tp : T.testBit p = true) (tn : T.testBit n = false) :
    ∃ (hp : p < 128) (hn : n < 128), H.owns (W a) ⟨p,hp⟩ ⟨n,hn⟩ := by
  simp only [only,Bool.and_eq_true,Nat.blt_eq,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨hp,hn⟩,hl⟩ := h
  refine ⟨hp,hn,?_⟩
  obtain ⟨v,hv⟩ := H.total ⟨p,hp⟩ ⟨n,hn⟩ (by rw [bit_W]; exact tp) (by rw [bit_W]; exact tn)
  obtain ⟨hm,h1,h2⟩ := H.valid hv
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  rw [bit_W] at h1 h2
  rcases hl x hx with (h | h) | h
  · rw [h] at h1; exact Bool.noConfusion h1
  · rw [h] at h2; exact Bool.noConfusion h2
  · rw [Nat.eq_of_beq_eq_true h] at hv
    exact hv
theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k+1) (lt : ∀ x ∈ l, x < 2^128) (q : KwD)
    (hT : kwOK T q = true) (h : kwList l q = true) : Impossible false (W T) k (l.map W).toFinset := by
  intro k' hk run
  have lb := live_size run
  rw [List.toFinset_card_of_nodup nd,List.length_map] at lb
  obtain ⟨H⟩ := kwTight run (by rw [List.toFinset_card_of_nodup nd,List.length_map]; omega)
  simp only [kwOK,Bool.and_eq_true,Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨⟨⟨t1,t2⟩,t3⟩,t4⟩,t5⟩,t6⟩ := hT
  simp only [kwList,Bool.and_eq_true] at h
  obtain ⟨⟨h1,h2⟩,h3⟩ := h
  obtain ⟨hp,hna,o1⟩ := only_own H h1 t1 t5
  obtain ⟨hpa,hn,o2⟩ := only_own H h2 t2 t4
  have own := H.rect o1 o2
  cases hc : (Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
  · rw [hc,Bool.cond_false] at h3
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at h3
    obtain ⟨⟨h4,h5⟩,h6⟩ := h3
    obtain ⟨_,hnb,o3⟩ := only_own H h4 t1 t6
    obtain ⟨hpb,_,o4⟩ := only_own H h5 t3 t4
    have own' := H.rect o3 o4
    have ee := H.unique own own'
    have mem : ∀ {a : Nat}, W a ∈ (l.map W).toFinset → ∃ x ∈ l, W x = W a := by
      intro a ha
      obtain ⟨x,hx,e⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
      exact ⟨x,hx,e⟩
    have fw : ∀ p n, findW l p n < 2^128 := by
      intro p n
      unfold findW
      cases hf : l.find? (fun x => Nat.testBit x p && !(Nat.testBit x n)) with
      | none => exact Nat.two_pow_pos 128
      | some x => exact lt x (List.mem_of_find?_eq_some hf)
    have := W_inj (fw _ _) (fw _ _) ee
    rw [this,Nat.beq_refl] at h6
    exact Bool.noConfusion h6
  · rw [hc,Bool.cond_true] at h3
    have v := (H.valid own).2
    rw [bit_W,bit_W] at v
    rw [v.1,v.2] at h3
    exact Bool.noConfusion h3
def picks : List Nat → List (Nat × List Nat)
  | [] => []
  | x::xs => (x,xs) :: (picks xs).map fun p => (p.1,x::p.2)
def pairs : List Nat → List (Nat × Nat × List Nat)
  | [] => []
  | x::xs => ((picks xs).map fun p => (x,p.1,p.2)) ++ (pairs xs).map fun p => (p.1,p.2.1,x::p.2.2)
theorem picks_ok {l : List Nat} {a : Nat} (h : a ∈ l) : ∃ p ∈ picks l, p.1 = a ∧ (a::p.2).Perm l := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨(a,xs),by simp [picks],rfl,List.Perm.refl _⟩
    · obtain ⟨p,hp,rfl,q⟩ := ih h
      refine ⟨(p.1,x::p.2),?_,rfl,?_⟩
      · simp only [picks,List.mem_cons,List.mem_map]
        exact Or.inr ⟨p,hp,rfl⟩
      · exact (List.Perm.swap x p.1 p.2).trans (q.cons x)
theorem pairs_ok {l : List Nat} {a b : Nat} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) :
    ∃ p ∈ pairs l, (p.1::p.2.1::p.2.2).Perm l ∧ ((p.1 = a ∧ p.2.1 = b) ∨ (p.1 = b ∧ p.2.1 = a)) := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    have first (c : Nat) (hc : c ∈ xs) : ∃ p ∈ pairs (x::xs), (p.1::p.2.1::p.2.2).Perm (x::xs) ∧ p.1 = x ∧ p.2.1 = c := by
      obtain ⟨p,hp,rfl,q⟩ := picks_ok hc
      refine ⟨(x,p.1,p.2),?_,q.cons x,rfl,rfl⟩
      simp only [pairs,List.mem_append,List.mem_map]
      exact Or.inl ⟨p,hp,rfl⟩
    rcases List.mem_cons.mp ha with rfl | ha2
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact absurd rfl hab
      · obtain ⟨p,h1,h2,h3,h4⟩ := first b hb
        exact ⟨p,h1,h2,Or.inl ⟨h3,h4⟩⟩
    · rcases List.mem_cons.mp hb with e | hb
      · subst e
        obtain ⟨p,h1,h2,h3,h4⟩ := first a ha2
        exact ⟨p,h1,h2,Or.inr ⟨h3,h4⟩⟩
      · obtain ⟨p,hp,q,e⟩ := ih ha2 hb
        refine ⟨(p.1,p.2.1,x::p.2.2),?_,?_,e⟩
        · simp only [pairs,List.mem_append,List.mem_map]
          exact Or.inr ⟨p,hp,rfl⟩
        · exact ((List.Perm.swap x p.2.1 p.2.2).cons p.1).trans ((List.Perm.swap x p.1 _).trans (q.cons x))
def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def beqL : List Nat → List Nat → Bool
  | [],[] => true
  | x::xs,y::ys => Nat.beq x y && beqL xs ys
  | _,_ => false
theorem beqL_ok {a b : List Nat} (h : beqL a b = true) : a = b := by
  induction a generalizing b with
  | nil => cases b with
    | nil => rfl
    | cons => simp [beqL] at h
  | cons x xs ih => cases b with
    | nil => simp [beqL] at h
    | cons y ys =>
      simp only [beqL,Bool.and_eq_true] at h
      rw [Nat.eq_of_beq_eq_true h.1,ih h.2]
def ins (z : Nat) : List Nat → List Nat
  | [] => [z]
  | x::xs => bif Nat.ble z x then z::x::xs else x :: ins z xs
theorem mem_ins {z v : Nat} {l : List Nat} : v ∈ ins z l ↔ v = z ∨ v ∈ l := by
  induction l with
  | nil => simp [ins]
  | cons x xs ih =>
    unfold ins
    cases Nat.ble z x
    · simp only [Bool.cond_false,List.mem_cons,ih]
      tauto
    · simp
def kidN (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  ins z (bif ka then ins a (bif kb then ins b rest else rest) else bif kb then ins b rest else rest)
theorem kid_fin (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidN rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset := by
  ext v
  cases ka <;> cases kb <;> simp [kidN,kidW,kept,mem_ins] <;> aesop
def keeps : List (Bool × Bool) := [(true,true),(true,false),(false,true),(false,false)]
def bl (b : Bool) : Nat := bif b then 1 else 0
def mkCut (u : Bool) (Z : List SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := Z.getD c.1 (0,0,[])
  (s.1,s.2.1,c.2.length,mkPool u (initPool s.1 s.2.2) c.2)
inductive RTree (α : Type)
  | empty
  | leaf (v : α)
  | node (l r : RTree α)
def RTree.get? {α : Type} : RTree α → Nat → Option α
  | .empty, _ => none
  | .leaf v, _ => some v
  | .node l r, i => bif Nat.beq (Nat.land i 1) 0 then l.get? (Nat.shiftRight i 1) else r.get? (Nat.shiftRight i 1)
def RTree.All {α : Type} (P : α → Prop) : RTree α → Prop
  | .empty => True
  | .leaf v => P v
  | .node l r => l.All P ∧ r.All P
theorem RTree.get_all {α : Type} {P : α → Prop} {t : RTree α} (h : t.All P) {i : Nat} {v : α}
    (hg : t.get? i = some v) : P v := by
  induction t generalizing i with
  | empty => cases hg
  | leaf x => cases hg; exact h
  | node l r ihl ihr =>
    unfold RTree.get? at hg
    cases hb : Nat.beq (Nat.land i 1) 0
    · rw [hb, Bool.cond_false] at hg; exact ihr h.2 hg
    · rw [hb, Bool.cond_true] at hg; exact ihl h.1 hg
def RTree.allB {α : Type} (p : α → Bool) : RTree α → Bool
  | .empty => true
  | .leaf v => p v
  | .node l r => l.allB p && r.allB p
theorem RTree.allB_ok {α : Type} {p : α → Bool} {t : RTree α} (h : t.allB p = true) :
    t.All (fun v => p v = true) := by
  induction t with
  | empty => trivial
  | leaf v => exact h
  | node l r ihl ihr =>
    simp only [RTree.allB, Bool.and_eq_true] at h
    exact ⟨ihl h.1, ihr h.2⟩
def RTree.map {α β : Type} (f : α → β) : RTree α → RTree β
  | .empty => .empty
  | .leaf v => .leaf (f v)
  | .node l r => .node (l.map f) (r.map f)
theorem RTree.all_map {α β : Type} {f : α → β} {P : α → Prop} {Q : β → Prop} {t : RTree α}
    (ht : t.All P) (hf : ∀ x, P x → Q (f x)) : (t.map f).All Q := by
  induction t with
  | empty => trivial
  | leaf v => exact hf v ht
  | node l r ihl ihr => exact ⟨ihl ht.1, ihr ht.2⟩
inductive BTree (α : Type)
  | leaf (xs : List α)
  | node (l r : BTree α)
def BTree.get {α : Type} : BTree α → Nat → List α
  | .leaf xs, _ => xs
  | .node l r, i => bif Nat.beq (Nat.land i 1) 0 then l.get (Nat.shiftRight i 1) else r.get (Nat.shiftRight i 1)
def h6Aux (acc : Nat) : List Nat → Nat
  | [] => Nat.land acc 63
  | x :: xs =>
    let v := Nat.land (Nat.xor (Nat.shiftRight x 29) (Nat.xor (Nat.shiftRight x 61) (Nat.xor (Nat.shiftRight x 97) (Nat.shiftRight x 117)))) 63
    h6Aux (Nat.land (Nat.xor (Nat.mul acc 3) v) 63) xs
def h6 (s : List Nat) : Nat := h6Aux 0 s
abbrev Tabs := Nat × Nat × RTree CutV × RTree (Nat × Nat) × RTree KwD
def Tabs.nc (t : Tabs) : Nat := t.1
def Tabs.ns (t : Tabs) : Nat := t.2.1
def Tabs.cuts (t : Tabs) : RTree CutV := t.2.2.1
def Tabs.seps (t : Tabs) : RTree (Nat × Nat) := t.2.2.2.1
def Tabs.kws (t : Tabs) : RTree KwD := t.2.2.2.2
abbrev StP := List Nat × List Nat
def hintOK (u : Bool) (k : Nat) (next : BTree StP) (t : Tabs) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.beq i 0 then
    let kid := kidN rest a b z ka kb
    (next.get (h6 kid)).any (fun p => beqL kid p.1)
  else bif Nat.blt (i - 1) t.ns then (match t.seps.get? (i - 1) with
    | some q => sepEval u rest a b z ka kb q
    | none => false)
  else bif Nat.blt (i - 1 - t.ns) t.nc then (match t.cuts.get? (i - 1 - t.ns) with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else (match t.kws.get? (i - 1 - t.ns - t.nc) with
    | some q => !u && Nat.beq (kidN rest a b z ka kb).length (k+1) && kwList (kidN rest a b z ka kb) q
    | none => false)
def kidOK (u : Bool) (k : Nat) (next : BTree StP) (t : Tabs) (rest : List Nat) (hints : List Nat)
    (a b z : Nat) (kk : Bool × Bool) : Bool :=
  Nat.blt k (Nat.add (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) 0) ||
  hints.any (hintOK u k next t rest a b z kk.1 kk.2)
def opsOf (u : Bool) : List Nat := bif u then [0,1,2,3] else [0,1]
def pairOK (u : Bool) (k : Nat) (next : BTree StP) (t : Tabs) (s : List Nat)
    (p : Nat × Nat × List Nat) (hints : List Nat) : Bool :=
  (opsOf u).all fun o =>
    let z := nb o p.1 p.2.1
    mem1 z s || Nat.beq z 0 || Nat.beq z full ||
      keeps.all (kidOK u k next t p.2.2 hints p.1 p.2.1 z)
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2^128)
  | x::y::l => Nat.blt x y && asc (y::l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2^128 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    cases l with
    | nil =>
      simp only [asc,Nat.blt_eq] at h
      simpa using h
    | cons y l =>
      simp only [asc,Bool.and_eq_true,Nat.blt_eq] at h
      obtain ⟨i1,i2⟩ := ih h.2
      have hy := List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨?_,i1⟩,?_⟩
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (by simp))
        · exact i2 v hv
theorem asc_nodup {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1,h2⟩ := asc_ok h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd,?_⟩
  refine nd.map_on ?_
  intro x hx y hy e
  exact W_inj (h2 x hx) (h2 y hy) e
def stOK (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : List Nat × List Nat) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  (pairs st.1).all (fun pr => pairOK u k next t st.1 pr st.2)
abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  t.cuts.All (CutP u R T) ∧ t.seps.All (fun q => sepOK T q = true) ∧ t.kws.All (fun q => kwOK T q = true)
theorem TabsP.c {u R T t} (h : TabsP u R T t) : t.cuts.All (CutP u R T) := h.1
theorem TabsP.s {u R T t} (h : TabsP u R T t) : t.seps.All (fun q => sepOK T q = true) := h.2.1
theorem TabsP.k {u R T t} (h : TabsP u R T t) : t.kws.All (fun q => kwOK T q = true) := h.2.2
theorem cutsGoodT {u R T} {Z : List SliceD} {C : RTree (Nat × List (Nat × Nat × Nat))}
    (hZ : ∀ s ∈ Z, SliceN u R T s)
    (hC : C.allB (fun c => Nat.blt c.1 Z.length) = true) : (C.map (mkCut u Z)).All (CutP u R T) := by
  refine RTree.all_map (RTree.allB_ok hC) ?_
  intro q hq
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using hq
  have hm : Z.getD q.1 (0,0,[]) ∈ Z := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
    exact List.getElem_mem hi
  obtain ⟨⟨f,roots,dom,base,nc,lo⟩,hv⟩ := hZ _ hm
  have ps : PS u f (roots.map observe) (initPool (Z.getD q.1 (0,0,[])).1 (Z.getD q.1 (0,0,[])).2.2) := by
    intro v hv'
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv'
    rw [rf_land dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank,b1,b2⟩ := mkPool_ok q.2 (Reach.start (u:=u) (roots:=roots.map observe)) ps
  refine ⟨f,roots,bank,dom,nc,?_,b2,lo⟩
  simpa [mkCut] using b1
def LevelNT (u : Bool) (T k : Nat) (D : BTree StP) : Prop :=
  ∀ b, ∀ p ∈ D.get b, Impossible u (W T) k ((p.1).map W).toFinset
theorem stStep {u R T E t k next st} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : LevelNT u T k next)
    (h : stOK u T t k next st = true) : Impossible u (W T) (k+1) (st.1.map W).toFinset := by
  have b := baseOK_ok hB
  simp only [stOK,Bool.and_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨ha,hT⟩,hz⟩ := h
  obtain ⟨nd,ndW⟩ := asc_nodup ha
  have lt := (asc_ok ha).2
  have hTm : W T ∉ st.1.map W := by
    intro hm
    obtain ⟨x,hx,e⟩ := List.mem_map.mp hm
    have := W_inj (lt x hx) b.lt e
    subst this
    have : mem1 x st.1 = true := List.any_eq_true.mpr ⟨x,hx,Nat.beq_refl x⟩
    rw [hT] at this
    exact Bool.noConfusion this
  apply enum_step ndW hTm
  intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
  obtain ⟨a,ham,rfl⟩ := List.mem_map.mp ha'
  obtain ⟨c,hcm,rfl⟩ := List.mem_map.mp hb'
  have hac : a ≠ c := fun h => hab (by rw [h])
  have inOps : ∀ {o : Nat}, allowed u o → o ∈ opsOf u := by
    intro o h
    cases u
    · rcases h with h | ⟨h,_⟩
      · have : o = 0 ∨ o = 1 := by omega
        simpa [opsOf] using this
      · exact Bool.noConfusion h
    · have : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases h with h | ⟨_,h⟩ <;> omega
      simpa [opsOf] using this
  have opk : ∀ {o : Nat}, allowed u o → opOK u o = true := by
    intro o h
    cases u
    · rcases h with h | ⟨h,_⟩
      · simpa only [opOK,Bool.false_or,Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  obtain ⟨p,hp,perm,ho⟩ := pairs_ok ham hcm hac
  have hx : pairOK u k next t st.1 p st.2 = true := List.all_eq_true.mp hz p hp
  have core : ∀ (o : Nat) (ja jb : Bool), allowed u o → W (nb o p.1 p.2.1) = bin d (W a) (W c) →
      (p.2.2.length + (bl ja + bl jb) ≤ k) →
      Impossible u (W T) k (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).toFinset := by
    intro o ja jb ho4 hW hl
    have hf := List.all_eq_true.mp hx o (inOps ho4)
    simp only [Bool.or_eq_true] at hf
    have pm (v : Nat) : v ∈ st.1 ↔ v = p.1 ∨ v = p.2.1 ∨ v ∈ p.2.2 := by
      rw [←perm.mem_iff]
      simp
    rcases hf with ((hf | hf) | hf) | hf
    · exfalso
      obtain ⟨y,hy,e⟩ := List.any_eq_true.mp hf
      apply fresh
      rw [←hW,←Nat.eq_of_beq_eq_true e]
      exact List.mem_map_of_mem hy
    · exfalso
      apply hprop.1
      rw [←hW,Nat.eq_of_beq_eq_true hf]
      rfl
    · exfalso
      apply hprop.2
      rw [←hW,Nat.eq_of_beq_eq_true hf]
      exact W_full
    have hk := List.all_eq_true.mp hf (ja,jb) (by cases ja <;> cases jb <;> simp [keeps])
    simp only [kidOK,Bool.or_eq_true] at hk
    have ndp : ((p.1::p.2.1::p.2.2).map W).Nodup := (perm.map W).nodup_iff.mpr ndW
    simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at ndp
    have nk : (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).Nodup := by
      have n1 := kept_nd jb (W p.2.1) _ ndp.2.2 ndp.2.1
      have n2 : W p.1 ∉ kept jb (W p.2.1) (p.2.2.map W) := by
        cases jb
        · exact ndp.1.2
        · simp only [kept,ite_true,List.mem_cons,not_or]
          exact ndp.1
      refine List.nodup_cons.mpr ⟨?_,kept_nd ja _ _ n1 n2⟩
      intro hm
      apply fresh
      rw [←hW]
      have sub : W (nb o p.1 p.2.1) ∈ (p.1::p.2.1::p.2.2).map W := by
        rcases mem_kept hm with h | h
        · rw [h]; simp
        · rcases mem_kept h with h | h
          · rw [h]; simp
          · simp [h]
      exact (perm.map W).mem_iff.mp sub
    rcases hk with hk | hk
    · exfalso
      rw [Nat.blt_eq] at hk
      have : k < p.2.2.length + (bl ja + bl jb) + 0 := hk
      omega
    · obtain ⟨i,_,hi⟩ := List.any_eq_true.mp hk
      unfold hintOK at hi
      have sub : ∀ x ∈ kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb, x < 2^128 := by
        intro x hx
        have hx' : x = nb o p.1 p.2.1 ∨ x ∈ st.1 := by
          unfold kidN at hx
          rw [mem_ins] at hx
          rcases hx with hx | hx
          · exact Or.inl hx
          · right
            rw [pm]
            cases ja <;> cases jb <;> simp only [Bool.cond_true,Bool.cond_false,mem_ins] at hx <;> tauto
        rcases hx' with rfl | hx'
        · have l1 : p.1 < 2^128 := lt _ ((pm _).mpr (Or.inl rfl))
          have l2 : p.2.1 < 2^128 := lt _ ((pm _).mpr (Or.inr (Or.inl rfl)))
          have la : Nat.land p.1 p.2.1 < 2^128 := Nat.lt_of_le_of_lt (Nat.and_le_left) l1
          unfold nb
          cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
            first | exact la | exact Nat.or_lt_two_pow l1 l2 | exact Nat.xor_lt_two_pow l1 la | exact Nat.xor_lt_two_pow l2 la
        · exact lt x hx'
      cases h0 : Nat.beq i 0
      · rw [h0,Bool.cond_false] at hi
        cases h1 : Nat.blt (i - 1) t.ns
        · rw [h1,Bool.cond_false] at hi
          cases h2 : Nat.blt (i - 1 - t.ns) t.nc
          · rw [h2,Bool.cond_false] at hi
            cases hg : t.kws.get? (i - 1 - t.ns - t.nc) with
            | none => rw [hg] at hi; exact Bool.noConfusion hi
            | some q =>
              rw [hg] at hi
              simp only [Bool.and_eq_true,Bool.not_eq_true'] at hi
              obtain ⟨⟨hu,hlen⟩,hkw⟩ := hi
              rw [←kid_fin]
              have sz := Nat.eq_of_beq_eq_true hlen
              have nd' : ((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map W).Nodup := by
                apply List.dedup_eq_self.mp
                apply (List.dedup_sublist _).eq_of_length
                have c1 : ((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map W).toFinset.card = (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).length := by
                  rw [kid_fin,List.toFinset_card_of_nodup nk]
                rw [List.card_toFinset] at c1
                rw [c1,List.length_map]
                have il : ∀ (z : Nat) (l : List Nat), (ins z l).length = l.length + 1 := by
                  intro z l
                  induction l with
                  | nil => rfl
                  | cons x xs ih =>
                    unfold ins
                    cases Nat.ble z x
                    · rw [Bool.cond_false,List.length_cons,ih,List.length_cons]
                    · rfl
                unfold kidN kidW
                cases ja <;> cases jb <;> simp [kept,il]
              subst hu
              exact kw_sound nd' sz sub q (RTree.get_all ht.k hg) hkw
          · rw [h2,Bool.cond_true] at hi
            cases hg : t.cuts.get? (i - 1 - t.ns) with
            | none => rw [hg] at hi; exact Bool.noConfusion hi
            | some c =>
              rw [hg] at hi
              exact cut_sound (RTree.get_all ht.c hg) (opk ho4) nk hi
        · rw [h1,Bool.cond_true] at hi
          cases hg : t.seps.get? (i - 1) with
          | none => rw [hg] at hi; exact Bool.noConfusion hi
          | some q =>
            rw [hg] at hi
            exact sep_sound (RTree.get_all ht.s hg) hi
      · rw [h0,Bool.cond_true] at hi
        obtain ⟨q, hq, e⟩ := List.any_eq_true.mp hi
        rw [←kid_fin, beqL_ok e]
        exact hn _ q hq
  have rp : (((st.1.map W).erase (W a)).erase (W c)).Perm (p.2.2.map W) := by
    have e : (W a :: W c :: p.2.2.map W).Perm (st.1.map W) := by
      rcases ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact perm.map W
      · exact (List.Perm.swap _ _ _).trans (perm.map W)
    have e1 := e.erase (W a)
    rw [List.erase_cons_head] at e1
    have e2 := e1.erase (W c)
    rw [List.erase_cons_head] at e2
    exact e2.symm
  have lenr : (((st.1.map W).erase (W a)).erase (W c)).length = p.2.2.length := by
    rw [rp.length_eq,List.length_map]
  have fits : p.2.2.length + (bl ka + bl kb) ≤ k := by
    have h := hlen
    unfold childTwo at h
    cases ka <;> cases kb <;> simp [kept,lenr] at h <;> simp [bl] <;> omega
  rw [Nat.add_sub_cancel]
  rcases ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have r := core d ka kb hd (W_nb _ _ _) fits
    have e : (childTwo (st.1.map W) (W p.1) (W p.2.1) d ka kb).toFinset = (kidW p.2.2 p.1 p.2.1 (nb d p.1 p.2.1) ka kb).toFinset := by
      unfold childTwo kidW
      rw [W_nb]
      ext v
      cases ka <;> cases kb <;> simp [kept,rp.mem_iff]
    rw [e]
    exact r
  · have hfl := flip_flip hd
    have r := core (flipOp d) kb ka hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) (by omega)
    have e : (childTwo (st.1.map W) (W p.2.1) (W p.1) d ka kb).toFinset = (kidW p.2.2 p.1 p.2.1 (nb (flipOp d) p.1 p.2.1) kb ka).toFinset := by
      unfold childTwo kidW
      rw [W_nb,bin_flip hd]
      ext v
      cases ka <;> cases kb <;> simp [kept,rp.mem_iff] <;> tauto
    rw [e]
    exact r
def bad2 (f : Nat → Bool) : List Nat → Option (List Nat)
  | [] => some []
  | x :: xs =>
    match bad2 f xs with
    | none => none
    | some bs =>
      bif f x then some bs
      else match bs with
        | [] => some [x]
        | [y] => some [x, y]
        | _ => none
theorem bad2_ok {f : Nat → Bool} {l bs : List Nat} (h : bad2 f l = some bs) :
    ∀ x ∈ l, x ∉ bs → f x = true := by
  induction l generalizing bs with
  | nil => intro x hx; cases hx
  | cons a xs ih =>
    unfold bad2 at h
    cases hb : bad2 f xs with
    | none => rw [hb] at h; cases h
    | some bs' =>
      rw [hb] at h; dsimp at h
      cases hfa : f a
      · rw [hfa, Bool.cond_false] at h
        cases bs' with
        | nil =>
          injection h with h; subst h; intro x hx hnx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact False.elim (hnx (by simp))
          · exact ih hb x hx (by simp)
        | cons y ys =>
          cases ys with
          | nil =>
            injection h with h; subst h; intro x hx hnx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact False.elim (hnx (by simp))
            · exact ih hb x hx (fun hxy => hnx (by simp at hxy ⊢; right; exact hxy))
          | cons _ _ => cases h
      · rw [hfa, Bool.cond_true] at h
        injection h with h; subst h; intro x hx hnx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hfa
        · exact ih hb x hx hnx
def allIn2 (a b : Nat) : List Nat → Bool
  | [] => true
  | x :: xs => (Nat.beq x a || Nat.beq x b) && allIn2 a b xs
theorem allIn2_ok {a b : Nat} {bs : List Nat} (h : allIn2 a b bs = true) :
    ∀ x ∈ bs, x = a ∨ x = b := by
  induction bs with
  | nil => intro x hx; cases hx
  | cons y ys ih =>
    simp only [allIn2, Bool.and_eq_true, Bool.or_eq_true] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1.imp Nat.eq_of_beq_eq_true Nat.eq_of_beq_eq_true
    · exact ih h.2 x hx
theorem not_mem1_ok {x : Nat} {l : List Nat} (h : !(mem1 x l) = true) : x ∉ l := by
  intro hm
  have : mem1 x l = true := List.any_eq_true.mpr ⟨x, hm, Nat.beq_refl x⟩
  rw [this] at h; exact Bool.noConfusion h
theorem sumc_perm {d : Nat} {l1 l2 : List Nat} (hp : l1.Perm l2) : sumc d l1 = sumc d l2 := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp only [sumc, ih]
  | swap x y l => simp only [sumc, Nat.add_eq]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
def splitHints (t : Tabs) : List Nat → Bool × List (Nat × Nat) × List CutV × List KwD
  | [] => (false, [], [], [])
  | i :: hs =>
    let r := splitHints t hs
    bif Nat.beq i 0 then (true, r.2.1, r.2.2.1, r.2.2.2)
    else bif Nat.blt (i - 1) t.ns then
      match t.seps.get? (i - 1) with
      | some q => (r.1, q :: r.2.1, r.2.2.1, r.2.2.2)
      | none => r
    else bif Nat.blt (i - 1 - t.ns) t.nc then
      match t.cuts.get? (i - 1 - t.ns) with
      | some c => (r.1, r.2.1, c :: r.2.2.1, r.2.2.2)
      | none => r
    else
      match t.kws.get? (i - 1 - t.ns - t.nc) with
      | some q => (r.1, r.2.1, r.2.2.1, q :: r.2.2.2)
      | none => r
theorem splitHints_ok {t : Tabs} {hs : List Nat} :
    ((splitHints t hs).1 = true → ∃ i ∈ hs, Nat.beq i 0 = true) ∧
    (∀ q ∈ (splitHints t hs).2.1, ∃ i ∈ hs, Nat.beq i 0 = false ∧ Nat.blt (i - 1) t.ns = true ∧ t.seps.get? (i - 1) = some q) ∧
    (∀ c ∈ (splitHints t hs).2.2.1, ∃ i ∈ hs, Nat.beq i 0 = false ∧ Nat.blt (i - 1) t.ns = false ∧ Nat.blt (i - 1 - t.ns) t.nc = true ∧ t.cuts.get? (i - 1 - t.ns) = some c) ∧
    (∀ q ∈ (splitHints t hs).2.2.2, ∃ i ∈ hs, Nat.beq i 0 = false ∧ Nat.blt (i - 1) t.ns = false ∧ Nat.blt (i - 1 - t.ns) t.nc = false ∧ t.kws.get? (i - 1 - t.ns - t.nc) = some q) := by
  induction hs with
  | nil => simp [splitHints]
  | cons i hs ih =>
    obtain ⟨h0, h1, h2, h3⟩ := ih
    have lift0 : (splitHints t hs).1 = true → ∃ j ∈ i :: hs, Nat.beq j 0 = true :=
      fun h => let ⟨j, hj, e⟩ := h0 h; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    have lift1 : ∀ q ∈ (splitHints t hs).2.1, ∃ j ∈ i :: hs, Nat.beq j 0 = false ∧ Nat.blt (j - 1) t.ns = true ∧ t.seps.get? (j - 1) = some q :=
      fun q hq => let ⟨j, hj, e⟩ := h1 q hq; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    have lift2 : ∀ c ∈ (splitHints t hs).2.2.1, ∃ j ∈ i :: hs, Nat.beq j 0 = false ∧ Nat.blt (j - 1) t.ns = false ∧ Nat.blt (j - 1 - t.ns) t.nc = true ∧ t.cuts.get? (j - 1 - t.ns) = some c :=
      fun c hc => let ⟨j, hj, e⟩ := h2 c hc; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    have lift3 : ∀ q ∈ (splitHints t hs).2.2.2, ∃ j ∈ i :: hs, Nat.beq j 0 = false ∧ Nat.blt (j - 1) t.ns = false ∧ Nat.blt (j - 1 - t.ns) t.nc = false ∧ t.kws.get? (j - 1 - t.ns - t.nc) = some q :=
      fun q hq => let ⟨j, hj, e⟩ := h3 q hq; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    unfold splitHints
    cases hi0 : Nat.beq i 0
    · simp only [Bool.cond_false]
      cases hi1 : Nat.blt (i - 1) t.ns
      · simp only [Bool.cond_false]
        cases hi2 : Nat.blt (i - 1 - t.ns) t.nc
        · simp only [Bool.cond_false]
          cases hg : t.kws.get? (i - 1 - t.ns - t.nc) with
          | none => exact ⟨lift0, lift1, lift2, lift3⟩
          | some q0 =>
            refine ⟨lift0, lift1, lift2, fun q hq => ?_⟩
            rcases List.mem_cons.mp hq with rfl | hq
            · exact ⟨i, List.mem_cons_self .., hi0, hi1, hi2, hg⟩
            · exact lift3 q hq
        · simp only [Bool.cond_true]
          cases hg : t.cuts.get? (i - 1 - t.ns) with
          | none => exact ⟨lift0, lift1, lift2, lift3⟩
          | some c0 =>
            refine ⟨lift0, lift1, fun c hc => ?_, lift3⟩
            rcases List.mem_cons.mp hc with rfl | hc
            · exact ⟨i, List.mem_cons_self .., hi0, hi1, hi2, hg⟩
            · exact lift2 c hc
      · simp only [Bool.cond_true]
        cases hg : t.seps.get? (i - 1) with
        | none => exact ⟨lift0, lift1, lift2, lift3⟩
        | some q0 =>
          refine ⟨lift0, fun q hq => ?_, lift2, lift3⟩
          rcases List.mem_cons.mp hq with rfl | hq
          · exact ⟨i, List.mem_cons_self .., hi0, hi1, hg⟩
          · exact lift1 q hq
    · simp only [Bool.cond_true]
      exact ⟨fun _ => ⟨i, List.mem_cons_self .., hi0⟩, lift1, lift2, lift3⟩
abbrev SepS := (Nat × Nat) × List Nat
abbrev CutS := Nat × Nat × Nat × List Nat × List Nat × Nat
abbrev SepP := (Nat × Nat) × Bool × Bool
abbrev CutP0 := Nat × Nat × Nat × List Nat × Nat × Nat × Bool × Bool
def mkSepsS (u : Bool) (s : List Nat) (ss : List (Nat × Nat)) : List SepS :=
  ss.filterMap fun q => match bad2 (same u q) s with | some bs => some (q, bs) | none => none
def mkCutsS (u : Bool) (k : Nat) (s : List Nat) (cs : List CutV) : List CutS :=
  let sLen1 := Nat.add s.length 1
  cs.filterMap fun c => match c with
    | (d, L, pr, P) =>
      bif Nat.blt (Nat.add k pr) (Nat.add L sLen1) then
        match bad2 (av u d P) s with | some bs => some (d, L, pr, P, bs, sumc d s) | none => none
      else none
def mkSepsP (a b : Nat) (sepsS : List SepS) : List SepP :=
  sepsS.filterMap fun q => bif allIn2 a b q.2 then some (q.1, !(mem1 a q.2), !(mem1 b q.2)) else none
def mkCutsP (k a b : Nat) (cutsS : List CutS) : List CutP0 :=
  cutsS.filterMap fun c => match c with
    | (d, L, pr, P, bs, tot) =>
      bif allIn2 a b bs then some (d, Nat.add k pr, Nat.add L tot, P, cn d a, cn d b, !(mem1 a bs), !(mem1 b bs)) else none
def mkSepsZ (u : Bool) (z : Nat) (sepsP : List SepP) : List (Bool × Bool) :=
  sepsP.filterMap fun q => bif same u q.1 z then some q.2 else none
def mkCutsZ (u : Bool) (z : Nat) (cutsP : List CutP0) : List (Nat × Nat × Nat × Nat × Bool × Bool × Bool) :=
  cutsP.filterMap fun c => match c with
    | (d, kp, lt, P, ca, cb, ava, avb) =>
      let ltz := Nat.add lt (cn d z)
      bif Nat.blt kp ltz then
        let avz := av u d P z
        bif avz || (ava && avb) then some (kp, ltz, ca, cb, ava, avb, avz) else none
      else none
def pairOKF (u : Bool) (k : Nat) (next : BTree StP) (un : Bool) (sepsS : List SepS) (cutsS : List CutS)
    (kws : List KwD) (s : List Nat) (p : Nat × Nat × List Nat) : Bool :=
  let a := p.1; let b := p.2.1; let rest := p.2.2
  let sepsP := mkSepsP a b sepsS
  let cutsP := mkCutsP k a b cutsS
  (opsOf u).all fun o =>
    let z := nb o a b
    mem1 z s || Nat.beq z 0 || Nat.beq z full ||
      let sepsZ := mkSepsZ u z sepsP
      sepsZ.any (fun q => q.1 && q.2) ||
        let remK := keeps.filter fun kk =>
          !(Nat.blt k (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) ||
            sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2)))
        remK.isEmpty ||
          let cutsZ := mkCutsZ u z cutsP
          remK.all fun kk =>
            cutsZ.any (fun c => match c with
              | (kp, ltz, ca, cb, ava, avb, avz) =>
                (!kk.1 || ava) && (!kk.2 || avb) &&
                Nat.blt (Nat.add (bif avz then kp else Nat.add kp 1)
                  (Nat.add (bif kk.1 then 0 else ca) (bif kk.2 then 0 else cb))) ltz) ||
            (un && (let kid := kidN rest a b z kk.1 kk.2; (next.get (h6 kid)).any (fun q => beqL kid q.1))) ||
            (!u && !kws.isEmpty && (let kid := kidN rest a b z kk.1 kk.2; Nat.beq kid.length (Nat.add k 1) && kws.any (kwList kid)))
def stOKF (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : StP) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  let sh := splitHints t st.2
  (pairs st.1).all (pairOKF u k next sh.1 (mkSepsS u st.1 sh.2.1) (mkCutsS u k st.1 sh.2.2.1) sh.2.2.2 st.1)
theorem pairs_perm : ∀ (l : List Nat), ∀ q ∈ pairs l, (q.1 :: q.2.1 :: q.2.2).Perm l
  | [], _, hq => by cases hq
  | x :: xs, q, hq => by
    simp only [pairs, List.mem_append, List.mem_map] at hq
    rcases hq with ⟨⟨y, r⟩, hy, rfl⟩ | ⟨⟨a, b, r⟩, hab, rfl⟩
    · have hp1 : ∀ (m : List Nat), ∀ pr ∈ picks m, (pr.1 :: pr.2).Perm m := by
        intro m; induction m with
        | nil => intro pr hpr; cases hpr
        | cons z zs ihz =>
          intro pr hpr; simp only [picks, List.mem_cons, List.mem_map] at hpr
          rcases hpr with rfl | ⟨⟨w, rw_⟩, hw, rfl⟩
          · exact List.Perm.refl _
          · exact (List.Perm.swap _ _ _).trans ((ihz _ hw).cons z)
      exact (hp1 xs _ hy).cons x
    · have h1 := (pairs_perm xs (a, b, r) hab).cons x
      exact ((List.Perm.swap x b r).cons a).trans ((List.Perm.swap x a (b :: r)).trans h1)
theorem stOKF_sound {u T t k next st} (h : stOKF u T t k next st = true) :
    stOK u T t k next st = true := by
  unfold stOKF at h; simp only [Bool.and_eq_true] at h
  obtain ⟨⟨ha, hT⟩, hpairs⟩ := h
  unfold stOK; simp only [Bool.and_eq_true, ha, hT, true_and]
  obtain ⟨nd, _⟩ := asc_nodup ha
  obtain ⟨hsh0, hsh1, hsh2, hsh3⟩ := splitHints_ok (t := t) (hs := st.2)
  rw [List.all_eq_true]; intro p hp
  have hpf := List.all_eq_true.mp hpairs p hp
  have hperm : (p.1 :: p.2.1 :: p.2.2).Perm st.1 := pairs_perm st.1 p hp
  have hndp : (p.1 :: p.2.1 :: p.2.2).Nodup := hperm.nodup_iff.mpr nd
  simp only [List.nodup_cons, List.mem_cons, not_or] at hndp
  have hlen : p.2.2.length + 2 = st.1.length := by have := hperm.length_eq; simp at this; omega
  unfold pairOK; unfold pairOKF at hpf; rw [List.all_eq_true] at hpf ⊢
  intro o ho; have hfo := hpf o ho; simp only [Bool.or_eq_true] at hfo ⊢
  rcases hfo with ((hz | h0) | hf) | hrest
  · exact Or.inl (Or.inl (Or.inl hz))
  · exact Or.inl (Or.inl (Or.inr h0))
  · exact Or.inl (Or.inr hf)
  · right; rw [List.all_eq_true]; intro kk hkk; simp only [kidOK, Bool.or_eq_true]
    cases hbud : Nat.blt k (Nat.add p.2.2.length (Nat.add (bl kk.1) (bl kk.2)))
    · right
      let sepsZ := mkSepsZ u (nb o p.1 p.2.1) (mkSepsP p.1 p.2.1 (mkSepsS u st.1 (splitHints t st.2).2.1))
      have sep_hit : ∀ qr ∈ sepsZ, (!kk.1 || qr.1) && (!kk.2 || qr.2) = true →
          st.2.any (hintOK u k next t p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) kk.1 kk.2) = true := by
        intro qr hqr hqok
        simp only [sepsZ, mkSepsZ, mkSepsP, mkSepsS, List.mem_filterMap] at hqr
        obtain ⟨⟨q0, sa, sb⟩, ⟨⟨q1, bs⟩, ⟨q2, hq2, hbad⟩, hall⟩, hsz⟩ := hqr
        cases hbd : bad2 (same u q2) st.1 with
        | none => rw [hbd] at hbad; cases hbad
        | some bs' =>
          rw [hbd] at hbad; cases hbad
          cases ha2 : allIn2 p.1 p.2.1 bs with
          | false => rw [ha2, Bool.cond_false] at hall; cases hall
          | true =>
            rw [ha2, Bool.cond_true] at hall; cases hall
            cases hsz' : same u q1 (nb o p.1 p.2.1) with
            | false => rw [hsz', Bool.cond_false] at hsz; cases hsz
            | true =>
              rw [hsz', Bool.cond_true] at hsz; cases hsz
              obtain ⟨i, hi, hi0, hi1, hg⟩ := hsh1 q1 hq2
              rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
              simp only [hintOK, hi0, Bool.cond_false, hi1, Bool.cond_true, hg, sepEval, hsz', true_and, Bool.and_eq_true]
              simp only [Bool.and_eq_true] at hqok
              refine ⟨⟨?_, ?_⟩, ?_⟩
              · cases hkk1 : kk.1
                · rfl
                · rw [hkk1] at hqok
                  have h1 : !(mem1 p.1 bs) = true := by simpa using hqok.1
                  simpa using bad2_ok hbd p.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h1)
              · cases hkk2 : kk.2
                · rfl
                · rw [hkk2] at hqok
                  have h2 : !(mem1 p.2.1 bs) = true := by simpa using hqok.2
                  simpa using bad2_ok hbd p.2.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h2)
              · rw [List.all_eq_true]; intro x hx
                apply bad2_ok hbd x (hperm.mem_iff.mp (by simp [hx]))
                intro hxb; rcases allIn2_ok ha2 x hxb with rfl | rfl
                · exact hndp.1.2 hx
                · exact hndp.2.1 hx
      rcases hrest with hsepsAll | hrest
      · obtain ⟨qr, hqr, hqok⟩ := List.any_eq_true.mp hsepsAll
        simp only [Bool.and_eq_true] at hqok
        exact sep_hit qr hqr (by simp [hqok.1, hqok.2])
      · cases hseps1 : sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2))
        · have hmemRem : kk ∈ keeps.filter (fun kk =>
              !(Nat.blt k (Nat.add p.2.2.length (Nat.add (bl kk.1) (bl kk.2))) ||
                sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2)))) := by
            rw [List.mem_filter]; refine ⟨hkk, ?_⟩; simp only [hbud, Bool.false_or, hseps1, Bool.not_false]
          rcases hrest with hempty | hallRem
          · rw [List.isEmpty_iff] at hempty; rw [hempty] at hmemRem; cases hmemRem
          · have hkk_ok := List.all_eq_true.mp hallRem kk hmemRem
            simp only [Bool.or_eq_true] at hkk_ok
            rcases hkk_ok with (hcut | hnext) | hkw
            · obtain ⟨cz, hcz, hczok⟩ := List.any_eq_true.mp hcut
              simp only [mkCutsZ, mkCutsP, mkCutsS, List.mem_filterMap] at hcz
              obtain ⟨⟨d, kp, lt, P, ca, cb, ava, avb⟩, ⟨⟨d1, L, pr, P1, bs, tot⟩, ⟨⟨d2, L2, pr2, P2⟩, hc2, hbad⟩, hall⟩, hczm⟩ := hcz
              cases hlt0 : Nat.blt (Nat.add k pr2) (Nat.add L2 (Nat.add st.1.length 1)) with
              | false => rw [hlt0, Bool.cond_false] at hbad; cases hbad
              | true =>
                rw [hlt0, Bool.cond_true] at hbad
                cases hbd : bad2 (av u d2 P2) st.1 with
                | none => rw [hbd] at hbad; cases hbad
                | some bs' =>
                  rw [hbd] at hbad; cases hbad
                  cases ha2 : allIn2 p.1 p.2.1 bs with
                  | false => rw [ha2, Bool.cond_false] at hall; cases hall
                  | true =>
                    rw [ha2, Bool.cond_true] at hall; cases hall
                    cases hlt1 : Nat.blt (Nat.add k pr2) (Nat.add (Nat.add L2 (sumc d2 st.1)) (cn d2 (nb o p.1 p.2.1))) with
                    | false => rw [hlt1, Bool.cond_false] at hczm; cases hczm
                    | true =>
                      rw [hlt1, Bool.cond_true] at hczm
                      cases hav0 : av u d2 P2 (nb o p.1 p.2.1) || (!(mem1 p.1 bs) && !(mem1 p.2.1 bs)) with
                      | false => rw [hav0, Bool.cond_false] at hczm; cases hczm
                      | true =>
                        rw [hav0, Bool.cond_true] at hczm; cases hczm
                        obtain ⟨i, hi, hi0, hi1, hi2, hg⟩ := hsh2 (d2, L2, pr2, P2) hc2
                        rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
                        simp only [hintOK, hi0, Bool.cond_false, hi1, Bool.cond_false, hi2, Bool.cond_true, hg, cutEval, Bool.and_eq_true]
                        have hsum : sumc d2 st.1 = cn d2 p.1 + cn d2 p.2.1 + sumc d2 p.2.2 := by
                          rw [←sumc_perm hperm]; simp only [sumc, Nat.add_eq]; omega
                        have hrest_av : p.2.2.all (av u d2 P2) = true := by
                          rw [List.all_eq_true]; intro x hx
                          apply bad2_ok hbd x (hperm.mem_iff.mp (by simp [hx]))
                          intro hxb; rcases allIn2_ok ha2 x hxb with rfl | rfl
                          · exact hndp.1.2 hx
                          · exact hndp.2.1 hx
                        simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.add_eq] at hczok hlt0
                        have hka : keepB u d2 P2 kk.1 p.1 = true := by
                          cases hkk1 : kk.1
                          · rfl
                          · rw [hkk1] at hczok
                            have h1 : !(mem1 p.1 bs) = true := by simpa using hczok.1.1
                            simpa [keepB] using bad2_ok hbd p.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h1)
                        have hkb : keepB u d2 P2 kk.2 p.2.1 = true := by
                          cases hkk2 : kk.2
                          · rfl
                          · rw [hkk2] at hczok
                            have h2 : !(mem1 p.2.1 bs) = true := by simpa using hczok.1.2
                            simpa [keepB] using bad2_ok hbd p.2.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h2)
                        have hsc : (bif av u d2 P2 (nb o p.1 p.2.1) then k + pr2 else k + pr2 + 1) <
                            L2 + ((sumc d2 p.2.2 + cn d2 (nb o p.1 p.2.1)) + (keepC d2 kk.1 p.1 + keepC d2 kk.2 p.2.1)) := by
                          have h1 := hczok.2
                          cases hkk1 : kk.1 <;> cases hkk2 : kk.2 <;> simp only [hkk1, hkk2, keepC, Bool.cond_true, Bool.cond_false] at h1 ⊢ <;> omega
                        refine ⟨?_, ⟨⟨⟨⟨?_, ?_⟩, hka⟩, hkb⟩, hrest_av⟩⟩
                        · rw [Nat.blt_eq]; simp only [Nat.add_eq]; omega
                        · rw [Nat.blt_eq]; simp only [Nat.add_eq]
                          cases havz : av u d2 P2 (nb o p.1 p.2.1) <;> simp only [havz, Bool.cond_true, Bool.cond_false] at hsc <;> omega
                        · cases havz : av u d2 P2 (nb o p.1 p.2.1)
                          · rw [havz, Bool.false_or, Bool.and_eq_true] at hav0
                            simp only [havz, Bool.cond_false, Bool.and_eq_true, Nat.blt_eq, Nat.add_eq] at hsc ⊢
                            exact ⟨⟨hsc, bad2_ok hbd p.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok hav0.1)⟩,
                              bad2_ok hbd p.2.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok hav0.2)⟩
                          · rfl
            · simp only [Bool.and_eq_true] at hnext
              obtain ⟨i, hi, hi0⟩ := hsh0 hnext.1
              rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
              simp only [hintOK, hi0, Bool.cond_true]; exact hnext.2
            · simp only [Bool.and_eq_true] at hkw
              obtain ⟨q, hq, hqok⟩ := List.any_eq_true.mp hkw.2.2
              obtain ⟨i, hi, hi0, hi1, hi2, hg⟩ := hsh3 q hq
              rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
              simp only [hintOK, hi0, Bool.cond_false, hi1, Bool.cond_false, hi2, Bool.cond_false, hg, Bool.and_eq_true]
              exact ⟨⟨hkw.1.1, hkw.2.1⟩, hqok⟩
        · obtain ⟨qr, hqr, hqok⟩ := List.any_eq_true.mp hseps1
          exact sep_hit qr hqr hqok
    · exact Or.inl (by simpa [Nat.add_zero] using hbud)
def stK {α : Type} (n : Nat) (f : Nat → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun m _ => f m) (Nat.succ n)
theorem stK_eq {α : Type} (n : Nat) (f : Nat → α) : stK n f = f n := by
  cases n <;> rfl
def avF (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  stK (Nat.land v d) fun m =>
    Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool)
          (P.any (Nat.beq m))
          (stK (Nat.xor d m) fun dm => P.any (fun x => Nat.beq x m || Nat.beq x dm)) u)
        true (Nat.beq m d))
      true (Nat.beq m 0)
theorem avF_eq (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : avF u d P v = av u d P v := by
  unfold avF av
  dsimp only
  simp only [stK_eq]
  cases h0 : Nat.beq (Nat.land v d) 0 <;> cases hd : Nat.beq (Nat.land v d) d <;> cases u <;> simp [h0, hd]
def cnF (d v : Nat) : Nat :=
  stK (Nat.land v d) fun m =>
    Bool.rec (motive := fun _ => Nat)
      (Bool.rec (motive := fun _ => Nat) 0 1 (Nat.beq m d))
      1 (Nat.beq m 0)
theorem cnF_eq (d v : Nat) : cnF d v = cn d v := by
  unfold cnF cn
  dsimp only
  simp only [stK_eq]
  cases h0 : Nat.beq (Nat.land v d) 0 <;> cases hd : Nat.beq (Nat.land v d) d <;> simp [h0, hd]
def btreeGetF {α : Type} : BTree α → Nat → List α
  | .leaf xs, _ => xs
  | .node l r, i => stK i fun i =>
    Bool.rec (motive := fun _ => List α)
      (btreeGetF r (Nat.shiftRight i 1))
      (btreeGetF l (Nat.shiftRight i 1))
      (Nat.beq (Nat.land i 1) 0)
theorem btreeGetF_eq {α : Type} (t : BTree α) (i : Nat) : btreeGetF t i = t.get i := by
  induction t generalizing i with
  | leaf xs => rfl
  | node l r ihl ihr =>
    unfold btreeGetF BTree.get
    rw [stK_eq]
    cases Nat.beq (Nat.land i 1) 0 <;> simp [ihl, ihr]
def h6AuxF (acc : Nat) : List Nat → Nat
  | [] => Nat.land acc 63
  | x :: xs =>
    stK (Nat.land (Nat.xor (Nat.mul acc 3)
      (Nat.land (Nat.xor (Nat.shiftRight x 29) (Nat.xor (Nat.shiftRight x 61)
        (Nat.xor (Nat.shiftRight x 97) (Nat.shiftRight x 117)))) 63)) 63) fun acc' =>
      h6AuxF acc' xs
theorem h6AuxF_eq (acc : Nat) (l : List Nat) : h6AuxF acc l = h6Aux acc l := by
  induction l generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    unfold h6AuxF h6Aux
    rw [stK_eq]
    exact ih _
def sumcF (d : Nat) : List Nat → Nat
  | [] => 0
  | v :: l => Nat.add (cnF d v) (sumcF d l)
theorem sumcF_eq (d : Nat) (l : List Nat) : sumcF d l = sumc d l := by
  induction l with
  | nil => rfl
  | cons v l ih => simp [sumcF, sumc, cnF_eq, ih]
def mkCutsSF (u : Bool) (k : Nat) (s : List Nat) (cs : List CutV) : List CutS :=
  let sLen1 := Nat.add s.length 1
  cs.filterMap fun c => match c with
    | (d, L, pr, P) =>
      Bool.rec (motive := fun _ => Option CutS) none
        (match bad2 (avF u d P) s with | some bs => some (d, L, pr, P, bs, sumcF d s) | none => none)
        (Nat.blt (Nat.add k pr) (Nat.add L sLen1))
theorem mkCutsSF_eq (u : Bool) (k : Nat) (s : List Nat) (cs : List CutV) :
    mkCutsSF u k s cs = mkCutsS u k s cs := by
  unfold mkCutsSF mkCutsS
  dsimp only
  congr 1; funext c
  rcases c with ⟨d, L, pr, P⟩
  have hav : avF u d P = av u d P := funext (avF_eq u d P)
  cases h : Nat.blt (Nat.add k pr) (Nat.add L (Nat.add s.length 1)) <;> simp [h, hav, sumcF_eq]
def mkCutsPF (k a b : Nat) (cutsS : List CutS) : List CutP0 :=
  cutsS.filterMap fun c => match c with
    | (d, L, pr, P, bs, tot) =>
      Bool.rec (motive := fun _ => Option CutP0) none
        (some (d, Nat.add k pr, Nat.add L tot, P, cnF d a, cnF d b, !(mem1 a bs), !(mem1 b bs)))
        (allIn2 a b bs)
theorem mkCutsPF_eq (k a b : Nat) (cutsS : List CutS) :
    mkCutsPF k a b cutsS = mkCutsP k a b cutsS := by
  unfold mkCutsPF mkCutsP
  congr 1; funext c
  rcases c with ⟨d, L, pr, P, bs, tot⟩
  cases h : allIn2 a b bs <;> simp [h, cnF_eq]
def mkCutsZF (u : Bool) (z : Nat) (cutsP : List CutP0) : List (Nat × Nat × Nat × Nat × Bool × Bool × Bool) :=
  cutsP.filterMap fun c => match c with
    | (d, kp, lt, P, ca, cb, ava, avb) =>
      stK (Nat.add lt (cnF d z)) fun ltz =>
        Bool.rec (motive := fun _ => Option (Nat × Nat × Nat × Nat × Bool × Bool × Bool)) none
          (let avz := avF u d P z
           Bool.rec (motive := fun _ => Option (Nat × Nat × Nat × Nat × Bool × Bool × Bool)) none
             (some (kp, ltz, ca, cb, ava, avb, avz)) (avz || (ava && avb)))
          (Nat.blt kp ltz)
theorem mkCutsZF_eq (u : Bool) (z : Nat) (cutsP : List CutP0) :
    mkCutsZF u z cutsP = mkCutsZ u z cutsP := by
  unfold mkCutsZF mkCutsZ
  congr 1; funext c
  rcases c with ⟨d, kp, lt, P, ca, cb, ava, avb⟩
  dsimp only
  simp only [stK_eq, cnF_eq, avF_eq]
  cases Nat.blt kp (Nat.add lt (cn d z))
  · rfl
  · cases av u d P z <;> cases ava <;> cases avb <;> rfl
def pairOKK (u : Bool) (k : Nat) (next : BTree StP) (un : Bool) (sepsS : List SepS) (cutsS : List CutS)
    (kws : List KwD) (s : List Nat) (p : Nat × Nat × List Nat) : Bool :=
  let a := p.1; let b := p.2.1; let rest := p.2.2
  let sepsP := mkSepsP a b sepsS
  let cutsP := mkCutsPF k a b cutsS
  (opsOf u).all fun o =>
    stK (nb o a b) fun z =>
      mem1 z s || Nat.beq z 0 || Nat.beq z full ||
        let sepsZ := mkSepsZ u z sepsP
        sepsZ.any (fun q => q.1 && q.2) ||
          let remK := keeps.filter fun kk =>
            !(Nat.blt k (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) ||
              sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2)))
          remK.isEmpty ||
            let cutsZ := mkCutsZF u z cutsP
            remK.all fun kk =>
              cutsZ.any (fun c => match c with
                | (kp, ltz, ca, cb, ava, avb, avz) =>
                  (!kk.1 || ava) && (!kk.2 || avb) &&
                  Nat.blt (Nat.add (bif avz then kp else Nat.add kp 1)
                    (Nat.add (bif kk.1 then 0 else ca) (bif kk.2 then 0 else cb))) ltz) ||
              (let kid := kidN rest a b z kk.1 kk.2
               (un && stK (h6AuxF 0 kid) fun hk => (btreeGetF next hk).any (fun q => beqL kid q.1)) ||
               (!u && !kws.isEmpty && (Nat.beq kid.length (Nat.add k 1) && kws.any (kwList kid))))
theorem pairOKK_eq (u : Bool) (k : Nat) (next : BTree StP) (un : Bool) (sepsS : List SepS) (cutsS : List CutS)
    (kws : List KwD) (s : List Nat) (p : Nat × Nat × List Nat) :
    pairOKK u k next un sepsS cutsS kws s p = pairOKF u k next un sepsS cutsS kws s p := by
  unfold pairOKK pairOKF
  dsimp only
  simp only [mkCutsPF_eq]
  congr 1; funext o
  simp only [stK_eq, mkCutsZF_eq, h6AuxF_eq, btreeGetF_eq, h6, Bool.or_assoc]
def stOKK (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : StP) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  let sh := splitHints t st.2
  (pairs st.1).all (pairOKK u k next sh.1 (mkSepsS u st.1 sh.2.1) (mkCutsSF u k st.1 sh.2.2.1) sh.2.2.2 st.1)
theorem stOKK_eq (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : StP) :
    stOKK u T t k next st = stOKF u T t k next st := by
  unfold stOKK stOKF
  simp only [mkCutsSF_eq]
  congr 1; congr 1; funext p
  exact pairOKK_eq ..
def stOKP (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (p : StP) : Bool :=
  stOKK u T t k next p
def levelOKP (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (D : List StP) : Bool :=
  D.all (stOKP u T t k next)
theorem levelLeaf {u R T E t k next xs} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hI : LevelNT u T k next) (h : levelOKP u T t k next xs = true) :
    LevelNT u T (k+1) (.leaf xs) := by
  intro _ p hp
  exact stStep hB ht hI (stOKF_sound (stOKK_eq u T t k next p ▸ List.all_eq_true.mp h p hp))
theorem levelEmpty {u T k} : LevelNT u T k (.leaf []) := by
  intro _ _ hp; cases hp
theorem levelNode {u T k l r} (hl : LevelNT u T k l) (hr : LevelNT u T k r) :
    LevelNT u T k (.node l r) := by
  intro b p hp
  unfold BTree.get at hp
  cases hb : Nat.beq (Nat.land b 1) 0
  · rw [hb, Bool.cond_false] at hp; exact hr _ p hp
  · rw [hb, Bool.cond_true] at hp; exact hl _ p hp
theorem lowSearchT {u R T E K D} (hB : baseOK T R E = true) (hI : LevelNT u T K D)
    (b : Nat) (h : (D.get b).any (fun p => beqL (R.map xN) (p.1)) = true) : LowN u R T (K+1) := by
  apply lowOf hB
  obtain ⟨q, hq, e⟩ := List.any_eq_true.mp h
  have := hI b q hq
  rw [←beqL_ok e] at this
  simpa only [rootsW,List.map_map,Function.comp_def] using this
def wiresLe (r s : Row) (w : List Sig) : Prop :=
  ∀ i, bit r (w.getD i zero) = true → bit s (w.getD i zero) = true
theorem mono_step {r s : Row} {w : List Sig} {g : Gate}
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hnot : isNot g = false) (hle : wiresLe r s w) :
    wiresLe r s (w ++ [gv w g]) := by
  have hv : bit r (gv w g) = true → bit s (gv w g) = true := by
    obtain ⟨o, l⟩ := g
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl
    · clear hnot
      induction l with
      | nil => simp [gv, bit_one]
      | cons a l ih =>
        change bit r (prime false _ _) = true → bit s (prime false _ _) = true
        simp only [bit_prime, Bool.false_eq_true, ite_false, Bool.and_eq_true]
        exact fun ⟨h1, h2⟩ => ⟨hle a h1, ih h2⟩
    · clear hnot
      induction l with
      | nil => simp [gv, bit_zero]
      | cons a l ih =>
        change bit r (prime true _ _) = true → bit s (prime true _ _) = true
        simp only [bit_prime, ite_true, Bool.or_eq_true]
        exact fun h => h.elim (fun h1 => Or.inl (hle a h1)) (fun h2 => Or.inr (ih h2))
    · simp [isNot] at hnot
  intro i
  simp only [List.getD_eq_getElem?_getD]
  by_cases hi : i < w.length
  · rw [List.getElem?_append_left hi]
    simpa only [List.getD_eq_getElem?_getD] using hle i
  · by_cases heq : i = w.length
    · subst heq
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      simpa using hv
    · rw [List.getElem?_eq_none (by simp; omega)]
      simp [bit_zero]
theorem mono_exec {r s : Row} (gs : List Gate) (w : List Sig)
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hnot : ∀ g ∈ gs, isNot g = false) (hle : wiresLe r s w) :
    wiresLe r s (execute gs w) := by
  induction gs generalizing w with
  | nil => exact hle
  | cons g gs ih =>
    exact ih (w ++ [gv w g])
      (fun a ha => hleg a (by simp [ha]))
      (fun a ha => hnot a (by simp [ha]))
      (mono_step (hleg g (by simp)) (hnot g (by simp)) hle)
theorem execute_append (gs1 gs2 : List Gate) (w : List Sig) :
    execute (gs1 ++ gs2) w = execute gs2 (execute gs1 w) :=
  List.foldl_append ..
theorem split_one_not (gs : List Gate) (h1 : gs.countP isNot = 1) :
    ∃ gs1 g gs2, gs = gs1 ++ g :: gs2 ∧ isNot g = true ∧
      (∀ x ∈ gs1, isNot x = false) ∧ (∀ x ∈ gs2, isNot x = false) := by
  induction gs with
  | nil => simp at h1
  | cons x xs ih =>
    rw [List.countP_cons] at h1
    cases hx : isNot x
    · simp only [hx, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h1
      obtain ⟨gs1, g, gs2, rfl, hg, h1', h2'⟩ := ih h1
      exact ⟨x :: gs1, g, gs2, rfl, hg, fun a ha => by rcases List.mem_cons.mp ha with rfl | ha; exact hx; exact h1' a ha, h2'⟩
    · simp only [hx, ↓reduceIte] at h1
      have h0 : xs.countP isNot = 0 := by omega
      have hall : ∀ y ∈ xs, isNot y = false := by
        intro y hy
        cases hy' : isNot y
        · rfl
        · have : 0 < xs.countP isNot := List.countP_pos_iff.mpr ⟨y, hy, hy'⟩
          omega
      exact ⟨[], x, xs, rfl, hx, by simp, hall⟩
theorem wiresLe_append_not {r s : Row} {w : List Sig} {h : Sig}
    (hle : wiresLe r s w) (hn : bit r (neg h) = true → bit s (neg h) = true) :
    wiresLe r s (w ++ [neg h]) := by
  intro i
  simp only [List.getD_eq_getElem?_getD]
  by_cases hi : i < w.length
  · rw [List.getElem?_append_left hi]
    simpa only [List.getD_eq_getElem?_getD] using hle i
  · by_cases heq : i = w.length
    · subst heq
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      simpa using hn
    · rw [List.getElem?_eq_none (by simp; omega)]
      simp [bit_zero]
theorem one_not_collapse {gs : List Gate} {w0 : List Sig} {outIdx : Nat} {T : Sig}
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (h1 : gs.countP isNot = 1)
    (h0r : ∀ r : Row, wiresLe ⟨0, by omega⟩ r w0)
    (hr1 : ∀ r : Row, wiresLe r ⟨127, by omega⟩ w0)
    (hT0 : bit ⟨0, by omega⟩ T = true) (hT1 : bit ⟨127, by omega⟩ T = false)
    (hout : (execute gs w0).getD outIdx zero = T) :
    ∃ gs1, gs1.length < gs.length ∧
      (∀ g ∈ gs1, g ∈ gs) ∧
      (∀ g ∈ gs1, isNot g = false) ∧
      (∃ i, (execute gs1 w0).getD i zero = neg T) := by
  obtain ⟨gs1, g, gs2, rfl, hgnot, h1not, h2not⟩ := split_one_not gs h1
  have hleg1 : ∀ x ∈ gs1, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  have hleg2 : ∀ x ∈ gs2, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  let w1 := execute gs1 w0
  have hgop : g.op = .not := by cases ho : g.op <;> simp [isNot, ho] at hgnot ⊢
  let h : Sig := (g.inputs.map (fun i => w1.getD i zero)).headD zero
  have hgv : gv w1 g = neg h := by simp [gv, hgop, h]
  have hw2 : execute (gs1 ++ g :: gs2) w0 = execute gs2 (w1 ++ [neg h]) := by
    rw [execute_append]
    change execute gs2 (w1 ++ [gv w1 g]) = _
    rw [hgv]
  have hout2 : (execute gs2 (w1 ++ [neg h])).getD outIdx zero = T := hw2 ▸ hout
  have h0w1 : ∀ r : Row, wiresLe ⟨0, by omega⟩ r w1 :=
    fun r => mono_exec gs1 w0 hleg1 h1not (h0r r)
  have hrw1 : ∀ r : Row, wiresLe r ⟨127, by omega⟩ w1 :=
    fun r => mono_exec gs1 w0 hleg1 h1not (hr1 r)
  have h_eq : h = neg T := by
    have h01_ne : bit ⟨0, by omega⟩ h ≠ bit ⟨127, by omega⟩ h := by
      intro heq
      have hle_all : wiresLe ⟨0, by omega⟩ ⟨127, by omega⟩ (w1 ++ [neg h]) :=
        wiresLe_append_not (h0w1 ⟨127, by omega⟩) (by rw [bit_neg, bit_neg, heq]; exact id)
      have hfinal := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_all outIdx
      rw [hout2, hT0, hT1] at hfinal
      exact Bool.noConfusion (hfinal rfl)
    have hle_h : bit ⟨0, by omega⟩ h = true → bit ⟨127, by omega⟩ h = true := by
      cases hi : g.inputs with
      | nil => simp [h, hi, bit_zero]
      | cons idx _ =>
        simp only [h, hi, List.map_cons, List.headD_cons]
        exact h0w1 ⟨127, by omega⟩ idx
    have hh0 : bit ⟨0, by omega⟩ h = false := by
      cases hb : bit ⟨0, by omega⟩ h
      · rfl
      · exact False.elim (h01_ne (hb.trans (hle_h hb).symm))
    have hh1 : bit ⟨127, by omega⟩ h = true := by
      cases hb : bit ⟨127, by omega⟩ h
      · exact False.elim (h01_ne (hh0.trans hb.symm))
      · rfl
    apply bit_ext
    intro r
    rw [bit_neg]
    cases hbr : bit r h
    · have hle_r : wiresLe ⟨0, by omega⟩ r (w1 ++ [neg h]) :=
        wiresLe_append_not (h0w1 r) (by rw [bit_neg, bit_neg, hh0, hbr]; exact id)
      have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_r outIdx
      rw [hout2, hT0] at hfin
      rw [hfin rfl]; rfl
    · have hle_r : wiresLe r ⟨127, by omega⟩ (w1 ++ [neg h]) :=
        wiresLe_append_not (hrw1 r) (by rw [bit_neg, bit_neg, hbr, hh1]; exact id)
      have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_r outIdx
      rw [hout2, hT1] at hfin
      cases htr : bit r T
      · rfl
      · exact Bool.noConfusion (hfin htr)
  refine ⟨gs1, by simp, fun x hx => by simp [hx], h1not, ?_⟩
  cases hi : g.inputs with
  | nil =>
    have : h = zero := by simp [h, hi]
    rw [this] at h_eq
    have := congrArg (bit ⟨127, by omega⟩) h_eq
    rw [bit_zero, bit_neg, hT1] at this
    exact Bool.noConfusion this
  | cons idx _ =>
    refine ⟨idx, ?_⟩
    simpa [h, hi, w1] using h_eq


theorem wiresLe_of_all {r s : Row} {w0 : List Sig}
    (h : w0.all (fun w => !bit r w || bit s w) = true) : wiresLe r s w0 := by
  intro i hi
  simp only [List.getD_eq_getElem?_getD] at hi ⊢
  by_cases hlt : i < w0.length
  · rw [List.getElem?_eq_getElem hlt, Option.getD_some] at hi ⊢
    have hm := List.all_eq_true.mp h w0[i] (List.getElem_mem hlt)
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at hm
    rcases hm with h0 | h1
    · rw [hi] at h0; exact Bool.noConfusion h0
    · exact h1
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt), Option.getD_none, bit_zero] at hi
    exact Bool.noConfusion hi

theorem one_drop_implies_one_not {gs : List Gate} {w0 : List Sig} {outIdx : Nat} {T : Sig}
    {r0 r1 : Row}
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hle01 : wiresLe r0 r1 w0)
    (hT0 : bit r0 T = true) (hT1 : bit r1 T = false)
    (hout : (execute gs w0).getD outIdx zero = T) :
    1 ≤ gs.countP isNot := by
  by_contra hlt
  have h0 : gs.countP isNot = 0 := by omega
  have hno : ∀ g ∈ gs, isNot g = false := fun g hg =>
    Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
  have hfin := mono_exec gs w0 hleg hno hle01 outIdx
  rw [hout, hT0, hT1] at hfin
  exact Bool.noConfusion (hfin rfl)

theorem two_drops_implies_two_nots {gs : List Gate} {w0 : List Sig} {outIdx : Nat} {T : Sig}
    {r0 r1 r2 r3 : Row}
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hle01 : wiresLe r0 r1 w0) (hle12 : wiresLe r1 r2 w0) (hle23 : wiresLe r2 r3 w0)
    (hT0 : bit r0 T = true) (hT1 : bit r1 T = false)
    (hT2 : bit r2 T = true) (hT3 : bit r3 T = false)
    (hout : (execute gs w0).getD outIdx zero = T) :
    2 ≤ gs.countP isNot := by
  have hge1 := one_drop_implies_one_not hleg hle01 hT0 hT1 hout
  by_contra hlt
  have h1 : gs.countP isNot = 1 := by omega
  obtain ⟨gs1, g, gs2, rfl, hgnot, h1not, h2not⟩ := split_one_not gs h1
  have hleg1 : ∀ x ∈ gs1, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  have hleg2 : ∀ x ∈ gs2, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  let w1 := execute gs1 w0
  have hgop : g.op = .not := by cases ho : g.op <;> simp [isNot, ho] at hgnot ⊢
  let h : Sig := (g.inputs.map (fun i => w1.getD i zero)).headD zero
  have hgv : gv w1 g = neg h := by simp [gv, hgop, h]
  have hout2 : (execute gs2 (w1 ++ [neg h])).getD outIdx zero = T := by
    rw [execute_append] at hout
    change (execute gs2 (w1 ++ [gv w1 g])).getD outIdx zero = T at hout
    rwa [hgv] at hout
  have hw01 : wiresLe r0 r1 w1 := mono_exec gs1 w0 hleg1 h1not hle01
  have hw12 : wiresLe r1 r2 w1 := mono_exec gs1 w0 hleg1 h1not hle12
  have hw23 : wiresLe r2 r3 w1 := mono_exec gs1 w0 hleg1 h1not hle23
  have hh_mono : ∀ {a b : Row}, wiresLe a b w1 → bit a h = true → bit b h = true := by
    intro a b hab
    cases hi : g.inputs with
    | nil => simp [h, hi, bit_zero]
    | cons idx _ => simp only [h, hi, List.map_cons, List.headD_cons]; exact hab idx
  cases hb1 : bit r1 h
  · have hb0 : bit r0 h = false := by
      cases h0 : bit r0 h
      · rfl
      · have := hh_mono hw01 h0; rw [hb1] at this; exact Bool.noConfusion this
    have hle_neg : wiresLe r0 r1 (w1 ++ [neg h]) :=
      wiresLe_append_not hw01 (by rw [bit_neg, bit_neg, hb0, hb1]; exact id)
    have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_neg outIdx
    rw [hout2, hT0, hT1] at hfin; exact Bool.noConfusion (hfin rfl)
  · have hb2 : bit r2 h = true := hh_mono hw12 hb1
    have hb3 : bit r3 h = true := hh_mono hw23 hb2
    have hle_neg : wiresLe r2 r3 (w1 ++ [neg h]) :=
      wiresLe_append_not hw23 (by rw [bit_neg, bit_neg, hb2, hb3]; exact id)
    have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_neg outIdx
    rw [hout2, hT2, hT3] at hfin; exact Bool.noConfusion (hfin rfl)

namespace LB
abbrev RE {α : Type} : RTree α := RTree.empty
abbrev RL {α : Type} := @RTree.leaf α
abbrev RN {α : Type} := @RTree.node α
abbrev BL {α : Type} := @BTree.leaf α
abbrev BN {α : Type} := @BTree.node α
abbrev LL {u R T E t k next xs} := @levelLeaf u R T E t k next xs
abbrev LN {u T k l r} := @levelNode u T k l r
abbrev K := levelOKP
def w0:=0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def w1:=0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def w2:=0xffff0000ffff0000ffff0000ffff0000
def w3:=0xcccccccccccccccccccccccccccccccc
def w4:=0xff00ff00ff00ff00ff00ff00ff00ff00
def w5:=0xf000f000f000f000f000f000f000f000
def w6:=0xff000000ff000000ff000000ff000000
def w7:=0xfcccfcccfcccfcccfcccfcccfcccfccc
def w8:=0x33330000333300003333000033330000
def w9:=0xf0f00000f0f00000f0f00000f0f00000
def w10:=0xfff00000fff00000fff00000fff0000
def w11:=0x33003300330033003300330033003300
def w12:=0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0
def w13:=0xfaaafaaafaaafaaafaaafaaafaaafaaa
def w14:=0xf0f0f000f0f0f000f0f0f000f0f0f0
def w15:=0xffffccccffffccccffffccccffffcccc
def w16:=0xf0000000f0000000f0000000f0000000
def w17:=0xffccccccffccccccffccccccffcccccc
def w18:=0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc
def w19:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
def w20:=0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
def w21:=0xffccffccffccffccffccffccffccffcc
def w22:=0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa
def w23:=0xfafafafafafafafafafafafafafafafa
def w24:=0xf000f000f000f000f000f000f000f0
def w25:=0xf0f00000f0f00000f0f00000f0f0000
def w26:=0xf0f00000f0f00000f0f00000f0f0
def w27:=0xf000f000f000f000f000f000f000f00
def w28:=0xf00ff000f00ff000f00ff000f00ff00
def w29:=0xfcccccccfcccccccfcccccccfccccccc
def w30:=0x30303030303030303030303030303030
def w31:=0xffaa0000ffaa0000ffaa0000ffaa0000
def w32:=0xbbaabbaabbaabbaabbaabbaabbaabbaa
def w33:=0xff000000ff000000ff000000ff0000
def w34:=0xfcfcccccfcfcccccfcfcccccfcfccccc
def w35:=0xfffff000fffff000fffff000fffff000
def w36:=0xff000000ff000000ff000000ff00
def w37:=0xfff0f0f0fff0f0f0fff0f0f0fff0f0f0
def w38:=0x44444444444444444444444444444444
def w39:=0xc0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f0
def w40:=0xf3f3f0f0f3f3f0f0f3f3f0f0f3f3f0f0
def w41:=0x33000000330000003300000033000000
def w42:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def w43:=0xf3330000f3330000f3330000f3330000
def w44:=0xf3f30000f3f30000f3f30000f3f30000
def w45:=0x50505050505050505050505050505050
def w46:=0xf300f300f300f300f300f300f300f300
def w47:=0xf3f00000f3f00000f3f00000f3f0000
def w48:=0xeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea
def w49:=0xfaeafaeafaeafaeafaeafaeafaeafaea
def w50:=0x3330000033300000333000003330000
def w51:=0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
def w52:=0xfff0ccc0fff0ccc0fff0ccc0fff0ccc
def w53:=0x30003000300030003000300030003000
def w54:=0xf0f000f0f0f000f0f0f000f0f0f000f0
def w55:=0xf000f0f0f000f0f0f000f0f0f000f0f0
def w56:=0xf000ff00f000ff00f000ff00f000ff00
def w57:=0xf300f000f300f000f300f000f300f000
def w58:=0xf0000000f0000000f0000000f000000
def w59:=0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c
def w60:=0x55005500550055005500550055005500
def w61:=0xfc00fc00fc00fc00fc00fc00fc00fc00
def w62:=0xff000f00ff000f00ff000f00ff000f00
def w63:=0xffaaffaaffaaffaaffaaffaaffaaffaa
def w64:=0xcccccc00cccccc00cccccc00cccccc
def w65:=0xcc00ff00cc00ff00cc00ff00cc00ff00
def w66:=0xf0ff0000f0ff0000f0ff0000f0ff0000
def w67:=0xfaaa0000faaa0000faaa0000faaa0000
def w68:=0xff0f0000ff0f0000ff0f0000ff0f0000
def w69:=0xffcc0000ffcc0000ffcc0000ffcc0000
def w70:=0xcc00cc00cc00cc00cc00cc00cc00cc00
def w71:=0xcccc0000cccc0000cccc0000cccc0000
def w72:=0xff00f000ff00f000ff00f000ff00f000
def w73:=0xfff0fff0fff0fff0fff0fff0fff0fff0
def w74:=0xffff0cccffff0cccffff0cccffff0ccc
def w75:=0x88aa88aa88aa88aa88aa88aa88aa88aa
def w76:=0xafaf0000afaf0000afaf0000afaf0000
def w77:=0xf333f000f333f000f333f000f333f000
def w78:=0xfaaaaaaafaaaaaaafaaaaaaafaaaaaaa
def w79:=0xa2a0a2a0a2a0a2a0a2a0a2a0a2a0a2a
def w80:=0x30300000303000003030000030300000
def w81:=0xcfffcccccfffcccccfffcccccfffcccc
def w82:=0xf3000000f3000000f3000000f3000000
def w83:=0xfafa0000fafa0000fafa0000fafa0000
def w84:=0xfccc0000fccc0000fccc0000fccc0000
def w85:=0xfff00000fff00000fff00000fff00000
def w86:=0xfffff0c0fffff0c0fffff0c0fffff0c0
def w87:=0xf0000000f0000000f0000000f000
def w88:=0x3f3f00003f3f00003f3f00003f3f0000
def w89:=0xbbbb0000bbbb0000bbbb0000bbbb0000
def w90:=0xc0f0f0f0c0f0f0f0c0f0f0f0c0f0f0f0
def w91:=0xccccffccccccffccccccffccccccffcc
def w92:=0xccffccccccffccccccffccccccffcccc
def w93:=0xfcfc0000fcfc0000fcfc0000fcfc0000
def w94:=0xff0c0c0cff0c0c0cff0c0c0cff0c0c0c
def w95:=0xffccfcccffccfcccffccfcccffccfccc
def w96:=0xfffff0f0fffff0f0fffff0f0fffff0f0
def w97:=0xff00ff00ff00ff00ff00ff00ff00ff0
def w98:=0x33ff000033ff000033ff000033ff0000
def w99:=0xf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0
def w100:=0xfeeeccccfeeeccccfeeeccccfeeecccc
def w101:=0xff00cc00ff00cc00ff00cc00ff00cc00
def w102:=0xffaaaaaaffaaaaaaffaaaaaaffaaaaaa
def w103:=0xffeeccccffeeccccffeeccccffeecccc
def w104:=0xfffffcccfffffcccfffffcccfffffccc
def w105:=0x3000300030003000300030003000300
def w106:=0xccccccc0ccccccc0ccccccc0ccccccc
def w107:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def w108:=0xbbaaaaaabbaaaaaabbaaaaaabbaaaaaa
def w109:=0xecececececececececececececececec
def w110:=0xf0c00000f0c00000f0c00000f0c00000
def w111:=0xff330000ff330000ff330000ff330000
def w112:=0xaaaa0000aaaa0000aaaa0000aaaa
def w113:=0xfaaa0000faaa0000faaa0000faaa
def w114:=0x330000003300000033000000330000
def w115:=0xc0f0f000c0f0f000c0f0f000c0f0f0
def w116:=0xcc00cc00cc00cc00cc00cc00cc00cc
def w117:=0xc0ccccc0c0ccccc0c0ccccc0c0ccccc
def w118:=0xfffcccc0fffcccc0fffcccc0fffcccc
def w119:=0x50005000500050005000500050005000
def w120:=0x55550000555500005555000055550000
def w121:=0xbb00bb00bb00bb00bb00bb00bb00bb00
def w122:=0xccccfcccccccfcccccccfcccccccfccc
def w123:=0xccccfcfcccccfcfcccccfcfcccccfcfc
def w124:=0xf0c0c0c0f0c0c0c0f0c0c0c0f0c0c0c0
def w125:=0xfaaac888faaac888faaac888faaac888
def w126:=0x50f0f00050f0f00050f0f00050f0f0
def w127:=0xfafafa00fafafa00fafafa00fafafa
def w128:=0xfc00fc00fc00fc00fc00fc00fc00fc
def w129:=0xf0c0c0c0f0c0c0c0f0c0c0c0f0c0c0c
def w130:=0x3300ff003300ff003300ff003300ff00
def w131:=0x33333000333330003333300033333000
def w132:=0xaaaa0000aaaa0000aaaa0000aaaa0000
def w133:=0xabaaabaaabaaabaaabaaabaaabaaabaa
def w134:=0xbaaabaaabaaabaaabaaabaaabaaabaaa
def w135:=0xcfff0000cfff0000cfff0000cfff0000
def w136:=0xf4f4f4f4f4f4f4f4f4f4f4f4f4f4f4f4
def w137:=0xf8c8f8c8f8c8f8c8f8c8f8c8f8c8f8c8
def w138:=0xfafaaaaafafaaaaafafaaaaafafaaaaa
def w139:=0xfc0cfc0cfc0cfc0cfc0cfc0cfc0cfc0c
def w140:=0xff003300ff003300ff003300ff003300
def w141:=0xffc0c0c0ffc0c0c0ffc0c0c0ffc0c0c0
def w142:=0xfff0ff00fff0ff00fff0ff00fff0ff00
def w143:=0xcccc0000cccc0000cccc0000cccc
def w144:=0xfccc0000fccc0000fccc0000fccc
def w145:=0xfcfc0000fcfc0000fcfc0000fcfc
def w146:=0xf0000000f0000000f0000000f00000
def w147:=0xfcfcfc00fcfcfc00fcfcfc00fcfcfc
def w148:=0xf0cffcc0f0cffcc0f0cffcc0f0cffcc
def w149:=0xf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c
def w150:=0xf0ff0f00f0ff0f00f0ff0f00f0ff0f0
def w151:=0xfaa00000faa00000faa00000faa0000
def w152:=0xff0f0f00ff0f0f00ff0f0f00ff0f0f0
def w153:=0x30f030f030f030f030f030f030f030f0
def w154:=0x33303300333033003330330033303300
def w155:=0x3f003f003f003f003f003f003f003f00
def w156:=0x55554444555544445555444455554444
def w157:=0xaaaa8888aaaa8888aaaa8888aaaa8888
def w158:=0xccfcccfcccfcccfcccfcccfcccfcccfc
def w159:=0xccfcfcfcccfcfcfcccfcfcfcccfcfcfc
def w160:=0xcfcfcccccfcfcccccfcfcccccfcfcccc
def w161:=0xf0c0f0f0f0c0f0f0f0c0f0f0f0c0f0f0
def w162:=0xf3003300f3003300f3003300f3003300
def w163:=0xfaaafafafaaafafafaaafafafaaafafa
def w164:=0xfcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0
def w165:=0xff33ff00ff33ff00ff33ff00ff33ff00
def w166:=0xffcc0cccffcc0cccffcc0cccffcc0ccc
def w167:=0xffcfccccffcfccccffcfccccffcfcccc
def w168:=0xfff000f0fff000f0fff000f0fff000f0
def w169:=0xffff0c0cffff0c0cffff0c0cffff0c0c
def w170:=0xffffaaaaffffaaaaffffaaaaffffaaaa
def w171:=0xccfccc00ccfccc00ccfccc00ccfccc
def w172:=0x3030000030300000303000003030000
def w173:=0x3220322032203220322032203220322
def w174:=0xaaaaaaa0aaaaaaa0aaaaaaa0aaaaaaa
def w175:=0xcccfccc0cccfccc0cccfccc0cccfccc
def w176:=0xf0a0a0a0f0a0a0a0f0a0a0a0f0a0a0a
def w177:=0xf3f0c0c0f3f0c0c0f3f0c0c0f3f0c0c
def w178:=0xff000000ff000000ff000000ff00000
def w179:=0xfff00f00fff00f00fff00f00fff00f0
def w180:=0xfff0aaa0fff0aaa0fff0aaa0fff0aaa
def w181:=0xffff0000ffff0000ffff0000ffff000
def w182:=0x3030f0f03030f0f03030f0f03030f0f0
def w183:=0x32323232323232323232323232323232
def w184:=0x3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c
def w185:=0x54445444544454445444544454445444
def w186:=0x55000000550000005500000055000000
def w187:=0xaaaafafaaaaafafaaaaafafaaaaafafa
def w188:=0xaaff0000aaff0000aaff0000aaff0000
def w189:=0xafff0000afff0000afff0000afff0000
def w190:=0xb0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0
def w191:=0xbbaa0000bbaa0000bbaa0000bbaa0000
def w192:=0xc000c000c000c000c000c000c000c000
def w193:=0xcc000000cc000000cc000000cc000000
def w194:=0xccff0000ccff0000ccff0000ccff0000
def w195:=0xcfcccfcccfcccfcccfcccfcccfcccfcc
def w196:=0xdcccdcccdcccdcccdcccdcccdcccdccc
def w197:=0xeaaaeaaaeaaaeaaaeaaaeaaaeaaaeaaa
def w198:=0xeaeafafaeaeafafaeaeafafaeaeafafa
def w199:=0xf000fcccf000fcccf000fcccf000fccc
def w200:=0xf030f000f030f000f030f000f030f000
def w201:=0xf0f0f000f0f0f000f0f0f000f0f0f000
def w202:=0xf0f30000f0f30000f0f30000f0f30000
def w203:=0xf3f0f0f0f3f0f0f0f3f0f0f0f3f0f0f0
def w204:=0xf3f3f0c0f3f3f0c0f3f3f0c0f3f3f0c0
def w205:=0xf444f444f444f444f444f444f444f444
def w206:=0xfa00fa00fa00fa00fa00fa00fa00fa00
def w207:=0xfaaa0aaafaaa0aaafaaa0aaafaaa0aaa
def w208:=0xfccc0cccfccc0cccfccc0cccfccc0ccc
def w209:=0xfcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0
def w210:=0xfcff0000fcff0000fcff0000fcff0000
def w211:=0xff000300ff000300ff000300ff000300
def w212:=0xff00aa00ff00aa00ff00aa00ff00aa00
def w213:=0xff0cff0cff0cff0cff0cff0cff0cff0c
def w214:=0xff0ff000ff0ff000ff0ff000ff0ff000
def w215:=0xff444444ff444444ff444444ff444444
def w216:=0xff505050ff505050ff505050ff505050
def w217:=0xffc0f0c0ffc0f0c0ffc0f0c0ffc0f0c0
def w218:=0xffffff00ffffff00ffffff00ffffff00
def w219:=0x3300000033000000330000003300
def w220:=0x303030003030300030303000303030
def w221:=0xc0f0c000c0f0c000c0f0c000c0f0c0
def w222:=0xccffcc00ccffcc00ccffcc00ccffcc
def w223:=0xf3f0f000f3f0f000f3f0f000f3f0f0
def w224:=0x3003300030033000300330003003300
def w225:=0x300ff000300ff000300ff000300ff00
def w226:=0x3ff000003ff000003ff000003ff0000
def w227:=0x500ff000500ff000500ff000500ff00
def w228:=0x8aa08aa08aa08aa08aa08aa08aa08aa
def w229:=0x8aa0aaa08aa0aaa08aa0aaa08aa0aaa
def w230:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
def w231:=0xafafafa0afafafa0afafafa0afafafa
def w232:=0xbaa0baa0baa0baa0baa0baa0baa0baa
def w233:=0xc00ff000c00ff000c00ff000c00ff00
def w234:=0xc0cfcfc0c0cfcfc0c0cfcfc0c0cfcfc
def w235:=0xcff00000cff00000cff00000cff0000
def w236:=0xfaa0faa0faa0faa0faa0faa0faa0faa
def w237:=0xff000f00ff000f00ff000f00ff000f0
def w238:=0xffff0f00ffff0f00ffff0f00ffff0f0
def w239:=0x11110000111100001111000011110000
def w240:=0x22222222222222222222222222222222
def w241:=0x30f000f030f000f030f000f030f000f0
def w242:=0x33003000330030003300300033003000
def w243:=0x33220000332200003322000033220000
def w244:=0x33303330333033303330333033303330
def w245:=0x33cccccc33cccccc33cccccc33cccccc
def w246:=0x33f300f033f300f033f300f033f300f0
def w247:=0x3c0c3c0c3c0c3c0c3c0c3c0c3c0c3c0c
def w248:=0x3c3ccccc3c3ccccc3c3ccccc3c3ccccc
def w249:=0x3ccc3ccc3ccc3ccc3ccc3ccc3ccc3ccc
def w250:=0x3f000f003f000f003f000f003f000f00
def w251:=0x3fff00003fff00003fff00003fff0000
def w252:=0x5000ff005000ff005000ff005000ff00
def w253:=0x50500000505000005050000050500000
def w254:=0x54545454545454545454545454545454
def w255:=0x55555444555554445555544455555444
def w256:=0x88888888888888888888888888888888
def w257:=0x88aaaaaa88aaaaaa88aaaaaa88aaaaaa
def w258:=0x8ccc8ccc8ccc8ccc8ccc8ccc8ccc8ccc
def w259:=0xaaaafaaaaaaafaaaaaaafaaaaaaafaaa
def w260:=0xabbb0000abbb0000abbb0000abbb0000
def w261:=0xaf00af00af00af00af00af00af00af00
def w262:=0xbbbbaaaabbbbaaaabbbbaaaabbbbaaaa
def w263:=0xc0c00000c0c00000c0c00000c0c00000
def w264:=0xc0c0ffc0c0c0ffc0c0c0ffc0c0c0ffc0
def w265:=0xc0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0
def w266:=0xddccddccddccddccddccddccddccddcc
def w267:=0xeaeaaaaaeaeaaaaaeaeaaaaaeaeaaaaa
def w268:=0xee00ee00ee00ee00ee00ee00ee00ee00
def w269:=0xeeee0000eeee0000eeee0000eeee0000
def w270:=0xeeeecccceeeecccceeeecccceeeecccc
def w271:=0xefefccccefefccccefefccccefefcccc
def w272:=0xf0003000f0003000f0003000f0003000
def w273:=0xf000f300f000f300f000f300f000f300
def w274:=0xf0300000f0300000f0300000f0300000
def w275:=0xf0a00000f0a00000f0a00000f0a00000
def w276:=0xf0c0ffccf0c0ffccf0c0ffccf0c0ffcc
def w277:=0xf0ccfcccf0ccfcccf0ccfcccf0ccfccc
def w278:=0xf0f0c0f0f0f0c0f0f0f0c0f0f0f0c0f0
def w279:=0xf0f0fff0f0f0fff0f0f0fff0f0f0fff0
def w280:=0xf0fcfcfcf0fcfcfcf0fcfcfcf0fcfcfc
def w281:=0xf0fff000f0fff000f0fff000f0fff000
def w282:=0xf0fff0f0f0fff0f0f0fff0f0f0fff0f0
def w283:=0xf3c0c0c0f3c0c0c0f3c0c0c0f3c0c0c0
def w284:=0xf3c0f0f0f3c0f0f0f3c0f0f0f3c0f0f0
def w285:=0xf3f03300f3f03300f3f03300f3f03300
def w286:=0xf4f44444f4f44444f4f44444f4f44444
def w287:=0xfbaafbaafbaafbaafbaafbaafbaafbaa
def w288:=0xfc000000fc000000fc000000fc000000
def w289:=0xfc00cc00fc00cc00fc00cc00fc00cc00
def w290:=0xfc0c0c0cfc0c0c0cfc0c0c0cfc0c0c0c
def w291:=0xfcccf000fcccf000fcccf000fcccf000
def w292:=0xfcccfcfcfcccfcfcfcccfcfcfcccfcfc
def w293:=0xfcccffccfcccffccfcccffccfcccffcc
def w294:=0xfcecccccfcecccccfcecccccfceccccc
def w295:=0xfcf0cc00fcf0cc00fcf0cc00fcf0cc00
def w296:=0xfcf0f0f0fcf0f0f0fcf0f0f0fcf0f0f0
def w297:=0xfcfc0c0cfcfc0c0cfcfc0c0cfcfc0c0c
def w298:=0xfcfcccfcfcfcccfcfcfcccfcfcfcccfc
def w299:=0xfcfcfcccfcfcfcccfcfcfcccfcfcfccc
def w300:=0xfcffccccfcffccccfcffccccfcffcccc
def w301:=0xfcfffcccfcfffcccfcfffcccfcfffccc
def w302:=0xfeeefeeefeeefeeefeeefeeefeeefeee
def w303:=0xfefeccccfefeccccfefeccccfefecccc
def w304:=0xff030000ff030000ff030000ff030000
def w305:=0xff0fcc0cff0fcc0cff0fcc0cff0fcc0c
def w306:=0xffaaf000ffaaf000ffaaf000ffaaf000
def w307:=0xfffcccccfffcccccfffcccccfffccccc
def w308:=0xff000000ff000000ff000000ff0
def w309:=0x3030000030300000303000003030
def w310:=0xbbaa0000bbaa0000bbaa0000bbaa
def w311:=0xf0c00000f0c00000f0c00000f0c0
def w312:=0xf3000000f3000000f3000000f300
def w313:=0xffaa0000ffaa0000ffaa0000ffaa
def w314:=0x300030003000300030003000300030
def w315:=0x30f0f00030f0f00030f0f00030f0f0
def w316:=0xccf0fc00ccf0fc00ccf0fc00ccf0fc
def w317:=0xf030f000f030f000f030f000f030f0
def w318:=0xf300f000f300f000f300f000f300f0
def w319:=0xf4f4f400f4f4f400f4f4f400f4f4f4
def w320:=0xff00f000ff00f000ff00f000ff00f0
def w321:=0xfffccc00fffccc00fffccc00fffccc
def w322:=0x3300330033003300330033003300330
def w323:=0x444fccc0444fccc0444fccc0444fccc
def w324:=0x5000500050005000500050005000500
def w325:=0x5050000050500000505000005050000
def w326:=0x5550444055504440555044405550444
def w327:=0x8aa88aa08aa88aa08aa88aa08aa88aa
def w328:=0xaaa0a0a0aaa0a0a0aaa0a0a0aaa0a0a
def w329:=0xc0ccc0c0c0ccc0c0c0ccc0c0c0ccc0c
def w330:=0xc0cfc0c0c0cfc0c0c0cfc0c0c0cfc0c
def w331:=0xc0cfccc0c0cfccc0c0cfccc0c0cfccc
def w332:=0xc0cff0c0c0cff0c0c0cff0c0c0cff0c
def w333:=0xcfcfcfc0cfcfcfc0cfcfcfc0cfcfcfc
def w334:=0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e
def w335:=0xe0eeeee0e0eeeee0e0eeeee0e0eeeee
def w336:=0xf003f000f003f000f003f000f003f00
def w337:=0xf00aaaa0f00aaaa0f00aaaa0f00aaaa
def w338:=0xf00f0000f00f0000f00f0000f00f000
def w339:=0xf00fff00f00fff00f00fff00f00fff0
def w340:=0xf03ff000f03ff000f03ff000f03ff00
def w341:=0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a
def w342:=0xf0affaa0f0affaa0f0affaa0f0affaa
def w343:=0xf0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a
def w344:=0xf0f0f000f0f0f000f0f0f000f0f0f00
def w345:=0xfccffcc0fccffcc0fccffcc0fccffcc
def w346:=0xff0ff000ff0ff000ff0ff000ff0ff00
def w347:=0xffffccc0ffffccc0ffffccc0ffffccc
def w348:=0x10101010101010101010101010101010
def w349:=0x1010f0f01010f0f01010f0f01010f0f0
def w350:=0x11001100110011001100110011001100
def w351:=0x23230000232300002323000023230000
def w352:=0x2a2a0a0a2a2a0a0a2a2a0a0a2a2a0a0a
def w353:=0x2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a
def w354:=0x30000000300000003000000030000000
def w355:=0x30003030300030303000303030003030
def w356:=0x30003300300033003000330030003300
def w357:=0x3000f0003000f0003000f0003000f000
def w358:=0x3000f0f03000f0f03000f0f03000f0f0
def w359:=0x3000ff003000ff003000ff003000ff00
def w360:=0x30300030303000303030003030300030
def w361:=0x30303000303030003030300030303000
def w362:=0x30330000303300003033000030330000
def w363:=0x30f0000030f0000030f0000030f00000
def w364:=0x30f0f0f030f0f0f030f0f0f030f0f0f0
def w365:=0x30ff000030ff000030ff000030ff0000
def w366:=0x32223222322232223222322232223222
def w367:=0x32320000323200003232000032320000
def w368:=0x33000300330003003300030033000300
def w369:=0x3300f3003300f3003300f3003300f300
def w370:=0x33030000330300003303000033030000
def w371:=0x33223322332233223322332233223322
def w372:=0x33300000333000003330000033300000
def w373:=0x33303030333030303330303033303030
def w374:=0x33332222333322223333222233332222
def w375:=0x33333030333330303333303033333030
def w376:=0x33333300333333003333330033333300
def w377:=0x33f000f033f000f033f000f033f000f0
def w378:=0x33f3000033f3000033f3000033f30000
def w379:=0x3c3c0c0c3c3c0c0c3c3c0c0c3c3c0c0c
def w380:=0x3f0000003f0000003f0000003f000000
def w381:=0x3f0033003f0033003f0033003f003300
def w382:=0x3f0f00003f0f00003f0f00003f0f0000
def w383:=0x3f330f003f330f003f330f003f330f00
def w384:=0x4040f0f04040f0f04040f0f04040f0f0
def w385:=0x4400ff004400ff004400ff004400ff00
def w386:=0x44554444445544444455444444554444
def w387:=0x44f4f4f444f4f4f444f4f4f444f4f4f4
def w388:=0x45554444455544444555444445554444
def w389:=0x4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c
def w390:=0x4fff44444fff44444fff44444fff4444
def w391:=0x5000f0f05000f0f05000f0f05000f0f0
def w392:=0x54444444544444445444444454444444
def w393:=0x55445544554455445544554455445544
def w394:=0x55505550555055505550555055505550
def w395:=0x73735050737350507373505073735050
def w396:=0x8aaa8aaa8aaa8aaa8aaa8aaa8aaa8aaa
def w397:=0x8baa8baa8baa8baa8baa8baa8baa8baa
def w398:=0xa000a000a000a000a000a000a000a000
def w399:=0xa0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0
def w400:=0xa0f0f0f0a0f0f0f0a0f0f0f0a0f0f0f0
def w401:=0xa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8
def w402:=0xaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaee
def w403:=0xaafaaafaaafaaafaaafaaafaaafaaafa
def w404:=0xaafafafaaafafafaaafafafaaafafafa
def w405:=0xaaffaaaaaaffaaaaaaffaaaaaaffaaaa
def w406:=0xabab0000abab0000abab0000abab0000
def w407:=0xaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeae
def w408:=0xaf000000af000000af000000af000000
def w409:=0xafaa0000afaa0000afaa0000afaa0000
def w410:=0xafaaafaaafaaafaaafaaafaaafaaafaa
def w411:=0xafafaaaaafafaaaaafafaaaaafafaaaa
def w412:=0xafffaaaaafffaaaaafffaaaaafffaaaa
def w413:=0xb000b000b000b000b000b000b000b000
def w414:=0xb0b00000b0b00000b0b00000b0b00000
def w415:=0xb888b888b888b888b888b888b888b888
def w416:=0xb8b88888b8b88888b8b88888b8b88888
def w417:=0xbaba0000baba0000baba0000baba0000
def w418:=0xbabababababababababababababababa
def w419:=0xbb000000bb000000bb000000bb000000
def w420:=0xbb888888bb888888bb888888bb888888
def w421:=0xbbaa0b0abbaa0b0abbaa0b0abbaa0b0a
def w422:=0xbbaa8888bbaa8888bbaa8888bbaa8888
def w423:=0xbbaa88aabbaa88aabbaa88aabbaa88aa
def w424:=0xc000ccccc000ccccc000ccccc000cccc
def w425:=0xc000f000c000f000c000f000c000f000
def w426:=0xc000f0f0c000f0f0c000f0f0c000f0f0
def w427:=0xc000ff00c000ff00c000ff00c000ff00
def w428:=0xc0c0f0c0c0c0f0c0c0c0f0c0c0c0f0c0
def w429:=0xc3c3f0f0c3c3f0f0c3c3f0f0c3c3f0f0
def w430:=0xc8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8
def w431:=0xc8c8fafac8c8fafac8c8fafac8c8fafa
def w432:=0xcc00fc00cc00fc00cc00fc00cc00fc00
def w433:=0xcc00fcf0cc00fcf0cc00fcf0cc00fcf0
def w434:=0xcc0c0c0ccc0c0c0ccc0c0c0ccc0c0c0c
def w435:=0xcc33ff00cc33ff00cc33ff00cc33ff00
def w436:=0xcc88ffaacc88ffaacc88ffaacc88ffaa
def w437:=0xccc0fff0ccc0fff0ccc0fff0ccc0fff0
def w438:=0xcccc0ccccccc0ccccccc0ccccccc0ccc
def w439:=0xccf0f0f0ccf0f0f0ccf0f0f0ccf0f0f0
def w440:=0xccfcccccccfcccccccfcccccccfccccc
def w441:=0xcf00cf00cf00cf00cf00cf00cf00cf00
def w442:=0xcf00ff00cf00ff00cf00ff00cf00ff00
def w443:=0xcfcccccccfcccccccfcccccccfcccccc
def w444:=0xcfccffcccfccffcccfccffcccfccffcc
def w445:=0xcfcf0000cfcf0000cfcf0000cfcf0000
def w446:=0xd0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0
def w447:=0xdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdc
def w448:=0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0
def w449:=0xeccceccceccceccceccceccceccceccc
def w450:=0xeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaa
def w451:=0xeeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaa
def w452:=0xefef0000efef0000efef0000efef0000
def w453:=0xf0000f00f0000f00f0000f00f0000f00
def w454:=0xf000a000f000a000f000a000f000a000
def w455:=0xf000aaaaf000aaaaf000aaaaf000aaaa
def w456:=0xf000c000f000c000f000c000f000c000
def w457:=0xf000f500f000f500f000f500f000f500
def w458:=0xf000fc00f000fc00f000fc00f000fc00
def w459:=0xf0300030f0300030f0300030f0300030
def w460:=0xf0303030f0303030f0303030f0303030
def w461:=0xf030f030f030f030f030f030f030f030
def w462:=0xf0a0a0a0f0a0a0a0f0a0a0a0f0a0a0a0
def w463:=0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0
def w464:=0xf0c0ccccf0c0ccccf0c0ccccf0c0cccc
def w465:=0xf0c0fcccf0c0fcccf0c0fcccf0c0fccc
def w466:=0xf0ccccccf0ccccccf0ccccccf0cccccc
def w467:=0xf0ccffccf0ccffccf0ccffccf0ccffcc
def w468:=0xf0f000c0f0f000c0f0f000c0f0f000c0
def w469:=0xf0f03030f0f03030f0f03030f0f03030
def w470:=0xf0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0
def w471:=0xf0f0fcfcf0f0fcfcf0f0fcfcf0f0fcfc
def w472:=0xf0f3f0f0f0f3f0f0f0f3f0f0f0f3f0f0
def w473:=0xf0f50000f0f50000f0f50000f0f50000
def w474:=0xf0fc0000f0fc0000f0fc0000f0fc0000
def w475:=0xf0fc00ccf0fc00ccf0fc00ccf0fc00cc
def w476:=0xf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fc
def w477:=0xf0ffc0ccf0ffc0ccf0ffc0ccf0ffc0cc
def w478:=0xf0ffccccf0ffccccf0ffccccf0ffcccc
def w479:=0xf0ffff00f0ffff00f0ffff00f0ffff00
def w480:=0xf100f100f100f100f100f100f100f100
def w481:=0xf1f10000f1f10000f1f10000f1f10000
def w482:=0xf2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2
def w483:=0xf300f0f0f300f0f0f300f0f0f300f0f0
def w484:=0xf3f00000f3f00000f3f00000f3f00000
def w485:=0xf3f0f3f0f3f0f3f0f3f0f3f0f3f0f3f0
def w486:=0xf400f400f400f400f400f400f400f400
def w487:=0xf4444444f4444444f4444444f4444444
def w488:=0xf4f40000f4f40000f4f40000f4f40000
def w489:=0xf5f00000f5f00000f5f00000f5f00000
def w490:=0xf5f05500f5f05500f5f05500f5f05500
def w491:=0xf5f0f0f0f5f0f0f0f5f0f0f0f5f0f0f0
def w492:=0xf5f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0
def w493:=0xf888f888f888f888f888f888f888f888
def w494:=0xfa000000fa000000fa000000fa000000
def w495:=0xfa00aa00fa00aa00fa00aa00fa00aa00
def w496:=0xfaaa0a0afaaa0a0afaaa0a0afaaa0a0a
def w497:=0xfaff0000faff0000faff0000faff0000
def w498:=0xfafff000fafff000fafff000fafff000
def w499:=0xfc00f000fc00f000fc00f000fc00f000
def w500:=0xfc00fcfcfc00fcfcfc00fcfcfc00fcfc
def w501:=0xfc00ff00fc00ff00fc00ff00fc00ff00
def w502:=0xfcccecccfcccecccfcccecccfccceccc
def w503:=0xfcccfdccfcccfdccfcccfdccfcccfdcc
def w504:=0xfcf00000fcf00000fcf00000fcf00000
def w505:=0xfcf000f0fcf000f0fcf000f0fcf000f0
def w506:=0xfcfc00fcfcfc00fcfcfc00fcfcfc00fc
def w507:=0xfcfcfc00fcfcfc00fcfcfc00fcfcfc00
def w508:=0xfcfff000fcfff000fcfff000fcfff000
def w509:=0xfdccfdccfdccfdccfdccfdccfdccfdcc
def w510:=0xfeccccccfeccccccfeccccccfecccccc
def w511:=0xfefe0000fefe0000fefe0000fefe0000
def w512:=0xfefefefefefefefefefefefefefefefe
def w513:=0xff000c00ff000c00ff000c00ff000c00
def w514:=0xff00fc00ff00fc00ff00fc00ff00fc00
def w515:=0xff00ffccff00ffccff00ffccff00ffcc
def w516:=0xff0cffccff0cffccff0cffccff0cffcc
def w517:=0xff0fccccff0fccccff0fccccff0fcccc
def w518:=0xff0fff00ff0fff00ff0fff00ff0fff00
def w519:=0xff303030ff303030ff303030ff303030
def w520:=0xffcc0f0cffcc0f0cffcc0f0cffcc0f0c
def w521:=0xffcccfccffcccfccffcccfccffcccfcc
def w522:=0xffccf0c0ffccf0c0ffccf0c0ffccf0c0
def w523:=0xfff00f00fff00f00fff00f00fff00f00
def w524:=0xfff0ccc0fff0ccc0fff0ccc0fff0ccc0
def w525:=0xfff0f000fff0f000fff0f000fff0f000
def w526:=0xfffcfcfcfffcfcfcfffcfcfcfffcfcfc
def w527:=0xffff00ccffff00ccffff00ccffff00cc
def w528:=0xffff0f00ffff0f00ffff0f00ffff0f00
def w529:=0xffff0f0cffff0f0cffff0f0cffff0f0c
def w530:=0xffffffff00000000ffffffff00000000
def s1_T : Nat := 0x66666666666666666666666666666666
def s1_R : List Nat := [0,1]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := rfl
def s1_Z : List SliceD := []
theorem s1_Y : ∀ s ∈ s1_Z, SliceN true s1_R s1_T s := by
  intro s hs; cases hs
def s1_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s1_t : Tabs := (0,4,s1_C.map (mkCut true s1_Z),(RN (RN (RL (1,0)) (RL (2,3))) (RN (RL (2,0)) (RL (1,3)))),RE)
theorem s1_W : TabsP true s1_R s1_T s1_t := ⟨cutsGoodT s1_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s1_D1 : BTree StP := BL []
theorem s1_I1 : LevelNT true s1_T 1 s1_D1 := levelEmpty
noncomputable def s1_G2x0:=[([w1,w3],[1,2,3,4])]
noncomputable def s1_D2:=(BL s1_G2x0)
set_option maxHeartbeats 0 in theorem s1_C2x0 : K true s1_T s1_t 1 s1_D1 s1_G2x0 = true := by decide +kernel
theorem s1_I2 : LevelNT true s1_T 2 s1_D2 := (LL s1_B s1_W s1_I1 s1_C2x0)
theorem s1_L : LowN true s1_R s1_T 3 := lowSearchT s1_B s1_I2 0 (rfl)
def s2_T : Nat := 0x2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := rfl
def s2_Z : List SliceD := []
theorem s2_Y : ∀ s ∈ s2_Z, SliceN true s2_R s2_T s := by
  intro s hs; cases hs
def s2_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s2_t : Tabs := (0,7,s2_C.map (mkCut true s2_Z),(RN (RN (RN (RL (1,0)) (RL (5,0))) (RN (RL (2,0)) (RL (1,7)))) (RN (RN (RL (5,6)) (RL (2,4))) (RL (1,4)))),RE)
theorem s2_W : TabsP true s2_R s2_T s2_t := ⟨cutsGoodT s2_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s2_D1 : BTree StP := BL []
theorem s2_I1 : LevelNT true s2_T 1 s2_D1 := levelEmpty
noncomputable def s2_G2x0:=[([w1,w3,w0],[1,2,3,4,5,6,7])]
noncomputable def s2_D2:=(BL s2_G2x0)
set_option maxHeartbeats 0 in theorem s2_C2x0 : K true s2_T s2_t 1 s2_D1 s2_G2x0 = true := by decide +kernel
theorem s2_I2 : LevelNT true s2_T 2 s2_D2 := (LL s2_B s2_W s2_I1 s2_C2x0)
theorem s2_L : LowN true s2_R s2_T 3 := lowSearchT s2_B s2_I2 63 (rfl)
def s3_T : Nat := 0x18181818181818181818181818181818
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := rfl
def s3_Z : List SliceD := []
theorem s3_Y : ∀ s ∈ s3_Z, SliceN true s3_R s3_T s := by
  intro s hs; cases hs
def s3_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s3_t : Tabs := (0,9,s3_C.map (mkCut true s3_Z),(RN (RN (RN (RN (RL (3,2)) (RL (4,2))) (RL (3,0))) (RN (RL (4,0)) (RL (4,5)))) (RN (RN (RL (3,1)) (RL (4,6))) (RN (RL (3,7)) (RL (4,1))))),RE)
theorem s3_W : TabsP true s3_R s3_T s3_t := ⟨cutsGoodT s3_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s3_D1 : BTree StP := BL []
theorem s3_I1 : LevelNT true s3_T 1 s3_D1 := levelEmpty
noncomputable def s3_G2x0:=[([w1,w3,w482],[1,2,3,4,7]),([w1,w3,w446],[1,2,3,4,6]),([w1,w109,w0],[1,2,3,4,6]),([w401,w3,w0],[1,3,4,7])]
noncomputable def s3_G2x1:=[([w1,w3,w136],[1,2,3,4,6]),([w1,w430,w0],[2,3,4,6]),([w3,w48,w0],[1,2,3,4,7]),([w19,w30,w1],[1,7,9])]
noncomputable def s3_G2x2:=[([w256,w51,w0],[3,4,5]),([w1,w190,w3],[1,2,3,4,7]),([w389,w1,w0],[1,2,6,7]),([w183,w1,w0],[1,2,6,7]),([w230,w45,w3],[2,6,8]),([w353,w3,w0],[1,2,6,7]),([w254,w3,w0],[1,2,6,7])]
noncomputable def s3_D2:=(BN (BL s3_G2x0) (BN (BL s3_G2x1) (BL s3_G2x2)))
set_option maxHeartbeats 0 in theorem s3_C2x0 : K true s3_T s3_t 1 s3_D1 s3_G2x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s3_C2x1 : K true s3_T s3_t 1 s3_D1 s3_G2x1 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s3_C2x2 : K true s3_T s3_t 1 s3_D1 s3_G2x2 = true := by decide +kernel
theorem s3_I2 : LevelNT true s3_T 2 s3_D2 := (LN (LL s3_B s3_W s3_I1 s3_C2x0) (LN (LL s3_B s3_W s3_I1 s3_C2x1) (LL s3_B s3_W s3_I1 s3_C2x2)))
noncomputable def s3_G3x0:=[([w107,w1,w3,w0],[1,2,3,4,6,7,8,0]),([w230,w1,w3,w0],[1,2,3,4,6,7,0]),([w1,w3,w0,w20],[1,2,3,4,6,7,9,0]),([w30,w1,w3,w0],[1,2,3,4,6,7,0])]
noncomputable def s3_G3x1:=[([w256,w1,w3,w0],[1,2,3,4,6,7,0]),([w1,w3,w51,w0],[1,2,3,4,6,7,0]),([w240,w1,w3,w0],[1,2,3,4,5,6,7,0]),([w38,w1,w3,w0],[1,2,3,4,5,6,7,0]),([w1,w3,w0,w23],[1,2,3,4,6,7,8,0]),([w45,w1,w3,w0],[1,2,3,4,6,7,0]),([w1,w42,w3,w0],[1,2,3,4,6,7,9,0]),([w19,w1,w3,w0],[1,2,3,4,6,7,0])]
noncomputable def s3_D3:=(BN (BL s3_G3x0) (BL s3_G3x1))
set_option maxHeartbeats 0 in theorem s3_C3x0 : K true s3_T s3_t 2 s3_D2 s3_G3x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s3_C3x1 : K true s3_T s3_t 2 s3_D2 s3_G3x1 = true := by decide +kernel
theorem s3_I3 : LevelNT true s3_T 3 s3_D3 := (LN (LL s3_B s3_W s3_I2 s3_C3x0) (LL s3_B s3_W s3_I2 s3_C3x1))
noncomputable def s3_G4x0:=[([w1,w3,w0],[1,2,3,4,6,7,0])]
noncomputable def s3_D4:=(BL s3_G4x0)
set_option maxHeartbeats 0 in theorem s3_C4x0 : K true s3_T s3_t 3 s3_D3 s3_G4x0 = true := by decide +kernel
theorem s3_I4 : LevelNT true s3_T 4 s3_D4 := (LL s3_B s3_W s3_I3 s3_C4x0)
theorem s3_L : LowN true s3_R s3_T 5 := lowSearchT s3_B s3_I4 63 (rfl)
def s4_T : Nat := 0x18a818a818a818a818a818a818a818a8
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,4,12)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := rfl
def s4_Z : List SliceD := [(0x30303030303030303030303030303030,3,[0,3]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,3,[1,2,3]),(0xff00ff00ff00ff00ff00ff00ff00ff00,5,[0,1,2])]
theorem s4_Y : ∀ s ∈ s4_Z, SliceN true s4_R s4_T s := by
  unfold s4_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=4) s4_B s1_B s1_L rfl,mkSlice (w:=1) s4_B s2_B s2_L rfl,mkSlice (w:=8) s4_B s3_B s3_L rfl,by simp⟩
def s4_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RL (0,[])) (RL (2,[(0,0,2),(1,1,3)]))) (RN (RL (2,[(1,0,1)])) (RL (2,[(3,0,2)])))) (RN (RN (RL (1,[])) (RL (2,[(0,0,2)]))) (RN (RL (2,[(2,0,1)])) (RL (2,[])))))
def s4_t : Tabs := (8,15,s4_C.map (mkCut true s4_Z),(RN (RN (RN (RN (RL (12,14)) (RL (12,4))) (RN (RL (11,13)) (RL (5,0)))) (RN (RN (RL (11,10)) (RL (11,15))) (RN (RL (11,9)) (RL (7,14))))) (RN (RN (RN (RL (3,2)) (RL (5,13))) (RN (RL (5,1)) (RL (12,13)))) (RN (RN (RL (3,1)) (RL (7,15))) (RL (12,8))))),RE)
theorem s4_W : TabsP true s4_R s4_T s4_t := ⟨cutsGoodT s4_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s4_D1 : BTree StP := BL []
theorem s4_I1 : LevelNT true s4_T 1 s4_D1 := levelEmpty
noncomputable def s4_G2x0:=[([w109,w5,w13],[1,2,4,8,16]),([w22,w109,w5],[1,4,5])]
noncomputable def s4_D2:=(BL s4_G2x0)
set_option maxHeartbeats 0 in theorem s4_C2x0 : K true s4_T s4_t 1 s4_D1 s4_G2x0 = true := by decide +kernel
theorem s4_I2 : LevelNT true s4_T 2 s4_D2 := (LL s4_B s4_W s4_I1 s4_C2x0)
noncomputable def s4_G3x0:=[([w107,w1,w109,w5],[8,10,16]),([w1,w109,w5],[1,2,4,5,8,16,0]),([w107,w3,w5,w13],[1,2,4,6,8,10,11,13,16,0]),([w22,w107,w3,w5],[1,2,4,6,8,10,13,14,0]),([w1,w449,w5,w0],[1,2,4,5,6,9,12,13]),([w366,w1,w5,w0],[1,2,4,11,14]),([w22,w119,w3,w0],[1,2,4,8,10,15])]
noncomputable def s4_D3:=(BL s4_G3x0)
set_option maxHeartbeats 0 in theorem s4_C3x0 : K true s4_T s4_t 2 s4_D2 s4_G3x0 = true := by decide +kernel
theorem s4_I3 : LevelNT true s4_T 3 s4_D3 := (LL s4_B s4_W s4_I2 s4_C3x0)
noncomputable def s4_G4x0:=[([w107,w1,w109,w0,w4],[2,4,5,8,9,10,16,0]),([w1,w109,w0,w4],[1,2,3,4,5,8,9,10,16,20,0]),([w107,w1,w3,w5],[1,2,4,6,8,12,16,21,0]),([w398,w1,w3,w5,w0],[1,2,4,6,8,9,13,14,15,16,22,0]),([w1,w3,w5,w0,w13],[1,4,6,9,10,11,14,15,16,22,0]),([w22,w1,w3,w5,w0],[1,4,6,8,9,10,14,16,21,0]),([w119,w1,w3,w5,w0],[1,2,4,6,10,11,13,14,21,0])]
noncomputable def s4_D4:=(BL s4_G4x0)
set_option maxHeartbeats 0 in theorem s4_C4x0 : K true s4_T s4_t 3 s4_D3 s4_G4x0 = true := by decide +kernel
theorem s4_I4 : LevelNT true s4_T 4 s4_D4 := (LL s4_B s4_W s4_I3 s4_C4x0)
noncomputable def s4_G5x0:=[([w1,w3,w51,w0,w4],[1,2,3,4,5,6,7,8,9,16,17,18]),([w240,w1,w3,w0,w4],[1,2,3,6,8,9,10,11,12,16,17,18,19]),([w107,w1,w3,w0,w4],[1,2,3,4,8,9,12,16,17,18,21,0]),([w45,w1,w3,w0,w4],[1,2,3,4,6,9,11,16,17,21,22]),([w1,w3,w5,w0],[1,2,4,6,9,10,14,16,18,0])]
noncomputable def s4_D5:=(BL s4_G5x0)
set_option maxHeartbeats 0 in theorem s4_C5x0 : K true s4_T s4_t 4 s4_D4 s4_G5x0 = true := by decide +kernel
theorem s4_I5 : LevelNT true s4_T 5 s4_D5 := (LL s4_B s4_W s4_I4 s4_C5x0)
noncomputable def s4_G6x0:=[([w1,w3,w0,w4],[1,2,4,6,8,9,10,11,12,16,23,0])]
noncomputable def s4_D6:=(BL s4_G6x0)
set_option maxHeartbeats 0 in theorem s4_C6x0 : K true s4_T s4_t 5 s4_D5 s4_G6x0 = true := by decide +kernel
theorem s4_I6 : LevelNT true s4_T 6 s4_D6 := (LL s4_B s4_W s4_I5 s4_C6x0)
theorem s4_L : LowN true s4_R s4_T 7 := lowSearchT s4_B s4_I6 5 (rfl)
def s5_T : Nat := 0x2ce02ce02ce02ce02ce02ce02ce02ce0
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,2,10)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := rfl
def s5_Z : List SliceD := [(0x44444444444444444444444444444444,3,[2,3]),(0x88888888888888888888888888888888,3,[2,3]),(0xaa00aa00aa00aa00aa00aa00aa00aa00,3,[1,2])]
theorem s5_Y : ∀ s ∈ s5_Z, SliceN true s5_R s5_T s := by
  unfold s5_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=2) s5_B s1_B s1_L rfl,mkSlice (w:=3) s5_B s1_B s1_L rfl,mkSlice (w:=9) s5_B s1_B s1_L rfl,by simp⟩
def s5_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RL (1,[])))
def s5_t : Tabs := (3,6,s5_C.map (mkCut true s5_Z),(RN (RN (RN (RL (5,4)) (RL (10,2))) (RL (6,4))) (RN (RN (RL (10,9)) (RL (6,14))) (RL (10,8)))),RE)
theorem s5_W : TabsP true s5_R s5_T s5_t := ⟨cutsGoodT s5_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s5_D4 : BTree StP := BL []
theorem s5_I4 : LevelNT true s5_T 4 s5_D4 := levelEmpty
noncomputable def s5_G5x0:=[([w1,w3,w0,w4],[1,2,3,4,5,6,7,8,9])]
noncomputable def s5_D5:=(BL s5_G5x0)
set_option maxHeartbeats 0 in theorem s5_C5x0 : K true s5_T s5_t 4 s5_D4 s5_G5x0 = true := by decide +kernel
theorem s5_I5 : LevelNT true s5_T 5 s5_D5 := (LL s5_B s5_W s5_I4 s5_C5x0)
theorem s5_L : LowN true s5_R s5_T 6 := lowSearchT s5_B s5_I5 5 (rfl)
def s6_T : Nat := 0xacacacacacacacacacacacacacacacac
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := rfl
def s6_Z : List SliceD := []
theorem s6_Y : ∀ s ∈ s6_Z, SliceN true s6_R s6_T s := by
  intro s hs; cases hs
def s6_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s6_t : Tabs := (0,5,s6_C.map (mkCut true s6_Z),(RN (RN (RN (RL (2,0)) (RL (5,1))) (RL (3,0))) (RN (RL (2,1)) (RL (2,6)))),RE)
theorem s6_W : TabsP true s6_R s6_T s6_t := ⟨cutsGoodT s6_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s6_D1 : BTree StP := BL []
theorem s6_I1 : LevelNT true s6_T 1 s6_D1 := levelEmpty
noncomputable def s6_G2x0:=[([w1,w3,w0],[1,2,3,4,5])]
noncomputable def s6_D2:=(BL s6_G2x0)
set_option maxHeartbeats 0 in theorem s6_C2x0 : K true s6_T s6_t 1 s6_D1 s6_G2x0 = true := by decide +kernel
theorem s6_I2 : LevelNT true s6_T 2 s6_D2 := (LL s6_B s6_W s6_I1 s6_C2x0)
theorem s6_L : LowN true s6_R s6_T 3 := lowSearchT s6_B s6_I2 63 (rfl)
def s7_T : Nat := 0xbf80bf80bf80bf80bf80bf80bf80bf8
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := rfl
def s7_Z : List SliceD := [(0x11111111111111111111111111111111,3,[2,3]),(0x22222222222222222222222222222222,3,[2,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,3,[0,3,1])]
theorem s7_Y : ∀ s ∈ s7_Z, SliceN true s7_R s7_T s := by
  unfold s7_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s7_B s1_B s1_L rfl,mkSlice (w:=1) s7_B s1_B s1_L rfl,mkSlice (w:=0) s7_B s6_B s6_L rfl,by simp⟩
def s7_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RL (1,[])))
def s7_t : Tabs := (3,12,s7_C.map (mkCut true s7_Z),(RN (RN (RN (RN (RL (8,10)) (RL (8,12))) (RL (11,13))) (RN (RN (RL (4,2)) (RL (3,2))) (RL (4,0)))) (RN (RN (RN (RL (3,1)) (RL (11,10))) (RL (4,12))) (RN (RN (RL (8,0)) (RL (4,1))) (RL (9,12))))),RE)
theorem s7_W : TabsP true s7_R s7_T s7_t := ⟨cutsGoodT s7_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s7_D3 : BTree StP := BL []
theorem s7_I3 : LevelNT true s7_T 3 s7_D3 := levelEmpty
noncomputable def s7_G4x0:=[([w1,w0,w20,w4],[1,2,3,4,5,6,13,14]),([w1,w3,w0,w4,w73],[1,2,5,6,7,8,9,10,11,13,14,15]),([w27,w1,w3,w0,w4],[1,2,3,6,7,9,10,11,12,15])]
noncomputable def s7_D4:=(BL s7_G4x0)
set_option maxHeartbeats 0 in theorem s7_C4x0 : K true s7_T s7_t 3 s7_D3 s7_G4x0 = true := by decide +kernel
theorem s7_I4 : LevelNT true s7_T 4 s7_D4 := (LL s7_B s7_W s7_I3 s7_C4x0)
noncomputable def s7_G5x0:=[([w1,w3,w0,w4],[1,2,3,6,7,9,13,14,15,0])]
noncomputable def s7_D5:=(BL s7_G5x0)
set_option maxHeartbeats 0 in theorem s7_C5x0 : K true s7_T s7_t 4 s7_D4 s7_G5x0 = true := by decide +kernel
theorem s7_I5 : LevelNT true s7_T 5 s7_D5 := (LL s7_B s7_W s7_I4 s7_C5x0)
theorem s7_L : LowN true s7_R s7_T 6 := lowSearchT s7_B s7_I5 5 (rfl)
def s8_T : Nat := 0xeac8eac8eac8eac8eac8eac8eac8eac8
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := rfl
def s8_Z : List SliceD := []
theorem s8_Y : ∀ s ∈ s8_Z, SliceN true s8_R s8_T s := by
  intro s hs; cases hs
def s8_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s8_t : Tabs := (0,9,s8_C.map (mkCut true s8_Z),(RN (RN (RN (RN (RL (6,4)) (RL (9,5))) (RL (6,2))) (RN (RL (3,2)) (RL (9,0)))) (RN (RN (RL (3,1)) (RL (9,1))) (RN (RL (9,12)) (RL (6,12))))),RE)
theorem s8_W : TabsP true s8_R s8_T s8_t := ⟨cutsGoodT s8_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s8_D2 : BTree StP := BL []
theorem s8_I2 : LevelNT true s8_T 2 s8_D2 := levelEmpty
noncomputable def s8_G3x0:=[([w1,w3,w0,w4],[1,2,3,4,5,6,7,8,9])]
noncomputable def s8_D3:=(BL s8_G3x0)
set_option maxHeartbeats 0 in theorem s8_C3x0 : K true s8_T s8_t 2 s8_D2 s8_G3x0 = true := by decide +kernel
theorem s8_I3 : LevelNT true s8_T 3 s8_D3 := (LL s8_B s8_W s8_I2 s8_C3x0)
theorem s8_L : LowN true s8_R s8_T 4 := lowSearchT s8_B s8_I3 5 (rfl)
def s9_T : Nat := 0xbeaf8c80beaf8c80beaf8c80beaf8c8
def s9_R : List Nat := [0,1,2,3,4]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,4,12),(4,1,17)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := rfl
def s9_Z : List SliceD := [(0x55555555555555555555555555555555,7,[2,1,3,4]),(0x33333333333333333333333333333333,6,[0,3,4,2]),(0x20202020202020202020202020202020,3,[3,4]),(0x55550000555500005555000055550000,5,[1,2,3]),(0x22002200220022002200220022002200,3,[2,4]),(0x11001100110011001100110011001100,3,[2,4]),(0xff00ff00ff00ff00ff00ff00ff00ff00,6,[0,1,2,4]),(0xff00ff00ff00ff00ff00ff00ff00ff,4,[0,1,2,4]),(0xcccc0000cccc0000cccc0000cccc0000,3,[0,2,3]),(0xf000f000f000f000f000f000f000f00,3,[0,4,1]),(0xffff0000ffff0000ffff0000ffff,4,[1,2,3,0]),(0x33330000333300003333000033330000,3,[0,3,2]),(0xcc00cc00cc00cc00cc00cc00cc00cc00,3,[0,2,4]),(0x50505050505050505050505050505050,3,[1,3,4])]
theorem s9_Y : ∀ s ∈ s9_Z, SliceN true s9_R s9_T s := by
  unfold s9_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s9_B s4_B s4_L rfl,mkSlice (w:=0) s9_B s5_B s5_L rfl,mkSlice (w:=5) s9_B s1_B s1_L rfl,mkSlice (w:=16) s9_B s3_B s3_L rfl,mkSlice (w:=9) s9_B s1_B s1_L rfl,mkSlice (w:=8) s9_B s1_B s1_L rfl,mkSlice (w:=8) s9_B s7_B s7_L rfl,mkSlice (w:=0) s9_B s8_B s8_L rfl,mkSlice (w:=18) s9_B s2_B s2_L rfl,mkSlice (w:=8) s9_B s6_B s6_L rfl,mkSlice (w:=0) s9_B s8_B s8_L rfl,mkSlice (w:=16) s9_B s2_B s2_L rfl,mkSlice (w:=10) s9_B s2_B s2_L rfl,mkSlice (w:=4) s9_B s2_B s2_L rfl,by simp⟩
def s9_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RL (0,[])) (RL (3,[(2,0,1),(2,2,3)]))) (RL (3,[(2,1,2)]))) (RN (RN (RL (7,[])) (RL (3,[(0,1,2),(2,0,3)]))) (RL (3,[(0,1,2),(1,0,3)])))) (RN (RN (RN (RL (3,[])) (RL (3,[(1,1,2)]))) (RL (3,[(3,0,2)]))) (RN (RL (3,[(0,1,2)])) (RL (0,[(0,0,2),(1,1,4),(0,2,3)]))))) (RN (RN (RN (RN (RL (1,[(1,0,3)])) (RL (0,[(2,0,1)]))) (RL (6,[(1,1,2)]))) (RN (RL (3,[(3,0,1)])) (RL (13,[])))) (RN (RN (RN (RL (5,[])) (RL (0,[(0,0,2),(0,2,3),(1,0,5)]))) (RL (12,[]))) (RN (RL (9,[])) (RL (0,[(3,0,2)])))))) (RN (RN (RN (RN (RN (RL (1,[])) (RL (6,[(1,2,3)]))) (RL (0,[(1,0,1)]))) (RN (RL (3,[(0,0,2)])) (RL (6,[(3,2,3)])))) (RN (RN (RN (RL (4,[])) (RL (3,[(0,0,1)]))) (RL (11,[]))) (RN (RL (3,[(1,0,1)])) (RL (0,[(0,0,2),(0,2,3)]))))) (RN (RN (RN (RN (RL (2,[])) (RL (3,[(1,0,2),(0,1,3)]))) (RL (10,[]))) (RN (RL (8,[])) (RL (0,[(0,0,2)])))) (RN (RN (RN (RL (6,[])) (RL (0,[(0,2,3),(1,0,4)]))) (RL (0,[(0,0,2),(1,1,4)]))) (RN (RL (3,[(3,1,2)])) (RL (0,[(0,2,3)])))))))
def s9_t : Tabs := (41,78,s9_C.map (mkCut true s9_Z),(RN (RN (RN (RN (RN (RN (RN (RL (17,16)) (RL (11,1))) (RL (21,5))) (RN (RL (24,8)) (RL (12,10)))) (RN (RN (RN (RL (21,20)) (RL (12,20))) (RL (27,31))) (RN (RL (24,26)) (RL (24,0))))) (RN (RN (RN (RN (RL (3,2)) (RL (14,26))) (RL (19,2))) (RN (RL (22,30)) (RL (3,9)))) (RN (RN (RN (RL (25,29)) (RL (12,0))) (RL (6,4))) (RN (RL (25,9)) (RL (14,8)))))) (RN (RN (RN (RN (RN (RL (3,5)) (RL (6,20))) (RL (3,0))) (RN (RL (7,5)) (RL (27,29)))) (RN (RN (RN (RL (12,4)) (RL (27,9))) (RL (3,28))) (RN (RL (22,20)) (RL (6,8))))) (RN (RN (RN (RN (RL (14,29)) (RL (19,1))) (RL (19,28))) (RN (RL (17,1)) (RL (24,18)))) (RN (RN (RL (21,29)) (RL (23,31))) (RN (RL (13,5)) (RL (6,18))))))) (RN (RN (RN (RN (RN (RN (RL (3,1)) (RL (14,4))) (RL (3,10))) (RN (RL (11,10)) (RL (22,16)))) (RN (RN (RN (RL (13,9)) (RL (22,4))) (RL (6,10))) (RN (RL (24,28)) (RL (6,0))))) (RN (RN (RN (RN (RL (11,9)) (RL (11,31))) (RL (12,29))) (RN (RL (14,30)) (RL (14,10)))) (RN (RN (RN (RL (19,18)) (RL (24,9))) (RL (24,20))) (RN (RL (12,5)) (RL (22,2)))))) (RN (RN (RN (RN (RN (RL (6,1)) (RL (6,30))) (RL (27,26))) (RN (RL (6,2)) (RL (22,26)))) (RN (RN (RN (RL (17,18)) (RL (24,1))) (RL (13,28))) (RN (RL (12,28)) (RL (3,29))))) (RN (RN (RN (RN (RL (12,9)) (RL (17,5))) (RL (17,20))) (RN (RL (12,8)) (RL (17,9)))) (RN (RN (RL (24,16)) (RL (15,31))) (RN (RL (22,18)) (RL (19,31)))))))),RE)
theorem s9_W : TabsP true s9_R s9_T s9_t := ⟨cutsGoodT s9_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s9_D2 : BTree StP := BL []
theorem s9_I2 : LevelNT true s9_T 2 s9_D2 := levelEmpty
noncomputable def s9_G3x0:=[([w10,w23,w7,w31],[1,2,5,7,25,103]),([w173,w5,w137,w2],[7,17,82]),([w5,w137,w7,w31],[1,7,82]),([w151,w23,w7,w31],[2,5,9,25,36]),([w47,w49,w7,w6],[1,2,5,25,36,93]),([w0,w125,w7,w6],[1,7,11,25,41,103]),([w10,w49,w7,w6],[1,2,5,25,36,93])]
noncomputable def s9_D3:=(BL s9_G3x0)
set_option maxHeartbeats 0 in theorem s9_C3x0 : K true s9_T s9_t 2 s9_D2 s9_G3x0 = true := by decide +kernel
theorem s9_I3 : LevelNT true s9_T 3 s9_D3 := (LL s9_B s9_W s9_I2 s9_C3x0)
noncomputable def s9_G4x0:=[([w1,w89,w0,w7,w6],[2,16,20,21,23,33,84,85,100]),([w10,w3,w5,w23,w31],[1,2,5,8,22,24,25,91,0]),([w1,w76,w0,w7,w6],[2,16,21,25,84,103]),([w1,w0,w82,w44,w7],[2,16,20,21,23,33,84,85,100]),([w3,w0,w49,w6,w86],[2,3,5,8,9,13,15,16,25,93]),([w1,w0,w67,w7,w6],[16,23,47,84,103]),([w0,w67,w13,w7,w6],[1,2,16,20,23,25,41,84,107]),([w1,w260,w0,w7,w6],[16,20,21,41,84,103])]
noncomputable def s9_G4x1:=[([w59,w10,w1,w7,w2],[1,5,11,16,20,25,93]),([w1,w5,w40,w17,w2],[1,5,11,13,23,33,84,101]),([w113,w0,w13,w7,w6],[2,5,16,23,33,47,84,103])]
noncomputable def s9_G4x2:=[([w1,w0,w7,w94,w2],[11,16,21,23,25,33,41,84,85]),([w47,w49,w7,w4,w2],[1,2,5,16,21,25,93,0]),([w8,w0,w13,w7,w6],[1,5,16,20,22,23,25,33,45,84]),([w50,w0,w13,w7,w6],[1,2,5,7,8,9,16,20,23,25,33])]
noncomputable def s9_G4x3:=[([w28,w52,w1,w3,w0],[1,10,11,15,16,18,20,21,22]),([w28,w118,w1,w3,w0],[1,10,11,15,16,18,20,21,25,27]),([w14,w8,w1,w5,w17],[1,2,5,11,13,16,20,23,33,84])]
noncomputable def s9_G4x4:=[([w3,w5,w23,w31,w306],[2,5,13,25,26,36,39,91,94]),([w48,w0,w7,w6,w2],[2,21,25,33,41,84,85,93]),([w14,w52,w1,w3,w4],[1,2,10,11,13,16,17,18,20,25,27]),([w14,w118,w1,w3,w4],[1,2,10,11,13,16,17,18,20,25,27]),([w1,w5,w0,w43,w17],[2,22,23,82,84,85]),([w1,w5,w0,w43,w166],[2,11,23,33,73,82,84,85])]
noncomputable def s9_G4x5:=[([w223,w8,w1,w3,w5],[1,5,11,13,16,20,25,41]),([w22,w8,w0,w7,w6],[1,2,9,16,21,23,25,33,36,85]),([w8,w1,w5,w0,w166],[2,11,22,23,33,73,84,85]),([w8,w1,w277,w0,w6],[2,16,20,21,23,33,84,85,100]),([w50,w175,w1,w0,w4],[1,2,9,16,17,18,20,22,25,33,42])]
noncomputable def s9_G4x6:=[([w3,w5,w0,w125,w6],[5,16,20,22,25,84,91,0]),([w14,w157,w3,w5,w6],[1,9,11,22,25,27,36,41]),([w3,w0,w77,w13,w6],[1,2,7,13,15,17,20,23,25,36]),([w1,w0,w77,w7,w6],[1,2,5,9,13,16,17,23,48,101]),([w1,w5,w0,w100,w6],[2,11,16,19,20,22,84,103]),([w1,w0,w43,w7,w6],[2,16,20,23,33,46,84,85,100]),([w1,w0,w43,w208,w4],[1,2,9,10,11,16,17,18,33,85])]
noncomputable def s9_G4x7:=[([w151,w3,w5,w23,w31],[2,5,8,24,25,36,93,94,0]),([w1,w0,w83,w7,w6],[2,16,21,27,84,103]),([w0,w49,w7,w6,w2],[1,2,5,9,16,21,23,25,33,41,84]),([w1,w0,w82,w43,w7],[2,16,20,23,33,46,84,85,100]),([w10,w49,w7,w4,w2],[1,2,5,16,21,25,93,0]),([w171,w50,w1,w0,w6],[1,5,13,16,20,23,27,36,41,90])]
noncomputable def s9_G4x8:=[([w10,w23,w7,w63,w2],[2,9,11,18,21,25,93,103,0]),([w5,w23,w7,w31,w2],[1,2,5,21,25,82,85,93,103,0]),([w1,w0,w44,w7,w6],[16,21,23,84,85,90]),([w0,w125,w100,w4,w2],[8,11,13,15,16,82]),([w22,w40,w7,w4,w2],[7,17,20,33,82,84]),([w5,w0,w13,w100,w6],[7,11,16,20,25,84,85,107])]
noncomputable def s9_G4x9:=[([w323,w0,w13,w4,w2],[1,2,13,15,17,18,20,23,25])]
noncomputable def s9_G4x10:=[([w88,w1,w0,w7,w6],[16,21,23,84,85,90]),([w47,w1,w0,w7,w6],[5,9,11,21,25,36,90,93])]
noncomputable def s9_G4x11:=[([w10,w1,w0,w7,w69],[5,9,11,14,21,22,25,93]),([w52,w1,w0,w7,w6],[1,9,16,23,25,31,48,103]),([w118,w1,w0,w29,w4],[1,5,10,20,23,25,27,31,103]),([w8,w3,w0,w207,w4],[1,11,13,15,20,22,25,47]),([w131,w3,w0,w13,w6],[1,13,15,20,22,25,36]),([w50,w22,w0,w7,w6],[1,2,7,9,11,16,23,33,36,103]),([w347,w1,w0,w7,w4],[1,9,18,20,23,25,27,49,103])]
noncomputable def s9_G4x12:=[([w1,w5,w0,w44,w17],[2,22,23,82,84,85]),([w0,w13,w7,w6,w15],[2,7,16,23,33,84,103,0]),([w8,w1,w0,w82,w95],[2,5,9,10,13,20,21,47,100]),([w0,w13,w7,w6,w104],[1,2,7,13,16,17,23,25,33,41,103,107]),([w321,w1,w0,w7,w6],[1,20,25,27,36,41,103]),([w14,w1,w270,w5,w6],[2,5,11,13,19,25,36,84,117])]
noncomputable def s9_G4x13:=[([w127,w132,w3,w5,w6],[2,8,25,36,41,84]),([w3,w48,w5,w6,w35],[1,2,5,10,13,16,17,22,25,26,41]),([w32,w5,w12,w7,w2],[1,5,17,20,21,22,82]),([w10,w1,w12,w7,w6],[1,2,5,10,20,22,25,32,36,93,0]),([w5,w49,w7,w6,w2],[1,2,5,16,21,23,25,41,49,84,0]),([w133,w5,w12,w7,w2],[1,5,17,20,21,22,82])]
noncomputable def s9_G4x14:=[([w5,w137,w7,w63,w2],[1,5,7,17,21,82,0]),([w10,w1,w3,w5,w94],[1,5,10,11,13,16,19,25,48,60]),([w177,w1,w3,w12,w6],[1,10,11,16,23,47,85,90]),([w221,w47,w1,w3,w6],[1,2,5,10,20,21,25,32,36,93]),([w52,w1,w0,w43,w4],[1,2,9,10,11,16,18,22,25,45,82]),([w12,w13,w7,w6,w2],[1,2,5,16,20,25,41,84])]
noncomputable def s9_G4x15:=[([w1,w5,w283,w17,w2],[11,13,84,85]),([w79,w12,w7,w6,w2],[1,2,16,20,21,23,25,32,36,41,85]),([w79,w47,w3,w12,w6],[1,2,8,11,20,23,25,28,36,93,114]),([w1,w3,w161,w57,w2],[1,11,13,20,22,23,30,101]),([w115,w50,w18,w1,w4],[1,2,6,10,11,16,18,20,25,33])]
noncomputable def s9_G4x16:=[([w10,w45,w1,w7,w6],[1,2,9,11,16,22,23,36,103]),([w10,w1,w0,w7,w31],[2,5,11,16,20,22,36,103,0]),([w48,w5,w7,w6,w2],[2,25,41,49,84,85]),([w10,w3,w48,w5,w6],[1,2,5,10,11,13,16,22,25,49,93]),([w1,w5,w7,w94,w2],[16,19,23,25,41,60,82,84,85]),([w1,w3,w5,w94,w35],[1,5,10,13,15,16,19,20,25,26,41]),([w22,w12,w7,w6,w2],[1,2,16,20,21,23,25,32,36,41,85])]
noncomputable def s9_G4x17:=[([w173,w5,w23,w7,w2],[1,7,17,82,85,0]),([w231,w1,w7,w4,w2],[2,9,17,20,23,25,93]),([w10,w1,w23,w7,w6],[1,2,9,16,20,22,23,25,43,103]),([w47,w3,w12,w49,w6],[2,4,16,21,25,37,114,0]),([w154,w1,w16,w0,w15],[1,2,9,11,13,15,16,21,28,45]),([w1,w3,w5,w284,w2],[1,11,13,16,22,23,82,101]),([w1,w12,w57,w95,w2],[1,5,20,21,22,23,82])]
noncomputable def s9_G4x18:=[([w0,w125,w7,w4,w2],[1,7,17,82,84,103,0])]
noncomputable def s9_G4x19:=[([w5,w23,w7,w31],[2,5,7,16,25,36,39,82,85,93,0]),([w19,w1,w12,w6,w86],[1,2,5,10,13,17,25,27,32,36]),([w19,w10,w1,w7,w6],[1,2,5,16,20,23,48,60,101]),([w19,w181,w1,w3,w4],[1,5,19,20,22,23,32,93]),([w12,w49,w7,w6,w2],[1,2,5,16,20,21,23,25,41,84,0]),([w3,w12,w49,w6,w86],[1,2,5,8,13,16,17,21,25,26,41]),([w47,w1,w12,w7,w6],[1,5,10,16,20,23,47,90,0])]
noncomputable def s9_G4x20:=[([w151,w1,w0,w7,w31],[2,5,11,20,21,25,36,47,93,0]),([w19,w47,w1,w12,w6],[1,2,4,5,11,16,25,47,90]),([w235,w1,w0,w95,w2],[2,5,9,10,20,23,32,100]),([w115,w1,w43,w7,w4],[16,17,19,20,23,26,42,82]),([w178,w1,w0,w7,w2],[5,9,11,20,25,46,93]),([w10,w1,w0,w7,w85],[5,9,11,20,25,46,93])]
noncomputable def s9_G4x21:=[([w1,w3,w110,w204,w4],[1,10,13,15,16,18,20,22,90]),([w1,w3,w12,w204,w6],[1,13,15,16,17,23,26,36,90]),([w47,w1,w3,w6,w217],[1,2,5,13,16,23,25,36]),([w10,w32,w0,w7,w2],[1,2,5,9,17,20,27,32]),([w10,w133,w0,w7,w2],[1,2,5,9,17,20,27,32]),([w10,w1,w0,w7,w210],[1,2,9,16,17,27,47,48])]
noncomputable def s9_D4:=(BN (BN (BN (BN (BL s9_G4x0) (BL s9_G4x1)) (BN (BN (BL s9_G4x2) (BN (BL s9_G4x3) (BL s9_G4x4))) (BN (BL s9_G4x5) (BL s9_G4x6)))) (BN (BN (BL s9_G4x7) (BL s9_G4x8)) (BN (BN (BL s9_G4x9) (BN (BL s9_G4x10) (BL s9_G4x11))) (BL s9_G4x12)))) (BN (BN (BN (BN (BL s9_G4x13) (BL s9_G4x14)) (BL s9_G4x15)) (BN (BL s9_G4x16) (BL s9_G4x17))) (BN (BL s9_G4x18) (BN (BN (BL s9_G4x19) (BL s9_G4x20)) (BL s9_G4x21)))))
set_option maxHeartbeats 0 in theorem s9_C4x0 : K true s9_T s9_t 3 s9_D3 s9_G4x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C4x1 : K true s9_T s9_t 3 s9_D3 s9_G4x1 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C4x2 : K true s9_T s9_t 3 s9_D3 s9_G4x2 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C4x3 : K true s9_T s9_t 3 s9_D3 s9_G4x3 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C4x4 : K true s9_T s9_t 3 s9_D3 s9_G4x4 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C4x5 : K true s9_T s9_t 3 s9_D3 s9_G4x5 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C4x6 : K true s9_T s9_t 3 s9_D3 s9_G4x6 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C4x7 : K true s9_T s9_t 3 s9_D3 s9_G4x7 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C4x8 : K true s9_T s9_t 3 s9_D3 s9_G4x8 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C4x9 : K true s9_T s9_t 3 s9_D3 s9_G4x9 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C4x10 : K true s9_T s9_t 3 s9_D3 s9_G4x10 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C4x11 : K true s9_T s9_t 3 s9_D3 s9_G4x11 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C4x12 : K true s9_T s9_t 3 s9_D3 s9_G4x12 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C4x13 : K true s9_T s9_t 3 s9_D3 s9_G4x13 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C4x14 : K true s9_T s9_t 3 s9_D3 s9_G4x14 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C4x15 : K true s9_T s9_t 3 s9_D3 s9_G4x15 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C4x16 : K true s9_T s9_t 3 s9_D3 s9_G4x16 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C4x17 : K true s9_T s9_t 3 s9_D3 s9_G4x17 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C4x18 : K true s9_T s9_t 3 s9_D3 s9_G4x18 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C4x19 : K true s9_T s9_t 3 s9_D3 s9_G4x19 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C4x20 : K true s9_T s9_t 3 s9_D3 s9_G4x20 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C4x21 : K true s9_T s9_t 3 s9_D3 s9_G4x21 = true := by decide +kernel
theorem s9_I4 : LevelNT true s9_T 4 s9_D4 := (LN (LN (LN (LN (LL s9_B s9_W s9_I3 s9_C4x0) (LL s9_B s9_W s9_I3 s9_C4x1)) (LN (LN (LL s9_B s9_W s9_I3 s9_C4x2) (LN (LL s9_B s9_W s9_I3 s9_C4x3) (LL s9_B s9_W s9_I3 s9_C4x4))) (LN (LL s9_B s9_W s9_I3 s9_C4x5) (LL s9_B s9_W s9_I3 s9_C4x6)))) (LN (LN (LL s9_B s9_W s9_I3 s9_C4x7) (LL s9_B s9_W s9_I3 s9_C4x8)) (LN (LN (LL s9_B s9_W s9_I3 s9_C4x9) (LN (LL s9_B s9_W s9_I3 s9_C4x10) (LL s9_B s9_W s9_I3 s9_C4x11))) (LL s9_B s9_W s9_I3 s9_C4x12)))) (LN (LN (LN (LN (LL s9_B s9_W s9_I3 s9_C4x13) (LL s9_B s9_W s9_I3 s9_C4x14)) (LL s9_B s9_W s9_I3 s9_C4x15)) (LN (LL s9_B s9_W s9_I3 s9_C4x16) (LL s9_B s9_W s9_I3 s9_C4x17))) (LN (LL s9_B s9_W s9_I3 s9_C4x18) (LN (LN (LL s9_B s9_W s9_I3 s9_C4x19) (LL s9_B s9_W s9_I3 s9_C4x20)) (LL s9_B s9_W s9_I3 s9_C4x21)))))
noncomputable def s9_G5x0:=[([w45,w1,w0,w7,w6,w2],[9,11,16,21,23,33,84,103,107,0]),([w10,w45,w1,w7,w4,w2],[1,2,5,9,16,20,21,24,42,93,103,0]),([w180,w1,w0,w7,w4,w2],[22,23,82,84,103]),([w28,w1,w3,w40,w4,w2],[1,6,10,13,15,18,27,32,98]),([w229,w3,w0,w57,w2],[1,2,5,20,21,82,85,87,111]),([w1,w3,w55,w40,w4,w2],[1,5,6,16,26,27,32,82,98,101]),([w1,w3,w5,w0,w67,w6],[2,3,16,23,25,82,84,91,0]),([w1,w0,w7,w4,w214,w2],[9,14,16,22,33,82,93])]
noncomputable def s9_G5x1:=[([w173,w1,w5,w0,w7,w2],[1,17,20,21,22,27,82,93,101,0]),([w19,w1,w12,w0,w6,w2],[2,11,21,25,27,33,84,85,90,93]),([w8,w1,w3,w12,w9,w4],[1,9,16,20,21,25,82,90,100])]
noncomputable def s9_G5x2:=[([w1,w51,w5,w0,w17,w2],[1,2,22,23,82,84,85]),([w1,w3,w5,w0,w215,w2],[1,11,16,20,21,22,23,36,82,84,87]),([w38,w1,w5,w0,w17,w2],[5,11,16,19,20,21,22,23,27,84]),([w1,w91,w0,w46,w2],[2,6,16,19,20,22,23,84,85,87,100]),([w1,w3,w5,w0,w69,w15],[1,2,11,16,22,23,33,84,85,101]),([w1,w3,w5,w0,w17,w2],[1,2,11,16,22,23,82,84,85,101]),([w1,w3,w276,w0,w6,w2],[5,6,10,16,22,31,82,90,114]),([w1,w3,w467,w0,w6,w2],[5,6,9,10,11,16,21,23,25,32,36,87,104]),([w32,w5,w0,w7,w2],[1,2,5,9,17,20,21,22,27,32,39,82,87,0]),([w3,w5,w0,w67,w13,w6],[2,16,20,23,25,82,84,91,108,0]),([w22,w3,w5,w0,w17,w2],[1,2,5,11,16,20,21,22,23,82,84,85]),([w133,w5,w0,w7,w2],[1,2,5,9,17,20,21,22,27,32,41,82,87,0]),([w1,w3,w5,w0,w166,w2],[1,2,5,11,16,20,21,25,32,82,84,0]),([w18,w1,w5,w0,w17,w2],[1,2,5,11,16,20,21,25,32,82,84,100,0]),([w18,w1,w5,w0,w166,w2],[1,2,5,11,16,20,21,25,32,82,84,100,0]),([w1,w3,w277,w0,w6,w2],[1,5,11,16,20,21,25,32,84,103,0]),([w14,w132,w1,w3,w5,w6],[1,2,5,11,16,20,22,23,25,33,41,76,84,93,0]),([w1,w3,w56,w0,w17,w2],[9,10,11,18,20,21,22,23,87]),([w1,w3,w464,w0,w4,w2],[1,10,15,16,31,82,90,98,114]),([w1,w3,w466,w0,w4,w2],[9,10,11,17,18,20,21,22,87]),([w1,w3,w273,w0,w17,w2],[1,2,9,10,11,22,23,30,101]),([w1,w3,w455,w0,w6,w4],[2,3,10,17,23,25,31,48,91]),([w112,w14,w58,w1,w3,w4],[1,2,5,10,11,16,20,25,29,31,36,69]),([w337,w1,w3,w0,w6,w4],[2,10,20,22,23,25,27,29,31,94])]
noncomputable def s9_G5x3:=[([w10,w3,w5,w23,w63,w2],[1,2,8,11,18,24,25,27,91,93,105,0]),([w10,w3,w48,w5,w4,w2],[1,2,5,10,11,13,16,22,24,25,49,82,93,0]),([w1,w3,w5,w0,w82,w44],[2,11,16,20,23,27,33,46,84,85,100,0]),([w26,w10,w11,w1,w3,w0],[5,9,10,11,19,21,22,29,30,33,38,93]),([w113,w3,w5,w0,w13,w6],[2,5,16,20,23,25,30,33,46,84,91,0]),([w249,w1,w0,w4,w2],[2,16,20,23,25,28,51,66,82,85]),([w175,w1,w0,w4,w2],[5,13,19,20,23,93,100,119]),([w10,w1,w0,w7,w6],[2,5,9,16,20,23,27,32,33,36,48,87,90,103,0]),([w1,w0,w7,w6,w102,w2],[1,11,20,25,41,84,103,107]),([w1,w0,w29,w4,w102,w2],[2,6,10,20,27,31,36,98,103]),([w152,w1,w3,w4,w2],[1,2,13,20,23,25,36,46,64,69,87,98])]
noncomputable def s9_G5x4:=[([w10,w1,w23,w7,w4,w2],[2,7,9,16,20,22,25,42,82,93,103,0]),([w1,w76,w3,w5,w0,w6],[2,3,16,22,25,84,91,95,0]),([w47,w1,w3,w12,w0,w6],[2,3,5,9,11,21,25,30,33,36,90,93,0]),([w47,w3,w12,w49,w4,w2],[1,2,4,5,16,21,22,25,93,114,0])]
noncomputable def s9_G5x5:=[([w1,w89,w3,w5,w0,w6],[2,11,16,20,22,23,33,84,91,100,0]),([w8,w1,w3,w12,w0,w6],[1,16,21,23,25,33,84,85,90,100]),([w345,w1,w3,w0,w6,w2],[5,6,9,10,11,13,15,20,25,33,36,87,93]),([w397,w3,w0,w4,w2],[20,22,23,82,84,90]),([w423,w3,w0,w4,w2],[1,8,9,11,13,22,23,84,87,90]),([w232,w3,w0,w4,w2],[1,2,5,6,20,23,27,32,82,84,87,105]),([w1,w0,w13,w7,w6,w2],[1,2,16,20,47,84,103,107,0]),([w1,w0,w13,w29,w4,w2],[10,17,19,22,23,31,93,103]),([w3,w0,w13,w7,w6,w2],[1,2,5,16,20,23,30,32,47,84,91,0]),([w0,w13,w7,w6,w2],[5,9,16,19,20,23,25,33,36,41,47,84,87,0]),([w0,w13,w7,w4,w2],[2,5,7,16,17,82,87,93,102,103]),([w3,w0,w13,w29,w4,w2],[5,8,9,20,22,33,87,93]),([w0,w13,w29,w4,w2],[1,5,7,8,17,19,20,25,87,93,103]),([w3,w0,w207,w13,w4,w2],[2,3,13,15,17,25,33,91]),([w0,w78,w7,w4,w2],[2,5,9,16,23,44,82,87,93,103]),([w1,w0,w78,w29,w4,w2],[2,10,17,23,31,82,98,103]),([w3,w0,w78,w29,w4,w2],[5,9,10,20,33,48,87,93]),([w0,w78,w29,w4,w2],[2,5,9,17,24,27,41,48,87,93,98])]
noncomputable def s9_G5x6:=[([w1,w42,w0,w7,w6,w2],[5,11,19,21,25,49,84,90,93,103,0]),([w1,w12,w0,w7,w6,w2],[2,5,9,21,25,33,36,84,90,93,103,0]),([w421,w3,w0,w4,w2],[1,6,11,13,15,17,20,23,82,99]),([w1,w199,w0,w7,w4,w2],[17,22,23,82,84,103]),([w22,w3,w5,w40,w4,w2],[2,5,6,17,20,22,24,33,82,84,0]),([w1,w3,w5,w40,w6,w2],[1,2,5,11,13,16,20,27,32,36,90,93,101,0]),([w112,w14,w1,w3,w5,w6],[1,2,5,11,20,22,25,29,31,36,41,84]),([w245,w1,w0,w4,w2],[2,10,13,18,19,23,33,84,85,87])]
noncomputable def s9_G5x7:=[([w1,w3,w0,w139,w6,w2],[1,16,23,33,82,84,85,87,101]),([w1,w3,w0,w290,w4,w2],[5,9,10,11,16,19,22,27,33,90,93]),([w1,w3,w12,w0,w6,w15],[1,2,11,16,21,23,33,84,85,90]),([w28,w8,w1,w3,w0,w4],[1,2,6,10,11,17,18,20,23,33,94]),([w154,w1,w9,w0,w4,w15],[2,9,10,15,17,18,20,28,84,90,0]),([w1,w3,w0,w284,w4,w2],[1,9,11,23,79,82,90,98,100,101,0]),([w340,w8,w1,w3,w0,w4],[2,5,6,10,18,20,25,98,100]),([w1,w3,w0,w77,w6,w4],[2,5,6,13,17,20,23,36,100,101]),([w8,w3,w16,w0,w13,w4],[1,2,6,8,13,15,16,17,18,20,22,33,82,91]),([w8,w3,w5,w0,w13,w6],[1,2,5,16,20,22,23,30,33,84,91,0]),([w8,w1,w16,w0,w7,w4],[1,2,6,9,10,16,17,18,20,21,22,25,33,41,42,82,100]),([w8,w1,w5,w0,w7,w6],[1,2,9,16,23,25,33,48,84,101,0]),([w27,w8,w1,w3,w54,w4],[1,2,6,11,13,16,17,18,23,48,84,94]),([w22,w3,w0,w84,w4,w2],[1,2,8,11,14,18,21,22,24,32,103]),([w18,w1,w0,w84,w4,w2],[1,2,10,11,14,15,16,18,22,32,80,90]),([w50,w1,w16,w0,w7,w4],[1,2,6,7,9,10,16,17,18,20,21,25,33,41,42,44,82,0]),([w50,w1,w5,w0,w7,w6],[1,2,9,11,16,19,23,25,33,48,101,0]),([w331,w1,w0,w7,w4,w2],[5,9,16,21,27,33,74,82,87,90,93]),([w117,w1,w0,w29,w4,w2],[5,9,11,16,27,87,90,93,98]),([w14,w129,w1,w3,w4,w2],[1,9,10,11,13,16,17,18,19,20,23,25,56,90])]
noncomputable def s9_G5x8:=[([w247,w1,w0,w7,w4,w2],[16,23,28,51,82,85]),([w19,w1,w0,w7,w6,w2],[1,2,5,11,16,21,23,27,33,84,85,87,90,0]),([w19,w1,w0,w29,w4,w2],[5,9,11,16,33,87,90,93,98,101]),([w1,w3,w110,w0,w4,w15],[1,2,10,11,17,20,22,23,28,47,82,90]),([w3,w5,w0,w13,w69,w2],[5,9,11,14,19,25,30,33,47,82,84,93]),([w1,w5,w0,w7,w69,w2],[5,9,14,19,21,25,33,47,82,84,93,0]),([w79,w47,w3,w12,w4,w2],[1,2,5,8,16,20,21,24,25,93,114,0]),([w14,w27,w1,w3,w4,w15],[1,2,10,11,13,16,17,18,20,23,41,64,84]),([w10,w1,w3,w0,w281,w2],[2,5,9,15,22,27,93,104]),([w14,w1,w3,w0,w168,w2],[2,5,9,10,11,19,25,33,93])]
noncomputable def s9_G5x9:=[([w1,w5,w0,w7,w4,w169],[17,22,23,82,84,103]),([w1,w0,w7,w4,w169],[17,22,23,82,84,103]),([w1,w3,w5,w6,w37,w15],[1,2,10,11,16,20,22,23,28,36,41,46,84,117]),([w157,w3,w16,w0,w6,w4],[1,8,9,11,13,17,25,27,36,69,84,91,94,101]),([w1,w3,w16,w0,w77,w4],[1,2,6,9,13,15,16,17,18,19,20,22,25,28,33,42,44,90]),([w1,w3,w5,w0,w77,w6],[1,2,5,9,16,17,19,20,23,25,33,48,73,101,0]),([w1,w3,w5,w0,w43,w6],[2,11,16,20,23,33,45,73,82,84,91,0]),([w18,w1,w16,w0,w43,w4],[1,2,6,10,11,13,15,16,17,18,20,22,25,33,82,85,0]),([w18,w1,w5,w0,w43,w6],[1,2,11,16,20,23,25,33,36,46,84,100,0]),([w97,w1,w3,w0,w2,w35],[1,2,5,9,11,22,27,42,93,112])]
noncomputable def s9_G5x10:=[([w48,w0,w7,w4,w2],[2,7,16,23,25,41,82,85,93,0]),([w1,w3,w12,w6,w37,w2],[1,2,5,11,25,33,36,41,93,104]),([w3,w16,w0,w13,w4,w15],[1,2,5,7,8,13,15,17,23,25,27,28,30,82,91]),([w3,w5,w0,w13,w6,w15],[1,2,5,16,20,22,23,25,30,33,84,91,0]),([w1,w16,w0,w7,w4,w15],[1,2,9,17,18,20,21,25,27,28,33,41,48,54,100,103]),([w1,w5,w0,w7,w6,w15],[1,2,9,16,23,25,33,48,84,101,103,107,0]),([w1,w0,w7,w6,w15],[1,9,16,20,23,25,31,33,36,41,47,84,90,103,107]),([w3,w16,w0,w78,w4,w15],[1,2,5,10,13,15,17,23,25,27,31,44,48,82,91]),([w1,w16,w0,w29,w4,w15],[1,2,5,10,17,20,21,23,25,27,31,41,48,80,103,0]),([w8,w1,w3,w5,w6,w37],[1,2,10,11,13,16,19,22,23,25,36,41,46,112]),([w1,w5,w0,w7,w4,w74],[17,22,23,82,84,103]),([w1,w0,w7,w4,w74],[17,22,23,82,84,103]),([w1,w16,w0,w7,w4,w104],[1,2,9,17,18,20,21,25,27,33,41,44,49,100,103,0]),([w1,w5,w0,w7,w6,w104],[1,2,9,16,17,23,25,27,33,48,73,101,103,107,0]),([w1,w0,w7,w6,w104],[1,2,9,16,17,20,23,25,27,33,36,41,47,90,103,107,0]),([w1,w3,w124,w4,w37,w2],[1,2,5,9,11,13,20,21,25,26,90,93,98])]
noncomputable def s9_G5x11:=[([w127,w132,w3,w0,w6,w4],[2,8,9,11,25,36,41,84,95,0]),([w148,w1,w3,w0,w4,w15],[1,6,10,11,15,17,18,20,23,82,90]),([w1,w3,w0,w6,w217,w2],[2,5,9,11,21,23,25,33,36,41,52,100,112]),([w28,w1,w3,w5,w0,w15],[1,2,5,9,10,15,16,17,21,25,27,33,48,0]),([w28,w1,w3,w16,w0,w15],[1,2,10,11,15,17,18,20,21,23,25,27,64,91,0]),([w1,w3,w9,w0,w4,w517],[5,9,10,20,22,25,27,31,33,95,98]),([w64,w8,w1,w5,w0,w6],[1,2,5,11,16,20,22,23,27,33,46,84,100,0]),([w97,w10,w1,w3,w0,w2],[1,2,5,9,16,27,46,93,104])]
noncomputable def s9_G5x12:=[([w1,w3,w12,w9,w4,w15],[1,2,9,16,17,21,23,24,82,90]),([w177,w1,w3,w12,w4,w2],[1,5,10,11,16,17,24,28,82,85,90,101,0]),([w14,w1,w3,w12,w6,w2],[2,3,5,9,11,21,25,33,36,41,84,93]),([w11,w1,w3,w16,w0,w15],[1,2,5,10,11,13,16,17,20,21,23,25,28,30,82]),([w1,w3,w9,w0,w4,w305],[10,16,19,22,23,25,31,33,95]),([w22,w8,w3,w16,w0,w4],[1,2,3,6,8,11,16,18,21,22,23,24,26,33,82,91,0]),([w22,w8,w3,w5,w0,w6],[1,2,11,16,20,22,23,33,36,73,84,85,91,0]),([w18,w8,w1,w16,w0,w4],[1,2,6,10,11,13,15,17,18,20,22,25,33,82,90]),([w18,w8,w1,w5,w0,w6],[1,2,11,16,20,22,23,25,33,36,84,90,100,0])]
noncomputable def s9_G5x13:=[([w3,w48,w5,w4,w2,w35],[1,2,5,10,13,15,16,22,25,26,41,82,93,0]),([w19,w1,w9,w7,w4,w2],[5,9,10,16,20,21,23,27,82,90,93]),([w59,w1,w3,w5,w2,w35],[1,5,11,13,15,19,21,22,25,82,93]),([w1,w12,w34,w4,w2],[1,8,16,17,23,24,25,82,90,93]),([w14,w1,w3,w5,w4,w15],[1,2,11,13,16,17,18,20,23,25,26,27,41,84,0]),([w14,w1,w3,w16,w4,w15],[1,2,10,11,13,16,17,18,20,23,25,27,41,64,95,0]),([w14,w1,w3,w5,w6,w15],[1,2,11,16,17,20,22,23,25,27,36,41,84,0]),([w28,w8,w1,w3,w40,w4],[1,2,6,10,13,15,17,18,20,27,98]),([w8,w1,w3,w0,w57,w6],[1,11,13,20,27,30,36,100,101]),([w14,w8,w1,w3,w5,w4],[1,2,6,11,13,16,17,18,20,23,25,26,41,82]),([w8,w1,w5,w0,w6,w17],[1,2,9,11,16,19,20,21,22,23,25,30,33,36,73,101,0]),([w14,w8,w1,w3,w5,w6],[1,2,11,13,16,17,20,22,23,25,33,36,41,84,0]),([w0,w13,w84,w7,w4,w2],[1,2,7,8,14,16,17,18,20,23,25,41,47,67]),([w10,w1,w12,w7,w4,w2],[1,2,5,10,16,20,21,25,32,42,93,0]),([w178,w97,w1,w3,w0,w2],[1,2,5,9,22,27,93,104,112])]
noncomputable def s9_G5x14:=[([w8,w1,w3,w5,w0,w69],[1,16,22,23,25,33,84,85,100,101]),([w52,w1,w3,w0,w6,w4],[1,10,23,25,27,28,31,36,91,101,0]),([w118,w1,w3,w0,w6,w4],[1,10,23,25,27,28,31,36,91,98,0]),([w1,w3,w0,w478,w6,w4],[1,10,17,20,22,25,27,31,36,94,98]),([w8,w1,w3,w0,w82,w57],[2,5,11,13,20,22,27,30,48,100,0]),([w1,w5,w0,w43,w7,w4],[1,9,16,22,23,82,85]),([w1,w0,w43,w7,w4],[2,16,20,22,23,82,84,85,100,0])]
noncomputable def s9_G5x15:=[([w1,w0,w510,w4,w2],[2,19,31,84,90,98,103]),([w1,w5,w0,w7,w509,w2],[1,9,16,22,23,82,85]),([w1,w0,w44,w4,w17],[2,10,13,19,20,21,22,23,31,84,85,98,0]),([w1,w3,w12,w0,w6,w86],[2,5,9,11,25,28,33,36,90,93,111,0]),([w32,w0,w4,w17,w2],[2,8,9,18,19,22,23,84,87,90]),([w108,w0,w4,w17,w2],[2,9,18,19,24,84,87,90,98]),([w11,w1,w3,w5,w99,w2],[1,6,10,16,17,21,82,85,101]),([w11,w1,w0,w68,w167,w2],[2,11,13,24,30,84,85,101]),([w41,w1,w3,w5,w40,w2],[1,5,11,13,16,23,28,33,82,84,93,101,0]),([w3,w0,w496,w4,w2],[2,11,13,15,19,82,91,93])]
noncomputable def s9_G5x16:=[([w3,w48,w5,w0,w6,w2],[11,19,25,33,82,84,85,93,100,0]),([w1,w3,w0,w44,w62,w4],[2,5,6,13,17,18,20,23,25,100]),([w1,w3,w12,w0,w101,w2],[1,11,16,21,22,23,84,85,90,101]),([w1,w3,w12,w204,w4,w2],[1,5,13,15,16,26,28,82,90,101,0]),([w14,w25,w1,w3,w21,w2],[1,2,5,6,9,10,11,16,20,25,32,33,93]),([w8,w1,w92,w5,w0,w2],[2,11,16,20,22,27,32,84,85,93,100,101]),([w144,w10,w1,w0,w7,w4],[1,2,9,18,20,22,23,25,27,49,87,103,0]),([w1,w3,w81,w16,w0,w4],[1,2,10,11,16,17,18,20,21,22,23,25,27,28,41,44]),([w1,w3,w81,w5,w0,w6],[1,2,9,11,16,23,25,27,28,30,36,91,101]),([w245,w1,w0,w4,w17,w2],[10,13,18,20,84,85,87])]
noncomputable def s9_G5x17:=[([w38,w0,w4,w31,w103,w2],[2,5,11,13,15,20,25,27,82,84,90]),([w1,w3,w0,w205,w6,w2],[2,11,16,20,21,84,85,103]),([w1,w415,w0,w7,w4,w2],[16,23,28,82,84,85]),([w38,w1,w0,w7,w6,w2],[2,5,16,20,21,25,84,85,103,0]),([w1,w3,w0,w487,w4,w2],[2,10,17,20,21,22,23,31,82,103]),([w38,w1,w0,w29,w4,w2],[2,10,11,17,20,21,22,23,25,31,90,103]),([w1,w420,w0,w4,w17,w2],[1,10,11,13,20,22,30,84,87,90]),([w1,w9,w23,w7,w4,w2],[2,13,17,21,23,25,41,82,93,103]),([w1,w0,w7,w212,w2],[23,48,82,84,103,107]),([w1,w0,w502,w4,w2],[11,17,22,82,84,103]),([w1,w0,w503,w4,w2],[22,23,82,84,103]),([w1,w0,w7,w6,w2],[2,5,9,16,20,23,33,47,84,87,90,103]),([w1,w0,w29,w4,w2],[9,11,19,93,98,101,103]),([w134,w0,w7,w4,w2],[9,17,82,87,90,93,101]),([w14,w25,w11,w1,w3,w2],[1,2,5,10,11,13,16,21,27,30,32,41,93]),([w1,w0,w7,w101,w2],[1,2,9,21,22,23,100,101,103]),([w1,w0,w7,w140,w2],[17,23,28,82,84,103]),([w8,w1,w3,w5,w40,w6],[1,11,13,16,23,27,36,84,101,0]),([w3,w0,w13,w6,w35],[1,2,5,13,15,20,22,23,27,30,87,91,93,108,0]),([w3,w122,w0,w13,w4,w2],[1,5,13,17,20,22,82,87,91,93]),([w122,w0,w13,w4,w2],[1,5,13,17,19,20,22,25,87,91,93]),([w3,w0,w207,w4,w2],[1,5,17,19,20,23,24,25,87,91,93,0]),([w22,w3,w0,w7,w6,w2],[1,2,5,9,11,16,20,21,36,85,103,0]),([w22,w0,w7,w6,w2],[2,5,9,11,16,20,21,23,33,36,85,87,103,0]),([w22,w3,w0,w29,w4,w2],[5,9,17,20,22,24,87,93,103]),([w22,w0,w29,w4,w2],[5,7,9,11,17,19,20,21,24,93,103]),([w197,w0,w7,w4,w2],[2,7,16,20,23,25,41,82,85,87]),([w249,w1,w0,w7,w4,w2],[16,23,28,51,82,85]),([w18,w1,w0,w7,w6,w2],[1,5,11,16,20,32,46,84,87,90,100,0]),([w10,w1,w3,w0,w7,w6],[5,9,10,16,20,22,36,49,84,87,90,104,0]),([w175,w1,w0,w7,w4,w2],[5,9,22,33,49,82,87,93,100,0]),([w1,w0,w7,w6,w35],[2,5,9,16,19,20,33,47,87,90,93,103]),([w1,w0,w7,w72,w2],[2,22,23,41,82,90,103]),([w259,w0,w7,w4,w2],[7,17,23,82,84,103]),([w1,w0,w208,w4,w2],[2,5,10,11,90,93,103]),([w1,w0,w7,w62,w2],[5,19,20,23,41,90,93,103]),([w33,w10,w1,w0,w7,w2],[1,2,5,9,20,27,32,87,103]),([w10,w1,w0,w7,w73,w2],[1,2,5,9,16,20,27,42,46,93,0]),([w185,w1,w0,w7,w6,w2],[2,16,20,21,84,90,103,107,0]),([w1,w0,w7,w514,w2],[1,2,5,9,23,82,101,103]),([w1,w0,w7,w211,w2],[2,5,9,11,16,17,33,47,87,90,103]),([w18,w1,w0,w29,w4,w2],[1,5,10,17,32,80,87,90,98,101]),([w18,w1,w0,w208,w4,w2],[5,9,10,20,22,33,80,87,90,93,0]),([w174,w3,w0,w29,w4,w2],[5,9,10,20,87,93,98,103]),([w174,w0,w29,w4,w2],[5,9,10,19,20,87,93,98,103]),([w106,w1,w0,w29,w4,w2],[5,9,10,20,22,33,80,87,93,98]),([w392,w1,w0,w29,w4,w2],[10,17,20,21,22,23,31,101,103]),([w1,w0,w138,w29,w4,w2],[9,10,19,21,25,93,98,103])]
noncomputable def s9_G5x18:=[([w1,w0,w137,w7,w4,w2],[16,22,23,41,82,85]),([w1,w0,w46,w7,w2],[2,16,20,22,23,27,32,82,84,85,87]),([w19,w1,w5,w0,w17,w2],[1,2,5,11,16,19,21,22,23,25,84,85,101,0]),([w148,w8,w1,w3,w0,w4],[1,10,11,15,17,18,20,25,33,84,90]),([w0,w49,w7,w4,w2],[2,5,7,9,16,23,25,82,93,0]),([w50,w52,w1,w0,w4,w2],[1,2,5,10,16,25,27,31,67,80,103]),([w1,w3,w161,w40,w4,w2],[1,11,13,18,22,28,84,90,98,105,0]),([w1,w3,w0,w483,w4,w2],[5,6,9,27,32,79,82,98,100,101]),([w3,w5,w0,w13,w17,w2],[1,2,5,11,16,20,22,23,30,47,82,84]),([w1,w5,w0,w7,w17,w2],[1,9,16,21,22,23,25,47,82,84,87,101]),([w1,w5,w0,w7,w95,w2],[1,9,16,21,22,23,25,82,101]),([w64,w1,w0,w7,w6,w2],[1,2,5,11,16,20,25,41,84,90,97]),([w1,w465,w0,w7,w4,w2],[16,22,23,82,84,85]),([w171,w1,w0,w7,w4,w2],[1,2,5,13,16,20,23,25,41,90,101]),([w171,w1,w0,w7,w6,w2],[1,2,5,13,16,17,20,23,25,36,41,90,97,0]),([w64,w1,w0,w29,w4,w2],[1,10,11,18,20,25,90,98])]
noncomputable def s9_G5x19:=[([w1,w416,w0,w34,w4,w2],[1,9,10,11,15,16,17,82,90,93]),([w1,w5,w0,w7,w31],[2,16,22,25,41,47,82,93,107,0]),([w126,w1,w3,w5,w31,w2],[2,5,11,20,25,36,41,82,95]),([w1,w5,w0,w44,w7,w4],[1,9,16,22,23,82,85]),([w1,w0,w44,w7,w4],[2,16,20,22,23,27,82,84,85,90,0]),([w19,w1,w12,w4,w2,w86],[1,2,5,10,13,22,27,82,90,93,0]),([w19,w10,w1,w7,w4,w2],[1,10,16,18,20,21,22,27,32,49,84,93,0]),([w1,w3,w12,w9,w6,w2],[2,5,10,33,82,84,90,93,114]),([w47,w1,w12,w7,w4,w2],[1,2,5,10,16,20,21,25,90,93,0]),([w32,w0,w7,w4,w2],[1,16,20,22,23,82,84,90]),([w232,w3,w5,w0,w2],[1,2,5,11,17,20,21,27,32,54,82,87,105]),([w156,w0,w7,w4,w2],[22,23,82,84,103]),([w1,w5,w40,w7,w4,w2],[1,5,20,22,33,82,93,101,0]),([w1,w40,w7,w4,w2],[1,2,5,20,33,82,90,101]),([w144,w0,w13,w7,w4,w2],[1,2,5,7,13,16,17,20,23,25,47,71,82,87,103]),([w133,w0,w7,w4,w2],[1,16,20,22,23,82,84,90]),([w255,w0,w7,w4,w2],[22,23,82,84,103]),([w1,w3,w9,w0,w4,w167],[2,9,10,11,16,18,21,33,90])]
noncomputable def s9_G5x20:=[([w59,w10,w1,w3,w5,w2],[1,5,10,11,15,19,22,25,30,82,93,0]),([w3,w12,w49,w4,w2,w86],[1,2,5,8,13,15,16,22,41,82,93,114,0]),([w148,w1,w3,w0,w6,w2],[5,6,9,15,21,27,33,90,93]),([w14,w27,w8,w1,w3,w4],[1,2,6,10,16,17,18,20,23,25,82]),([w187,w0,w7,w4,w2],[7,17,23,82,84,103]),([w25,w1,w0,w7,w6,w2],[1,2,5,9,11,16,20,25,47,93,103]),([w14,w1,w3,w5,w102,w2],[2,11,16,20,23,27,36,41,76,82,87,93])]
noncomputable def s9_G5x21:=[([w1,w0,w23,w7,w6,w2],[1,2,9,16,21,23,25,33,84,103,107,0]),([w1,w0,w23,w29,w4,w2],[10,17,19,22,23,25,31,93,103]),([w88,w1,w3,w5,w0,w6],[3,5,9,11,22,84,91,93,100,0]),([w1,w0,w46,w17,w2],[2,10,11,13,19,22,23,30,84,85,87]),([w19,w47,w1,w12,w4,w2],[1,2,4,5,16,21,22,24,25,90,93,0]),([w8,w1,w3,w16,w0,w21],[1,2,5,10,11,13,15,16,17,20,21,25,33,82]),([w3,w12,w0,w49,w6,w2],[2,3,5,9,11,16,21,25,30,33,84,93,0]),([w1,w0,w57,w95,w2],[1,2,5,13,20,21,22,23,82,87,100,0]),([w22,w25,w0,w7,w4,w2],[1,7,16,25,33,82,93,103]),([w14,w1,w3,w5,w17,w2],[1,5,11,16,17,23,25,32,41,84,87,0]),([w1,w3,w0,w66,w4,w17],[9,10,11,18,20,21,22,23,87]),([w1,w3,w0,w202,w4,w17],[1,2,10,11,18,20,21,23,90])]
noncomputable def s9_G5x22:=[([w47,w1,w3,w12,w6,w2],[2,5,10,16,47,84,90,93,114]),([w11,w1,w3,w55,w9,w2],[2,9,10,11,17,21,22,23,27,30,32,46,93]),([w8,w1,w3,w5,w0,w6],[1,16,22,23,33,84,91,100,101]),([w156,w5,w0,w7,w4,w2],[22,23,82,84,103]),([w52,w1,w3,w16,w0,w4],[1,2,5,10,23,25,27,28,31,48,91,0]),([w118,w1,w3,w16,w0,w4],[1,2,5,10,23,25,27,28,31,44,91,0]),([w52,w1,w3,w5,w0,w6],[1,2,5,9,10,16,23,25,27,31,48,91,0]),([w50,w1,w3,w5,w0,w6],[1,2,9,11,16,19,23,25,30,33,48,73,101]),([w8,w1,w3,w5,w54,w4],[1,2,6,10,15,17,18,20,23,48,49,84,91,100]),([w8,w1,w3,w5,w0,w62],[1,2,9,13,16,19,23,31,33,48,73,90,91]),([w0,w493,w13,w7,w4,w2],[7,17,23,82,84,102]),([w255,w5,w0,w7,w4,w2],[22,23,82,84,103]),([w131,w1,w3,w16,w0,w4],[1,2,6,9,13,15,18,19,23,28,48,54,73,91,98]),([w131,w1,w3,w5,w0,w6],[1,2,9,16,19,23,28,33,36,73,91,101,0])]
noncomputable def s9_G5x23:=[([w1,w3,w5,w0,w83,w6],[2,11,16,25,27,82,84,91,0]),([w79,w3,w12,w0,w6,w2],[2,3,9,11,21,30,33,36,85,93,103,114]),([w0,w67,w13,w100,w4,w2],[8,12,13,15,16,17,25,30,32,82]),([w112,w1,w0,w29,w6,w4],[2,10,29,31,36,41,84,98,103])]
noncomputable def s9_G5x24:=[([w1,w3,w5,w0,w141,w2],[3,9,21,22,36,82,84,87,93]),([w1,w71,w5,w0,w17,w2],[1,2,5,11,14,19,20,21,22,27,32,84]),([w18,w1,w16,w0,w4,w15],[1,2,7,10,11,13,15,16,17,18,20,23,25,27,28,48,90]),([w18,w1,w5,w0,w6,w15],[1,2,11,16,20,22,23,25,27,33,36,84,85,90,100]),([w106,w1,w16,w0,w4,w15],[1,2,10,11,13,15,16,17,18,20,22,23,25,27,28,82,85]),([w10,w1,w0,w84,w7,w4],[1,2,6,9,10,16,17,20,22,23,25,32,36,42,68,90]),([w18,w1,w16,w0,w4,w74],[1,2,5,10,13,15,17,20,22,23,25,27,31,82,90,119]),([w18,w1,w5,w0,w6,w74],[1,2,5,11,16,20,23,25,27,33,46,84,85,90,119]),([w18,w1,w5,w0,w513,w74],[1,2,5,11,16,20,23,25,27,33,42,84,85,90,119]),([w1,w3,w91,w0,w66,w4],[6,10,15,20,22,23,29,82,87,94])]
noncomputable def s9_G5x25:=[([w3,w5,w23,w31,w2],[2,5,8,25,36,39,82,85,91,93,105,0]),([w28,w1,w3,w0,w44,w4],[1,6,10,17,18,20,27,33,98]),([w1,w3,w5,w0,w94,w2],[11,16,19,23,25,33,82,84,85,100,0]),([w1,w3,w16,w0,w21,w15],[1,5,6,10,11,13,15,16,17,20,21,23,27,28,82]),([w22,w3,w5,w0,w69,w2],[9,11,14,19,21,25,30,33,82,85,93]),([w18,w1,w5,w0,w69,w2],[11,19,21,25,33,82,84,85,93,100]),([w1,w3,w5,w0,w69,w35],[5,9,11,13,14,19,21,22,25,33,47,93,100]),([w191,w32,w0,w4,w103,w2],[2,13,15,20,21,27,30,82,84,90]),([w87,w8,w3,w0,w13,w4],[1,5,8,13,15,20,22,28,30,47,82,91,0]),([w8,w1,w0,w7,w6],[1,2,9,16,20,21,23,33,36,41,84,90,97,100,103]),([w50,w1,w0,w7,w6],[1,2,9,11,16,20,23,33,36,41,47,90,97,103,0]),([w1,w3,w5,w0,w82,w43],[1,2,5,11,16,20,23,27,33,46,84,100,0]),([w18,w1,w5,w0,w82,w43],[1,5,11,16,20,23,27,33,46,84,100,0]),([w181,w1,w3,w0,w4],[1,5,19,22,23,25,70,87,91,93,0])]
noncomputable def s9_G5x26:=[([w28,w1,w89,w3,w0,w4],[1,2,6,10,11,17,18,20,23,33,94]),([w379,w1,w0,w34,w4,w2],[1,5,9,11,15,16,82,93]),([w10,w1,w0,w20,w21,w2],[5,6,9,10,11,16,22,25,82,93]),([w26,w226,w1,w3,w0,w4],[1,2,11,18,19,22,27,32,33,38,41,90,98]),([w10,w1,w3,w5,w0,w69],[5,9,10,11,14,19,21,22,25,30,33,93,0]),([w11,w1,w3,w9,w0,w68],[2,9,11,13,21,27,29,30,33,84,93]),([w248,w1,w0,w34,w4,w2],[1,9,15,16,67,82,93])]
noncomputable def s9_G5x27:=[([w1,w3,w5,w0,w44,w6],[2,11,16,20,27,33,82,84,91,100,0]),([w1,w0,w283,w4,w17,w2],[11,24,47,84,85,90,0]),([w11,w8,w1,w3,w16,w0],[1,5,6,10,11,13,16,17,20,21,27,30,33,82]),([w58,w157,w3,w0,w6,w4],[1,8,9,13,20,22,25,27,36,70,91,94]),([w28,w8,w1,w3,w5,w0],[1,2,5,9,10,15,16,17,19,20,21,25,33,48]),([w3,w0,w13,w84,w4,w2],[1,2,8,14,16,17,18,22,23,25,32,47,67,87]),([w22,w0,w84,w7,w4,w2],[1,2,7,9,14,16,17,18,19,21,23,32,49,103]),([w18,w1,w5,w468,w4,w74],[1,2,5,10,17,20,23,25,27,82,84,90,119])]
noncomputable def s9_G5x28:=[([w1,w3,w5,w0,w498,w2],[1,2,5,9,17,22,27,47,85]),([w14,w8,w1,w3,w0,w21],[1,2,5,9,10,11,13,16,21,25,41,82]),([w1,w3,w12,w6,w86],[2,5,13,16,25,32,36,47,90,93,104,114,0]),([w52,w1,w3,w9,w0,w4],[1,2,5,10,23,25,27,31,48,91,0]),([w118,w1,w3,w9,w0,w4],[5,9,10,23,25,27,28,31,91,98,0]),([w28,w8,w1,w0,w34,w4],[1,2,6,10,17,18,20,27,98]),([w18,w10,w0,w13,w4,w2],[5,7,8,9,19,25,82,87,93]),([w3,w135,w0,w13,w4,w2],[5,8,9,19,25,28,82,87,93]),([w22,w10,w0,w7,w4,w2],[5,9,19,49,87,93,103]),([w1,w189,w0,w7,w4,w2],[2,20,22,82,84,87,103]),([w1,w0,w7,w6,w37,w2],[1,2,5,9,11,23,25,33,36,41,87,93]),([w1,w3,w5,w124,w17,w2],[1,2,10,11,20,22,23,82,84,101]),([w1,w0,w29,w4,w37,w2],[2,5,9,19,22,23,41,87,93])]
noncomputable def s9_G5x29:=[([w1,w5,w137,w7,w4,w2],[1,16,17,22,23,82,84,85,0]),([w1,w5,w0,w7,w31,w2],[2,21,25,41,82,93,103,107,0]),([w3,w48,w5,w6,w2],[2,10,25,41,82,84,85,93,0]),([w1,w0,w44,w7,w4,w2],[2,16,20,27,82,84,85,87,90,0]),([w1,w3,w5,w139,w6,w2],[1,16,20,23,41,54,84,85,101]),([w1,w3,w5,w290,w4,w2],[1,5,10,11,19,20,23,24,27,32,41,93]),([w1,w3,w12,w101,w2],[1,11,16,21,22,23,84,85,90,101]),([w59,w1,w5,w7,w2],[1,5,6,17,21,22,25,41,82,93,0]),([w1,w3,w12,w72,w2],[1,22,23,82,90,114]),([w1,w3,w12,w62,w2],[2,5,13,23,31,90,93,114]),([w1,w3,w16,w12,w6,w2],[1,2,5,10,13,25,32,36,52,84,85,90,93,104]),([w1,w122,w12,w4,w2],[1,2,5,13,20,23,93,101,114]),([w32,w3,w5,w0,w2,w35],[1,2,5,9,13,15,20,21,22,27,30,32,87]),([w11,w1,w5,w12,w7,w2],[2,16,17,22,84,85,101,0]),([w14,w8,w1,w3,w0,w4],[2,6,10,13,16,19,23,31,33,48,95]),([w0,w13,w7,w4,w2,w15],[2,5,7,20,67,82,84,87,93,103,0]),([w223,w8,w1,w3,w0,w4],[2,5,6,9,11,18,19,25,41,98,100,0]),([w24,w8,w1,w3,w0,w62],[2,13,15,16,19,20,23,31,33,48,95]),([w0,w13,w7,w4,w2,w104],[1,2,5,7,13,16,17,20,25,47,67,82,84,102,103,0]),([w5,w0,w13,w100,w4,w2],[2,7,16,17,20,25,82,84,85,102,103,0]),([w0,w13,w100,w4,w2],[2,5,8,12,13,15,16,20,25,30,82,84,0]),([w5,w49,w7,w4,w2],[1,2,5,7,16,23,25,41,49,82,84,93,0]),([w105,w1,w5,w12,w7,w2],[1,5,16,17,20,21,22,82,84,0]),([w308,w97,w1,w3,w0,w2],[1,2,11,18,19,22,23,42,64,93]),([w1,w3,w5,w124,w6,w2],[1,2,5,10,11,20,25,36,84,90,93])]
noncomputable def s9_G5x30:=[([w1,w3,w5,w6,w216,w2],[1,2,5,10,11,25,36,41,84]),([w1,w42,w5,w7,w6,w2],[1,2,19,20,25,32,49,52,84,85,90,0]),([w1,w42,w3,w5,w6,w35],[1,2,5,10,13,19,20,22,25,26,32,36,90,93,0]),([w19,w1,w7,w6,w2],[2,10,13,20,41,84,85,90]),([w1,w0,w203,w4,w17,w2],[1,2,9,11,27,87,90,98,101]),([w14,w11,w1,w3,w0,w15],[1,2,5,9,10,11,13,16,17,21,25,30,33,41,84]),([w1,w0,w40,w4,w17,w2],[2,5,9,11,19,25,87,98,100,101,0]),([w12,w13,w7,w4,w2],[1,2,5,7,16,20,23,25,32,47,84,93,0]),([w33,w0,w13,w7,w2],[2,5,7,9,16,17,20,27,32,47,84,87,93]),([w1,w3,w16,w0,w168,w2],[2,5,9,11,13,15,19,21,25,33,93,104]),([w1,w3,w56,w0,w479,w2],[1,2,5,9,15,20,21,22,27,57,104])]
noncomputable def s9_G5x31:=[([w60,w1,w5,w12,w7,w2],[17,18,22,82,85]),([w19,w1,w5,w17,w2],[1,2,5,10,13,16,20,22,23,25,82,84,85,101,0]),([w1,w3,w5,w0,w508,w2],[2,17,21,22,27,84,85]),([w326,w52,w3,w0,w4,w2],[1,2,5,7,8,11,22,23,25,27,82,91]),([w24,w28,w1,w3,w0,w15],[1,2,5,10,11,15,16,17,20,21,33,48,54]),([w346,w1,w3,w0,w2],[1,5,15,17,19,21,23,25,46,64,68,93,98])]
noncomputable def s9_G5x32:=[([w5,w23,w7,w63,w2],[2,7,9,17,20,21,25,27,82,85,93,103,0]),([w236,w3,w5,w23,w2],[2,9,11,20,21,22,25,27,32,82,85,93,105]),([w28,w1,w3,w5,w23,w2],[2,9,10,17,20,21,23,24,25,93]),([w25,w1,w3,w12,w6,w2],[2,5,10,15,82,84,90,93,114]),([w58,w1,w3,w12,w6,w2],[1,2,5,10,13,15,21,25,32,36,93]),([w64,w14,w11,w1,w0,w2],[1,2,6,9,10,11,16,17,27,30,33]),([w18,w0,w13,w4,w2,w35],[5,7,9,13,19,25,82,87,93])]
noncomputable def s9_G5x33:=[([w231,w1,w3,w5,w4,w2],[2,9,10,11,17,20,23,25,26,93,0]),([w45,w1,w5,w7,w6,w2],[9,20,21,23,25,45,46,84,103,107,0]),([w22,w0,w7,w20,w4,w2],[1,7,16,23,82,85]),([w22,w10,w11,w3,w0,w2],[1,2,5,8,11,16,20,27,30,32,93]),([w149,w1,w7,w4,w2],[17,22,33,82,84,101,103]),([w229,w8,w3,w0,w57,w2],[1,2,5,13,16,20,21,82,85,111]),([w1,w39,w3,w5,w6,w2],[1,5,11,13,19,20,25,36,51,84,93,112]),([w1,w39,w3,w56,w4,w2],[1,6,10,18,19,20,22,23,82,93]),([w1,w3,w81,w9,w0,w4],[1,2,9,10,11,16,17,23,28,47,90])]
noncomputable def s9_G5x34:=[([w127,w1,w3,w5,w6,w2],[2,9,10,25,36,41,84,95,0]),([w1,w0,w294,w4,w31],[5,8,20,27,82,90,93,98,101]),([w1,w0,w20,w4,w141,w2],[2,3,9,22,23,25,27,84,93]),([w422,w3,w0,w4,w2],[8,11,13,20,47,82,99,101]),([w1,w3,w16,w0,w285,w2],[5,9,10,11,13,15,16,19,21,27,28,46,93,101]),([w18,w52,w1,w0,w4,w2],[1,2,10,11,16,17,18,22,25,27,32,82,85,0]),([w1,w92,w5,w0,w7,w2],[16,17,22,27,82,84,85,101])]
noncomputable def s9_G5x35:=[([w1,w0,w83,w7,w4,w2],[2,17,21,27,82,84,103,0]),([w1,w16,w23,w7,w4,w2],[2,9,13,17,20,21,22,23,25,41,93,103,0]),([w1,w5,w23,w7,w6,w2],[1,2,16,20,21,23,25,84,85,103,107,0]),([w1,w5,w23,w29,w4,w2],[2,9,10,11,17,20,23,24,25,93,103]),([w1,w264,w0,w20,w4,w2],[2,6,16,22,23,47,84,85,90]),([w1,w12,w0,w20,w6,w2],[2,3,5,9,11,19,21,25,36,84,90,93]),([w79,w12,w7,w4,w2],[1,2,5,7,16,20,21,23,25,32,41,85,93,0]),([w22,w3,w5,w0,w85,w2],[1,2,5,9,11,21,24,25,82,93,105]),([w1,w9,w0,w7,w6,w2],[2,5,9,15,20,27,33,47,93,103]),([w18,w10,w1,w0,w4,w74],[1,2,5,7,10,17,20,22,25,27,31,90,119]),([w1,w3,w5,w0,w85,w35],[5,9,11,13,15,19,21,22,25,82,93]),([w1,w3,w5,w0,w525,w2],[5,9,11,13,15,19,21,22,25,82,93]),([w1,w0,w296,w4,w17,w2],[2,18,19,22,23,84,85,87])]
noncomputable def s9_G5x36:=[([w247,w1,w5,w7,w4,w2],[1,16,17,18,23,28,82,84,85]),([w19,w1,w3,w5,w62,w2],[1,5,11,13,19,20,23,27,32,41,90,93]),([w19,w1,w16,w7,w4,w2],[1,5,13,19,20,21,22,23,27,32,41,82,85,93]),([w19,w1,w5,w7,w6,w2],[1,5,16,19,20,23,27,32,82,84,85,90,97,0]),([w19,w1,w5,w29,w4,w2],[1,5,10,11,19,20,22,23,24,32,93,101]),([w19,w1,w3,w16,w4,w35],[1,5,13,15,19,20,22,23,27,32,41,93,0]),([w19,w1,w3,w5,w6,w35],[1,5,10,13,16,19,20,23,26,27,32,41,48,90,93,0]),([w330,w1,w3,w5,w4,w2],[1,5,13,15,19,20,22,23,27,54,93]),([w19,w1,w122,w5,w4,w2],[1,5,13,15,19,20,22,23,26,32,93,101]),([w1,w3,w5,w94,w2],[10,16,19,23,25,41,82,84,85,0]),([w79,w3,w12,w6,w2],[1,2,5,20,21,26,36,84,85,93,114,0]),([w32,w0,w4,w103,w2],[2,5,11,20,27,30,82,84,90]),([w52,w11,w1,w3,w0,w2],[1,5,10,11,17,21,25,28,30,32,84,101]),([w235,w1,w3,w0,w57,w2],[1,2,5,13,20,23,27,31,32,111,0]),([w22,w18,w10,w0,w4,w2],[5,9,11,19,24,93,119]),([w22,w3,w135,w0,w4,w2],[5,9,19,24,25,28,82,87,93]),([w33,w25,w1,w0,w7,w2],[1,2,5,9,11,16,25,33,47,93,103]),([w18,w1,w135,w0,w4,w2],[5,9,10,19,25,28,82,87,93]),([w237,w1,w3,w0,w6,w2],[2,5,10,23,25,33,36,46,54,64,87,104]),([w150,w1,w3,w453,w0,w4],[2,6,9,11,15,16,18,19,23,91,93]),([w152,w1,w3,w0,w4,w2],[2,5,9,11,19,25,33,64,87,93])]
noncomputable def s9_G5x37:=[([w1,w3,w54,w0,w46,w2],[5,9,15,16,17,19,27,33,93,100]),([w19,w10,w1,w3,w5,w6],[1,2,5,10,11,13,16,19,20,23,27,32,48,54,0]),([w1,w3,w0,w505,w4,w2],[5,6,9,10,17,87,100,101]),([w79,w47,w3,w0,w4,w2],[5,9,11,16,22,25,45,82,93]),([w10,w32,w3,w0,w4,w2],[6,8,9,18,22,27,32,84,87]),([w14,w32,w3,w0,w4,w2],[6,9,13,17,18,27,33,82,87]),([w1,w5,w0,w43,w4,w15],[2,16,22,25,27,82,84,85,100,0]),([w8,w1,w0,w57,w95,w2],[1,2,9,20,21,22,82,100,101,0]),([w33,w1,w3,w0,w57,w2],[1,2,5,9,11,20,23,27,28,30,32,100,101]),([w1,w5,w0,w43,w4,w74],[2,25,27,45,82,84,90,119,0]),([w10,w388,w3,w0,w4,w2],[1,2,8,11,16,18,23,25,32]),([w377,w1,w3,w0,w6,w2],[9,10,26,84,85,90,101]),([w176,w132,w3,w0,w6,w4],[2,5,9,20,22,25,36,78,84,94]),([w1,w3,w439,w0,w4,w2],[6,9,11,16,17,18,19,22,87]),([w14,w108,w3,w0,w4,w2],[6,9,11,13,18,27,29,33,82,87]),([w14,w1,w270,w0,w6,w4],[2,13,19,22,25,31,36,84,95,98,0]),([w1,w3,w54,w0,w162,w2],[9,15,17,19,33,93,111])]
noncomputable def s9_G5x38:=[([w19,w28,w1,w3,w5,w2],[1,5,10,19,20,21,23,27,32,54,93]),([w14,w11,w1,w0,w17,w2],[1,5,9,11,13,21,23,25,27,30,33,84,87,93]),([w10,w0,w13,w7,w4,w2],[5,7,9,16,19,25,42,82,87,93])]
noncomputable def s9_G5x39:=[([w48,w5,w7,w4,w2],[1,2,7,16,23,25,41,49,82,84,85,93,0]),([w1,w3,w110,w12,w4,w15],[1,2,10,16,17,20,22,23,28,47,82,90]),([w22,w59,w3,w5,w2],[1,5,6,11,21,22,24,25,82,93,105]),([w79,w25,w3,w12,w4,w2],[1,2,16,17,20,22,25,26,33,82]),([w1,w12,w7,w6,w2],[1,2,5,16,20,21,23,25,36,41,84,85,90,0]),([w1,w12,w29,w4,w2],[2,5,10,16,17,20,23,25,47,90,93]),([w26,w11,w1,w3,w0,w68],[5,9,10,11,19,21,22,29,30,33,85,93]),([w1,w429,w3,w4,w2],[1,5,11,15,82,90,101]),([w22,w12,w7,w4,w2],[1,2,5,7,16,20,21,23,25,32,41,85,93,0]),([w1,w5,w12,w7,w6,w2],[1,2,5,20,21,25,32,36,52,84,90,93,0])]
noncomputable def s9_G5x40:=[([w10,w1,w3,w5,w0,w31],[2,5,16,22,27,31,36,91,104,0]),([w48,w0,w34,w4,w2],[1,5,9,11,15,16,82,93]),([w145,w1,w3,w0,w4,w304],[1,5,11,13,17,20,33,90,101]),([w26,w1,w3,w5,w44,w4],[1,2,5,6,16,17,20,26,32,41,82,84,90]),([w14,w11,w8,w1,w3,w0],[1,5,6,9,10,11,13,16,21,27,30,41,82]),([w149,w1,w5,w7,w4,w2],[20,22,33,41,82,84,103]),([w1,w3,w9,w0,w77,w4],[2,5,6,9,15,16,17,20,22,23,92,100]),([w8,w1,w9,w0,w7,w4],[1,2,9,16,17,21,25,82,90,100]),([w10,w3,w0,w67,w13,w4],[2,5,8,16,17,22,25,28,30,32,70,87,91]),([w50,w1,w9,w0,w7,w4],[1,2,9,10,16,17,25,47,74,82,90]),([w129,w1,w3,w5,w6,w2],[1,5,10,11,19,20,25,36,84,90,101]),([w14,w238,w1,w3,w4,w2],[2,5,9,10,11,16,19,25,33,64,93]),([w14,w152,w1,w3,w4,w2],[2,5,9,11,19,25,33,64,87,93])]
noncomputable def s9_G5x41:=[([w10,w60,w1,w0,w7,w2],[1,2,5,9,10,16,18,20,22,25,42,87,103]),([w19,w10,w1,w0,w21,w2],[2,5,6,9,11,16,20,22,25,82,93]),([w24,w28,w8,w1,w3,w0],[1,2,9,11,16,17,20,25,33,45,48]),([w115,w1,w3,w5,w43,w4],[2,6,16,17,20,23,25,26,41,45,82,84,0]),([w115,w18,w1,w5,w43,w4],[1,2,6,17,18,20,23,25,26,82,84,0]),([w129,w1,w3,w5,w17,w2],[1,5,10,16,19,20,21,23,84,101]),([w267,w0,w34,w4,w2],[1,9,15,16,82,93,98]),([w338,w150,w1,w3,w0,w4],[2,9,11,19,23,25,36,62,69,93,94])]
noncomputable def s9_G5x42:=[([w1,w3,w5,w6,w141,w2],[2,11,25,41,84,85]),([w228,w3,w9,w0,w46,w2],[2,5,9,11,13,16,17,21,27,82]),([w19,w1,w5,w6,w17,w2],[1,2,5,11,13,20,25,41,84,85]),([w177,w1,w3,w0,w4,w2],[1,9,10,11,16,18,19,25,79,82,90,93]),([w25,w1,w12,w7,w4,w2],[1,16,17,18,20,22,25,32,33,82]),([w1,w0,w34,w4,w111],[1,9,15,16,82,93,98]),([w32,w3,w278,w0,w4,w2],[5,6,8,9,82,87,99,101]),([w32,w3,w54,w0,w4,w2],[5,6,8,9,17,19,82,87,99]),([w52,w3,w0,w13,w4,w2],[1,2,5,7,8,22,25,27,30,87,91]),([w52,w1,w0,w7,w4,w2],[1,5,9,20,25,27,67,82,87,101,103,0]),([w114,w1,w3,w5,w40,w2],[1,5,11,13,15,17,27,28,33,84,101,0]),([w241,w1,w3,w0,w6,w2],[5,9,15,16,19,33,93,100,101]),([w50,w3,w0,w13,w4,w2],[1,2,6,7,8,13,16,17,18,25,28,30,32,84]),([w131,w3,w0,w13,w4,w2],[1,2,5,6,13,20,22,82,85,91,0]),([w50,w22,w0,w7,w4,w2],[1,2,7,9,16,17,18,19,21,49,85,103,0]),([w10,w1,w196,w0,w4,w2],[5,9,10,19,31,93,103]),([w10,w258,w1,w0,w4,w2],[5,9,10,11,19,93,119]),([w10,w3,w197,w0,w4,w2],[5,9,10,19,22,25,82,87,93]),([w1,w5,w0,w7,w301,w2],[9,16,17,21,47,48,82,84,93,101]),([w10,w134,w3,w0,w4,w2],[5,8,9,19,22,25,82,87,93]),([w327,w3,w9,w0,w162,w2],[1,2,5,9,11,16,21,27,82,111]),([w1,w3,w92,w56,w0,w2],[1,5,10,16,21,27,31,32,82,98])]
noncomputable def s9_G5x43:=[([w38,w0,w4,w103,w2],[1,5,11,18,20,27,82,84,90]),([w1,w3,w5,w0,w31,w306],[2,5,11,13,15,19,22,25,36,47,82,91,93,0]),([w88,w1,w0,w7,w4,w2],[2,16,20,21,25,82,84,85,90,0]),([w10,w1,w3,w0,w46,w2],[1,2,5,6,10,11,16,27,30,32,87]),([w14,w1,w3,w0,w46,w2],[5,9,10,11,16,19,27,30,33,93]),([w1,w3,w5,w6,w94,w2],[11,19,25,41,84,85]),([w47,w1,w0,w7,w4,w2],[5,9,16,19,20,21,25,90,93,0]),([w11,w1,w39,w3,w5,w2],[1,6,16,17,21,22,82,85,101]),([w10,w11,w3,w0,w13,w2],[1,2,5,8,16,27,30,32,93]),([w10,w11,w1,w0,w7,w2],[1,2,5,6,9,16,20,27,28,32,46,84,87,0]),([w41,w1,w39,w3,w5,w2],[1,11,13,16,17,20,22,23,25,82,84,101,0]),([w8,w1,w39,w3,w5,w6],[1,11,13,16,20,25,33,48,84,101]),([w1,w435,w3,w0,w2],[1,11,16,20,84,85,90,98,101]),([w154,w1,w3,w16,w0,w2],[5,9,11,13,15,16,19,21,22,73,93,0])]
noncomputable def s9_G5x44:=[([w3,w5,w23,w31],[2,5,8,13,16,22,25,36,39,82,85,93,0]),([w14,w98,w1,w3,w0,w4],[6,9,11,16,17,18,27,33,87]),([w221,w1,w3,w12,w6,w2],[1,2,5,10,13,15,21,25,26,36,41,84,93,114,0]),([w22,w3,w0,w77,w4,w2],[1,2,6,9,16,18,20,22,26,28,73,82,114]),([w8,w1,w3,w0,w6,w168],[1,10,13,84,101,115]),([w14,w8,w1,w0,w4,w17],[1,2,6,9,11,13,18,21,22,23,25,33,45,98,0]),([w14,w378,w1,w3,w0,w4],[1,6,9,13,16,27,31,82,98])]
noncomputable def s9_G5x45:=[([w222,w1,w0,w20,w6,w2],[1,5,6,9,15,16,20,90,97,100]),([w1,w5,w0,w20,w17,w2],[1,9,11,16,22,23,30,82,84,101]),([w8,w1,w3,w110,w12,w4],[1,10,16,17,20,22,25,47,82,90,0]),([w114,w1,w3,w0,w57,w2],[1,5,9,11,20,23,27,28,30,82,100,101,0]),([w10,w181,w1,w3,w0,w4],[1,2,18,19,25,70,87,91])]
noncomputable def s9_G5x46:=[([w38,w1,w81,w0,w4,w2],[2,10,11,20,21,22,28,31,38,90,103]),([w1,w3,w110,w12,w6,w2],[2,5,10,16,47,84,90,93,104,114]),([w1,w3,w459,w0,w6,w2],[2,5,9,15,16,19,20,25,33,93,100]),([w41,w1,w3,w200,w0,w2],[11,15,16,20,25,84,85,100,101]),([w22,w3,w81,w0,w4,w2],[1,8,11,18,20,21,22,24,28,32,82,103]),([w18,w1,w81,w0,w4,w2],[1,2,5,10,11,16,27,28,32,82,85,98,101])]
noncomputable def s9_G5x47:=[([w10,w1,w42,w3,w5,w6],[1,2,5,10,11,13,19,20,22,25,32,36,49,93,104,0]),([w1,w3,w54,w0,w44,w4],[2,5,9,15,16,17,19,21,23,54,92,100]),([w8,w1,w3,w200,w0,w6],[15,16,25,84,85,100,101]),([w8,w0,w13,w7,w4,w2],[1,5,16,20,32,45,47,51,82,84,91,0]),([w50,w0,w13,w7,w4,w2],[1,2,7,8,16,17,18,20,25,41,47,71,82,84,0]),([w64,w1,w159,w0,w4,w2],[1,2,5,13,16,20,23,90,101])]
noncomputable def s9_G5x48:=[([w14,w1,w3,w0,w44,w4],[1,6,9,13,16,27,31,82,98]),([w98,w1,w3,w54,w0,w4],[6,10,18,19,48,87,88,100]),([w3,w5,w0,w125,w4,w2],[5,17,22,25,45,82,84,91,0]),([w3,w0,w125,w4,w2],[5,11,13,20,45,47,82,84,91,0]),([w3,w0,w77,w13,w4,w2],[1,2,6,13,15,18,20,22,28,30,82,91,0]),([w1,w0,w77,w7,w4,w2],[1,2,5,9,16,17,20,22,32,82,100,101,0]),([w1,w5,w0,w100,w4,w2],[2,17,22,82,84,85,103,0]),([w1,w0,w100,w4,w2],[2,82,84,90,98,103]),([w1,w0,w43,w7,w4,w2],[2,16,20,32,41,82,84,85,87,119,0]),([w1,w3,w5,w0,w301,w2],[1,2,17,22,84,85,101])]
noncomputable def s9_G5x49:=[([w151,w1,w3,w5,w0,w31],[5,10,11,19,20,22,25,30,36,82,91,93,0]),([w246,w1,w3,w9,w0,w4],[2,5,6,9,15,16,17,22,54,99,100])]
noncomputable def s9_G5x50:=[([w1,w0,w294,w4,w2],[8,16,82,90,93,98,103]),([w147,w1,w3,w0,w4,w2],[1,5,11,13,17,20,80,90,101]),([w128,w1,w3,w0,w211,w2],[5,9,11,13,16,20,33,36,90,101]),([w52,w1,w3,w0,w21,w2],[1,5,10,11,16,17,21,27,28,32,82,101]),([w14,w1,w3,w0,w21,w15],[1,5,6,9,10,11,13,16,17,21,27,33,41,84]),([w14,w157,w3,w0,w6,w4],[1,8,9,11,13,17,22,25,27,36,70,95,0]),([w8,w1,w5,w0,w17,w2],[1,2,5,9,11,20,22,23,25,30,32,82,100,101,0]),([w10,w238,w1,w3,w0,w4],[1,2,5,19,25,31,68,70,91])]
noncomputable def s9_G5x51:=[([w333,w1,w3,w0,w4,w2],[1,5,9,11,16,17,19,27,33,93,100]),([w50,w22,w3,w0,w4,w2],[1,2,3,6,8,11,16,17,18,24,25,26,84,103]),([w50,w18,w1,w0,w4,w2],[1,2,5,8,11,13,16,17,20,32,84,101,103]),([w22,w8,w0,w7,w4,w2],[1,2,9,18,20,85,87,93,103,0]),([w3,w81,w0,w13,w4,w2],[1,2,8,16,18,22,28,30,32,47,82,85]),([w322,w1,w5,w0,w7,w2],[9,17,21,22,82,93,101]),([w18,w10,w1,w0,w43,w4],[1,2,6,10,11,16,18,22,25,32,82,93,0]),([w14,w1,w3,w280,w4,w2],[1,9,10,11,16,17,18,19,25,33])]
noncomputable def s9_G5x52:=[([w390,w1,w3,w0,w4,w2],[1,2,10,11,21,22,25,28,30,32,37,82,103]),([w387,w1,w3,w0,w4,w2],[1,2,6,9,11,13,16,17,20,27,30,33]),([w19,w1,w12,w6,w2],[2,10,13,21,25,84,85,90,93,0]),([w1,w3,w12,w6,w15],[1,2,10,13,16,21,23,84,85,90,0]),([w12,w49,w7,w4,w2],[1,2,5,7,16,20,21,23,25,41,84,93,0]),([w10,w32,w3,w5,w0,w2],[1,2,5,8,9,11,15,20,22,27,30,32,87,0]),([w25,w11,w1,w3,w55,w2],[1,2,5,10,11,13,16,21,27,30,32,84,93]),([w28,w8,w1,w39,w3,w4],[1,2,6,10,13,15,18,20,25,33,98]),([w0,w13,w7,w4,w2,w35],[5,19,20,41,87,93,103]),([w10,w3,w0,w163,w4,w2],[2,3,5,8,11,17,25,91]),([w14,w1,w3,w5,w37,w2],[2,5,9,11,19,20,25,33,41,64,93]),([w24,w1,w3,w16,w37,w2],[2,5,9,13,15,19,20,22,25,26,33,41,64,93])]
noncomputable def s9_G5x53:=[([w319,w1,w3,w0,w4,w2],[1,2,6,9,11,13,16,17,20,27,30,33]),([w126,w1,w3,w5,w31],[5,11,19,20,25,36,41,82,93,95]),([w87,w19,w10,w1,w3,w4],[1,5,10,11,19,20,22,23,27,32,54,93,0]),([w3,w12,w49,w6,w2],[1,2,5,8,21,25,36,41,84,85,93,0]),([w10,w11,w75,w3,w0,w2],[1,2,5,8,9,11,16,25,27,30,32,87]),([w14,w11,w75,w3,w0,w2],[1,2,9,11,16,17,25,27,30,33,87]),([w1,w5,w0,w7,w85,w2],[2,5,9,21,25,41,82,93,0]),([w237,w1,w3,w6,w37,w2],[1,2,5,13,22,23,25,33,36,64,87]),([w152,w1,w3,w4,w37,w2],[6,9,11,13,18,19,23,64,69,87])]
noncomputable def s9_G5x54:=[([w10,w3,w48,w0,w4,w2],[5,9,10,11,16,19,22,25,82,93]),([w10,w155,w1,w3,w0,w2],[5,9,10,19,20,21,22,25,93]),([w47,w1,w3,w12,w6],[1,2,5,10,16,20,23,25,36,47,85,90,0]),([w113,w0,w13,w7,w4,w2],[2,5,17,82,84,87,93,103,0]),([w179,w1,w0,w7,w4,w2],[9,16,22,33,82,93,103]),([w10,w381,w1,w3,w0,w2],[5,10,11,16,19,25,32,36,87]),([w248,w1,w0,w4,w2],[1,9,15,16,82,93,98]),([w14,w176,w1,w3,w4,w2],[2,6,9,10,11,13,15,16,23,24,27,29,33,36,78])]
noncomputable def s9_G5x55:=[([w10,w1,w121,w3,w0,w2],[1,5,6,10,11,16,27,30,32,87]),([w14,w1,w121,w3,w0,w2],[1,6,9,11,16,17,27,30,33,87]),([w14,w1,w89,w3,w0,w4],[2,6,13,16,19,23,31,82,95,98]),([w10,w1,w3,w5,w23,w6],[1,2,9,10,16,20,22,23,24,25,44,91,0]),([w184,w1,w0,w6,w4,w2],[1,2,15,25,27,33,50,82,84,85,93]),([w24,w225,w1,w3,w0,w2],[2,9,10,11,16,18,19,20,33,41,101]),([w10,w11,w1,w3,w0,w2],[1,2,5,10,11,16,27,30,32,93]),([w14,w11,w1,w3,w0,w2],[5,9,10,11,16,19,27,30,33,93]),([w8,w1,w3,w12,w6],[1,10,13,16,21,23,25,84,85,90,0]),([w32,w90,w3,w0,w4,w2],[1,9,11,13,17,22,30,84,87,90]),([w108,w90,w3,w0,w4,w2],[1,2,9,11,27,87,90,98,101]),([w14,w130,w1,w3,w0,w2],[6,9,11,16,17,18,27,33,87]),([w14,w369,w1,w3,w0,w2],[5,9,10,11,16,19,27,30,33,93])]
noncomputable def s9_G5x56:=[([w1,w0,w136,w4,w17,w2],[1,2,9,11,20,22,23,27,30,84,87]),([w14,w1,w3,w136,w4,w2],[1,2,6,9,10,11,16,17,27,30,33]),([w1,w89,w0,w7,w4,w2],[2,16,20,21,32,82,83,84,85,93,0]),([w38,w0,w4,w31,w103],[5,8,11,13,15,20,25,27,82,84,101]),([w1,w188,w5,w0,w7,w2],[1,9,17,21,22,27,82,85,103]),([w26,w19,w10,w1,w3,w4],[1,5,10,11,16,19,20,22,23,27,32,33,41,93]),([w10,w3,w0,w13,w21,w2],[2,5,6,8,9,16,25,30,32,82,93]),([w10,w1,w0,w7,w21,w2],[2,5,6,9,10,16,20,22,25,82,93,0]),([w75,w90,w3,w0,w4,w2],[1,9,11,13,16,17,18,48,84,90]),([w257,w90,w3,w0,w4,w2],[1,9,11,16,18,19,25,90,98]),([w33,w1,w3,w5,w40,w2],[1,2,5,11,13,15,20,27,28,32,33,101]),([w1,w0,w67,w7,w4,w2],[2,17,21,41,82,84,100,103,0]),([w3,w0,w67,w13,w4,w35],[2,5,7,13,15,17,20,23,25,28,82,91]),([w113,w10,w3,w0,w13,w4],[2,3,5,8,23,25,30,91]),([w27,w10,w1,w0,w7,w2],[5,9,11,21,22,25,42,93]),([w58,w10,w1,w0,w7,w2],[1,2,5,9,10,20,25,32,36,46,93]),([w1,w5,w0,w7,w210,w2],[1,2,9,16,17,21,27,41,82,84,0]),([w1,w260,w0,w7,w4,w2],[2,20,22,41,82,84,87,103,0]),([w178,w1,w3,w5,w0,w2],[5,9,10,11,15,19,22,25,30,82,93,0]),([w10,w1,w3,w5,w0,w85],[5,9,10,11,15,19,22,25,30,82,93,0])]
noncomputable def s9_G5x57:=[([w1,w76,w0,w7,w4,w2],[2,20,21,22,25,82,84,103,0]),([w3,w0,w49,w4,w2,w86],[2,3,5,9,13,15,16,22,25,82,93,0]),([w47,w3,w0,w49,w4,w2],[5,8,9,16,19,22,25,30,82,93]),([w10,w3,w0,w13,w4,w2],[2,3,5,8,17,25,30,91]),([w251,w1,w0,w7,w4,w2],[2,9,25,82,85,87,93]),([w10,w1,w0,w7,w4,w2],[5,9,19,49,87,93,103]),([w105,w10,w1,w0,w7,w2],[1,2,5,6,9,16,20,27,32,46,84,87,0]),([w10,w1,w0,w7,w6,w2],[1,2,5,9,10,16,20,22,25,36,46,87,103]),([w14,w1,w0,w7,w6,w2],[5,9,11,21,25,33,36,41,87,93]),([w24,w1,w0,w29,w6,w2],[5,9,19,21,25,33,36,41,87,93])]
noncomputable def s9_G5x58:=[([w10,w1,w0,w7,w63,w2],[2,16,18,20,21,22,27,36,42,87,103,0]),([w36,w184,w1,w0,w4,w2],[1,3,6,11,18,23,45,49,84,90]),([w10,w11,w32,w3,w0,w2],[1,2,5,6,8,11,27,28,32,84,87]),([w14,w11,w32,w3,w0,w2],[1,2,5,6,9,11,13,17,27,33,82,87]),([w1,w194,w5,w0,w7,w2],[16,17,21,22,27,28,82,84,85]),([w10,w11,w1,w3,w9,w0],[2,9,11,21,22,27,28,29,30,32,93]),([w14,w11,w1,w3,w9,w2],[2,5,9,10,11,13,16,21,27,30,33,41,93]),([w1,w9,w0,w7,w4,w15],[1,2,9,16,17,21,22,23,25,27,82,103]),([w1,w9,w0,w29,w4,w15],[1,9,10,11,16,17,23,27,33,47,90,98]),([w1,w3,w16,w0,w142,w15],[1,2,10,11,13,15,16,17,18,20,21,23,25,28,68,0]),([w18,w10,w1,w0,w4,w2],[5,9,10,11,19,93,119]),([w1,w9,w0,w7,w4,w104],[1,2,9,16,17,25,27,33,47,82,90,103]),([w50,w18,w1,w0,w43,w4],[1,2,6,10,11,13,16,17,18,20,22,84,90,0])]
noncomputable def s9_G5x59:=[([w10,w45,w1,w3,w5,w6],[1,2,9,10,16,22,23,27,36,91,0]),([w22,w10,w3,w0,w21,w2],[2,5,6,9,11,16,20,22,24,25,82,93]),([w18,w10,w1,w0,w21,w2],[2,5,6,9,10,11,16,25,32,82,93]),([w1,w3,w12,w6,w217,w2],[1,2,5,10,13,21,23,25,26,36,41,52,90,93,0]),([w0,w67,w13,w7,w4,w2],[1,2,16,17,20,25,41,47,82,84,102,0]),([w33,w22,w0,w7,w2],[2,5,7,9,16,17,21,23,85,93,103]),([w22,w97,w3,w0,w2],[1,2,5,11,16,23,27,82,85,93]),([w97,w1,w0,w7,w2],[2,5,9,16,17,22,25,82,93,0]),([w18,w10,w1,w0,w46,w2],[1,2,5,10,11,16,27,30,32,93]),([w18,w52,w1,w0,w4,w74],[1,5,7,10,17,20,22,25,27,31,82,90,119,0]),([w25,w3,w55,w163,w4,w2],[2,3,5,8,11,13,17,25,84,91])]
noncomputable def s9_D5:=(BN (BN (BN (BN (BN (BN (BL s9_G5x0) (BL s9_G5x1)) (BN (BL s9_G5x2) (BL s9_G5x3))) (BN (BN (BL s9_G5x4) (BL s9_G5x5)) (BL s9_G5x6))) (BN (BN (BN (BL s9_G5x7) (BL s9_G5x8)) (BN (BL s9_G5x9) (BL s9_G5x10))) (BN (BN (BL s9_G5x11) (BL s9_G5x12)) (BN (BL s9_G5x13) (BL s9_G5x14))))) (BN (BN (BN (BN (BL s9_G5x15) (BL s9_G5x16)) (BN (BL s9_G5x17) (BL s9_G5x18))) (BN (BN (BL s9_G5x19) (BL s9_G5x20)) (BN (BL s9_G5x21) (BL s9_G5x22)))) (BN (BN (BL s9_G5x23) (BN (BL s9_G5x24) (BL s9_G5x25))) (BN (BL s9_G5x26) (BL s9_G5x27))))) (BN (BN (BN (BN (BN (BL s9_G5x28) (BL s9_G5x29)) (BN (BL s9_G5x30) (BL s9_G5x31))) (BN (BN (BL s9_G5x32) (BL s9_G5x33)) (BN (BL s9_G5x34) (BL s9_G5x35)))) (BN (BN (BN (BL s9_G5x36) (BL s9_G5x37)) (BN (BL s9_G5x38) (BL s9_G5x39))) (BN (BN (BL s9_G5x40) (BL s9_G5x41)) (BN (BL s9_G5x42) (BL s9_G5x43))))) (BN (BN (BN (BN (BL s9_G5x44) (BL s9_G5x45)) (BN (BL s9_G5x46) (BL s9_G5x47))) (BN (BN (BL s9_G5x48) (BL s9_G5x49)) (BN (BL s9_G5x50) (BL s9_G5x51)))) (BN (BN (BN (BL s9_G5x52) (BL s9_G5x53)) (BN (BL s9_G5x54) (BL s9_G5x55))) (BN (BN (BL s9_G5x56) (BL s9_G5x57)) (BN (BL s9_G5x58) (BL s9_G5x59)))))))
set_option maxHeartbeats 0 in theorem s9_C5x0 : K true s9_T s9_t 4 s9_D4 s9_G5x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x1 : K true s9_T s9_t 4 s9_D4 s9_G5x1 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x2 : K true s9_T s9_t 4 s9_D4 s9_G5x2 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x3 : K true s9_T s9_t 4 s9_D4 s9_G5x3 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x4 : K true s9_T s9_t 4 s9_D4 s9_G5x4 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x5 : K true s9_T s9_t 4 s9_D4 s9_G5x5 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x6 : K true s9_T s9_t 4 s9_D4 s9_G5x6 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x7 : K true s9_T s9_t 4 s9_D4 s9_G5x7 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x8 : K true s9_T s9_t 4 s9_D4 s9_G5x8 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x9 : K true s9_T s9_t 4 s9_D4 s9_G5x9 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x10 : K true s9_T s9_t 4 s9_D4 s9_G5x10 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x11 : K true s9_T s9_t 4 s9_D4 s9_G5x11 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x12 : K true s9_T s9_t 4 s9_D4 s9_G5x12 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x13 : K true s9_T s9_t 4 s9_D4 s9_G5x13 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x14 : K true s9_T s9_t 4 s9_D4 s9_G5x14 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x15 : K true s9_T s9_t 4 s9_D4 s9_G5x15 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x16 : K true s9_T s9_t 4 s9_D4 s9_G5x16 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x17 : K true s9_T s9_t 4 s9_D4 s9_G5x17 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x18 : K true s9_T s9_t 4 s9_D4 s9_G5x18 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x19 : K true s9_T s9_t 4 s9_D4 s9_G5x19 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x20 : K true s9_T s9_t 4 s9_D4 s9_G5x20 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x21 : K true s9_T s9_t 4 s9_D4 s9_G5x21 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x22 : K true s9_T s9_t 4 s9_D4 s9_G5x22 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x23 : K true s9_T s9_t 4 s9_D4 s9_G5x23 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x24 : K true s9_T s9_t 4 s9_D4 s9_G5x24 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x25 : K true s9_T s9_t 4 s9_D4 s9_G5x25 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x26 : K true s9_T s9_t 4 s9_D4 s9_G5x26 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x27 : K true s9_T s9_t 4 s9_D4 s9_G5x27 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x28 : K true s9_T s9_t 4 s9_D4 s9_G5x28 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x29 : K true s9_T s9_t 4 s9_D4 s9_G5x29 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x30 : K true s9_T s9_t 4 s9_D4 s9_G5x30 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x31 : K true s9_T s9_t 4 s9_D4 s9_G5x31 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x32 : K true s9_T s9_t 4 s9_D4 s9_G5x32 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x33 : K true s9_T s9_t 4 s9_D4 s9_G5x33 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x34 : K true s9_T s9_t 4 s9_D4 s9_G5x34 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x35 : K true s9_T s9_t 4 s9_D4 s9_G5x35 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x36 : K true s9_T s9_t 4 s9_D4 s9_G5x36 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x37 : K true s9_T s9_t 4 s9_D4 s9_G5x37 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x38 : K true s9_T s9_t 4 s9_D4 s9_G5x38 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x39 : K true s9_T s9_t 4 s9_D4 s9_G5x39 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x40 : K true s9_T s9_t 4 s9_D4 s9_G5x40 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x41 : K true s9_T s9_t 4 s9_D4 s9_G5x41 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x42 : K true s9_T s9_t 4 s9_D4 s9_G5x42 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x43 : K true s9_T s9_t 4 s9_D4 s9_G5x43 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x44 : K true s9_T s9_t 4 s9_D4 s9_G5x44 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x45 : K true s9_T s9_t 4 s9_D4 s9_G5x45 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x46 : K true s9_T s9_t 4 s9_D4 s9_G5x46 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x47 : K true s9_T s9_t 4 s9_D4 s9_G5x47 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x48 : K true s9_T s9_t 4 s9_D4 s9_G5x48 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x49 : K true s9_T s9_t 4 s9_D4 s9_G5x49 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x50 : K true s9_T s9_t 4 s9_D4 s9_G5x50 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x51 : K true s9_T s9_t 4 s9_D4 s9_G5x51 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x52 : K true s9_T s9_t 4 s9_D4 s9_G5x52 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x53 : K true s9_T s9_t 4 s9_D4 s9_G5x53 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x54 : K true s9_T s9_t 4 s9_D4 s9_G5x54 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x55 : K true s9_T s9_t 4 s9_D4 s9_G5x55 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x56 : K true s9_T s9_t 4 s9_D4 s9_G5x56 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x57 : K true s9_T s9_t 4 s9_D4 s9_G5x57 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x58 : K true s9_T s9_t 4 s9_D4 s9_G5x58 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C5x59 : K true s9_T s9_t 4 s9_D4 s9_G5x59 = true := by decide +kernel
theorem s9_I5 : LevelNT true s9_T 5 s9_D5 := (LN (LN (LN (LN (LN (LN (LL s9_B s9_W s9_I4 s9_C5x0) (LL s9_B s9_W s9_I4 s9_C5x1)) (LN (LL s9_B s9_W s9_I4 s9_C5x2) (LL s9_B s9_W s9_I4 s9_C5x3))) (LN (LN (LL s9_B s9_W s9_I4 s9_C5x4) (LL s9_B s9_W s9_I4 s9_C5x5)) (LL s9_B s9_W s9_I4 s9_C5x6))) (LN (LN (LN (LL s9_B s9_W s9_I4 s9_C5x7) (LL s9_B s9_W s9_I4 s9_C5x8)) (LN (LL s9_B s9_W s9_I4 s9_C5x9) (LL s9_B s9_W s9_I4 s9_C5x10))) (LN (LN (LL s9_B s9_W s9_I4 s9_C5x11) (LL s9_B s9_W s9_I4 s9_C5x12)) (LN (LL s9_B s9_W s9_I4 s9_C5x13) (LL s9_B s9_W s9_I4 s9_C5x14))))) (LN (LN (LN (LN (LL s9_B s9_W s9_I4 s9_C5x15) (LL s9_B s9_W s9_I4 s9_C5x16)) (LN (LL s9_B s9_W s9_I4 s9_C5x17) (LL s9_B s9_W s9_I4 s9_C5x18))) (LN (LN (LL s9_B s9_W s9_I4 s9_C5x19) (LL s9_B s9_W s9_I4 s9_C5x20)) (LN (LL s9_B s9_W s9_I4 s9_C5x21) (LL s9_B s9_W s9_I4 s9_C5x22)))) (LN (LN (LL s9_B s9_W s9_I4 s9_C5x23) (LN (LL s9_B s9_W s9_I4 s9_C5x24) (LL s9_B s9_W s9_I4 s9_C5x25))) (LN (LL s9_B s9_W s9_I4 s9_C5x26) (LL s9_B s9_W s9_I4 s9_C5x27))))) (LN (LN (LN (LN (LN (LL s9_B s9_W s9_I4 s9_C5x28) (LL s9_B s9_W s9_I4 s9_C5x29)) (LN (LL s9_B s9_W s9_I4 s9_C5x30) (LL s9_B s9_W s9_I4 s9_C5x31))) (LN (LN (LL s9_B s9_W s9_I4 s9_C5x32) (LL s9_B s9_W s9_I4 s9_C5x33)) (LN (LL s9_B s9_W s9_I4 s9_C5x34) (LL s9_B s9_W s9_I4 s9_C5x35)))) (LN (LN (LN (LL s9_B s9_W s9_I4 s9_C5x36) (LL s9_B s9_W s9_I4 s9_C5x37)) (LN (LL s9_B s9_W s9_I4 s9_C5x38) (LL s9_B s9_W s9_I4 s9_C5x39))) (LN (LN (LL s9_B s9_W s9_I4 s9_C5x40) (LL s9_B s9_W s9_I4 s9_C5x41)) (LN (LL s9_B s9_W s9_I4 s9_C5x42) (LL s9_B s9_W s9_I4 s9_C5x43))))) (LN (LN (LN (LN (LL s9_B s9_W s9_I4 s9_C5x44) (LL s9_B s9_W s9_I4 s9_C5x45)) (LN (LL s9_B s9_W s9_I4 s9_C5x46) (LL s9_B s9_W s9_I4 s9_C5x47))) (LN (LN (LL s9_B s9_W s9_I4 s9_C5x48) (LL s9_B s9_W s9_I4 s9_C5x49)) (LN (LL s9_B s9_W s9_I4 s9_C5x50) (LL s9_B s9_W s9_I4 s9_C5x51)))) (LN (LN (LN (LL s9_B s9_W s9_I4 s9_C5x52) (LL s9_B s9_W s9_I4 s9_C5x53)) (LN (LL s9_B s9_W s9_I4 s9_C5x54) (LL s9_B s9_W s9_I4 s9_C5x55))) (LN (LN (LL s9_B s9_W s9_I4 s9_C5x56) (LL s9_B s9_W s9_I4 s9_C5x57)) (LN (LL s9_B s9_W s9_I4 s9_C5x58) (LL s9_B s9_W s9_I4 s9_C5x59)))))))
noncomputable def s9_G6x0:=[([w45,w1,w0,w7,w4,w2],[2,9,21,22,23,27,41,82,85,90,93,102,0]),([w1,w3,w5,w0,w31],[2,5,11,16,19,20,22,25,47,82,84,93,108,0]),([w60,w1,w5,w0,w7,w2],[1,2,9,16,17,20,22,25,42,82,87,97,102,103,0]),([w120,w1,w0,w7,w4,w2],[1,23,48,82,84,102,103]),([w228,w3,w0,w46,w2],[1,2,5,9,11,13,16,20,21,23,27,82,84,111,0]),([w19,w1,w3,w0,w62,w4,w2],[5,9,10,11,13,19,27,33,82,87,92,93,100,0]),([w24,w1,w3,w9,w0,w4,w15],[1,2,5,10,16,17,22,23,25,27,82,91,95,0]),([w27,w1,w3,w99,w4,w2],[1,2,5,11,13,15,16,20,82,93,94]),([w3,w0,w13,w6,w4,w2],[5,19,20,25,33,36,41,82,84,87,91,93]),([w1,w3,w0,w7,w6,w4,w2],[1,20,23,41,84,85,87,90,97,100,101]),([w1,w0,w7,w6,w4,w2],[2,5,9,16,20,23,25,33,36,41,82,85,87,93,97,101,0]),([w28,w25,w1,w3,w0,w4,w2],[1,9,10,19,20,25,87,93,94,98]),([w25,w1,w3,w55,w0,w4,w2],[1,9,11,16,19,25,82,91,93,95,98]),([w3,w0,w78,w6,w4,w2],[9,15,19,25,33,36,41,82,84,87,93,98]),([w1,w3,w0,w29,w6,w4,w2],[1,10,11,20,23,36,41,80,90,98,101,0]),([w1,w0,w29,w6,w4,w2],[9,10,19,23,25,31,33,36,41,56,87,90,93,98,101,103,0])]
noncomputable def s9_G6x1:=[([w1,w3,w0,w480,w2],[1,2,9,11,16,20,21,23,26,27,82,85]),([w28,w1,w3,w0,w23,w4,w2],[9,10,11,17,19,25,33,87,93,94,0]),([w1,w3,w0,w83,w303,w4,w2],[5,9,16,20,21,82,84,92,98]),([w19,w1,w12,w0,w4,w2],[2,9,16,19,23,25,27,82,85,93,97,0]),([w53,w75,w3,w0,w4,w2],[9,16,17,18,22,28,82,84,87,90,102]),([w11,w1,w3,w5,w0,w7,w2],[1,9,16,17,21,22,82,84,93,101]),([w25,w11,w1,w3,w0,w6,w2],[2,5,10,23,31,82,84,87,90,99,104,0]),([w33,w10,w1,w3,w5,w0,w2],[5,9,19,27,31,32,87,91,93,104,0]),([w1,w3,w0,w66,w300,w4,w2],[5,9,10,11,21,27,32,82,93,94,98]),([w1,w3,w55,w9,w4,w2],[5,9,10,11,19,20,22,32,84,91,93,98,0])]
noncomputable def s9_G6x2:=[([w385,w1,w3,w0,w4,w2],[6,10,11,18,19,22,23,82,84,87,88,93,100]),([w1,w3,w54,w0,w20,w4,w2],[1,9,15,16,17,19,33,92,93,100]),([w1,w3,w5,w0,w46,w2],[2,6,16,17,20,22,27,32,82,84,85,87,100,0]),([w36,w1,w3,w0,w46,w2],[2,9,10,11,15,18,20,21,23,27,33,82,84,87,100,0]),([w312,w1,w3,w0,w46,w2],[2,10,11,15,19,21,23,33,82,84,85,87,111,0]),([w233,w1,w3,w0,w4,w2],[6,9,11,18,23,27,33,54,82,83,84,87,100]),([w19,w10,w1,w3,w5,w4,w2],[1,10,11,13,16,18,19,20,22,24,27,32,54,59,82,84,93,104,0]),([w1,w3,w9,w0,w297,w4,w2],[5,9,11,15,16,19,82,92,93]),([w30,w1,w92,w0,w4,w2],[2,9,11,20,22,25,27,28,84,90,93]),([w1,w3,w5,w164,w4,w2],[1,20,22,32,41,42,54,82,85,87,101]),([w1,w65,w3,w0,w4,w2],[6,10,11,22,23,84,85,87,100,101]),([w1,w70,w91,w0,w4,w2],[10,21,22,23,25,84,85,87,100,101]),([w22,w3,w5,w0,w21,w2],[2,5,6,9,16,20,21,22,23,25,32,82,85,93,0]),([w18,w1,w5,w0,w21,w2],[2,5,6,9,16,22,23,25,82,84,85,93,97,100,0]),([w1,w3,w16,w0,w21,w2],[5,6,9,10,11,13,15,16,17,21,25,31,32,33,82,87,93,104,0]),([w3,w0,w49,w4,w2],[1,2,5,8,9,16,17,25,30,41,82,84]),([w1,w3,w56,w0,w21,w2],[1,2,6,10,16,18,23,25,32,82,93,98,104]),([w1,w3,w276,w0,w4,w2],[1,5,6,10,20,21,23,25,82,90,93,104,0]),([w222,w1,w3,w0,w6,w2],[5,6,9,11,13,15,16,20,23,25,33,36,84,85,100,0]),([w26,w32,w3,w0,w4,w2],[5,6,8,13,17,19,23,30,32,82,84,87,99,0]),([w11,w3,w5,w0,w13,w2],[1,2,5,6,16,20,21,22,27,32,47,82,84,87,0]),([w11,w1,w5,w0,w7,w2],[1,2,5,9,16,17,20,21,27,32,46,47,48,82,84,85,87,93,0]),([w1,w3,w99,w0,w34,w4,w2],[5,9,10,11,16,21,22,82,92,93]),([w1,w3,w0,w57,w2],[1,2,5,11,13,16,20,21,22,82,87,111,0]),([w8,w1,w92,w0,w4,w2],[2,13,20,27,31,84,90,93,98,99,0]),([w1,w65,w3,w0,w6,w2],[6,9,11,15,16,19,22,36,41,55,88,98,100,0]),([w8,w1,w3,w9,w0,w34,w4],[1,2,9,10,15,16,17,27,82,90]),([w105,w1,w5,w0,w7,w2],[1,2,5,9,16,17,20,21,22,27,32,46,82,87,97,0]),([w18,w1,w5,w0,w46,w2],[2,6,16,17,20,22,27,32,82,84,85,87,100,0]),([w1,w3,w5,w0,w17,w2],[1,5,9,16,20,21,22,23,25,31,32,82,84,86,87,0]),([w64,w1,w3,w5,w0,w6,w2],[1,5,11,16,20,25,32,36,46,84,86,87,91,100,0]),([w24,w1,w3,w0,w6,w37,w2],[1,2,5,9,13,15,23,25,27,33,36,82,87,93,0]),([w1,w432,w3,w0,w4,w2],[5,6,9,11,17,22,53,87,88,100,101]),([w1,w3,w124,w0,w6,w4,w2],[2,3,5,9,10,11,25,33,36,83,84,87,90,93,98,0]),([w64,w1,w3,w16,w0,w4,w2],[9,10,13,15,17,18,25,28,32,75,82,85,87,91,93,0]),([w14,w1,w3,w0,w4,w37,w2],[2,5,9,11,13,15,19,25,33,82,87,93,95,0]),([w1,w3,w54,w0,w298,w4,w2],[1,9,15,16,17,19,33,92,93,100])]
noncomputable def s9_G6x3:=[([w1,w3,w51,w16,w0,w4,w2],[1,2,3,6,10,11,13,15,17,22,23,24,31,82,85,90,91]),([w1,w3,w51,w5,w0,w6,w2],[1,2,11,16,20,82,84,85,90,91,0]),([w1,w51,w9,w0,w34,w4,w2],[1,5,10,11,15,16,17,24,27,82,83,90,92,93]),([w1,w413,w3,w0,w4,w2],[9,19,25,28,82,83,85,87,93,97,98]),([w38,w1,w3,w16,w0,w4,w2],[2,5,6,10,13,15,17,20,22,23,31,82,87,91,93,98,0]),([w38,w1,w3,w5,w0,w6,w2],[2,5,11,16,20,82,84,85,87,91,0]),([w38,w1,w9,w0,w34,w4,w2],[5,10,11,17,20,21,25,82,92,98]),([w1,w3,w5,w9,w23,w4,w2],[2,10,17,23,24,25,27,82,84,91,93,0]),([w1,w196,w0,w4,w2],[2,20,23,25,31,82,84,90,102]),([w252,w1,w3,w0,w4,w2],[6,10,11,15,19,22,84,87,91,93]),([w1,w3,w454,w0,w4,w2],[11,17,19,22,82,84,91,93,0]),([w1,w3,w5,w0,w212,w2],[6,11,20,82,84,87,91,108,0]),([w1,w3,w457,w0,w4,w2],[6,20,22,82,84,87,91,0]),([w53,w1,w3,w0,w4,w2],[1,9,17,28,82,85,87,90,97,101]),([w1,w427,w3,w0,w4,w2],[6,9,11,18,22,24,27,82,84,87,93,100]),([w11,w1,w3,w0,w61,w2],[1,9,16,17,53,82,84,90,101]),([w145,w1,w3,w0,w61,w4,w2],[1,3,5,9,19,20,23,82,87,90,101]),([w19,w1,w3,w5,w4,w2,w35],[1,10,13,15,16,18,19,20,22,26,27,32,41,59,82,84,90,93,112,0]),([w53,w134,w3,w0,w4,w2],[9,22,28,79,82,84,87,90,93,0]),([w134,w3,w0,w4,w2],[1,2,5,13,20,21,25,30,82,84]),([w53,w396,w3,w0,w4,w2],[9,28,48,82,85,87,90,93,102]),([w354,w1,w3,w0,w4,w2],[2,10,13,15,20,25,28,79,82,87,90,93,98,0]),([w53,w1,w3,w0,w6,w2],[5,9,11,16,19,20,23,25,30,33,82,83,84,85,87,90,0]),([w359,w1,w3,w0,w4,w2],[6,9,10,18,25,28,82,87,90]),([w1,w65,w3,w0,w21,w2],[2,11,15,16,21,22,23,84,85,100,101]),([w41,w32,w3,w0,w4,w2],[6,9,13,15,18,22,23,82,83,84,87,90,0]),([w11,w32,w3,w0,w6,w2],[1,2,5,6,9,11,13,20,21,23,27,33,84,87,90,0]),([w25,w11,w75,w3,w0,w4,w2],[1,8,17,20,22,25,28,33,82,84,87,90]),([w11,w1,w195,w0,w4,w2],[25,82,84,85,87,90,93]),([w41,w108,w3,w0,w4,w2],[1,6,9,13,15,79,82,84,87,90,98,101,0]),([w356,w1,w3,w0,w4,w2],[1,6,10,20,23,28,79,82,90,101]),([w11,w1,w160,w0,w4,w2],[5,9,10,20,25,28,33,82,90,101]),([w357,w1,w3,w0,w4,w2],[2,9,25,28,82,85,87,90,93,97]),([w1,w71,w0,w4,w17,w2],[1,2,9,11,18,19,20,22,24,27,84,90,98,0]),([w1,w3,w456,w0,w4,w2],[5,9,10,15,17,19,22,82,87,91,93,101,0]),([w1,w3,w5,w0,w101,w2],[2,9,16,18,19,20,22,23,25,31,82,84,87,90,91,0]),([w1,w3,w273,w0,w4,w2],[2,3,6,10,22,25,82,87,91]),([w1,w3,w458,w0,w4,w2],[2,3,17,22,25,82,84,87,91,97]),([w1,w3,w272,w0,w4,w2],[9,19,22,23,82,85,91,93,97]),([w1,w3,w5,w0,w140,w2],[2,3,6,17,28,82,84,87,91,0]),([w1,w3,w272,w0,w140,w2],[2,3,6,17,28,82,84,87,91,0]),([w1,w425,w3,w0,w4,w2],[10,11,13,19,20,22,23,25,82,83,87,93,100]),([w114,w8,w1,w3,w5,w0,w2],[1,11,15,16,20,22,25,32,82,84,87,93,100,101,0]),([w22,w18,w5,w0,w4,w2],[5,7,9,19,20,25,32,82,85,87,93,102,119,0]),([w22,w18,w0,w4,w2],[1,2,5,7,8,11,16,19,20,23,25,82,85,93,119]),([w22,w53,w3,w0,w4,w2],[5,9,19,20,22,25,28,32,82,83,85,87,93,102,0]),([w22,w3,w16,w0,w4,w2],[5,9,11,17,19,20,21,22,24,26,85,87,91,93,0]),([w22,w3,w5,w0,w6,w2],[2,5,9,11,16,19,20,23,25,30,33,36,46,82,85,87,91,0]),([w1,w196,w5,w0,w4,w2],[19,22,82,84,87,93,102,103,0]),([w258,w1,w5,w0,w4,w2],[9,19,22,25,82,85,87,93,97,100,0]),([w3,w197,w5,w0,w4,w2],[9,19,22,25,82,85,87,93,100,0]),([w18,w1,w5,w0,w4,w2],[9,19,22,25,82,85,87,93,97,100,0]),([w27,w1,w5,w0,w7,w2],[2,5,9,17,21,22,25,82,93,97,0]),([w18,w53,w1,w0,w4,w2],[9,19,25,28,82,85,87,93,100,0]),([w18,w1,w3,w16,w0,w4,w2],[5,9,10,13,15,20,22,33,82,85,87,90,91,93,98,0]),([w18,w1,w3,w5,w0,w6,w2],[1,5,11,16,20,32,36,46,84,87,90,91,100,0]),([w18,w1,w16,w0,w4,w2],[5,9,10,13,15,17,19,20,22,25,33,82,85,87,93,119,0]),([w87,w18,w1,w0,w4,w2],[5,10,11,13,19,20,22,23,82,85,93,100,119,0]),([w18,w1,w5,w0,w6,w2],[5,9,11,16,19,20,23,25,30,33,36,73,82,84,85,87,119,0]),([w36,w18,w1,w0,w4,w2],[1,6,10,11,18,19,33,82,84,87,93,119]),([w134,w3,w5,w0,w4,w2],[5,9,19,22,25,79,82,84,87,90,93,0]),([w106,w1,w5,w0,w4,w2],[9,19,25,28,82,85,87,93,97,98,100]),([w1,w3,w16,w0,w4,w35],[5,9,13,15,19,28,33,48,69,87,91,93,0]),([w174,w3,w16,w0,w4,w2],[5,9,10,19,20,21,22,26,82,85,87,91,93,98,0]),([w106,w1,w3,w16,w0,w4,w2],[5,9,10,13,15,20,28,33,82,85,87,90,91,93,98,0]),([w106,w1,w16,w0,w4,w2],[2,5,9,10,13,15,17,23,27,28,32,82,85,87,93,98,0]),([w1,w3,w5,w0,w6,w35],[2,5,9,11,16,17,19,20,22,23,33,36,73,87,90,91,95,0]),([w1,w3,w5,w0,w72,w2],[1,2,9,19,20,22,25,82,87,91,112,0]),([w259,w3,w5,w0,w4,w2],[17,19,23,38,82,84,91,93,0]),([w1,w3,w122,w5,w0,w4,w2],[9,22,33,82,87,93,94,100,101,0]),([w1,w122,w5,w0,w4,w2],[9,15,16,19,22,33,42,80,87,91,93,97,100,101,0]),([w1,w438,w5,w0,w4,w2],[9,19,23,28,82,85,91,93,97]),([w1,w3,w16,w0,w4,w2],[5,9,10,13,15,19,20,22,82,87,90,91,93,98,0]),([w1,w3,w5,w54,w4,w2],[5,9,10,15,19,20,33,54,84,87,91,93,0]),([w1,w3,w5,w0,w62,w2],[5,9,13,16,19,20,31,33,82,87,90,91,93,0]),([w1,w3,w56,w0,w4,w2],[3,6,10,22,82,87,91]),([w1,w3,w91,w5,w0,w4,w2],[6,15,20,22,82,84,87,91,93,101]),([w1,w3,w5,w279,w4,w2],[6,13,20,22,49,82,84,87,91]),([w1,w3,w5,w0,w6,w2],[2,5,9,16,19,20,23,25,31,33,36,82,84,87,90,91,0]),([w339,w1,w3,w0,w4,w2],[2,5,9,10,11,19,32,82,93,94]),([w1,w3,w16,w0,w138,w4,w2],[9,10,15,19,25,31,48,82,91,93,95,98,0]),([w1,w3,w9,w0,w34,w4,w2],[5,9,10,16,21,82,92,93,98]),([w1,w3,w56,w0,w6,w2],[6,9,10,16,19,20,25,31,36,82,87,90,91,98,104,0]),([w1,w3,w124,w0,w4,w17,w2],[1,2,9,10,11,22,23,47,82,84,85,90,0]),([w1,w3,w201,w0,w299,w4,w2],[1,15,16,22,23,84,90,92,93]),([w386,w3,w0,w4,w2],[1,2,5,11,13,20,21,27,82,84])]
noncomputable def s9_G6x4:=[([w349,w1,w3,w0,w4,w2],[2,11,13,16,17,19,25,82,85,89]),([w1,w51,w0,w6,w4,w17,w2],[1,10,11,13,20,31,84,85,90]),([w1,w3,w0,w6,w4,w215,w2],[1,2,10,13,20,21,23,25,36,83,84,85]),([w38,w1,w0,w6,w4,w17,w2],[2,10,11,13,20,23,25,27,31,84,85,87,90,98]),([w1,w3,w16,w0,w23,w4,w2],[10,15,17,19,22,25,31,33,82,91,93,95,0]),([w1,w3,w5,w0,w23,w6,w2],[1,2,3,9,11,16,23,25,33,82,84,85,91,108,0]),([w391,w1,w3,w0,w4,w2],[9,11,19,82,85,91,93]),([w380,w1,w3,w0,w4,w2],[9,15,19,22,25,26,36,82,84,87,93,98]),([w155,w1,w3,w0,w6,w2],[10,13,18,19,21,25,33,84,85,87,93]),([w10,w1,w3,w0,w20,w4,w2],[1,3,9,10,11,16,18,19,20,22,27,32,82,84,91,93,98,0]),([w24,w1,w3,w0,w20,w6,w2],[2,9,11,15,16,20,23,33,82,84,85,90,101,0]),([w1,w0,w61,w7,w4,w2],[1,2,5,9,17,20,27,41,53,82,87,101]),([w14,w1,w3,w0,w20,w4,w2],[1,9,11,13,16,17,19,20,27,33,93,0]),([w30,w1,w158,w0,w4,w2],[1,9,16,33,82,85,90,93]),([w1,w3,w442,w0,w4,w2],[2,9,10,17,27,32,33,87,93,98,101]),([w316,w1,w3,w0,w4,w2],[5,11,13,19,20,25,82,93,100]),([w116,w1,w123,w0,w4,w2],[5,11,13,19,20,21,82,88,93,100]),([w382,w1,w3,w0,w4,w2],[1,9,16,19,22,25,26,31,82,84,93,98]),([w358,w1,w3,w0,w4,w2],[9,11,16,19,25,28,79,84,90,93]),([w336,w1,w3,w0,w4,w2],[1,5,10,11,17,19,87,93,94,101]),([w8,w1,w39,w3,w5,w4,w2],[1,2,5,6,13,16,25,26,32,71,82,84,93,98,101,0]),([w8,w1,w39,w3,w9,w4],[2,5,6,9,10,18,20,21,22,82,98,100,116,0]),([w250,w1,w3,w0,w4,w2],[5,9,13,15,19,20,22,23,25,87,93]),([w22,w25,w3,w5,w0,w4,w2],[1,5,16,19,22,25,33,82,91,93,95,0]),([w26,w18,w1,w0,w4,w2],[5,9,10,11,13,19,82,85,93,119]),([w10,w1,w3,w16,w0,w4],[2,5,9,10,20,23,27,28,48,68,70,87,91,93,98,0]),([w28,w1,w3,w0,w4,w2],[1,5,10,11,17,19,20,87,93,94,0]),([w10,w1,w3,w5,w0,w6],[2,5,9,11,16,20,23,27,31,32,33,36,48,87,91,104,0]),([w1,w3,w0,w4,w68,w167,w2],[2,9,10,11,13,16,20,25,84,85,101,0]),([w27,w1,w3,w54,w4,w2],[1,5,13,16,17,19,20,82,87,93,94,0]),([w28,w1,w3,w0,w6,w2],[6,9,10,11,15,19,20,21,36,64,87,90,93,94,98]),([w1,w3,w0,w72,w4,w95,w2],[1,2,13,20,22,23,36,82,90,112]),([w1,w3,w0,w6,w4,w17,w2],[1,11,13,24,84,85,87,90,101])]
noncomputable def s9_G6x5:=[([w32,w3,w0,w4,w2],[1,2,5,13,20,21,23,27,30,82,84]),([w1,w3,w0,w4,w216,w2],[2,10,21,25,26,31,46,79,84,105]),([w1,w39,w3,w20,w4,w2],[1,2,10,11,16,17,20,21,82,100,101]),([w133,w3,w0,w4,w2],[1,2,5,11,13,20,21,27,82,84]),([w225,w1,w3,w0,w4,w2],[6,9,10,11,15,17,18,20,21,27,33,82,83,87,90,0]),([w26,w1,w3,w0,w46,w2],[2,10,11,13,17,19,23,32,82,85,87,93,111]),([w1,w3,w0,w82,w44,w4],[1,6,11,15,18,20,23,26,27,33,82,84,85,98,0]),([w19,w1,w5,w0,w7,w4,w2],[1,9,18,22,23,82,85,87,97,0]),([w355,w1,w3,w0,w4,w2],[9,11,16,19,22,28,79,84,90,93]),([w41,w1,w3,w0,w4,w2],[1,13,15,25,31,82,84,87,90,93,98,99]),([w11,w1,w3,w0,w6,w2],[2,5,6,10,13,21,23,30,33,84,87,90,99,0]),([w53,w32,w3,w0,w4,w2],[1,16,20,22,23,28,82,84,90,0]),([w219,w32,w3,w0,w4,w2],[6,8,9,15,18,22,23,30,82,84,87,90,0]),([w36,w32,w3,w0,w4,w2],[6,8,9,18,19,20,23,30,33,82,84,87,99,0]),([w108,w3,w0,w4,w2],[1,2,5,11,13,20,21,27,82,84]),([w11,w1,w91,w0,w4,w2],[2,6,15,18,19,22,23,84,87,90,99]),([w11,w1,w3,w0,w101,w2],[1,10,22,23,25,30,84,87,90,99,101]),([w11,w1,w3,w0,w68,w2],[2,6,11,13,16,20,21,27,31,33,84,85,87,0]),([w224,w1,w3,w0,w4,w2],[1,2,6,9,10,11,15,17,20,27,33,82,83,87,90,101]),([w242,w1,w3,w0,w4,w2],[1,13,20,23,25,28,82,90,99,101]),([w11,w1,w3,w0,w72,w2],[1,6,13,20,22,28,82,87,90,99]),([w368,w1,w3,w0,w4,w2],[9,11,13,15,17,19,21,33,82,87,93,99,101]),([w11,w1,w3,w0,w62,w2],[9,13,17,19,31,33,82,87,90,93,99,0]),([w130,w1,w3,w0,w6,w2],[6,13,18,21,84,90,98,99,0]),([w143,w1,w5,w0,w7,w4,w2],[1,2,5,17,20,22,23,28,82,84,87,93,103,0]),([w370,w1,w3,w0,w4,w2],[1,9,16,22,25,26,31,82,84,90,93,98]),([w1,w5,w0,w13,w7,w4,w2],[17,22,23,82,84,93,102]),([w1,w0,w13,w7,w4,w2],[1,2,17,20,22,23,82,84,102,103,0]),([w3,w5,w0,w13,w7,w4,w2],[5,9,20,22,23,82,84,85,87,93]),([w5,w0,w13,w7,w4,w2],[5,7,9,16,17,19,20,25,32,42,47,84,87,93,102,0]),([w3,w0,w13,w7,w4,w2],[1,18,20,22,23,32,47,82,84,87,91,0]),([w0,w13,w7,w4,w2],[7,9,16,17,18,19,20,23,25,41,47,82,84,87,93,102,0]),([w1,w5,w0,w7,w302,w4,w2],[1,16,17,22,23,82,84,85,93,101,102]),([w144,w1,w5,w0,w7,w4,w2],[1,2,9,16,17,18,20,21,23,25,27,42,71,87,93,100,101,103,0]),([w1,w0,w7,w302,w4,w2],[1,16,17,22,23,82,84,85,90,97,102]),([w1,w3,w444,w0,w4,w2],[2,6,9,10,15,20,21,22,25,33,82,90,93,116]),([w242,w1,w3,w0,w72,w2],[1,13,20,22,25,28,82,87,90,99])]
noncomputable def s9_G6x6:=[([w1,w419,w3,w0,w4,w2],[6,15,18,22,23,25,26,27,82,84,85,87,93,98]),([w1,w121,w3,w0,w6,w2],[6,13,19,20,21,23,30,33,84,85,87,99,0]),([w1,w42,w0,w7,w4,w2],[2,9,16,19,21,22,23,25,82,85,90,93,102,0]),([w1,w3,w201,w0,w20,w4,w2],[15,16,19,22,23,84,92,93]),([w1,w433,w3,w0,w4,w2],[2,11,13,16,17,53,82,88,101]),([w1,w3,w12,w0,w7,w4,w2],[1,2,9,16,22,23,82,85,90]),([w1,w12,w0,w7,w4,w2],[2,5,9,16,21,22,23,25,82,84,85,90,93,97,102,0]),([w32,w3,w5,w0,w4,w2],[6,9,18,20,22,27,32,82,84,87,90,0]),([w105,w75,w3,w0,w4,w2],[1,16,17,25,48,82,84,87,90,0]),([w41,w75,w3,w0,w4,w2],[9,11,13,16,18,22,23,25,82,84,87,90,0]),([w11,w75,w3,w0,w6,w2],[1,2,9,23,25,27,30,33,41,47,84,87,90,0]),([w41,w257,w3,w0,w4,w2],[1,6,9,13,16,25,82,85,87,90,98,101,105,0]),([w1,w71,w0,w7,w4,w2],[1,9,16,22,23,25,28,82,85,90]),([w156,w3,w5,w0,w4,w2],[2,3,6,22,23,82,84,91,0]),([w1,w3,w5,w99,w4,w2],[2,5,9,10,20,23,49,82,84,91,93,101,0]),([w1,w3,w5,w40,w4,w2],[1,2,6,16,18,20,22,26,27,32,33,82,84,98,101,0]),([w25,w1,w65,w3,w0,w4,w2],[6,10,15,16,19,23,36,88,98,100,101]),([w1,w3,w123,w5,w0,w4,w2],[9,19,22,23,82,84,87,91,93,101]),([w129,w1,w3,w0,w6,w4,w2],[1,9,10,11,18,19,22,23,25,33,36,56,82,84,87,90,93,0])]
noncomputable def s9_G6x7:=[([w28,w1,w3,w51,w0,w4,w2],[1,2,5,6,10,11,12,17,18,23,24,25,32,87,93,94]),([w28,w38,w1,w3,w0,w4,w2],[2,5,6,10,11,15,17,20,21,23,82,87,93,94,0]),([w227,w1,w3,w0,w4,w2],[6,10,11,15,17,19,33,82,84,87,94]),([w1,w408,w3,w0,w4,w2],[2,13,15,20,25,31,84,94,105]),([w1,w426,w3,w0,w4,w2],[5,9,10,11,16,19,22,79,82,93,100]),([w64,w11,w1,w0,w6,w2],[2,6,10,11,13,15,21,23,27,30,33,82,84,85,87,0]),([w146,w1,w3,w9,w0,w4,w15],[1,2,5,9,10,15,16,17,22,23,25,27,28,31,68,91,95,0]),([w8,w1,w39,w3,w0,w6,w4],[1,2,6,9,11,13,22,25,33,36,83,84,98,100,101,0]),([w187,w3,w5,w0,w4,w2],[17,19,23,38,82,84,91,93,0]),([w25,w1,w3,w5,w0,w6,w2],[1,2,5,9,16,19,20,25,31,82,91,93,95,0]),([w27,w1,w3,w91,w0,w4,w2],[6,16,20,22,82,84,87,93,94,101,0]),([w28,w1,w3,w0,w138,w4,w2],[9,10,11,17,19,20,25,33,87,93,94]),([w129,w1,w3,w0,w4,w17,w2],[1,9,10,11,18,19,22,23,84,90,93,0]),([w64,w41,w1,w0,w4,w2],[6,9,15,23,25,26,27,33,36,82,84,87,98,0]),([w328,w3,w55,w0,w4,w2],[2,5,9,11,19,22,82,85,91,93])]
noncomputable def s9_G6x8:=[([w127,w1,w3,w0,w6,w4,w2],[2,9,10,25,31,41,84,95,0]),([w1,w3,w0,w139,w4,w2],[1,16,19,23,41,54,82,83,85,97,98,101,0]),([w1,w3,w5,w0,w139,w4,w2],[9,19,22,23,82,85,93,101]),([w30,w1,w0,w34,w4,w2],[1,5,9,10,11,16,82,90,93]),([w1,w3,w5,w0,w291,w4,w2],[1,2,3,6,9,18,22,23,82,85,87,90]),([w1,w3,w0,w291,w4,w2],[1,2,9,16,22,23,82,85,90,97]),([w8,w1,w0,w34,w4,w2],[1,9,10,11,16,27,51,82,90,92,93,98,101]),([w36,w27,w8,w1,w3,w0,w4],[1,11,15,16,20,21,22,23,33,84,93,94,101,0]),([w28,w8,w1,w3,w0,w4],[1,2,6,9,10,15,17,18,19,20,21,23,33,48,83,84,94,98,0]),([w1,w3,w5,w0,w84,w4,w2],[1,2,6,9,11,14,16,17,18,19,20,23,32,42,67,82,87,90,98,101,0]),([w1,w3,w0,w84,w4,w2],[1,2,6,9,10,11,16,17,18,20,22,25,31,45,67,90,98,0]),([w1,w3,w158,w9,w0,w4,w2],[9,16,17,19,21,23,27,82,83,84,90,93,98])]
noncomputable def s9_G6x9:=[([w1,w3,w9,w0,w286,w4,w2],[2,10,11,16,17,21,82,92]),([w26,w88,w1,w3,w0,w4],[5,9,10,11,16,19,22,25,82,93,100]),([w19,w1,w0,w7,w4,w2],[1,9,16,18,19,22,23,27,82,85,90,97,0]),([w59,w8,w1,w3,w4,w2],[1,10,11,13,15,16,22,25,82,85,90]),([w1,w3,w12,w4,w2,w96],[2,5,17,22,33,82,84,90,104,112,114,0]),([w11,w8,w1,w3,w0,w6],[1,6,10,11,13,21,23,27,30,33,84,85,90,0]),([w1,w71,w5,w0,w7,w4,w2],[1,9,22,23,25,28,32,36,82,85,87,90,93]),([w143,w1,w0,w7,w4,w2],[2,5,20,22,23,28,82,84,90,97,103,0]),([w144,w1,w0,w7,w4,w2],[2,5,9,16,17,20,25,27,33,47,49,71,82,87,90,93,97,101,103,0]),([w1,w3,w0,w4,w85,w307,w2],[1,2,10,11,13,20,21,82,85,101]),([w24,w1,w3,w0,w66,w2],[2,5,9,11,15,16,20,27,82,93])]
noncomputable def s9_G6x10:=[([w1,w3,w12,w20,w4,w2],[1,2,16,22,23,82,85,90]),([w1,w3,w5,w0,w43,w4],[1,2,5,6,9,16,20,22,23,82,85,98,100,0]),([w18,w1,w5,w0,w43,w4],[1,2,5,6,9,16,20,22,23,25,82,85,100,0])]
noncomputable def s9_G6x11:=[([w1,w76,w3,w271,w0,w4,w2],[1,5,10,11,16,20,21,82,84,89,98]),([w27,w1,w3,w0,w6,w4,w15],[1,2,20,22,23,25,27,31,33,84,85,91,93,94,101,0]),([w58,w1,w3,w0,w6,w4,w15],[1,2,10,11,13,20,22,23,25,27,28,36,70,91,94,0]),([w114,w1,w3,w0,w40,w4,w2],[1,5,9,11,27,28,33,82,84,90,98,100,101,0]),([w1,w39,w3,w0,w6,w4,w2],[13,19,25,31,36,84,93,98,100,112,116,0]),([w8,w1,w3,w16,w5,w0,w4],[1,2,6,9,10,11,16,17,18,19,20,22,33,42,82,91,98,0]),([w27,w8,w1,w3,w0,w6,w4],[1,2,6,20,22,23,33,83,84,93,94,98,101,0]),([w10,w1,w3,w81,w0,w4,w2],[1,10,11,16,18,25,27,32,80,91,98,0]),([w14,w1,w3,w159,w0,w4,w2],[1,9,11,13,16,17,19,20,27,33,41,80,93])]
noncomputable def s9_G6x12:=[([w36,w88,w1,w3,w0,w4],[9,10,11,16,18,19,20,21,22,84,89,93,100]),([w1,w42,w3,w5,w4,w2,w35],[1,2,5,10,13,15,16,19,20,22,25,26,32,42,82,90,93,0]),([w1,w3,w0,w4,w141,w2],[2,10,11,22,25,41,47,52,82,84,85,93,0]),([w1,w3,w0,w500,w4,w2],[1,2,11,16,19,20,22,23,55,84,85,87,90,101]),([w19,w1,w0,w6,w21,w2],[2,6,10,11,13,19,21,25,33,84,85,90,93,100,0]),([w19,w1,w0,w4,w17,w2],[1,2,5,10,11,13,19,22,23,25,47,84,85,90,93,98,0]),([w80,w1,w0,w34,w4,w2],[1,9,10,11,15,20,25,27,51,82,90,93,98]),([w1,w3,w0,w4,w522,w2],[1,2,9,13,22,23,25,32,82,90,112]),([w115,w1,w3,w0,w4,w111],[5,9,10,11,16,19,25,82,85,93,100]),([w1,w3,w5,w0,w73,w2,w35],[1,2,5,9,11,13,15,16,20,21,22,27,82,93,0])]
noncomputable def s9_G6x13:=[([w126,w1,w3,w0,w4,w31],[5,10,11,13,15,19,25,26,36,82,83,93,0]),([w1,w3,w0,w4,w94,w2],[10,11,19,23,25,31,33,41,82,84,85,93,100,0]),([w1,w3,w0,w4,w305,w2],[10,16,19,22,25,31,84,87,95,101,0])]
noncomputable def s9_G6x14:=[([w1,w5,w0,w7,w4,w2,w170],[5,20,23,45,48,82,84,87,93,102,103,0]),([w1,w0,w7,w4,w2,w170],[5,20,23,45,82,84,90,97,102,103,0]),([w120,w1,w5,w0,w7,w4,w2],[1,23,48,82,84,102,103]),([w3,w48,w0,w6,w4,w2],[2,10,11,19,25,31,33,41,82,84,85,93,100,0]),([w88,w1,w3,w0,w6,w4],[9,11,13,15,19,20,22,23,25,33,36,84,93,98,0]),([w10,w30,w1,w3,w0,w4,w2],[2,5,9,10,11,16,19,20,25,28,50,82,93]),([w24,w30,w1,w3,w0,w6,w2],[9,11,15,19,20,33,82,84,85,90,93,101]),([w1,w3,w0,w6,w21,w15],[1,6,10,11,13,21,23,27,33,84,85,90,100,0]),([w8,w1,w3,w0,w6,w21],[1,2,10,11,21,23,25,26,33,84,85,90,100,0]),([w39,w3,w198,w0,w4,w2],[5,8,9,11,16,19,22,79,82,93,100]),([w24,w8,w1,w3,w0,w6,w2],[2,13,15,19,20,31,54,84,85,95,100,101]),([w14,w8,w1,w3,w0,w4,w2],[1,2,6,13,16,17,19,31,82,95,98]),([w1,w3,w440,w9,w0,w4,w2],[1,9,10,11,16,17,22,27,47,82,84,90,98]),([w1,w3,w92,w9,w0,w4,w2],[1,10,20,21,22,31,82,84,90,98,99])]
noncomputable def s9_G6x15:=[([w33,w1,w3,w5,w0,w20,w2],[9,15,16,17,22,23,27,82,84,85,93,101]),([w128,w1,w3,w0,w93,w4,w2],[1,5,10,16,20,23,82,90,98,101]),([w1,w3,w12,w4,w2,w86],[2,5,13,16,21,22,63,90,93,104,112,114,0]),([w8,w1,w3,w0,w6,w4],[2,6,13,20,22,23,31,33,83,84,98,101,0]),([w1,w3,w5,w0,w6,w4,w15],[1,2,11,20,22,23,25,27,33,84,85,91,101,0]),([w1,w3,w0,w4,w68,w15],[1,2,10,16,25,27,31,33,84,85,91,93,95,101]),([w1,w3,w16,w0,w6,w4,w15],[1,2,10,13,17,23,25,27,31,36,69,84,91,94,101,0]),([w8,w1,w3,w0,w4,w68],[1,2,6,9,11,16,26,33,84,93,95,98,101,0]),([w8,w1,w3,w9,w0,w4,w142],[2,5,6,9,10,15,17,18,20,22,23,72,84,98,115,0]),([w8,w1,w3,w0,w62,w4],[2,5,6,9,13,17,18,19,20,23,31,33,48,83,90,98,100,0]),([w154,w1,w3,w9,w0,w4,w2],[2,9,10,15,17,20,22,23,84,90,93,0])]
noncomputable def s9_G6x16:=[([w1,w3,w0,w494,w4,w2],[1,2,6,15,19,31,84,91,95,98,0]),([w1,w3,w0,w206,w6,w2],[6,13,16,19,20,23,25,30,33,82,84,87,91,108]),([w10,w45,w1,w3,w5,w4,w2],[1,2,5,9,10,11,20,27,82,91,93,104,0]),([w128,w1,w3,w0,w20,w6,w2],[1,5,6,11,16,20,23,41,84,87,90,101]),([w147,w1,w3,w0,w20,w4,w2],[1,3,5,13,16,19,20,23,25,41,82,87,90,101]),([w1,w3,w110,w0,w4,w2],[9,10,16,17,19,20,21,22,25,31,33,79,82,90,93,98,0]),([w59,w1,w3,w4,w2,w529],[1,5,10,11,13,16,19,25,82,85,90,93]),([w11,w32,w3,w5,w0,w2],[1,2,5,6,16,20,21,22,27,32,82,84,87,0]),([w11,w1,w0,w4,w17,w2],[2,9,11,18,19,22,23,24,25,84,87,90,0]),([w41,w1,w0,w4,w17,w2],[1,6,9,13,24,25,27,55,84,87,90,98,101,0]),([w11,w1,w0,w6,w17,w2],[1,2,5,9,10,11,13,21,23,25,27,31,33,47,85,87,90,0]),([w352,w39,w3,w0,w4,w2],[5,11,13,16,19,20,22,82,93,100,116]),([w26,w8,w1,w3,w5,w0,w4],[1,6,9,13,16,17,19,20,22,23,82,90,91,98,100,0]),([w8,w1,w0,w6,w4,w17],[1,6,9,11,20,21,22,25,26,31,33,36,45,84,98,101,0]),([w14,w27,w1,w3,w4,w2],[5,9,10,16,17,19,20,25,33,82,87,93,0]),([w14,w25,w1,w3,w4,w2],[1,2,9,10,13,16,17,18,19,20,25,31,32,41,87,95,98,0]),([w14,w58,w1,w3,w4,w2],[9,11,13,16,17,19,20,23,25,26,33,36,41,64,70,82,87,98,0]),([w112,w58,w1,w3,w0,w6,w4],[2,5,10,13,20,25,31,48,82,84,91,94,0]),([w3,w55,w0,w163,w4,w2],[1,5,11,16,19,22,84,91,93,0])]
noncomputable def s9_G6x17:=[([w1,w5,w0,w7,w63,w2],[1,2,16,17,20,21,22,27,47,82,93,97,102,0]),([w3,w48,w5,w0,w4,w2],[9,16,19,22,23,25,82,85,93,100,0]),([w1,w3,w0,w44,w6,w4],[1,6,9,11,15,20,23,26,27,33,36,82,84,98,0]),([w59,w1,w3,w4,w2,w15],[1,6,10,11,16,22,82,85,90]),([w1,w3,w12,w0,w6,w2],[1,2,3,5,9,11,16,21,23,25,30,33,36,83,84,85,90,100,114,0]),([w59,w1,w3,w9,w4,w2],[5,6,9,10,11,13,15,16,27,82,93]),([w59,w1,w3,w202,w4,w2],[1,5,6,10,11,13,15,20,27,82,93]),([w24,w11,w1,w3,w9,w0,w2],[2,9,13,16,17,20,21,23,27,82,84,87,93,101,0]),([w1,w3,w5,w199,w0,w4,w2],[1,5,17,22,23,25,27,82,84,87,91,0]),([w1,w3,w199,w0,w4,w2],[1,5,17,22,23,25,27,82,84,91,97,0]),([w24,w8,w1,w3,w9,w0,w4],[1,2,6,9,16,17,20,22,23,45,82,83,95,98,0]),([w1,w3,w124,w0,w4,w2],[2,3,5,9,10,16,22,23,31,82,90,93,94,98,114,0])]
noncomputable def s9_G6x18:=[([w1,w51,w5,w0,w7,w4,w2],[1,16,22,23,82,84,85]),([w1,w51,w0,w7,w4,w2],[1,2,16,20,22,23,32,82,83,84,85,90]),([w1,w3,w5,w0,w205,w4,w2],[1,2,3,6,9,16,22,23,35,82,85,87,102]),([w1,w3,w0,w205,w4,w2],[2,20,21,22,23,32,82,83,84,85,98,102,103,0]),([w38,w1,w5,w0,w7,w4,w2],[5,20,22,23,25,82,84,85,87,93,102]),([w38,w1,w0,w7,w4,w2],[2,5,20,21,22,23,25,82,84,85,103,0]),([w3,w0,w13,w4,w2],[1,2,18,20,23,25,30,82,84,91]),([w1,w3,w0,w4,w31,w103,w2],[2,10,11,13,20,25,47,82,85,101,0]),([w1,w42,w3,w5,w0,w6,w2],[2,3,11,19,20,25,33,82,84,85,86,87,91,93,100,0]),([w1,w3,w0,w61,w21,w2],[1,2,16,23,82,84,85,90,101]),([w1,w3,w0,w7,w4,w2],[1,2,9,16,23,82,85,90,101]),([w1,w0,w7,w4,w2],[1,5,9,16,19,20,22,23,25,82,84,90,93,97,102,0]),([w332,w1,w3,w0,w4,w2],[5,6,9,11,15,16,21,23,27,33,54,84,92,100]),([w19,w1,w91,w0,w4,w2],[2,5,6,9,15,16,19,21,22,23,24,84,92,93,100,0]),([w53,w1,w0,w7,w4,w2],[9,23,28,54,82,84,85,87,90,93,102,0]),([w1,w123,w0,w4,w21,w2],[3,9,13,19,20,22,23,53,82,83,90,93,114]),([w26,w11,w1,w3,w5,w0,w2],[5,9,13,16,17,19,20,21,23,27,82,85,87,93,0]),([w1,w71,w3,w5,w0,w6,w2],[1,2,5,11,14,16,20,32,46,84,86,87,90,91,0]),([w1,w3,w16,w0,w13,w4,w2],[10,13,15,17,19,22,25,31,33,82,91,93,0]),([w1,w3,w5,w0,w13,w6,w2],[1,2,16,20,25,31,46,84,91,108,0]),([w18,w5,w0,w13,w4,w2],[5,7,9,19,25,82,84,85,87,93,0]),([w18,w0,w13,w4,w2],[1,2,13,15,18,20,23,25,30,82,84]),([w53,w3,w0,w13,w4,w2],[5,9,19,25,28,82,84,85,87,91,93,0]),([w3,w16,w0,w13,w4,w2],[5,8,9,13,15,17,19,20,22,25,33,82,87,91,93,0]),([w87,w3,w0,w13,w4,w2],[1,5,8,13,17,19,20,22,25,30,33,82,87,91,93,0]),([w3,w5,w0,w13,w6,w2],[2,5,9,16,20,23,25,27,30,33,82,84,87,91,0]),([w3,w5,w0,w13,w4,w2],[5,9,19,22,82,84,87,91,93,0]),([w36,w3,w0,w13,w4,w2],[6,8,18,27,30,33,82,84,87,91,93]),([w22,w3,w5,w0,w7,w4,w2],[5,9,17,20,22,82,85,87,93]),([w22,w5,w0,w7,w4,w2],[5,7,9,16,19,20,21,33,42,85,87,93,102,103,0]),([w22,w3,w0,w7,w4,w2],[1,5,9,16,20,21,22,23,82,85,93,103,0]),([w22,w0,w7,w4,w2],[2,7,9,16,17,18,19,21,33,49,85,87,93,102,103,0]),([w119,w1,w0,w7,w4,w2],[2,21,22,23,41,82,85,87,93,102,103,0]),([w1,w192,w0,w7,w4,w2],[2,9,21,22,23,25,41,82,85,87,90,93,102,0]),([w18,w1,w5,w0,w7,w4,w2],[1,9,18,22,23,82,85,87,97,0]),([w18,w1,w0,w7,w4,w2],[1,5,9,16,20,22,23,32,82,85,90,97,100,0]),([w1,w3,w16,w0,w7,w4,w2],[5,9,10,21,22,33,41,54,82,85,87,90,91,93,98,100,0]),([w1,w3,w5,w0,w7,w6,w2],[5,9,16,20,23,32,36,82,84,86,87,90,91,0]),([w185,w1,w5,w0,w7,w4,w2],[5,20,22,23,82,84,87,93,102]),([w1,w16,w0,w7,w4,w2],[5,9,17,19,21,22,25,33,41,49,82,87,93,102,103,0]),([w87,w1,w0,w7,w4,w2],[5,19,20,22,23,41,49,90,93,102,103,0]),([w1,w5,w0,w7,w6,w2],[5,9,11,16,19,20,23,25,33,36,46,82,87,97,103,107,0]),([w1,w3,w5,w0,w7,w4,w2],[9,22,23,82,85,87,93,101]),([w1,w3,w0,w7,w6,w2],[1,5,9,11,16,20,21,23,33,36,41,49,73,84,86,87,90,100,107,0]),([w185,w1,w0,w7,w4,w2],[2,5,20,21,22,23,82,84,102,103,0]),([w1,w5,w0,w7,w4,w2],[5,9,19,20,21,22,33,84,87,93,97,102,103,0]),([w1,w0,w7,w6,w2],[1,2,5,9,16,20,23,25,27,33,36,41,47,87,90,97,103,107,0]),([w36,w1,w0,w7,w4,w2],[6,9,18,19,33,49,82,87,90,93,97,103,0]),([w3,w5,w0,w78,w4,w2],[5,9,19,48,82,84,87,91,93,98,0]),([w1,w3,w5,w0,w29,w4,w2],[9,11,22,33,82,87,93,101,0]),([w1,w5,w0,w29,w4,w2],[5,9,11,16,19,20,22,23,42,80,87,93,97,98,101,103,0]),([w1,w3,w16,w0,w78,w4,w2],[2,3,10,13,15,17,23,25,31,48,82,91,98,0]),([w3,w16,w0,w78,w4,w2],[2,5,9,10,13,15,17,23,27,32,44,82,87,91,93,98,0]),([w3,w0,w78,w4,w2],[1,2,11,13,18,20,25,47,82,84]),([w1,w3,w16,w0,w29,w4,w2],[5,9,10,20,21,22,33,41,80,87,91,93,98,0]),([w1,w16,w0,w29,w4,w2],[2,5,9,10,17,21,22,23,27,32,41,80,87,93,98,103,0]),([w1,w3,w0,w29,w4,w2],[1,9,10,11,16,17,20,31,33,82,90,93,101,103,0]),([w1,w0,w29,w4,w2],[9,10,11,16,18,19,22,32,33,47,87,90,93,98,103,0]),([w1,w3,w56,w0,w293,w4,w2],[6,9,10,18,20,22,23,82,87,104]),([w1,w3,w0,w293,w4,w2],[1,2,5,10,20,23,82,84,90,101])]
noncomputable def s9_G6x19:=[([w1,w3,w0,w486,w4,w2],[6,16,17,20,22,27,32,82,83,84,85,87,97,98]),([w38,w3,w0,w4,w31],[1,2,5,6,11,13,20,22,36,82,83,84,0]),([w1,w3,w0,w288,w4,w2],[6,9,16,17,24,27,31,33,36,41,82,87,90,95,98,101,0]),([w1,w3,w0,w61,w6,w2],[2,5,9,11,16,20,23,27,33,36,41,55,82,83,84,85,87,90,101,0]),([w1,w3,w0,w61,w4,w2],[1,17,20,32,82,84,85,87,97,101]),([w1,w3,w0,w501,w4,w2],[1,5,6,10,32,82,87,101]),([w26,w1,w3,w0,w46,w4,w2],[5,9,10,13,17,19,23,27,32,82,83,85,87,93,100]),([w19,w1,w5,w0,w21,w2],[2,6,9,16,19,21,22,25,82,85,93,97,0]),([w30,w1,w39,w3,w4,w2],[5,9,11,19,20,21,82,100,101]),([w1,w70,w0,w7,w4,w2],[2,6,17,20,27,82,84,85,87,90,101]),([w3,w5,w0,w13,w21,w2],[2,5,6,9,16,20,21,22,23,25,47,82,84,93,0]),([w1,w3,w5,w0,w7,w21,w2],[1,16,22,23,82,84,85,87,101]),([w1,w5,w0,w7,w21,w2],[5,6,9,16,20,21,22,23,25,32,47,82,84,85,93,0]),([w25,w1,w3,w0,w6,w21,w2],[1,5,6,9,10,11,15,21,25,33,82,84,90,93,99,0]),([w58,w1,w3,w0,w6,w21,w2],[1,2,5,6,10,11,13,15,21,23,25,32,36,64,93,104,0]),([w32,w3,w0,w6,w4,w2],[5,6,9,15,20,23,27,33,36,41,82,84,87,0]),([w11,w1,w3,w55,w0,w2],[5,9,11,16,17,19,21,22,27,30,32,84,85,87,93,0]),([w1,w3,w0,w499,w4,w2],[5,6,20,22,27,32,36,82,83,84,87,97,98]),([w80,w1,w3,w9,w0,w4,w15],[1,2,10,11,15,16,17,27,82,89,90,100]),([w8,w1,w3,w161,w4,w2],[1,11,16,25,26,84,85,90,93,98,101,0]),([w1,w3,w5,w4,w37,w2],[1,2,5,9,10,22,25,26,32,41,82,87,98,112]),([w1,w3,w5,w6,w37,w2],[1,2,5,10,11,16,20,23,25,32,33,36,41,52,82,84,87,112,117,0]),([w1,w3,w195,w0,w6,w4,w2],[9,33,82,84,85,87,90,93,101]),([w27,w1,w3,w0,w4,w17,w2],[1,20,25,32,82,84,85,87,90,93,101,0]),([w1,w3,w0,w289,w4,w2],[1,2,5,6,9,10,11,15,17,27,32,33,53,87,101,0]),([w1,w3,w160,w0,w6,w4,w2],[9,10,20,22,31,41,82,89,90,98]),([w25,w1,w3,w0,w4,w17,w2],[1,10,11,18,20,23,25,82,84,90,98,0]),([w58,w1,w3,w0,w4,w17,w2],[9,10,13,20,22,23,25,36,82,87,0]),([w108,w3,w0,w6,w4,w2],[6,9,15,23,27,33,36,41,82,84,87,98,0]),([w1,w3,w16,w4,w37,w2],[1,2,10,13,15,22,23,25,26,31,32,36,41,46,52,69,87,98,0]),([w1,w3,w443,w0,w6,w4,w2],[1,10,11,20,23,36,41,82,90,98,101]),([w1,w3,w55,w0,w292,w4,w2],[9,11,16,17,19,22,84,85,93,101])]
noncomputable def s9_G6x20:=[([w3,w0,w23,w4,w31],[2,3,5,8,11,13,17,25,36,82,83,84,0]),([w45,w1,w3,w5,w0,w6,w2],[2,9,11,25,27,33,84,91,93,105,108,0]),([w180,w1,w3,w5,w0,w4,w2],[2,6,22,23,45,82,84,91,0]),([w3,w0,w287,w4,w2],[1,2,13,18,20,27,30,47,82,84]),([w3,w0,w46,w287,w2],[1,2,5,11,13,20,23,27,30,47,82,84]),([w11,w1,w3,w5,w0,w2],[2,6,16,17,20,21,22,27,32,82,84,85,87,0]),([w1,w3,w0,w4,w69,w15],[1,2,11,18,20,22,23,24,33,84,85,90,0]),([w1,w3,w12,w9,w4,w2],[2,5,9,10,16,17,20,21,23,25,82,83,84,90,93,114,0]),([w115,w1,w3,w0,w4,w2],[5,9,10,11,16,19,25,79,82,93,100]),([w32,w3,w5,w0,w2],[1,2,5,9,17,20,21,22,27,30,32,82,84,87,0]),([w11,w1,w0,w7,w4,w2],[16,17,18,22,84,85,87,90,102,0]),([w41,w1,w3,w5,w0,w2],[1,2,5,9,16,20,21,22,23,25,27,31,32,82,84,87,0]),([w11,w1,w3,w16,w0,w2],[1,2,5,9,10,11,13,16,17,21,22,27,31,32,33,82,87,93,0]),([w11,w1,w3,w56,w0,w2],[2,6,9,10,16,18,21,22,27,28,32,82,87,98,0]),([w130,w1,w3,w5,w0,w2],[6,9,17,18,20,21,27,28,32,82,85,87,98]),([w244,w1,w0,w4,w2,w15],[2,9,10,11,20,82,85,90,101]),([w8,w1,w9,w0,w34,w4],[1,2,6,9,10,15,16,17,18,20,22,27,82,92,98,0]),([w105,w1,w0,w7,w4,w2],[1,9,16,17,22,82,84,87,90,97,102,0]),([w1,w3,w5,w0,w6,w102,w2],[1,2,11,20,25,27,82,84,91,108,0]),([w1,w3,w16,w0,w4,w102,w2],[2,6,10,13,20,27,31,36,48,82,91,94,98,0])]
noncomputable def s9_G6x21:=[([w1,w3,w0,w83,w6,w4],[2,13,17,20,23,25,27,31,82,83,84,98,0]),([w155,w1,w3,w5,w0,w2],[9,19,21,22,25,82,85,87,93,0]),([w234,w1,w3,w0,w4,w2],[5,11,13,19,20,21,23,27,82,87,93,100]),([w148,w1,w3,w0,w4,w2],[5,6,9,10,15,17,20,21,27,33,82,90,91,93,0]),([w11,w1,w65,w3,w0,w2],[6,10,15,16,22,23,84,85,90,100,101]),([w41,w1,w65,w3,w0,w2],[1,9,11,13,15,16,23,55,85,90,98,100,101]),([w27,w8,w1,w39,w3,w4,w2],[1,11,13,15,16,18,20,21,25,82,98,101]),([w26,w3,w0,w13,w4,w2],[1,5,8,13,19,30,82,91,93,0]),([w27,w1,w0,w7,w4,w2],[2,5,9,16,22,23,25,82,87,93,97]),([w26,w1,w0,w7,w4,w2],[5,19,20,21,22,23,41,62,90,93,97,102,103,0]),([w25,w1,w0,w7,w4,w2],[1,2,9,16,18,20,22,25,33,49,62,82,87,90,93,0]),([w28,w1,w3,w5,w0,w2],[5,9,10,15,17,19,20,21,25,32,33,42,68,87,91,93,98,0]),([w28,w1,w3,w16,w0,w2],[2,5,9,10,15,17,21,23,27,32,64,68,79,87,93,98,0]),([w1,w3,w9,w0,w4,w68],[9,10,14,19,20,23,25,27,31,33,73,93,95,98,101,0]),([w3,w0,w163,w4,w2],[1,2,8,11,18,25,32,47,82,84])]
noncomputable def s9_G6x22:=[([w1,w121,w3,w5,w0,w2],[6,16,17,20,21,22,27,32,82,84,85,87,0]),([w1,w5,w0,w23,w7,w4,w2],[16,17,22,23,25,82,85,93,102]),([w1,w0,w23,w7,w4,w2],[1,2,16,17,22,23,25,41,82,84,90,102,0]),([w10,w1,w3,w5,w23,w4,w2],[2,9,10,11,20,22,24,25,38,82,91,93,104,0]),([w1,w76,w3,w0,w6,w4],[2,13,19,20,22,23,25,31,83,84,93,98,0]),([w1,w3,w0,w6,w4,w216,w2],[1,2,5,10,11,21,23,25,26,31,36,41,84,0]),([w60,w1,w0,w7,w4,w2],[2,20,22,23,82,84,85,87,97,103]),([w1,w0,w46,w21,w2],[1,2,5,6,9,13,20,21,23,27,82,84,93]),([w1,w3,w0,w82,w46,w2],[2,6,10,11,13,15,23,27,30,33,82,84,85,87,0]),([w30,w1,w3,w12,w4,w2],[3,9,20,22,23,82,90,93]),([w1,w70,w0,w4,w17,w2],[2,6,10,13,19,21,22,23,84,85,87,101]),([w8,w1,w3,w12,w4,w2],[1,13,16,20,22,25,47,84,85,90,93,0]),([w3,w12,w0,w49,w4,w2],[2,3,5,9,16,22,23,25,79,82,84,93,0]),([w1,w3,w0,w4,w520,w2],[9,10,11,13,17,19,25,31,32,33,82,90,93,114]),([w11,w75,w3,w5,w0,w2],[1,2,5,9,17,20,25,27,32,47,48,82,84,87,0]),([w22,w11,w3,w5,w0,w2],[1,5,9,16,19,20,21,22,27,32,82,85,87,93,0]),([w18,w11,w1,w5,w0,w2],[2,6,16,17,20,21,22,27,32,66,82,84,85,87,100]),([w146,w11,w1,w3,w9,w0,w2],[2,5,9,10,11,13,15,16,22,27,30,63,84,87,93,101,0]),([w33,w11,w1,w3,w9,w0,w2],[2,5,10,15,22,23,31,82,84,87,90,93,99,0]),([w8,w1,w65,w3,w0,w6],[2,6,9,13,15,16,36,56,88,98,100,101]),([w25,w1,w5,w0,w7,w4,w2],[1,9,16,22,25,32,33,49,82,93,0]),([w18,w1,w0,w6,w4,w2],[10,13,15,18,19,25,33,82,84,85,87,93]),([w10,w1,w3,w5,w0,w73,w2],[1,2,5,9,10,11,15,16,20,22,27,30,82,93,0]),([w10,w1,w3,w0,w6,w4],[9,10,19,20,23,25,28,36,48,70,87,91,93,98,101,104]),([w1,w3,w5,w0,w4,w214,w2],[9,14,16,19,22,25,33,82,93,95,0]),([w1,w3,w0,w4,w214,w2],[2,13,20,22,25,33,82,95,112]),([w1,w193,w0,w4,w17,w2],[2,9,19,21,22,23,24,25,33,36,41,84,87,98,0]),([w112,w1,w3,w16,w0,w6,w4],[2,3,10,13,17,25,29,31,36,69,84,91,94,98,0]),([w106,w1,w0,w6,w4,w2],[9,15,19,25,26,33,36,82,84,87,93,98])]
noncomputable def s9_G6x23:=[([w1,w51,w0,w4,w17,w2],[1,2,10,11,19,20,22,23,31,84,85,90,0]),([w1,w89,w3,w0,w6,w4],[2,6,13,19,20,22,23,31,33,83,84,98,0]),([w1,w3,w0,w4,w215,w2],[2,10,11,19,20,22,23,25,31,82,84,85,93,100,0]),([w38,w1,w0,w4,w17,w2],[2,10,11,19,20,21,22,23,25,27,31,84,85,90,98,0]),([w1,w261,w3,w5,w0,w2],[2,9,10,11,16,21,25,82,93,105]),([w236,w1,w3,w5,w0,w2],[2,11,16,20,21,25,82,84,93,105,0]),([w26,w1,w3,w0,w61,w4,w2],[9,16,17,18,19,20,23,27,82,85,87,90,93,0]),([w1,w3,w0,w82,w4,w2],[6,15,23,25,26,27,33,36,82,84,85,87,93,98]),([w1,w3,w0,w46,w6,w2],[2,6,10,11,13,15,23,27,30,33,82,84,85,87,0]),([w80,w1,w39,w3,w4,w2],[2,9,10,11,15,20,25,26,51,82,90,93,98]),([w153,w1,w3,w5,w4,w2],[3,5,9,28,41,54,82,84,87,93,101]),([w98,w1,w3,w0,w6,w4],[1,6,9,22,23,26,33,84,87,88,98,101,0]),([w1,w3,w12,w4,w2,w15],[1,2,16,22,24,47,84,85,90,93,0]),([w1,w3,w0,w101,w21,w2],[1,2,9,11,15,20,21,22,23,84,90,93,101,0]),([w1,w3,w0,w4,w17,w2],[1,2,9,11,18,20,22,23,24,82,84,90,93,0]),([w8,w1,w3,w0,w4,w69],[1,9,11,20,23,25,33,84,90,98,101,0]),([w47,w1,w3,w12,w4,w2],[1,2,5,10,16,20,22,25,28,47,48,62,82,90,93,104,114,0]),([w1,w3,w0,w72,w21,w2],[1,2,9,13,22,23,36,82,90,112,0]),([w1,w3,w0,w62,w21,w2],[2,6,9,10,13,15,17,25,31,33,82,90,93,114,0]),([w1,w3,w16,w0,w6,w21,w2],[2,5,6,9,10,11,13,16,20,25,33,36,52,84,85,90,93,104,0]),([w1,w3,w0,w57,w4,w2],[6,13,18,20,22,25,27,82,85,87,100,0]),([w8,w1,w3,w9,w0,w4,w165],[2,5,6,9,10,15,16,20,22,23,25,98,100,0]),([w8,w1,w3,w16,w0,w4],[1,2,6,9,10,13,15,16,17,18,20,22,31,33,45,82,91,98,0]),([w87,w8,w1,w3,w5,w0,w4],[1,2,6,9,13,15,16,17,18,19,20,22,23,28,33,42,82,90,91,98,100,0]),([w8,w1,w3,w5,w0,w6],[1,2,9,11,16,19,20,22,23,30,33,36,73,83,84,86,91,100,101,0]),([w36,w8,w1,w3,w5,w0,w4],[1,2,6,15,20,22,23,33,84,91,98,100,101,0]),([w22,w27,w3,w5,w0,w2],[1,2,5,11,21,22,25,82,85,93,105]),([w14,w1,w3,w5,w4,w2],[5,9,11,13,17,19,25,26,32,33,41,70,84,87,93,98,0]),([w14,w1,w3,w16,w4,w2],[2,5,9,10,13,17,23,27,32,41,64,70,87,93,95,98,0]),([w1,w3,w5,w0,w4,w17,w2],[1,11,20,22,23,25,82,84,85,87,93,101]),([w1,w3,w5,w0,w6,w17,w2],[5,9,11,20,23,25,30,32,36,52,84,87,90,91,0]),([w14,w1,w3,w5,w6,w2],[5,9,11,16,19,20,23,25,32,33,36,41,46,84,87,93,0]),([w1,w3,w0,w4,w167,w2],[2,9,11,16,18,22,24,82,84,90,93,0]),([w1,w3,w0,w66,w6,w4],[9,10,19,20,25,27,36,82,84,87,93,94,101,0]),([w1,w3,w0,w4,w95,w2],[1,2,5,13,20,23,82,84,90,101]),([w1,w3,w0,w72,w95,w2],[1,2,13,20,22,23,36,82,90,0]),([w1,w3,w0,w4,w521,w2],[2,6,9,10,11,13,20,22,31,33,82,90,93,114]),([w1,w3,w16,w0,w4,w17,w2],[9,10,13,18,21,22,25,32,56,82,84,85,87,90,91,93,98]),([w1,w3,w0,w292,w4,w2],[1,2,9,11,16,17,18,22,84,90])]
noncomputable def s9_G6x24:=[([w19,w1,w3,w16,w0,w4,w2],[5,9,11,13,15,16,19,20,22,27,33,82,85,87,91,93,98,0]),([w19,w1,w3,w5,w0,w6,w2],[1,2,5,9,11,16,19,20,23,27,33,50,82,84,87,91,100,0]),([w79,w3,w12,w0,w4,w2],[2,3,5,9,16,21,22,23,25,82,83,85,93,102,114,0]),([w150,w1,w3,w9,w0,w4],[9,15,16,19,27,82,83,93])]
noncomputable def s9_G6x25:=[([w36,w3,w48,w0,w4,w2],[2,6,9,11,16,18,19,21,23,24,25,33,82,84,93,100]),([w10,w1,w42,w3,w5,w4,w2],[1,2,5,10,11,13,16,19,20,22,24,25,32,49,82,93,104,0]),([w1,w3,w9,w0,w295,w4,w2],[2,5,9,11,15,16,27,41,82,93]),([w318,w8,w1,w3,w0,w2],[5,9,10,11,16,21,25,82,100,101]),([w8,w1,w3,w200,w0,w4,w2],[2,5,6,9,20,25,82,84,100,101,0]),([w33,w8,w1,w3,w5,w0,w2],[2,11,15,20,22,82,84,87,91,93,100,101,0]),([w24,w1,w3,w9,w0,w6,w2],[5,9,10,11,15,19,20,25,27,33,82,93,95]),([w117,w1,w3,w16,w0,w4,w2],[5,9,10,13,15,20,27,28,33,82,85,87,91,93,98,101,0])]
noncomputable def s9_G6x26:=[([w36,w98,w1,w3,w0,w4],[6,10,11,22,84,87,88,100,101,0]),([w1,w3,w16,w5,w0,w4,w15],[1,2,9,10,11,16,17,18,20,25,27,28,33,42,48,82,91,0]),([w1,w3,w16,w0,w4,w15],[1,9,10,16,17,18,20,25,27,28,31,33,48,80,91,94,95,98,0]),([w1,w3,w5,w0,w6,w15],[1,2,9,16,20,23,25,27,31,33,36,48,84,91,101,108,0]),([w1,w3,w9,w0,w34,w4,w15],[1,10,11,15,16,17,82,90,92,98]),([w8,w1,w3,w5,w0,w6,w4],[1,2,6,11,20,22,23,33,83,84,91,98,101,0]),([w1,w3,w5,w0,w4,w74],[1,5,17,22,23,25,27,82,84,91,0]),([w18,w1,w5,w0,w4,w74],[1,2,9,18,20,22,23,25,27,82,85,119,0]),([w24,w14,w1,w3,w0,w6,w2],[5,9,13,19,25,33,36,64,82,87,93,95,0]),([w36,w1,w3,w0,w66,w4],[1,6,10,11,17,18,20,22,23,27,87,90,93,94,0])]
noncomputable def s9_G6x27:=[([w1,w264,w3,w0,w4,w2],[2,3,9,16,18,21,22,23,84,89,100,0]),([w24,w1,w3,w0,w93,w4,w2],[2,5,6,9,10,13,16,20,23,82,90,98,101,0]),([w1,w3,w5,w0,w4,w169],[17,19,22,23,25,82,84,91,0]),([w26,w1,w3,w0,w44,w4],[2,5,6,9,10,11,13,16,17,18,19,23,25,82,85,100,0]),([w1,w3,w5,w0,w69,w2],[1,2,5,9,14,16,19,20,21,23,25,31,32,33,82,84,85,87,0]),([w11,w1,w39,w3,w0,w4,w2],[9,17,21,23,82,85,93,100,101,116,0]),([w41,w1,w39,w3,w0,w4,w2],[1,9,11,13,17,23,25,82,84,85,90,98,100,101,116,0]),([w1,w39,w3,w9,w4,w2],[2,9,10,22,47,51,93,98,100,116]),([w87,w10,w1,w3,w0,w4],[1,5,10,11,19,22,23,25,28,38,70,87,90,91,93,0]),([w36,w10,w1,w3,w0,w4],[2,6,9,10,11,18,20,22,23,27,28,87,90,91,93,104]),([w1,w428,w3,w0,w4,w2],[2,3,10,13,16,22,23,47,82,93,100,116])]
noncomputable def s9_G6x28:=[([w1,w42,w123,w0,w4,w2],[3,5,11,19,21,22,26,27,82,89,93,100]),([w1,w3,w0,w6,w4,w141,w2],[1,2,5,11,23,24,25,36,41,84,100,0]),([w26,w1,w3,w0,w213,w2],[5,9,10,11,16,19,25,82,85,93,100]),([w19,w1,w3,w5,w9,w4,w2],[5,9,16,19,20,23,24,27,32,46,54,82,91,93,100,0]),([w26,w1,w3,w0,w4,w111],[5,9,10,11,16,19,25,82,85,93,100]),([w11,w1,w3,w0,w6,w15],[1,2,10,13,21,23,25,30,33,84,85,90,99,0]),([w3,w198,w0,w4,w2],[1,2,3,8,11,16,18,23,25,82,84,116]),([w26,w10,w1,w3,w0,w4],[5,9,10,19,22,23,25,28,31,33,38,70,90,91,93,0])]
noncomputable def s9_G6x29:=[([w384,w1,w3,w0,w4,w2],[5,9,11,16,19,22,82,89,93,100]),([w127,w1,w3,w0,w4,w2],[2,10,16,17,19,25,31,33,84,87,95]),([w126,w1,w3,w0,w4,w2],[10,11,13,16,17,19,82,93,95]),([w1,w3,w0,w6,w4,w94,w2],[1,11,18,19,23,24,25,36,41,84,100,0]),([w26,w98,w1,w3,w0,w4],[6,11,13,19,22,23,32,82,87,88,98]),([w1,w3,w9,w0,w285,w4,w2],[2,5,9,10,15,17,20,23,27,28,63,82,84,90,93,0]),([w28,w1,w3,w0,w4,w15],[1,2,9,10,15,17,18,20,21,22,25,27,33,80,91,94,0]),([w33,w1,w3,w0,w40,w4,w2],[6,9,11,14,27,33,82,93,98,100,101,0])]
noncomputable def s9_G6x30:=[([w335,w1,w3,w9,w0,w4,w2],[2,5,9,16,17,21,26,27,31,82,83]),([w1,w3,w9,w0,w490,w4,w2],[2,5,9,10,15,20,26,27,31,82,93]),([w180,w1,w3,w0,w4,w2],[2,6,22,23,45,82,84,91]),([w1,w39,w3,w0,w4,w2],[5,9,11,16,19,22,82,89,93,100]),([w36,w1,w3,w0,w44,w4],[2,6,9,10,11,15,16,18,19,20,23,82,84,92,100,0]),([w1,w3,w5,w0,w44,w4],[2,6,16,20,22,23,27,82,84,85,98,100,0]),([w19,w1,w0,w6,w4,w17,w2],[1,2,11,13,18,19,23,24,25,36,84,87,90,98,0]),([w1,w3,w9,w0,w4,w142,w15],[1,5,10,15,17,20,23,25,27,28,48,82,94,98,115,0]),([w1,w5,w0,w84,w7,w4,w2],[1,2,6,9,16,17,19,20,21,25,32,33,36,42,67,82,87,90,93,101,0]),([w1,w0,w84,w7,w4,w2],[1,2,6,9,16,17,20,23,33,41,45,47,67,82,87,90,93,101,103]),([w117,w28,w1,w3,w0,w4,w2],[5,9,10,11,20,27,33,74,87,93,94,0])]
noncomputable def s9_G6x31:=[([w26,w3,w48,w0,w4,w2],[5,10,11,16,19,25,82,83,85,93,100]),([w30,w1,w0,w20,w6,w4,w2],[2,5,9,11,20,25,33,36,41,82,84,90,93]),([w233,w1,w3,w0,w44,w4],[2,6,9,10,11,15,16,18,20,23,27,33,82,84,100,0]),([w19,w28,w1,w3,w0,w4,w2],[5,9,10,11,13,15,19,20,27,33,82,87,93,94,0]),([w28,w1,w71,w3,w0,w4,w2],[2,6,10,14,18,32,47,90,94,98,0]),([w8,w1,w90,w3,w0,w4,w2],[1,9,11,13,16,17,25,71,82,90,98,101]),([w1,w437,w3,w0,w4,w2],[5,9,16,21,23,82,83,100,101]),([w64,w8,w1,w0,w6,w4],[1,2,6,9,11,15,20,22,23,26,27,33,36,45,75,82,84,98,0])]
noncomputable def s9_G6x32:=[([w1,w436,w3,w0,w4,w2],[10,16,18,31,47,82,88,100,101]),([w19,w1,w3,w16,w5,w4,w2],[1,5,10,11,13,19,20,22,23,24,27,32,54,82,85,93,0]),([w311,w1,w3,w12,w4,w2],[2,5,10,13,22,23,32,62,84,85,90,93,114,0]),([w26,w59,w1,w3,w4,w2],[1,5,10,11,13,16,19,25,82,85,90,93]),([w8,w1,w3,w9,w0,w4],[2,6,10,15,17,20,22,23,82,83,98,0]),([w8,w1,w3,w0,w66,w4],[1,2,6,10,15,17,18,21,22,25,32,82,87,98,0]),([w117,w8,w1,w9,w0,w4],[2,6,9,10,13,15,17,18,20,22,23,25,74,82,84,98]),([w113,w3,w0,w13,w4,w2],[2,3,5,8,17,25,30,82,84,91]),([w27,w1,w3,w5,w0,w2,w35],[5,9,11,15,19,21,22,25,82,93,112]),([w1,w263,w0,w34,w4,w2],[1,9,16,21,22,27,32,82,93,98,0]),([w1,w3,w0,w491,w6,w4,w2],[1,2,19,25,26,31,84,87,93,98,115])]
noncomputable def s9_G6x33:=[([w3,w0,w23,w4,w31,w2],[2,3,5,8,11,13,25,36,82,83,84,0]),([w3,w48,w5,w4,w2],[1,2,16,18,22,23,24,25,41,82,84,85,93,0]),([w88,w1,w3,w9,w0,w4],[9,13,15,16,19,22,25,82,93,98]),([w10,w1,w42,w3,w0,w4,w2],[2,3,5,9,10,11,16,19,20,22,25,82,90,91,93,104,0]),([w1,w42,w0,w34,w4,w2],[1,5,9,11,16,19,20,21,22,27,82,93,98,0]),([w8,w1,w3,w0,w93,w4],[1,9,10,16,17,27,82,90,101]),([w1,w3,w9,w0,w46,w4,w2],[2,9,10,13,17,20,23,27,82,83,84,87,93]),([w1,w3,w5,w139,w4,w2],[1,16,19,20,22,23,32,41,54,59,82,84,85,101,0]),([w14,w19,w1,w3,w0,w4,w2],[5,9,10,11,16,19,27,33,41,93,95,0]),([w59,w1,w3,w5,w2],[1,5,6,11,16,17,20,21,22,27,82,84,93,0]),([w53,w1,w3,w12,w4,w2],[1,2,20,22,23,28,82,84,85,90,93,97]),([w1,w3,w12,w6,w2],[1,2,5,10,16,20,21,23,25,26,36,84,85,90,114,0]),([w1,w3,w9,w0,w6,w21,w2],[2,5,6,9,10,11,15,21,23,25,33,82,84,90,93,0]),([w32,w3,w0,w4,w2,w15],[2,5,8,20,21,22,30,82,84,99,0]),([w11,w1,w3,w5,w0,w2,w35],[1,2,5,9,16,20,21,27,28,32,46,47,84,87,100,112,0]),([w10,w11,w1,w3,w5,w0,w2],[1,2,5,9,11,16,20,21,27,28,32,46,66,84,87,104,0]),([w1,w71,w0,w34,w4,w2],[2,6,10,16,20,22,25,82,90,92,98]),([w14,w1,w71,w3,w0,w4,w2],[2,6,9,14,16,19,31,41,90,93,95,98,0]),([w24,w8,w1,w3,w0,w6],[2,9,10,11,15,16,19,20,22,23,25,26,33,36,84,101,0]),([w14,w8,w1,w3,w0,w4],[1,2,6,9,11,13,16,17,18,19,31,33,41,48,82,83,95,98,0]),([w10,w1,w424,w3,w0,w4,w2],[1,10,16,17,18,20,25,27,32,90,91,98,0]),([w1,w3,w9,w0,w162,w4,w2],[2,9,10,13,17,20,23,27,82,83,84,87,93]),([w1,w3,w9,w0,w4,w17,w2],[9,10,11,20,22,25,47,82,84,90,98]),([w14,w1,w3,w0,w4,w102,w2],[2,6,13,23,27,31,33,36,78,84,87,93,95,0]),([w14,w1,w434,w3,w0,w4,w2],[5,9,10,11,13,16,19,27,33,41,90,93,95,0])]
noncomputable def s9_G6x34:=[([w1,w190,w3,w0,w6,w4,w2],[1,5,19,20,25,33,82,84,87,89,93]),([w1,w42,w5,w7,w4,w2],[1,2,16,19,20,22,23,25,32,49,51,82,84,85,93,97,0]),([w1,w42,w3,w5,w6,w2],[1,2,10,13,19,20,25,32,49,52,82,84,85,86,93,0]),([w19,w1,w7,w4,w2],[1,10,16,18,20,22,23,27,32,84,90,97,0]),([w30,w1,w3,w5,w0,w6,w2],[2,5,9,11,16,19,20,25,30,33,50,82,84,90,93]),([w14,w1,w3,w0,w6,w21,w2],[5,6,9,11,13,16,21,25,33,36,41,64,84,87,90,93,100,0]),([w33,w25,w11,w1,w3,w0,w2],[2,5,10,15,31,33,82,84,90,93,99,0]),([w8,w1,w3,w5,w0,w4,w2],[2,6,20,22,82,84,87,91,93,98,100,101,0]),([w52,w1,w3,w5,w0,w4,w2],[1,2,9,10,11,16,18,20,22,25,27,28,42,82,91,93,0]),([w50,w1,w3,w5,w0,w4,w2],[1,2,5,6,9,11,16,17,19,20,25,28,32,82,84,90,98,100,101,0]),([w8,w1,w3,w5,w0,w6,w2],[1,2,5,9,16,19,20,31,82,84,87,90,91,100,0]),([w8,w1,w3,w56,w0,w4,w2],[1,2,3,6,10,16,82,84,91,98,0]),([w22,w3,w5,w0,w73,w2],[1,2,5,11,16,20,21,23,24,25,82,93,105,0]),([w1,w3,w5,w0,w66,w2],[2,5,9,10,11,16,21,27,82,93]),([w131,w1,w3,w5,w0,w4,w2],[1,2,5,6,9,15,19,20,22,82,84,91,100,101,0]),([w1,w3,w5,w0,w281,w2],[2,5,9,15,16,20,21,22,27,32,82,84,93,0]),([w24,w1,w3,w0,w6,w17,w2],[9,11,13,21,24,84,85,87,90,101]),([w14,w1,w3,w0,w4,w17,w2],[1,9,11,13,18,23,25,33,41,56,84,87,90,93,95,0])]
noncomputable def s9_G6x35:=[([w183,w8,w1,w0,w4,w2],[2,5,10,11,13,16,82,84,89,90]),([w8,w1,w3,w0,w83,w4],[2,6,13,15,20,22,82,83,84,98]),([w10,w60,w1,w3,w5,w0,w2],[1,2,5,9,16,19,20,22,25,31,42,87,91,104,0]),([w88,w1,w3,w5,w0,w4,w2],[9,16,19,22,25,82,85,87,93,98,100,0]),([w153,w1,w3,w0,w6,w4,w2],[9,15,19,33,82,84,85,87,93,101]),([w8,w1,w3,w5,w0,w21,w2],[1,2,16,20,21,22,25,32,82,84,87,93,100,101,0]),([w1,w3,w0,w40,w6,w4,w2],[6,9,11,13,22,27,36,83,84,87,93,98,100,0]),([w1,w5,w0,w7,w4,w2,w96],[2,5,9,16,20,22,33,41,82,87,93,103,0]),([w1,w0,w7,w4,w2,w96],[2,5,20,22,33,41,63,82,87,90,93,97,103,0]),([w14,w1,w3,w0,w4,w68,w2],[1,9,11,16,19,25,93,95,98]),([w400,w1,w3,w0,w6,w4,w2],[1,2,19,25,31,82,84,87,95,98]),([w364,w1,w3,w0,w6,w4,w2],[9,15,19,25,33,82,84,85,87,93]),([w1,w3,w0,w203,w6,w4,w2],[6,9,11,13,15,22,27,36,56,82,87,95,98,0]),([w14,w1,w3,w0,w6,w4,w2],[9,11,13,19,25,36,82,87,93,95,98])]
noncomputable def s9_G6x36:=[([w1,w188,w3,w5,w0,w2],[1,2,9,17,22,27,47,82,85,91,0]),([w1,w3,w0,w288,w20,w4,w2],[1,2,3,5,10,16,19,20,23,36,41,82,90,101,0]),([w1,w3,w0,w61,w20,w6,w2],[1,2,3,5,11,16,19,20,23,36,41,84,90,101]),([w26,w1,w3,w12,w4,w2],[2,3,5,10,13,22,23,32,62,84,85,90,93,114,0]),([w25,w1,w3,w12,w4,w2],[1,2,5,16,20,22,25,33,82,90,93,104,0]),([w18,w1,w5,w0,w4,w2,w15],[1,2,5,9,16,20,22,25,27,32,82,85,87,90,93,100,0]),([w1,w3,w0,w4,w85,w15],[1,2,10,11,20,21,82,85,101,115]),([w8,w1,w3,w5,w40,w4,w2],[1,2,6,16,22,26,27,32,82,84,93,98,101,0]),([w28,w8,w1,w3,w9,w0,w4],[2,6,9,10,15,17,18,20,22,23,33,72,74,94,98,0]),([w10,w1,w3,w0,w13,w4,w2],[2,3,10,22,25,31,48,82,87,91,98]),([w3,w5,w0,w13,w4,w2,w35],[1,5,13,15,16,19,20,22,42,87,91,93,0]),([w3,w0,w13,w4,w2,w35],[1,2,5,13,15,16,19,20,22,25,28,30,47,82,87,91,93,106,0]),([w10,w3,w5,w0,w13,w4,w2],[5,8,9,16,19,22,25,30,42,82,87,91,93,0]),([w10,w1,w3,w0,w7,w4,w2],[1,9,10,11,16,18,20,22,28,32,42,49,82,87,91,98,101,104,0]),([w1,w5,w0,w7,w4,w2,w35],[5,9,16,19,20,21,22,41,42,87,93,100,103,0]),([w1,w0,w7,w4,w2,w35],[2,5,9,16,20,22,41,47,82,87,90,93,97,100,103,0]),([w10,w1,w5,w0,w7,w4,w2],[5,9,16,19,20,22,25,42,49,87,93,103,0]),([w18,w1,w5,w0,w4,w2,w74],[1,2,5,9,20,25,27,82,85,87,90,93,119,0])]
noncomputable def s9_G6x37:=[([w38,w3,w0,w4,w31,w2],[2,5,6,11,13,14,18,20,36,82,83,84,0]),([w1,w3,w9,w0,w206,w4,w2],[2,6,10,17,23,27,29,82,84,87,91]),([w45,w1,w5,w7,w4,w2],[1,2,9,16,20,22,23,27,42,82,84,85,93,102,103,0]),([w45,w1,w3,w5,w6,w2],[2,9,10,20,23,25,27,41,46,82,84,91,108,0]),([w1,w0,w61,w20,w21,w2],[1,5,9,16,20,23,82,84,90,101]),([w1,w0,w7,w20,w4,w2],[1,9,16,17,22,23,82,84,90,97]),([w1,w5,w0,w7,w20,w4,w2],[1,5,9,16,22,23,82,84,93,0]),([w145,w128,w1,w3,w0,w4,w2],[5,9,13,20,23,82,90,101,0]),([w1,w3,w5,w0,w21,w2,w15],[1,6,16,20,21,22,27,32,82,84,85,93,101,0]),([w11,w8,w1,w3,w9,w0,w4],[1,6,10,17,20,21,23,27,82,83,85,90,0]),([w1,w39,w3,w5,w4,w2],[1,5,13,16,19,20,22,23,25,26,51,82,84,90,93,98,0]),([w8,w1,w3,w55,w0,w4,w2],[1,2,6,16,19,31,82,84,91,93,98,0]),([w1,w3,w9,w0,w495,w4,w2],[2,6,10,11,17,27,29,82,84,87,91])]
noncomputable def s9_G6x38:=[([w395,w1,w3,w0,w4,w2],[2,5,6,9,10,11,16,27,31,82,84,100]),([w1,w3,w9,w0,w61,w4,w2],[2,9,16,17,23,27,32,82,83,84,87,93,98]),([w1,w3,w0,w164,w6,w4,w2],[1,2,15,23,33,41,84,85,87,95,97,101]),([w24,w32,w3,w0,w2],[1,2,5,13,20,21,27,30,54,82,84]),([w11,w1,w3,w5,w9,w0,w2],[2,9,10,16,17,21,23,27,32,82,84,87,93,0]),([w11,w1,w3,w16,w9,w0,w2],[2,5,9,10,11,16,21,27,30,32,33,63,82,84,87,93,0]),([w1,w3,w0,w209,w6,w4,w2],[2,31,32,41,84,87,90,92,93,98]),([w8,w1,w3,w9,w40,w4],[2,5,6,10,17,18,20,21,22,27,32,82,98,100,0]),([w8,w3,w198,w0,w4,w2],[5,8,11,16,21,22,41,82,84,100,116]),([w8,w250,w1,w3,w0,w4,w2],[2,5,9,11,17,18,20,21,25,71,84,100,101]),([w26,w24,w8,w1,w3,w0,w4],[6,10,13,16,17,19,22,23,32,82,90,95,100,0]),([w1,w3,w81,w5,w0,w4,w2],[1,2,5,9,11,16,20,25,27,28,32,82,85,90,91,101,0]),([w1,w3,w9,w0,w289,w4,w2],[2,9,10,11,16,18,22,27,63,82,87,90,93,98,101]),([w1,w3,w0,w296,w6,w4,w2],[6,9,15,27,36,41,82,84,87,92,93,98,0]),([w1,w3,w0,w6,w72,w37,w2],[2,5,13,19,23,25,33,36,87,95,112,115]),([w1,w3,w0,w6,w4,w37,w2],[2,13,19,25,36,84,87,93,98,115])]
noncomputable def s9_G6x39:=[([w1,w5,w23,w7,w4,w2],[1,2,9,16,17,20,22,23,25,82,84,85,97,102,103,0]),([w8,w1,w3,w0,w4,w31],[2,13,15,20,47,82,83,101]),([w243,w1,w3,w0,w4,w31],[2,5,13,15,20,25,27,47,82,85,98,101]),([w36,w1,w42,w0,w20,w4,w2],[1,6,11,16,18,19,20,21,23,27,49,84,100,0]),([w1,w12,w0,w20,w4,w2],[2,5,9,16,19,22,23,25,27,82,84,93,0]),([w1,w3,w12,w0,w4,w2,w86],[2,5,9,16,21,22,27,82,90,93,98,114,0]),([w1,w3,w0,w6,w21,w37,w2],[1,5,6,9,11,13,15,21,23,25,33,36,41,52,87,93,112,0]),([w8,w1,w3,w54,w0,w4],[1,2,6,9,10,15,16,17,18,19,23,33,83,84,90,98,100,0]),([w3,w9,w0,w13,w4,w2],[2,5,9,13,15,16,27,30,82,93]),([w1,w3,w9,w0,w7,w4,w2],[9,16,17,21,23,82,83,90,93,98,100,0]),([w1,w9,w0,w7,w4,w2],[2,5,9,16,17,20,21,23,27,63,82,85,90,93,0]),([w97,w1,w3,w0,w2],[1,2,5,9,11,16,17,22,27,42,64,82,93,0]),([w1,w3,w5,w0,w85,w2],[1,2,5,9,11,16,20,21,23,27,46,82,84,0]),([w33,w25,w1,w3,w5,w0,w2],[1,5,9,15,16,19,25,27,31,33,82,91,93,95,0]),([w3,w9,w0,w78,w4,w2],[2,9,13,15,16,27,82,93,98]),([w1,w3,w9,w0,w29,w4,w2],[9,10,11,16,17,21,22,82,90,93,98,0]),([w1,w9,w0,w29,w4,w2],[2,9,10,16,17,21,22,23,27,31,63,90,93,98,103,0]),([w1,w3,w16,w0,w142,w2],[1,5,10,13,15,16,17,19,20,21,22,23,25,31,46,93,98,0]),([w1,w3,w0,w4,w17,w37,w2],[1,9,11,13,21,22,23,36,41,52,82,84,87,90,0])]
noncomputable def s9_G6x40:=[([w1,w3,w452,w0,w4,w2],[1,2,5,11,13,20,21,25,82,84]),([w227,w1,w3,w0,w83,w4,w2],[2,6,9,10,15,20,27,84,94,98]),([w1,w3,w275,w0,w4,w31],[1,5,10,13,15,19,20,25,82,83,93,98,0]),([w1,w42,w0,w20,w6,w4,w2],[1,2,3,19,25,27,33,51,84,85,90,93,97,0]),([w19,w1,w5,w7,w4,w2],[1,16,18,19,20,22,23,27,32,82,84,85,90,97,0]),([w87,w19,w1,w3,w5,w4,w2],[1,5,10,13,15,19,20,22,23,26,27,32,41,82,85,90,93,0]),([w19,w1,w3,w5,w6,w2],[1,2,5,10,13,16,19,20,23,27,32,41,82,84,85,0]),([w1,w417,w3,w0,w4,w2],[9,13,16,19,27,47,82,84,89,98]),([w1,w3,w135,w0,w4,w2],[1,9,10,11,16,17,18,19,20,25,31,90,98]),([w365,w1,w3,w0,w4,w2],[9,15,27,32,82,93,98,101]),([w363,w1,w3,w0,w4,w2],[2,9,13,15,16,27,82,93,98]),([w79,w3,w12,w4,w2],[1,2,16,18,20,21,22,23,25,84,85,93,114,0]),([w41,w1,w3,w0,w203,w4,w2],[1,9,11,13,15,18,27,28,82,84,87,90,93,98,105,0]),([w41,w1,w3,w0,w40,w4,w2],[2,5,9,11,13,27,28,82,87,90,93,98,100,101,105,0]),([w8,w1,w0,w4,w17,w2],[1,2,9,13,19,20,25,31,55,84,90,98,101,114,0]),([w179,w1,w3,w0,w4,w2],[2,10,19,22,33,82,91,104]),([w150,w1,w3,w0,w4],[2,16,19,21,23,62,70,82,83,93,0])]
noncomputable def s9_G6x41:=[([w1,w121,w3,w9,w0,w4,w2],[1,2,9,10,13,17,20,21,23,27,82,84,87,93]),([w1,w3,w5,w0,w44,w4,w2],[2,6,16,20,27,82,84,85,87,91,98,100,0]),([w36,w1,w3,w0,w164,w4,w2],[11,21,23,54,84,85,87,90,100,101,0]),([w1,w70,w3,w54,w0,w4,w2],[9,18,19,21,54,82,87,88,93,101,0]),([w11,w75,w3,w9,w0,w4,w2],[2,5,8,9,17,20,23,25,65,82,84,87,90,99]),([w1,w3,w0,w484,w4,w2],[2,13,20,21,27,82,85,98]),([w11,w8,w1,w3,w5,w0,w2],[1,6,16,20,22,27,32,82,84,85,87,100,101,0]),([w11,w1,w3,w0,w66,w4,w2],[2,9,10,17,27,82,84,87,90,93,94]),([w41,w8,w1,w3,w5,w0,w2],[1,2,5,9,11,16,19,20,22,27,30,32,71,82,84,100,101,0]),([w246,w1,w3,w0,w4,w2],[2,5,6,9,15,16,24,33,84,99,100,101,0]),([w14,w1,w3,w9,w4,w2],[5,9,10,11,13,20,27,33,41,64,93,95,98,0])]
noncomputable def s9_G6x42:=[([w1,w414,w3,w0,w4,w2],[9,13,15,16,19,27,82,89,93,98]),([w10,w45,w1,w3,w0,w4,w2],[1,5,9,10,11,16,19,22,27,91,93]),([w1,w3,w0,w489,w4,w2],[10,19,20,21,25,26,82,85,98]),([w11,w1,w3,w9,w0,w4,w2],[10,17,19,20,23,82,84,87,93,99,101]),([w32,w3,w9,w0,w4,w2],[1,2,5,6,8,9,17,20,21,23,27,30,82,84,87,99]),([w224,w1,w3,w9,w0,w4,w2],[2,9,10,11,15,17,20,22,23,27,82,83,84,87,90,93,101]),([w11,w1,w3,w9,w0,w6,w2],[2,5,10,31,33,82,84,87,90,93,99,0]),([w130,w1,w3,w9,w0,w4,w2],[6,10,20,21,82,84,90,98,99]),([w8,w1,w39,w3,w9,w0,w4],[2,5,9,16,19,21,22,25,82,83,98,100]),([w27,w1,w39,w3,w4,w2],[1,5,10,11,15,16,19,20,25,82,93]),([w25,w1,w39,w3,w4,w2],[2,10,13,16,17,20,21,25,32,82,98,100,116,0]),([w114,w1,w65,w3,w0,w2],[15,16,21,23,27,84,85,98,100,101,0]),([w27,w10,w1,w3,w0,w4,w2],[5,9,16,19,25,32,87,93,104])]
noncomputable def s9_G6x43:=[([w1,w3,w0,w481,w4,w2],[2,6,10,11,16,26,27,82,85]),([w1,w3,w12,w7,w4,w2],[1,2,16,22,23,47,84,85,90]),([w1,w12,w7,w4,w2],[1,2,5,16,20,22,23,25,41,47,84,85,90,93,97,0]),([w11,w1,w3,w99,w0,w4,w2],[9,10,17,21,23,82,83,84,87,93,101,0]),([w1,w3,w9,w40,w4,w2],[5,6,10,18,20,21,26,27,82,92,98,100,0]),([w172,w1,w39,w3,w4,w2],[1,16,17,20,21,25,82,98,100,101,0]),([w1,w3,w5,w12,w7,w4,w2],[1,5,16,22,23,82,84,85,93,0]),([w1,w5,w12,w7,w4,w2],[1,2,5,16,20,21,22,23,25,32,42,84,85,90,93,0])]
noncomputable def s9_G6x44:=[([w1,w3,w0,w511,w4,w2],[2,5,9,11,13,20,21,27,82,84]),([w33,w1,w3,w0,w61,w2],[1,2,11,16,17,20,22,27,32,82,84,85,87,90,97,101]),([w1,w3,w9,w0,w46,w2],[1,2,5,9,10,11,16,17,20,21,23,27,82,84,87,93,100,0]),([w1,w3,w9,w209,w4,w2],[1,10,13,15,20,32,41,82,90,92,98]),([w149,w1,w3,w5,w4,w2],[17,19,22,25,33,82,84,91,101,0]),([w1,w65,w3,w9,w0,w4,w2],[6,9,10,15,16,18,22,27,88,98,100,101]),([w1,w3,w9,w0,w162,w2],[1,2,5,9,10,11,16,17,20,21,23,27,82,84,87,93,100,0])]
noncomputable def s9_G6x45:=[([w1,w3,w5,w0,w83,w4,w2],[2,6,17,27,82,84,87,91,98,0]),([w1,w3,w16,w5,w23,w4,w2],[2,9,10,11,17,20,22,23,24,25,82,91,93,0]),([w1,w3,w5,w23,w6,w2],[1,2,10,16,20,23,25,41,82,84,85,91,108,0]),([w1,w3,w0,w497,w4,w2],[1,2,6,20,27,82,84,94,98]),([w11,w32,w3,w9,w0,w4,w2],[1,2,6,8,9,17,18,20,23,27,82,83,84,87,90]),([w33,w3,w5,w0,w13,w2],[2,5,9,15,20,22,27,30,32,84,87,91,93,0]),([w33,w1,w5,w0,w7,w2],[2,5,9,16,17,20,21,22,27,32,82,84,87,93,103,0]),([w33,w1,w3,w0,w7,w2],[1,2,9,16,17,22,23,47,84,90]),([w18,w1,w9,w0,w4,w2],[2,5,9,11,13,15,16,27,82,93]),([w1,w3,w5,w9,w0,w6,w2],[5,9,10,19,20,25,27,31,33,82,91,93,0]),([w106,w1,w9,w0,w4,w2],[2,9,13,15,16,27,82,93,98]),([w1,w3,w56,w9,w0,w4,w2],[6,9,10,19,27,82,87,91,93,98,104]),([w1,w3,w9,w282,w4,w2],[1,13,15,16,19,27,82,93,94,98])]
noncomputable def s9_G6x46:=[([w1,w3,w0,w488,w4,w2],[1,2,6,10,20,21,82,84,87,92,98]),([w252,w1,w76,w3,w0,w4,w2],[2,6,10,15,25,84,91,98,105]),([w27,w3,w48,w4,w2],[2,10,11,13,15,16,25,82,85]),([w1,w3,w5,w0,w93,w4,w2],[1,2,6,9,10,16,17,23,27,82,87,90,92,93,98]),([w1,w3,w0,w210,w4,w2],[1,10,18,20,27,82,90,98]),([w1,w3,w0,w93,w4,w2],[1,10,20,82,90,92,98]),([w1,w3,w0,w507,w4,w2],[2,15,16,22,23,84,90,92]),([w30,w1,w0,w7,w4,w2],[9,16,17,23,49,82,90,93,101]),([w1,w3,w0,w504,w4,w2],[6,9,20,21,23,27,41,82,87,98,101]),([w36,w153,w1,w3,w0,w4,w2],[9,11,18,19,33,82,84,87,93,101]),([w1,w3,w0,w295,w4,w2],[1,2,5,10,11,20,21,27,41,82,101]),([w1,w3,w274,w0,w4,w111],[9,13,15,16,19,25,82,93,98,0]),([w11,w1,w3,w278,w0,w4,w2],[9,10,17,33,82,87,88,93,101,0]),([w11,w1,w3,w54,w0,w4,w2],[10,15,17,19,23,82,87,93,99,0]),([w24,w1,w3,w0,w101,w2],[2,10,15,16,19,22,23,25,31,82,84,87,95,101]),([w317,w1,w3,w0,w4,w2],[5,9,10,11,16,19,33,93,95,101]),([w241,w1,w3,w0,w4,w2],[5,9,10,15,16,17,19,24,25,33,79,82,93,100,101,0]),([w8,w3,w0,w13,w4,w2],[1,13,15,18,20,22,30,47,82,84,91]),([w8,w1,w0,w7,w4,w2],[1,2,5,9,16,20,51,82,83,84,85,90,93,101,0]),([w22,w10,w3,w5,w0,w4,w2],[5,9,11,16,19,20,24,25,42,87,91,93,0]),([w1,w189,w3,w5,w0,w4,w2],[19,22,25,82,84,87,91,93,0]),([w50,w1,w0,w7,w4,w2],[1,2,9,16,17,20,22,41,45,47,48,71,82,90,97,101,103,0]),([w18,w10,w1,w3,w0,w4,w2],[1,10,11,16,18,22,28,32,66,82,87,91,98,104,0]),([w18,w10,w1,w5,w0,w4,w2],[5,9,10,11,16,19,22,25,42,82,87,93,100,0]),([w14,w1,w3,w0,w4,w2],[5,9,10,11,13,16,19,33,41,80,90,93,95,0]),([w10,w1,w3,w0,w4,w2],[1,2,5,9,10,11,17,20,27,80,90,91,98,104,0]),([w1,w3,w92,w5,w0,w2],[5,9,11,16,20,21,22,27,32,82,84,85,87,93,0]),([w24,w1,w3,w0,w72,w2],[1,5,9,19,20,23,25,33,82,95,112]),([w24,w1,w3,w0,w62,w2],[5,9,11,15,16,19,20,33,41,77,90,93,95,101,0]),([w1,w409,w3,w0,w4,w2],[2,15,20,22,25,82,84,94,98])]
noncomputable def s9_G6x47:=[([w1,w3,w268,w9,w0,w4,w2],[1,2,6,9,10,11,13,16,17,20,27,29,82,83,84,85,87]),([w3,w5,w23,w63,w2],[2,8,9,11,16,17,18,22,25,27,39,82,85,91,93,0]),([w1,w3,w0,w473,w4,w2],[9,10,19,20,27,82,93,94,98]),([w1,w3,w0,w4,w103,w2],[2,10,11,12,20,22,82,85,90,0]),([w1,w406,w3,w0,w4,w2],[1,2,6,16,25,82,84,92,98]),([w226,w1,w3,w0,w4,w2],[1,6,9,10,16,17,22,27,31,32,48,82,85,98,101,0]),([w26,w19,w1,w3,w5,w4,w2],[1,5,10,16,19,20,23,26,27,32,41,82,85,90,93,0]),([w10,w1,w3,w0,w21,w2],[1,2,5,6,9,10,11,16,21,22,25,28,31,32,48,82,93,104,0]),([w1,w3,w0,w202,w4,w2],[2,9,10,13,15,20,27,82,93,98]),([w14,w1,w3,w0,w21,w2],[2,5,6,9,10,11,13,16,17,21,25,26,31,33,41,84,93,0]),([w1,w3,w0,w474,w4,w2],[2,9,13,15,16,27,82,93,98]),([w1,w191,w3,w0,w4,w2],[6,13,15,20,22,25,82,84,98,99]),([w8,w1,w3,w0,w6,w165],[5,11,13,15,16,20,21,23,25,83,84,85,98,100,101,0]),([w1,w3,w0,w66,w4,w2],[9,10,19,20,27,82,93,94,98]),([w10,w1,w412,w3,w0,w4,w2],[1,2,10,11,20,23,25,31,45,91,98]),([w1,w3,w0,w4,w307,w2],[1,2,10,11,20,22,82,85,90]),([w24,w1,w3,w0,w17,w2],[2,5,9,11,13,16,20,21,22,23,24,82,84,101,0]),([w64,w14,w1,w3,w0,w4,w2],[1,9,11,13,16,17,18,25,33,41,75,82,87,93,95,0]),([w14,w1,w404,w3,w0,w4,w2],[9,10,16,17,19,25,31,33,93,95])]
noncomputable def s9_G6x48:=[([w3,w269,w0,w23,w4,w2],[1,2,3,5,6,8,9,11,12,13,14,15,16,82,83,84]),([w76,w3,w0,w23,w4,w2],[2,3,5,8,11,16,25,82,83,84]),([w10,w1,w3,w0,w23,w4,w2],[2,3,9,10,16,22,25,31,38,82,91,93,98]),([w14,w1,w3,w0,w23,w4,w2],[9,16,17,19,25,31,33,91,93,95]),([w80,w1,w3,w0,w4,w2],[9,10,11,13,15,16,22,27,82,90,93]),([w22,w3,w5,w0,w20,w4,w2],[1,5,16,19,22,23,82,85,93,0]),([w1,w3,w16,w0,w20,w4,w2],[1,9,10,11,15,16,17,19,22,27,33,41,82,85,90,93,0]),([w1,w3,w5,w0,w20,w6,w2],[1,2,3,5,9,11,16,19,20,23,27,30,33,82,84,90,0]),([w1,w0,w20,w6,w4,w17,w2],[1,3,5,11,19,20,23,25,36,41,84,87,90,101]),([w1,w91,w0,w20,w4,w2],[1,3,9,15,16,19,22,23,84,90,92,93,101]),([w1,w3,w0,w506,w4,w2],[5,6,9,10,15,16,17,18,19,20,33,82,87,90,92]),([w361,w1,w3,w0,w4,w2],[9,15,16,22,23,27,28,84,90,93]),([w8,w32,w3,w0,w4,w2],[1,13,15,18,20,22,27,30,82,84,90]),([w8,w108,w3,w0,w4,w2],[1,11,13,15,20,22,27,82,84,90]),([w1,w3,w5,w0,w77,w4,w2],[1,2,6,9,15,16,18,19,20,22,25,28,32,42,82,93,100,101,0]),([w1,w3,w0,w77,w4,w2],[2,5,6,9,13,15,16,18,20,22,28,45,48,73,82,83,85,100,0]),([w362,w1,w3,w0,w4,w2],[9,10,11,13,15,20,22,27,82,90,93]),([w1,w3,w5,w0,w43,w4,w2],[2,6,16,20,25,32,45,82,84,85,87,93,98,100,0]),([w18,w1,w5,w0,w43,w4,w2],[1,2,6,9,16,18,20,25,32,82,85,87,93,100,0]),([w1,w3,w460,w0,w6,w4,w2],[2,9,15,19,20,25,33,82,84,85,87,93]),([w1,w3,w159,w0,w6,w4,w2],[1,2,5,11,13,19,20,23,36,84,87,90,101,0]),([w1,w3,w0,w298,w4,w2],[1,9,10,15,16,19,22,23,80,90,92,93,101])]
noncomputable def s9_G6x49:=[([w8,w1,w266,w0,w4,w2],[1,10,13,15,18,20,31,82,85,90]),([w1,w5,w0,w20,w21,w2],[5,6,9,16,19,21,22,25,82,84,93,0]),([w30,w1,w3,w99,w4,w2],[3,5,9,11,21,82,89,101]),([w182,w1,w3,w9,w4,w2],[3,9,15,82,89,90,93,98]),([w28,w1,w3,w0,w34,w4,w2],[1,5,9,10,11,23,27,32,33,87,93,94,0]),([w25,w1,w3,w92,w0,w4,w2],[1,10,17,20,31,82,84,90,98,99,0])]
noncomputable def s9_G6x50:=[([w1,w89,w3,w9,w0,w4],[2,6,10,15,17,20,22,23,82,83,98,0]),([w367,w1,w3,w0,w4,w2],[2,13,15,16,27,82,84,89,90,98]),([w1,w3,w271,w0,w4,w2],[1,2,10,11,16,22,82,84,89,90]),([w1,w0,w20,w6,w21,w2],[1,3,5,6,9,11,15,19,20,21,23,25,27,33,36,41,84,85,90,93,0]),([w1,w0,w20,w4,w17,w2],[1,3,9,11,19,20,22,23,25,31,55,84,85,90,93,101,0]),([w64,w1,w0,w20,w6,w4,w2],[1,2,11,18,19,20,23,25,27,33,36,41,84,87,90]),([w1,w3,w0,w6,w4,w526,w2],[1,2,5,10,11,13,20,23,36,82,83,84,90,101,0]),([w98,w1,w3,w9,w0,w4],[6,9,10,13,15,16,17,18,20,22,23,27,82,87,98]),([w1,w3,w110,w12,w4,w2],[1,2,5,10,16,17,20,23,25,47,63,84,85,90,93,104,114,0]),([w28,w1,w3,w9,w0,w4,w15],[1,9,10,15,17,18,20,22,23,25,27,33,68,94,98,0]),([w1,w3,w81,w0,w4,w2],[1,2,9,10,11,16,20,25,27,28,31,48,82,85,90,101,0]),([w1,w3,w158,w0,w6,w2],[1,2,10,13,16,19,21,23,27,33,84,85,90]),([w1,w3,w0,w280,w6,w4,w2],[1,15,18,19,20,23,25,33,84,87,105,0]),([w1,w3,w159,w0,w4,w2],[1,9,13,16,19,20,22,23,27,31,79,82,90,93,101])]
noncomputable def s9_G6x51:=[([w1,w76,w3,w9,w0,w4],[2,8,15,16,22,25,82,83,93,105]),([w1,w3,w0,w20,w4,w68,w2],[1,2,5,11,16,19,20,41,84,95,97,98,101]),([w1,w3,w0,w20,w62,w4,w2],[1,5,9,13,19,20,23,33,41,87,92,93]),([w1,w3,w0,w20,w4,w304,w2],[1,2,5,11,16,20,41,84,90,98,101,0]),([w1,w3,w0,w20,w211,w4,w2],[1,2,3,5,11,13,17,19,20,41,82,87,90,92,101,0]),([w1,w3,w0,w20,w6,w4,w2],[2,5,19,20,31,41,84,87,90,92,98,0]),([w30,w1,w123,w0,w4,w2],[3,5,9,11,16,82,90,93]),([w1,w3,w0,w6,w4,w519,w2],[1,2,5,11,13,20,23,25,28,33,36,56,83,90]),([w11,w1,w3,w9,w0,w4,w15],[1,2,10,17,20,21,23,25,82,84,90,99,0]),([w8,w1,w160,w0,w4,w2],[2,10,16,25,82,89,90,98,101]),([w8,w3,w5,w0,w13,w4,w2],[1,2,6,16,18,20,22,32,82,84,87,91,93,0]),([w8,w1,w5,w0,w7,w4,w2],[1,2,5,6,9,16,19,20,22,32,82,87,90,91,93,101,0]),([w28,w8,w1,w3,w0,w4,w2],[1,2,6,10,15,17,20,84,93,94,98,0]),([w8,w1,w3,w0,w6,w4,w37],[1,2,6,9,11,13,19,22,23,36,82,83,84,98,112,115,0]),([w50,w1,w5,w0,w7,w4,w2],[1,2,5,6,9,16,17,19,20,21,22,25,32,71,82,90,93,101,0]),([w10,w1,w3,w9,w0,w4],[2,5,9,10,16,20,23,27,28,31,48,68,91,93,98,0]),([w117,w80,w1,w0,w4,w2],[9,13,15,16,19,25,82,93,98,0]),([w373,w1,w3,w0,w6,w4,w2],[5,9,11,13,19,20,33,36,82,90,101])]
noncomputable def s9_G6x52:=[([w1,w431,w3,w0,w4,w2],[2,3,5,10,11,16,17,25,26,82,84,100]),([w1,w3,w0,w303,w4,w2],[2,9,11,16,17,22,82,84,90,92]),([w30,w1,w3,w0,w6,w4,w2],[2,5,19,20,31,33,82,84,89,90,93]),([w1,w3,w99,w20,w4,w2],[1,2,11,16,17,21,82,92,100,101]),([w30,w1,w3,w0,w4,w68,w2],[2,5,9,11,16,19,33,82,84,89,93,101]),([w220,w1,w3,w0,w6,w4,w2],[2,5,9,10,11,13,19,20,25,33,36,82,90,93]),([w1,w0,w34,w4,w21,w2],[1,10,20,21,22,23,25,27,53,82,90,93,0]),([w1,w3,w5,w9,w0,w4,w15],[1,2,5,9,10,16,17,22,23,25,27,82,91,0]),([w1,w3,w16,w9,w0,w4,w15],[5,9,10,15,17,23,25,27,31,33,82,91,95,98,0])]
noncomputable def s9_G6x53:=[([w147,w1,w3,w0,w6,w4,w2],[1,11,13,17,18,19,20,23,25,36,56,83,84,90]),([w19,w30,w1,w0,w6,w4,w2],[2,9,11,19,25,33,50,82,84,85,90,93,0]),([w1,w3,w9,w0,w4,w111],[9,13,15,16,19,25,82,93,98,0]),([w182,w1,w3,w0,w6,w4,w2],[19,31,32,41,82,84,89,90,98]),([w8,w1,w3,w0,w57,w4,w2],[2,5,6,9,20,27,82,85,87,100,101,0]),([w41,w1,w3,w0,w165,w2],[1,5,11,13,15,16,20,22,25,84,85,90,98,0]),([w1,w3,w0,w34,w6,w4,w2],[1,10,17,20,31,41,82,84,90,92,98])]
noncomputable def s9_G6x54:=[([w1,w51,w0,w34,w4,w2],[1,2,6,10,11,17,20,23,24,27,82,90,92,93]),([w38,w1,w0,w34,w4,w2],[2,6,10,11,20,21,22,23,25,27,82,92,101,0]),([w1,w3,w0,w34,w4,w2],[1,2,5,10,11,20,82,90,101]),([w147,w1,w3,w0,w4,w2],[1,9,11,13,16,17,18,19,20,25,31,33,84,90,91,93,101]),([w1,w3,w9,w0,w44,w4],[6,9,10,13,17,18,20,21,23,27,82,84,98,0]),([w36,w19,w30,w1,w0,w4,w2],[2,5,6,11,18,23,45,58,82,84,90,93,100,0]),([w8,w1,w3,w9,w0,w4,w21],[1,2,9,10,17,20,21,22,23,25,82,90,98,0]),([w47,w1,w3,w0,w4,w2],[1,9,10,16,19,20,22,25,28,31,48,62,79,82,90,93,98,104]),([w315,w1,w3,w0,w4,w2],[9,10,11,13,17,19,25,31,32,33,79,82,90,93]),([w1,w3,w274,w0,w4,w2],[9,13,15,16,19,25,27,82,93,98]),([w1,w3,w0,w66,w4,w15],[1,2,5,10,11,17,20,25,27,82,87,91,94]),([w80,w1,w3,w40,w4,w2],[5,9,10,11,15,20,27,82,90,101,0]),([w8,w1,w3,w0,w57,w2],[2,5,11,13,20,21,22,27,82,87,100,0]),([w8,w1,w3,w0,w40,w6,w4],[2,5,6,9,11,13,19,23,27,36,98,100,101,0]),([w383,w1,w3,w0,w4,w2],[5,11,13,19,20,22,82,93,100]),([w14,w8,w1,w3,w0,w6,w4],[1,2,6,9,11,13,19,22,23,33,36,75,84,93,95,98,0]),([w1,w3,w5,w0,w34,w4,w2],[9,16,22,23,27,82,85,87,92,93,101]),([w1,w3,w0,w300,w4,w2],[1,2,5,10,11,20,79,82,90,101]),([w3,w267,w9,w0,w4,w2],[9,13,15,16,19,25,82,93,98,0]),([w1,w3,w16,w0,w34,w4,w2],[1,5,9,10,15,16,22,27,32,41,82,84,87,90,91,92,93,98]),([w1,w3,w0,w299,w4,w2],[1,2,15,16,22,23,84,90,92])]
noncomputable def s9_G6x55:=[([w351,w1,w3,w0,w4,w2],[1,16,25,82,84,90,92,98]),([w243,w1,w3,w0,w4,w2],[2,10,11,13,15,20,25,82,85,90,99]),([w126,w1,w3,w0,w4,w31,w2],[2,11,13,19,25,36,82,95,98,0]),([w3,w48,w9,w0,w4,w2],[5,9,11,13,15,16,19,25,82,93,0]),([w1,w3,w0,w93,w4,w15],[1,2,10,11,17,20,82,90,101]),([w28,w1,w3,w0,w20,w4,w2],[1,9,10,11,17,19,20,27,33,54,87,93]),([w1,w3,w0,w297,w4,w2],[10,11,17,19,23,32,82,84,87,90,92]),([w1,w3,w55,w0,w20,w4,w2],[5,9,11,16,17,19,22,84,85,93]),([w220,w1,w3,w0,w4,w2],[2,9,10,11,13,19,20,22,25,31,33,79,82,90,93]),([w360,w1,w3,w0,w4,w2],[9,10,13,15,16,19,22,33,89,90,93]),([w1,w3,w0,w475,w4,w2],[5,6,9,11,15,16,27,82,93,94]),([w116,w1,w0,w34,w4,w2],[1,2,5,9,11,15,16,20,21,27,82,93,98,101,0]),([w52,w1,w3,w0,w4,w2],[1,2,5,9,10,16,17,20,22,25,27,28,31,82,91,101,0]),([w24,w1,w3,w0,w6,w15],[1,2,10,13,16,22,23,25,27,31,33,84,85,91,95,101,115]),([w1,w3,w0,w477,w4,w2],[5,6,9,10,11,20,27,82,93,94]),([w14,w1,w3,w0,w4,w15],[1,2,9,13,16,17,18,22,25,27,31,33,41,80,91,95,0]),([w8,w1,w3,w472,w4,w2],[1,10,11,13,15,16,22,25,82,85,90]),([w50,w1,w3,w0,w4,w2],[1,2,9,10,16,17,20,25,28,31,45,82,85,90,98,101]),([w22,w8,w3,w5,w0,w4,w2],[1,2,6,9,18,20,22,82,85,87,91,93,0]),([w18,w8,w1,w5,w0,w4,w2],[2,6,16,20,22,25,32,45,82,84,85,87,90,91,93,100,0]),([w372,w1,w3,w0,w4,w2],[1,13,15,20,25,82,85,90,98,101]),([w8,w1,w3,w0,w4,w85],[1,13,15,20,21,25,82,85,98,101])]
noncomputable def s9_G6x56:=[([w1,w89,w3,w5,w0,w4,w2],[2,6,20,22,82,84,87,91,93,98,100,0]),([w1,w3,w275,w0,w4,w2],[10,11,13,15,17,19,82,91,93,0]),([w1,w3,w0,w61,w93,w4,w2],[1,2,9,17,19,20,23,82,87,90,101]),([w19,w1,w12,w4,w2],[1,2,10,16,18,21,22,23,25,27,84,85,93,97,0]),([w98,w1,w3,w5,w0,w4,w2],[1,6,9,20,22,25,32,82,85,87,100,101]),([w10,w1,w70,w3,w0,w4,w2],[2,9,18,22,27,32,54,87,101,104,0]),([w14,w1,w70,w3,w0,w4,w2],[9,18,19,27,33,41,87,93,95,101,0]),([w1,w3,w9,w0,w4,w21,w15],[1,6,9,10,17,20,21,22,23,27,82,90,0]),([w8,w1,w3,w12,w0,w4,w2],[1,9,16,22,25,82,85,90,93,98,100,0]),([w10,w1,w3,w5,w0,w21,w2],[2,5,6,9,10,11,16,20,21,22,25,59,82,93,0]),([w11,w1,w3,w5,w0,w2,w15],[1,2,16,20,21,22,25,32,82,84,85,87,101,0]),([w8,w1,w65,w3,w9,w0,w4],[2,6,9,15,16,17,18,22,27,54,98,100]),([w33,w1,w65,w3,w0,w2],[15,16,21,23,27,84,88,98,100,101]),([w14,w1,w193,w3,w0,w4,w2],[6,9,17,25,27,33,36,41,82,87,0])]
noncomputable def s9_G6x57:=[([w10,w1,w3,w51,w0,w4,w2],[1,2,3,5,6,10,11,14,17,22,24,28,31,82,85,90,91]),([w14,w1,w3,w51,w0,w4,w2],[1,2,5,6,10,11,12,13,16,17,19,23,25,26,31,33,82,85,95]),([w10,w38,w1,w3,w0,w4,w2],[1,2,5,6,10,17,20,22,31,38,82,91,98,104,0]),([w14,w38,w1,w3,w0,w4,w2],[2,5,6,10,13,16,17,19,31,33,84,93,95,0]),([w1,w76,w3,w5,w0,w4,w2],[1,2,22,25,84,91,93,95,105,0]),([w33,w53,w1,w3,w0,w2],[9,11,15,16,21,22,23,28,84,90,93,97]),([w47,w1,w3,w12,w0,w4,w2],[2,3,5,9,16,19,21,22,25,90,93,104,0]),([w3,w12,w49,w4,w2],[1,2,5,8,16,17,21,22,23,25,41,84,85,93,0]),([w310,w32,w3,w0,w4,w2],[5,6,8,20,22,30,82,84,99]),([w8,w1,w3,w5,w9,w0,w4],[1,2,6,9,10,16,17,22,23,45,82,83,91,98,0]),([w33,w22,w3,w5,w0,w2],[5,9,19,21,22,23,27,30,32,85,91,93,0]),([w10,w119,w1,w3,w0,w4,w2],[5,9,10,11,19,22,24,25,31,91,93,0]),([w251,w1,w3,w5,w0,w4,w2],[9,19,22,25,82,85,87,91,93,0]),([w10,w1,w192,w3,w0,w4,w2],[5,9,10,19,22,25,54,82,87,90,91,93,0]),([w33,w18,w1,w5,w0,w2],[2,5,9,11,15,20,22,27,32,84,87,93,97,100]),([w10,w53,w1,w3,w0,w4,w2],[5,9,10,11,19,25,28,54,82,87,91,93,100,0]),([w10,w1,w3,w5,w0,w4,w2],[5,9,11,19,25,87,91,93,104,0]),([w10,w1,w3,w5,w0,w6,w2],[1,2,5,9,16,19,20,25,31,36,46,87,91,104,0]),([w10,w1,w3,w56,w0,w4,w2],[1,2,6,8,18,27,87,91,98,104]),([w97,w1,w3,w5,w0,w2],[2,5,9,16,19,22,25,64,82,93,0]),([w1,w3,w5,w0,w6,w37,w2],[2,5,9,11,13,19,23,25,30,33,36,87,93,115,0]),([w14,w1,w3,w5,w0,w6,w2],[5,9,19,25,31,33,36,82,87,93,95,0]),([w1,w3,w0,w6,w168,w2],[1,2,5,9,10,11,19,21,23,25,33,36,41,84,90,115,0]),([w24,w1,w3,w16,w0,w6,w2],[5,9,19,25,33,36,84,87,93,95,104,0]),([w33,w1,w3,w56,w0,w2],[1,2,6,9,10,15,18,23,27,32,82,84,90,91,98,0]),([w25,w1,w3,w55,w4,w2],[1,2,5,11,17,19,20,25,32,82,84,91,98,104,112,0]),([w1,w3,w16,w0,w4,w37,w2],[2,5,9,11,13,15,19,22,25,33,82,87,93,105,0])]
noncomputable def s9_G6x58:=[([w342,w1,w3,w0,w4,w2],[9,10,17,19,20,27,31,82,93,94]),([w14,w1,w3,w0,w6,w4,w15],[1,9,13,17,22,23,25,27,31,33,36,70,95,98,0]),([w27,w10,w1,w3,w5,w0,w2],[5,9,11,15,19,22,25,30,82,93,104,0]),([w58,w10,w1,w3,w5,w0,w2],[1,2,5,9,10,11,15,19,20,22,25,30,32,36,46,87,91,93,0]),([w24,w28,w1,w3,w0,w2],[5,9,10,11,15,16,17,19,20,21,24,25,33,64,82,93,98,101,0])]
noncomputable def s9_G6x59:=[([w10,w1,w3,w5,w0,w63,w2],[1,11,18,19,20,27,31,36,91,93,104,105,0]),([w19,w10,w1,w3,w0,w4,w2],[1,9,10,11,16,18,19,20,22,27,50,82,84,91,93,98,104,0]),([w11,w1,w90,w3,w0,w4,w2],[9,11,13,17,33,82,87,93,101,0]),([w41,w1,w90,w3,w0,w4,w2],[1,9,11,13,16,17,18,25,27,82,84,87,90,98,0]),([w24,w41,w1,w3,w0,w2],[1,10,11,13,15,16,22,23,25,47,82,84,85,87,101]),([w10,w11,w1,w3,w0,w2],[1,2,5,9,10,11,16,21,22,27,28,31,32,48,84,87,104,0]),([w14,w11,w1,w3,w0,w2],[1,2,5,9,11,13,16,17,21,26,27,31,33,41,84,87,93,0]),([w33,w1,w3,w5,w0,w7,w2],[9,16,17,21,22,23,32,84,85,93,101,0]),([w1,w90,w3,w0,w6,w4,w2],[5,9,13,16,19,25,33,36,87,93,112]),([w112,w14,w1,w3,w0,w6,w4],[1,2,13,17,19,22,23,25,29,31,33,36,84,95,98,0])]
noncomputable def s9_G6x60:=[([w1,w3,w0,w286,w4,w2],[2,6,10,11,17,20,21,23,82,84,87,92]),([w1,w3,w0,w4,w31,w103],[2,10,11,13,20,25,47,82,85,101,0]),([w234,w1,w3,w9,w0,w4,w2],[5,9,11,13,15,16,19,27,82,93]),([w1,w3,w5,w0,w21,w2,w35],[2,5,6,9,13,15,16,20,21,22,25,47,59,82,93,100,104,0]),([w11,w1,w3,w0,w6,w37,w2],[2,5,9,11,13,21,23,27,30,33,36,82,84,87,112,115,0]),([w1,w3,w0,w4,w524,w2],[2,10,11,25,42,82,85,101,115]),([w3,w5,w0,w67,w13,w4,w2],[2,16,17,20,25,82,84,87,91,93,106,0]),([w3,w0,w67,w13,w4,w2],[2,13,15,16,17,20,25,30,82,84,91,0]),([w26,w1,w3,w0,w4,w68],[9,10,13,14,19,23,25,31,33,62,85,90,93,95,101,112,0]),([w24,w25,w1,w3,w0,w6,w2],[1,2,5,10,15,19,25,31,82,91,93,95]),([w24,w58,w1,w3,w0,w6,w2],[1,2,5,9,10,11,13,15,19,20,23,25,33,36,64,82,93,0]),([w14,w25,w1,w3,w0,w4,w2],[1,9,11,16,19,25,91,93,95,98]),([w1,w3,w462,w0,w6,w4,w2],[1,2,5,19,20,25,31,33,82,84,91,93]),([w41,w1,w3,w0,w4,w37,w2],[6,9,13,15,18,19,22,23,25,28,82,84,87,105,0]),([w14,w58,w1,w3,w0,w4,w2],[5,9,11,13,16,19,25,33,36,64,82,87,93,0])]
noncomputable def s9_G6x61:=[([w1,w3,w0,w136,w6,w4,w2],[2,6,20,31,82,84,85,87,92,98,0]),([w1,w3,w9,w0,w4,w31],[10,15,19,20,25,27,82,83,93,98]),([w10,w11,w1,w3,w0,w4,w2],[1,2,5,10,11,27,28,32,84,87,91,104,0]),([w26,w24,w11,w1,w3,w0,w2],[5,9,10,16,17,19,21,23,27,32,82,85,93,101,0]),([w14,w11,w1,w3,w0,w4,w2],[9,11,13,17,19,27,33,82,87,93,95,0]),([w14,w11,w1,w3,w0,w6,w2],[2,5,9,11,13,21,23,27,30,33,36,84,87,93,95,0]),([w3,w5,w0,w13,w4,w2,w15],[1,2,5,20,22,25,27,82,84,87,91,93,0]),([w3,w0,w13,w4,w2,w15],[1,2,5,8,22,25,27,30,82,84,91,0]),([w1,w5,w0,w7,w4,w2,w15],[1,2,5,9,20,22,25,27,67,82,87,93,101,102,103,0]),([w1,w0,w7,w4,w2,w15],[1,2,5,9,20,25,27,49,67,82,93,97,101,102,103,0]),([w10,w3,w0,w13,w4,w2],[2,5,6,8,9,16,22,27,28,30,32,82,87,91,93,106,0]),([w113,w3,w5,w0,w13,w4,w2],[2,3,5,17,25,82,84,87,91,93,106,0]),([w10,w1,w0,w7,w4,w2],[1,2,6,9,16,18,20,22,27,32,48,49,82,87,90,93,97,103,0]),([w1,w5,w0,w7,w73,w2],[1,2,5,9,16,20,21,22,23,25,41,82,93,0]),([w1,w5,w0,w7,w4,w2,w104],[1,2,5,9,17,20,21,22,25,27,67,87,93,100,101,102,103,0]),([w1,w0,w7,w4,w2,w104],[1,2,5,9,17,20,21,22,25,27,67,82,97,101,102,103,0]),([w18,w1,w5,w0,w4,w2,w35],[5,9,13,15,16,19,20,22,42,87,90,93,119,0]),([w18,w1,w0,w4,w2,w35],[2,5,9,11,13,15,16,20,22,73,82,87,90,93,100,119]),([w1,w3,w0,w4,w523,w2],[5,9,11,13,19,20,82,93,115]),([w24,w41,w1,w3,w0,w6,w2],[9,10,11,20,21,25,26,84,85,90,101,0]),([w14,w41,w1,w3,w0,w4,w2],[6,9,13,16,17,18,25,27,56,82,84,87,90,95,98,0])]
noncomputable def s9_G6x62:=[([w1,w189,w3,w0,w4,w2],[1,2,3,25,82,84,91,98]),([w10,w60,w1,w3,w0,w4,w2],[1,2,3,5,10,22,24,25,87,91,104]),([w14,w60,w1,w3,w0,w4,w2],[9,17,19,25,26,33,85,87,93,95]),([w184,w1,w0,w4,w2],[1,2,3,9,11,16,17,18,23,25,50,82,84,0]),([w19,w1,w3,w54,w0,w4,w2],[5,9,16,19,21,27,33,92,93,100,0]),([w1,w265,w3,w0,w6,w2],[2,10,11,13,21,25,27,31,33,84,85,90,93,115]),([w1,w90,w3,w0,w4,w2],[9,11,13,16,19,22,25,26,31,33,79,82,90,93,98]),([w1,w3,w194,w5,w0,w2],[2,11,16,17,20,21,27,28,32,82,84,85,87,0]),([w22,w10,w3,w0,w4,w2],[1,2,6,9,11,16,18,20,22,24,27,28,82,87,91,93,0]),([w18,w10,w1,w0,w4,w2],[1,2,6,9,10,16,18,22,27,31,32,48,82,87,93,119,0]),([w1,w3,w135,w5,w0,w4,w2],[5,9,10,11,16,19,25,28,42,82,87,90,91,93,0]),([w179,w1,w3,w5,w0,w4,w2],[2,9,19,22,33,82,91,93,104,0]),([w1,w3,w9,w0,w516,w2],[5,6,9,11,13,15,16,27,82,93]),([w176,w1,w3,w0,w6,w4,w2],[2,9,19,20,25,30,82,84,87,94,98,0]),([w14,w186,w1,w3,w0,w4,w2],[1,2,9,17,19,25,26,31,36,87,95,98,105]),([w329,w1,w3,w54,w0,w4,w2],[5,9,16,19,21,27,33,92,93,100,0])]
noncomputable def s9_G6x63:=[([w1,w3,w5,w0,w31,w2],[2,5,11,16,19,20,25,36,47,82,84,91,93,105,0]),([w1,w3,w9,w0,w213,w2],[5,6,9,11,13,15,16,27,82,93]),([w1,w3,w12,w0,w4,w2,w15],[1,2,9,16,22,82,85,90,93,0]),([w191,w32,w3,w0,w4,w2],[2,5,13,15,20,21,22,30,82,84,99,0]),([w1,w3,w0,w6,w4,w37,w15],[1,13,22,23,25,27,28,31,33,36,69,84,95,98,101,115,118,0]),([w8,w1,w3,w161,w0,w4,w2],[1,11,16,25,82,84,85,90,93,98,101,0]),([w1,w3,w5,w0,w67,w4,w2],[2,3,6,17,82,84,87,91,93,98,0]),([w1,w3,w0,w67,w4,w2],[2,17,41,47,82,84,91,98,0]),([w33,w1,w0,w7,w2],[1,2,5,9,16,17,20,23,47,48,84,90,93,97,103,0]),([w10,w1,w3,w55,w0,w4,w2],[9,11,16,19,25,91,93,98,0]),([w146,w28,w1,w3,w0,w2],[2,5,9,15,16,17,21,23,24,27,31,32,33,64,68,93,98,101,0]),([w33,w28,w1,w3,w0,w2],[5,9,10,11,15,16,21,23,27,32,90,93,94,98]),([w1,w3,w9,w4,w37,w2],[1,2,10,15,25,27,32,82,87,98,115]),([w14,w132,w1,w3,w0,w6,w4],[1,2,13,19,22,23,25,31,33,78,84,93,95,98,0])]
noncomputable def s9_D6:=(BN (BN (BN (BN (BN (BN (BL s9_G6x0) (BL s9_G6x1)) (BN (BL s9_G6x2) (BL s9_G6x3))) (BN (BN (BL s9_G6x4) (BL s9_G6x5)) (BN (BL s9_G6x6) (BL s9_G6x7)))) (BN (BN (BN (BL s9_G6x8) (BL s9_G6x9)) (BN (BL s9_G6x10) (BL s9_G6x11))) (BN (BN (BL s9_G6x12) (BL s9_G6x13)) (BN (BL s9_G6x14) (BL s9_G6x15))))) (BN (BN (BN (BN (BL s9_G6x16) (BL s9_G6x17)) (BN (BL s9_G6x18) (BL s9_G6x19))) (BN (BN (BL s9_G6x20) (BL s9_G6x21)) (BN (BL s9_G6x22) (BL s9_G6x23)))) (BN (BN (BN (BL s9_G6x24) (BL s9_G6x25)) (BN (BL s9_G6x26) (BL s9_G6x27))) (BN (BN (BL s9_G6x28) (BL s9_G6x29)) (BN (BL s9_G6x30) (BL s9_G6x31)))))) (BN (BN (BN (BN (BN (BL s9_G6x32) (BL s9_G6x33)) (BN (BL s9_G6x34) (BL s9_G6x35))) (BN (BN (BL s9_G6x36) (BL s9_G6x37)) (BN (BL s9_G6x38) (BL s9_G6x39)))) (BN (BN (BN (BL s9_G6x40) (BL s9_G6x41)) (BN (BL s9_G6x42) (BL s9_G6x43))) (BN (BN (BL s9_G6x44) (BL s9_G6x45)) (BN (BL s9_G6x46) (BL s9_G6x47))))) (BN (BN (BN (BN (BL s9_G6x48) (BL s9_G6x49)) (BN (BL s9_G6x50) (BL s9_G6x51))) (BN (BN (BL s9_G6x52) (BL s9_G6x53)) (BN (BL s9_G6x54) (BL s9_G6x55)))) (BN (BN (BN (BL s9_G6x56) (BL s9_G6x57)) (BN (BL s9_G6x58) (BL s9_G6x59))) (BN (BN (BL s9_G6x60) (BL s9_G6x61)) (BN (BL s9_G6x62) (BL s9_G6x63)))))))
set_option maxHeartbeats 0 in theorem s9_C6x0 : K true s9_T s9_t 5 s9_D5 s9_G6x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x1 : K true s9_T s9_t 5 s9_D5 s9_G6x1 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x2 : K true s9_T s9_t 5 s9_D5 s9_G6x2 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x3 : K true s9_T s9_t 5 s9_D5 s9_G6x3 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x4 : K true s9_T s9_t 5 s9_D5 s9_G6x4 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x5 : K true s9_T s9_t 5 s9_D5 s9_G6x5 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x6 : K true s9_T s9_t 5 s9_D5 s9_G6x6 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x7 : K true s9_T s9_t 5 s9_D5 s9_G6x7 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x8 : K true s9_T s9_t 5 s9_D5 s9_G6x8 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x9 : K true s9_T s9_t 5 s9_D5 s9_G6x9 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x10 : K true s9_T s9_t 5 s9_D5 s9_G6x10 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x11 : K true s9_T s9_t 5 s9_D5 s9_G6x11 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x12 : K true s9_T s9_t 5 s9_D5 s9_G6x12 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x13 : K true s9_T s9_t 5 s9_D5 s9_G6x13 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x14 : K true s9_T s9_t 5 s9_D5 s9_G6x14 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x15 : K true s9_T s9_t 5 s9_D5 s9_G6x15 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x16 : K true s9_T s9_t 5 s9_D5 s9_G6x16 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x17 : K true s9_T s9_t 5 s9_D5 s9_G6x17 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x18 : K true s9_T s9_t 5 s9_D5 s9_G6x18 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x19 : K true s9_T s9_t 5 s9_D5 s9_G6x19 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x20 : K true s9_T s9_t 5 s9_D5 s9_G6x20 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x21 : K true s9_T s9_t 5 s9_D5 s9_G6x21 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x22 : K true s9_T s9_t 5 s9_D5 s9_G6x22 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x23 : K true s9_T s9_t 5 s9_D5 s9_G6x23 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x24 : K true s9_T s9_t 5 s9_D5 s9_G6x24 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x25 : K true s9_T s9_t 5 s9_D5 s9_G6x25 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x26 : K true s9_T s9_t 5 s9_D5 s9_G6x26 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x27 : K true s9_T s9_t 5 s9_D5 s9_G6x27 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x28 : K true s9_T s9_t 5 s9_D5 s9_G6x28 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x29 : K true s9_T s9_t 5 s9_D5 s9_G6x29 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x30 : K true s9_T s9_t 5 s9_D5 s9_G6x30 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x31 : K true s9_T s9_t 5 s9_D5 s9_G6x31 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x32 : K true s9_T s9_t 5 s9_D5 s9_G6x32 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x33 : K true s9_T s9_t 5 s9_D5 s9_G6x33 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x34 : K true s9_T s9_t 5 s9_D5 s9_G6x34 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x35 : K true s9_T s9_t 5 s9_D5 s9_G6x35 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x36 : K true s9_T s9_t 5 s9_D5 s9_G6x36 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x37 : K true s9_T s9_t 5 s9_D5 s9_G6x37 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x38 : K true s9_T s9_t 5 s9_D5 s9_G6x38 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x39 : K true s9_T s9_t 5 s9_D5 s9_G6x39 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x40 : K true s9_T s9_t 5 s9_D5 s9_G6x40 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x41 : K true s9_T s9_t 5 s9_D5 s9_G6x41 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x42 : K true s9_T s9_t 5 s9_D5 s9_G6x42 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x43 : K true s9_T s9_t 5 s9_D5 s9_G6x43 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x44 : K true s9_T s9_t 5 s9_D5 s9_G6x44 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x45 : K true s9_T s9_t 5 s9_D5 s9_G6x45 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x46 : K true s9_T s9_t 5 s9_D5 s9_G6x46 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x47 : K true s9_T s9_t 5 s9_D5 s9_G6x47 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x48 : K true s9_T s9_t 5 s9_D5 s9_G6x48 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x49 : K true s9_T s9_t 5 s9_D5 s9_G6x49 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x50 : K true s9_T s9_t 5 s9_D5 s9_G6x50 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x51 : K true s9_T s9_t 5 s9_D5 s9_G6x51 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x52 : K true s9_T s9_t 5 s9_D5 s9_G6x52 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x53 : K true s9_T s9_t 5 s9_D5 s9_G6x53 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x54 : K true s9_T s9_t 5 s9_D5 s9_G6x54 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x55 : K true s9_T s9_t 5 s9_D5 s9_G6x55 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x56 : K true s9_T s9_t 5 s9_D5 s9_G6x56 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x57 : K true s9_T s9_t 5 s9_D5 s9_G6x57 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x58 : K true s9_T s9_t 5 s9_D5 s9_G6x58 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x59 : K true s9_T s9_t 5 s9_D5 s9_G6x59 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x60 : K true s9_T s9_t 5 s9_D5 s9_G6x60 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x61 : K true s9_T s9_t 5 s9_D5 s9_G6x61 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x62 : K true s9_T s9_t 5 s9_D5 s9_G6x62 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C6x63 : K true s9_T s9_t 5 s9_D5 s9_G6x63 = true := by decide +kernel
theorem s9_I6 : LevelNT true s9_T 6 s9_D6 := (LN (LN (LN (LN (LN (LN (LL s9_B s9_W s9_I5 s9_C6x0) (LL s9_B s9_W s9_I5 s9_C6x1)) (LN (LL s9_B s9_W s9_I5 s9_C6x2) (LL s9_B s9_W s9_I5 s9_C6x3))) (LN (LN (LL s9_B s9_W s9_I5 s9_C6x4) (LL s9_B s9_W s9_I5 s9_C6x5)) (LN (LL s9_B s9_W s9_I5 s9_C6x6) (LL s9_B s9_W s9_I5 s9_C6x7)))) (LN (LN (LN (LL s9_B s9_W s9_I5 s9_C6x8) (LL s9_B s9_W s9_I5 s9_C6x9)) (LN (LL s9_B s9_W s9_I5 s9_C6x10) (LL s9_B s9_W s9_I5 s9_C6x11))) (LN (LN (LL s9_B s9_W s9_I5 s9_C6x12) (LL s9_B s9_W s9_I5 s9_C6x13)) (LN (LL s9_B s9_W s9_I5 s9_C6x14) (LL s9_B s9_W s9_I5 s9_C6x15))))) (LN (LN (LN (LN (LL s9_B s9_W s9_I5 s9_C6x16) (LL s9_B s9_W s9_I5 s9_C6x17)) (LN (LL s9_B s9_W s9_I5 s9_C6x18) (LL s9_B s9_W s9_I5 s9_C6x19))) (LN (LN (LL s9_B s9_W s9_I5 s9_C6x20) (LL s9_B s9_W s9_I5 s9_C6x21)) (LN (LL s9_B s9_W s9_I5 s9_C6x22) (LL s9_B s9_W s9_I5 s9_C6x23)))) (LN (LN (LN (LL s9_B s9_W s9_I5 s9_C6x24) (LL s9_B s9_W s9_I5 s9_C6x25)) (LN (LL s9_B s9_W s9_I5 s9_C6x26) (LL s9_B s9_W s9_I5 s9_C6x27))) (LN (LN (LL s9_B s9_W s9_I5 s9_C6x28) (LL s9_B s9_W s9_I5 s9_C6x29)) (LN (LL s9_B s9_W s9_I5 s9_C6x30) (LL s9_B s9_W s9_I5 s9_C6x31)))))) (LN (LN (LN (LN (LN (LL s9_B s9_W s9_I5 s9_C6x32) (LL s9_B s9_W s9_I5 s9_C6x33)) (LN (LL s9_B s9_W s9_I5 s9_C6x34) (LL s9_B s9_W s9_I5 s9_C6x35))) (LN (LN (LL s9_B s9_W s9_I5 s9_C6x36) (LL s9_B s9_W s9_I5 s9_C6x37)) (LN (LL s9_B s9_W s9_I5 s9_C6x38) (LL s9_B s9_W s9_I5 s9_C6x39)))) (LN (LN (LN (LL s9_B s9_W s9_I5 s9_C6x40) (LL s9_B s9_W s9_I5 s9_C6x41)) (LN (LL s9_B s9_W s9_I5 s9_C6x42) (LL s9_B s9_W s9_I5 s9_C6x43))) (LN (LN (LL s9_B s9_W s9_I5 s9_C6x44) (LL s9_B s9_W s9_I5 s9_C6x45)) (LN (LL s9_B s9_W s9_I5 s9_C6x46) (LL s9_B s9_W s9_I5 s9_C6x47))))) (LN (LN (LN (LN (LL s9_B s9_W s9_I5 s9_C6x48) (LL s9_B s9_W s9_I5 s9_C6x49)) (LN (LL s9_B s9_W s9_I5 s9_C6x50) (LL s9_B s9_W s9_I5 s9_C6x51))) (LN (LN (LL s9_B s9_W s9_I5 s9_C6x52) (LL s9_B s9_W s9_I5 s9_C6x53)) (LN (LL s9_B s9_W s9_I5 s9_C6x54) (LL s9_B s9_W s9_I5 s9_C6x55)))) (LN (LN (LN (LL s9_B s9_W s9_I5 s9_C6x56) (LL s9_B s9_W s9_I5 s9_C6x57)) (LN (LL s9_B s9_W s9_I5 s9_C6x58) (LL s9_B s9_W s9_I5 s9_C6x59))) (LN (LN (LL s9_B s9_W s9_I5 s9_C6x60) (LL s9_B s9_W s9_I5 s9_C6x61)) (LN (LL s9_B s9_W s9_I5 s9_C6x62) (LL s9_B s9_W s9_I5 s9_C6x63)))))))
noncomputable def s9_G7x0:=[([w1,w3,w5,w0,w63,w2],[1,2,11,16,17,18,20,22,27,31,47,82,86,91,93,106,0]),([w19,w1,w3,w0,w6,w4,w2],[1,2,11,13,18,19,20,23,24,27,33,50,82,83,84,85,86,98,100,0]),([w105,w11,w1,w3,w0,w4,w2],[1,17,18,20,22,23,82,84,85,90,97,0]),([w41,w11,w1,w3,w0,w4,w2],[1,6,11,13,18,22,23,65,82,83,84,85,87,90,0]),([w1,w3,w9,w0,w4,w73,w2],[2,5,9,10,11,15,16,20,23,27,42,82,93,98,115,0]),([w26,w27,w1,w3,w0,w4,w2],[5,9,11,13,16,19,20,32,64,82,93,94,109,0])]
noncomputable def s9_G7x1:=[([w1,w3,w268,w0,w4,w2],[1,2,6,11,13,16,17,18,20,27,82,84,85,88,0]),([w313,w1,w3,w0,w4],[1,2,9,10,16,18,19,20,21,22,23,82,83,86]),([w27,w11,w1,w3,w0,w4,w2],[2,9,17,18,20,27,32,82,84,86,87,90,109,0]),([w26,w11,w1,w3,w0,w4,w2],[5,9,10,13,17,18,19,23,32,62,65,82,84,85,87,90,93,99,0]),([w25,w11,w1,w3,w0,w4,w2],[1,2,10,17,18,20,21,22,28,33,62,82,83,84,87,98,99,104,0])]
noncomputable def s9_G7x2:=[([w1,w3,w0,w20,w4,w2,w15],[1,5,9,11,16,19,20,21,25,80,82,92,96,101,0]),([w33,w1,w3,w0,w20,w4,w2],[1,2,11,17,19,20,22,23,27,32,57,82,84,85,92,97,98,101,0]),([w1,w3,w0,w46,w2],[2,5,6,9,13,16,20,23,27,31,80,82,85,0]),([w1,w3,w450,w0,w4,w2],[1,2,6,10,11,13,16,27,82,85]),([w1,w70,w3,w5,w0,w4,w2],[1,2,18,20,22,27,32,82,84,85,86,87,88,91,0]),([w36,w1,w70,w3,w0,w4,w2],[1,2,11,18,19,21,23,33,54,82,84,86,87,88,0]),([w1,w3,w5,w0,w21,w2],[2,5,6,9,16,20,21,22,23,25,32,47,59,80,82,84,85,86,93,0]),([w1,w402,w3,w0,w4,w2],[1,2,10,11,16,25,41,82,85]),([w1,w65,w3,w0,w4,w2],[1,6,9,10,11,15,16,18,19,20,22,23,80,82,83,84,87,88,101,0]),([w24,w1,w3,w0,w4,w2,w96],[1,2,5,9,10,16,17,19,32,33,69,82,95,112,0])]
noncomputable def s9_G7x3:=[([w1,w3,w51,w5,w0,w4,w2],[1,2,5,6,12,16,20,22,23,25,82,83,84,85,91,0]),([w38,w1,w3,w5,w0,w4,w2],[1,2,5,6,9,16,20,22,23,35,82,85,86,87,91,0]),([w119,w1,w3,w0,w4,w2],[2,6,11,20,22,23,24,31,80,82,84,91,106,0]),([w53,w1,w3,w0,w4,w2],[1,2,9,16,18,19,20,22,23,25,28,41,82,83,85,87,90,93,0]),([w11,w32,w3,w0,w4,w2],[1,2,6,9,18,20,21,22,23,27,65,79,82,84,90,0]),([w1,w3,w0,w140,w2],[1,2,9,10,16,17,19,20,25,31,33,36,80,82,83,84,0]),([w22,w3,w5,w0,w4,w2],[6,9,16,18,19,20,22,23,42,85,87,91,93,106,109,0]),([w119,w1,w3,w5,w0,w4,w2],[19,22,82,84,85,87,91,93,106,0]),([w1,w192,w3,w5,w0,w4,w2],[9,19,22,25,82,85,87,91,93,100,106,0]),([w18,w1,w3,w5,w0,w4,w2],[1,9,16,18,20,22,23,32,82,85,86,87,91,100,0]),([w18,w1,w5,w0,w4,w2],[1,2,9,16,18,19,20,22,23,25,32,42,82,84,85,87,93,0]),([w18,w1,w0,w4,w2],[2,5,9,11,13,16,19,20,23,25,36,80,82,85,0]),([w53,w1,w3,w5,w0,w4,w2],[5,9,16,19,20,25,28,32,42,82,84,85,87,90,91,93,101,106,0]),([w1,w3,w16,w5,w0,w4,w2],[5,9,10,11,16,17,19,20,22,25,33,42,82,87,91,93,98,106,0]),([w1,w3,w16,w0,w4,w2],[9,10,13,15,16,17,18,19,22,25,31,32,33,79,80,82,87,91,93,98,0]),([w87,w1,w3,w5,w0,w4,w2],[5,9,13,15,16,19,20,22,33,42,82,87,90,91,93,100,106,0]),([w1,w3,w5,w0,w6,w2],[2,5,9,16,19,20,23,25,31,33,36,46,82,83,86,87,91,108,0]),([w36,w1,w3,w5,w0,w4,w2],[6,9,15,18,19,20,33,82,84,86,87,90,91,93,0]),([w1,w3,w5,w0,w4,w2],[1,2,5,9,19,20,22,23,80,82,84,86,91,93,106,0]),([w1,w3,w0,w138,w4,w2],[1,2,11,17,20,25,82,83,84]),([w1,w3,w9,w0,w34,w4,w2],[1,5,9,10,11,16,17,20,23,27,47,63,82,83,92,93,98,101,0]),([w1,w3,w0,w72,w2],[1,2,9,13,16,19,20,21,22,23,25,36,82,83,0]),([w1,w3,w56,w0,w4,w2],[6,9,10,16,18,19,20,22,23,82,86,87,91,104,0]),([w1,w3,w91,w0,w4,w2],[1,5,6,9,10,13,15,16,20,21,22,23,80,82,83,100,101,0])]
noncomputable def s9_G7x4:=[([w3,w51,w0,w23,w4,w2],[1,2,3,4,5,6,7,8,9,10,11,16,17,79,80,81,82,83,84,0]),([w1,w3,w5,w0,w23,w4,w2],[1,2,3,9,16,17,22,23,25,40,82,83,84,85,91,106,0]),([w60,w1,w3,w5,w0,w4,w2],[17,19,20,22,25,82,84,85,86,87,91,0]),([w155,w1,w3,w0,w4,w2],[1,2,9,13,18,19,20,21,23,25,82,83,84,93,0]),([w24,w1,w3,w0,w20,w4,w2],[1,2,9,16,19,20,23,33,41,54,82,85,90,95,97,101,0]),([w1,w3,w0,w93,w20,w4,w2],[1,2,3,9,10,16,17,19,20,23,27,82,83,90,101,0]),([w1,w3,w441,w0,w4,w2],[1,2,11,15,16,17,18,19,20,23,25,41,82,83,84,87,0]),([w8,w1,w3,w0,w4,w165,w2],[2,5,6,9,11,15,16,20,22,25,80,82,83,84,100,101,0]),([w27,w1,w3,w0,w4,w2],[1,2,9,11,15,16,17,18,19,20,25,82,86,94,109,0]),([w1,w410,w3,w0,w4,w2],[1,2,6,11,20,22,23,27,82,84,94,109,0]),([w58,w1,w3,w0,w4,w2],[1,2,5,10,11,13,15,16,17,25,32,36,82,87,104,0]),([w36,w27,w1,w3,w0,w4,w2],[6,9,11,16,18,19,20,33,82,84,86,87,90,93,94,0]),([w28,w1,w3,w0,w4,w2],[9,10,11,15,17,18,19,20,21,25,33,82,83,87,93,94,0]),([w25,w1,w3,w0,w4,w2],[1,2,5,10,16,17,20,22,25,33,82,83,84,0]),([w187,w3,w0,w4,w2],[1,2,6,8,9,16,18,19,21,23,32,48,82,83,84,0]),([w1,w411,w3,w0,w4,w2],[2,5,6,11,20,22,27,82,83,84]),([w1,w3,w0,w6,w4,w17,w2],[1,9,10,11,13,18,20,23,25,31,33,36,56,83,84,85,86,87,90,98,101,0]),([w344,w1,w3,w0,w4,w2],[1,2,6,9,11,16,17,19,82,83,86]),([w1,w3,w55,w0,w4,w2],[1,2,5,9,16,22,23,31,32,45,79,84,86,91,93,0])]
noncomputable def s9_G7x5:=[([w105,w1,w3,w0,w4,w2],[1,2,5,6,10,11,16,17,20,21,27,41,82,83,87,97,0]),([w172,w1,w3,w0,w4,w2],[1,2,6,10,11,13,16,17,18,25,27,32,33,82,84,90,98,101,0]),([w1,w418,w3,w0,w4,w2],[1,2,9,11,17,20,21,25,82,84,89,113,0]),([w30,w1,w3,w0,w4,w2,w15],[2,5,9,11,20,80,82,90,92,101,113,0]),([w11,w1,w3,w0,w4,w2],[1,2,9,18,19,20,22,23,79,82,84,86,99,0]),([w1,w32,w3,w0,w4,w2],[1,2,13,20,21,22,27,31,82,83,85,0]),([w32,w3,w0,w4,w2],[1,2,6,9,13,18,20,21,22,23,27,30,82,84,0]),([w53,w11,w1,w3,w0,w4,w2],[1,6,17,18,22,28,65,82,84,85,87,90,0]),([w41,w1,w3,w0,w4,w2],[1,2,6,9,11,13,15,18,19,20,22,23,25,31,79,82,84,87,90,98,99,0]),([w219,w11,w1,w3,w0,w4,w2],[1,10,15,18,22,23,25,65,82,84,85,87,90,99,0]),([w11,w1,w3,w0,w6,w2],[1,2,5,9,10,21,23,27,31,33,36,41,80,83,84,85,86,87,90,99,0]),([w36,w11,w1,w3,w0,w4,w2],[2,10,15,18,23,33,82,84,86,87,90,99,0]),([w130,w1,w3,w0,w4,w2],[1,2,6,9,13,18,20,23,27,82,84,99,0]),([w156,w3,w0,w4,w2],[1,2,6,8,9,16,18,19,20,21,22,23,82,83,84,0]),([w1,w262,w3,w0,w4,w2],[2,5,6,11,20,22,82,83,84]),([w1,w3,w195,w0,w4,w2],[1,2,6,11,17,18,20,21,23,25,41,61,82,83,84,86,90,0]),([w1,w3,w123,w0,w4,w2],[1,5,9,13,16,19,20,21,22,23,31,82,83,84,100,101,0]),([w1,w3,w160,w0,w4,w2],[1,2,9,10,11,18,21,22,25,32,33,82,84,89,101,0])]
noncomputable def s9_G7x6:=[([w348,w1,w3,w0,w4,w2],[1,2,5,9,11,13,15,17,20,24,25,27,28,82,83,84,0]),([w350,w1,w3,w0,w4,w2],[2,11,13,20,21,23,25,27,31,82,84,85,0]),([w239,w1,w3,w0,w4,w2],[1,2,6,11,16,17,20,22,26,82,83,84]),([w1,w121,w3,w0,w4,w2],[1,2,6,13,20,21,22,23,27,34,82,83,84,85,99,0]),([w183,w1,w3,w0,w4,w2],[2,5,9,11,13,20,21,22,82,84,89,0]),([w1,w3,w447,w0,w4,w2],[1,2,5,11,13,20,21,22,45,82,84,92,96,0]),([w371,w1,w3,w0,w4,w2],[2,5,20,21,22,27,31,35,41,45,82,83,85,0]),([w1,w3,w266,w0,w4,w2],[1,2,5,10,21,22,25,31,32,82,85,0]),([w374,w1,w3,w0,w4,w2],[1,5,11,20,21,22,82,83,84]),([w254,w1,w3,w0,w4,w2],[2,5,11,13,20,21,22,82,84,92,96,0]),([w1,w3,w9,w0,w20,w4,w2],[1,3,5,9,10,11,16,17,19,20,21,23,27,54,82,84,92,93,98,0]),([w26,w1,w70,w3,w0,w4,w2],[1,10,11,13,17,18,19,23,32,41,53,82,85,87,88,90,93,0]),([w393,w1,w3,w0,w4,w2],[2,5,20,21,25,31,41,82,85]),([w26,w116,w1,w3,w0,w4,w2],[5,6,10,11,13,21,25,32,65,82,85,88,93,100,0]),([w11,w75,w3,w0,w4,w2],[1,2,9,11,18,19,20,21,22,23,25,65,84,99,0]),([w11,w1,w3,w5,w0,w4,w2],[9,18,19,20,22,27,32,82,84,85,86,87,90,93,106,0]),([w1,w3,w0,w6,w4,w102,w2],[1,2,13,20,23,25,27,31,33,82,83,84,110,0])]
noncomputable def s9_G7x7:=[([w324,w1,w3,w0,w4,w2],[2,11,15,16,17,18,20,24,25,82,84,94,109,0]),([w325,w1,w3,w0,w4,w2],[1,2,11,16,17,20,22,25,82,83,84]),([w1,w261,w3,w0,w4,w2],[1,2,11,13,18,19,20,23,25,82,84,93,94,109,0]),([w186,w1,w3,w0,w4,w2],[2,17,20,25,26,36,82,83,84,110]),([w27,w1,w3,w5,w0,w4,w2],[5,9,19,22,25,82,86,87,93,94,109,0]),([w26,w1,w3,w5,w0,w4,w2],[5,9,13,16,19,20,23,32,46,62,82,86,90,91,93,106,0]),([w25,w1,w3,w5,w0,w4,w2],[1,2,9,16,18,19,20,22,25,33,62,82,83,87,91,93,98,104,0]),([w1,w3,w9,w0,w4,w142,w2],[5,9,10,15,17,19,20,21,23,27,63,82,84,93,98,101,104,115,0]),([w25,w1,w3,w56,w0,w4,w2],[1,2,6,10,16,18,20,22,23,25,33,62,82,91,98,104,0])]
noncomputable def s9_G7x8:=[([w45,w1,w3,w0,w6,w4,w2],[2,9,10,11,25,27,31,33,41,82,83,84,87,93,110,0]),([w33,w30,w1,w3,w0,w4,w2],[2,5,9,11,19,20,23,28,32,57,82,84,89,93,98,101,0]),([w26,w8,w1,w3,w0,w4],[1,6,9,10,13,16,17,18,19,22,23,31,32,48,82,83,90,100,0]),([w33,w8,w1,w3,w0,w4,w2],[1,2,6,13,19,31,32,80,82,83,84,93,98,0]),([w80,w1,w3,w9,w0,w4,w2],[9,10,15,16,17,19,25,27,63,82,89,90,93,98,0])]
noncomputable def s9_G7x9:=[([w1,w42,w3,w0,w6,w4,w2],[1,2,3,11,13,18,19,20,24,25,33,82,83,84,85,86,93,98,100,0]),([w30,w1,w0,w20,w4,w2],[1,2,5,9,11,16,17,19,20,23,25,27,41,80,82,90,93,97,0]),([w19,w1,w0,w4,w21,w2],[1,2,6,9,13,18,19,21,23,24,25,27,59,82,84,93,97,0]),([w1,w3,w0,w4,w69,w2],[1,5,9,11,13,14,19,20,23,25,33,47,82,84,85,86,90,98,0]),([w1,w71,w3,w0,w6,w4,w2],[2,6,14,19,20,31,41,82,83,84,86,98,0]),([w1,w3,w0,w4,w73,w2,w15],[1,2,10,11,16,20,21,25,42,80,82,85,101,115,0]),([w36,w8,w1,w3,w0,w4],[1,6,9,10,11,15,16,18,19,20,21,22,23,33,83,84,100,101,0])]
noncomputable def s9_G7x10:=[([w24,w30,w1,w3,w0,w4,w2],[2,9,16,19,20,33,82,85,89,93,101,0]),([w30,w1,w3,w9,w0,w4,w2],[2,5,9,10,11,15,16,19,20,25,58,82,89,93,0]),([w1,w3,w0,w6,w4,w15],[1,2,9,10,13,20,22,23,25,27,31,33,36,83,84,101,110,0]),([w8,w1,w3,w0,w40,w4,w2],[2,5,6,9,11,16,19,22,27,80,82,83,100,101,0]),([w24,w8,w1,w3,w0,w4,w2],[2,5,6,9,10,16,19,20,25,26,64,82,83,84,93,98,101,0]),([w8,w1,w3,w9,w0,w4,w2],[2,6,9,10,15,16,18,19,20,80,82,83,84,90,93,98,0]),([w8,w1,w3,w0,w6,w4],[1,2,6,9,13,19,20,22,23,31,33,36,80,83,84,86,98,101,0])]
noncomputable def s9_G7x11:=[([w1,w3,w0,w206,w4,w2],[1,2,6,19,20,22,23,34,82,84,91,106,0]),([w60,w1,w3,w0,w6,w4,w2],[6,13,19,20,23,25,33,82,83,84,85,86,87,0]),([w128,w1,w3,w0,w20,w4,w2],[1,6,9,16,19,20,23,33,82,85,90,97,101,0]),([w186,w1,w3,w0,w6,w4,w2],[1,18,19,25,26,36,82,83,84,85,87,98,0]),([w1,w405,w3,w0,w4,w2],[2,5,10,11,20,25,82,83,85])]
noncomputable def s9_G7x12:=[([w3,w0,w23,w4,w63,w2],[2,8,9,17,18,23,25,27,30,34,40,82,83,84,0]),([w8,w1,w3,w0,w20,w4,w2],[1,2,5,9,11,16,20,27,80,82,83,90,101,0]),([w1,w407,w3,w0,w4,w2],[1,2,6,10,11,13,16,27,82,85]),([w1,w3,w12,w0,w4,w2],[1,2,3,5,9,16,17,19,21,23,25,48,82,83,84,85,86,93,0])]
noncomputable def s9_G7x13:=[([w1,w3,w0,w23,w6,w4,w2],[1,2,9,10,19,23,25,31,33,41,82,83,84,86,87,110,0]),([w1,w42,w3,w5,w0,w4,w2],[2,3,9,16,19,20,22,23,25,82,85,86,91,93,100,106,0]),([w36,w19,w1,w3,w0,w4,w2],[2,9,11,16,18,19,21,23,24,27,33,50,82,84,86,92,100,0]),([w1,w71,w3,w5,w0,w4,w2],[1,2,6,9,20,22,23,28,32,36,67,82,85,86,87,91,98,0]),([w1,w3,w5,w0,w13,w4,w2],[1,2,17,20,22,23,25,82,84,91,106,0]),([w3,w5,w0,w13,w4,w2],[9,16,17,18,19,20,22,23,25,32,42,82,84,87,93,106,0]),([w1,w3,w0,w13,w4,w2],[1,2,17,20,23,25,31,82,84,91,106,0]),([w3,w0,w13,w4,w2],[1,2,9,13,16,17,18,19,20,22,23,25,30,47,82,84,0]),([w1,w3,w5,w0,w7,w4,w2],[1,9,16,18,20,22,23,32,42,82,84,85,86,87,90,91,93,102,0]),([w1,w5,w0,w7,w4,w2],[9,16,18,19,20,21,22,23,25,32,42,80,87,93,97,102,0]),([w1,w3,w0,w7,w4,w2],[1,2,9,16,18,20,21,22,23,41,49,82,83,85,86,90,97,101,102,0]),([w1,w0,w7,w4,w2],[1,5,9,16,19,20,22,23,25,41,47,97,102,0]),([w27,w1,w3,w0,w6,w4,w2],[5,9,19,20,23,25,33,36,82,83,84,85,86,87,93,94,98,0]),([w25,w1,w3,w0,w4,w518,w2],[1,2,5,10,16,20,25,33,62,82,93,95,98,104,0]),([w25,w1,w3,w0,w6,w4,w2],[9,10,19,20,22,23,25,31,36,82,83,84,86,87,98,0]),([w58,w1,w3,w0,w6,w4,w2],[9,10,13,19,22,23,25,31,32,33,36,56,82,84,87,94,98,0])]
noncomputable def s9_G7x14:=[([w1,w3,w0,w4,w31],[2,5,10,19,20,22,23,25,36,41,47,82,86,110,0]),([w1,w3,w0,w61,w4,w2],[1,2,9,16,17,18,20,22,23,27,41,53,82,83,85,86,87,97,101,0]),([w26,w1,w3,w0,w4,w21,w2],[6,9,10,13,17,23,25,32,53,62,82,84,85,90,93,99,114,0]),([w25,w1,w3,w0,w4,w21,w2],[1,2,5,6,10,20,21,25,33,62,82,83,90,93,98,104,0]),([w11,w1,w3,w0,w6,w4,w2],[2,11,20,21,23,27,33,36,41,82,83,84,85,86,87,0]),([w41,w1,w3,w0,w6,w4,w2],[6,9,11,13,23,25,27,31,33,36,56,83,84,85,87,90,98,101,0])]
noncomputable def s9_G7x15:=[([w1,w3,w0,w512,w4,w2],[1,2,5,6,9,11,13,16,17,20,22,24,25,27,82,83,84,0]),([w38,w3,w0,w4,w63,w2],[1,2,6,18,20,22,23,30,34,35,82,83,84,0]),([w45,w1,w3,w5,w0,w4,w2],[9,19,22,23,27,82,84,86,91,93,106,0]),([w120,w1,w3,w5,w0,w4,w2],[1,2,3,6,23,48,82,84,91,106,0]),([w59,w1,w3,w0,w4,w2],[1,5,9,11,15,16,17,19,25,82,83,86,0]),([w11,w1,w3,w5,w0,w2],[1,2,5,9,16,20,21,22,27,29,32,46,47,80,82,84,85,86,87,0]),([w149,w1,w3,w0,w4,w2],[1,9,10,16,17,19,22,25,33,82,83,84,0]),([w1,w3,w0,w4,w102,w2],[1,2,6,20,27,82,83,84,110])]
noncomputable def s9_G7x16:=[([w27,w1,w3,w5,w0,w2],[1,2,9,11,16,17,18,19,20,21,22,25,32,82,86,87,0])]
noncomputable def s9_G7x17:=[([w1,w3,w51,w0,w6,w4,w2],[1,2,6,11,13,19,20,23,31,33,82,83,84,85,0]),([w38,w120,w3,w0,w4,w2],[2,5,11,17,20,21,82,83,84]),([w38,w1,w3,w0,w6,w4,w2],[2,5,6,13,19,20,23,31,33,82,83,84,85,86,87,0]),([w1,w3,w0,w212,w4,w2],[1,2,6,19,20,23,36,82,83,84,110,0]),([w26,w19,w1,w3,w0,w4,w2],[5,9,10,11,13,16,19,21,23,27,50,82,85,92,93,100,0]),([w1,w3,w445,w0,w4,w2],[1,2,10,11,16,17,18,25,28,32,33,82,84,89,98,0]),([w1,w3,w0,w101,w4,w2],[1,2,9,10,13,18,19,20,22,23,25,31,82,83,84,87,101,0]),([w1,w3,w0,w140,w4,w2],[1,2,18,19,20,23,25,36,82,83,84,0]),([w1,w3,w5,w0,w6,w4,w2],[5,9,11,19,20,23,25,33,36,82,83,84,85,86,87,91,93,98,0]),([w1,w403,w3,w0,w4,w2],[1,2,10,16,25,31,41,82,85]),([w1,w3,w0,w4,w68,w2],[1,2,5,9,13,16,19,20,25,31,33,82,84,85,86,95,98,0]),([w1,w3,w0,w72,w4,w2],[1,2,9,13,19,20,22,23,25,36,82,83,86,87,112,0]),([w1,w3,w0,w62,w4,w2],[6,9,13,17,18,19,20,31,33,82,83,87,93,0]),([w1,w3,w16,w0,w6,w4,w2],[9,10,13,19,23,25,31,32,33,36,56,82,83,84,87,91,93,98,0]),([w1,w3,w0,w6,w4,w2],[1,2,5,9,10,11,19,20,23,25,33,36,41,82,83,84,86,87,0])]
noncomputable def s9_G7x18:=[([w45,w3,w0,w23,w4,w2],[2,5,10,11,16,17,22,25,27,82,83,84,0]),([w120,w3,w0,w23,w4,w2],[2,3,5,16,17,23,25,82,83,84]),([w60,w1,w3,w5,w0,w2],[1,2,9,16,17,19,20,22,25,31,42,47,82,86,87,91,106,0]),([w1,w3,w5,w0,w4,w2,w170],[2,5,6,20,23,45,48,82,84,86,87,91,106,0]),([w1,w3,w0,w46,w4,w2],[1,2,9,13,18,20,23,27,80,82,83,84,86,0]),([w1,w70,w3,w0,w6,w4,w2],[2,15,20,23,27,33,36,41,82,83,84,85,86,87,98,0]),([w1,w3,w0,w6,w21,w2],[1,2,5,6,9,11,13,15,20,21,23,25,31,33,36,83,84,85,86,90,0]),([w1,w193,w3,w0,w6,w4,w2],[6,9,15,23,25,27,33,36,41,82,84,87,98,0]),([w1,w3,w0,w4,w17,w2],[1,2,9,10,11,18,20,22,23,25,47,82,83,84,85,86,90,101,0]),([w64,w1,w3,w0,w6,w4,w2],[1,11,13,18,20,23,25,33,82,83,84,85,86,98,100,0])]
noncomputable def s9_G7x19:=[([w1,w3,w48,w0,w4,w2],[1,2,10,11,16,25,41,82,85]),([w3,w48,w0,w4,w2],[2,5,9,10,16,18,19,23,25,31,41,80,82,85,0]),([w19,w1,w3,w5,w0,w4,w2],[1,2,9,16,18,19,20,22,23,27,50,82,85,86,91,100,0]),([w314,w30,w1,w3,w0,w4,w2],[9,16,22,33,82,85,90,93,97,0]),([w30,w8,w1,w3,w0,w4,w2],[5,9,11,16,19,20,80,82,89,90,101,0]),([w1,w3,w451,w0,w4,w2],[1,2,6,11,20,41,82,83,85]),([w143,w1,w3,w5,w0,w4,w2],[1,2,5,17,20,22,23,25,27,28,71,82,84,86,87,91,0]),([w24,w1,w3,w9,w0,w4,w2],[2,5,9,10,16,17,20,23,27,54,69,77,82,83,84,93,95,98,101,0])]
noncomputable def s9_G7x20:=[([w253,w1,w3,w0,w4,w2],[2,9,11,16,17,21,22,27,82,83,84]),([w1,w3,w0,w4,w527],[5,6,9,16,20,21,22,23,27,80,83,86]),([w1,w3,w0,w515,w2],[6,9,11,14,16,20,22,23,27,80,83,86]),([w394,w1,w3,w0,w4,w2],[2,9,10,11,13,21,27,42,82,85])]
noncomputable def s9_G7x21:=[([w36,w1,w42,w3,w0,w4,w2],[2,3,6,9,11,16,18,19,21,23,24,25,33,82,84,89,93,100,0]),([w1,w3,w0,w20,w4,w2,w218],[2,5,11,15,16,17,19,20,22,23,56,82,84,90,92,0]),([w1,w3,w0,w213,w2],[1,5,9,11,16,17,19,24,25,41,80,82,85,86,0]),([w1,w3,w0,w4,w169],[1,9,10,16,17,18,19,25,31,32,33,80,82,83,84,0]),([w1,w3,w0,w4,w111],[2,5,9,11,13,16,17,19,20,25,80,82,85,86,0]),([w8,w1,w3,w0,w4,w73,w2],[1,2,6,10,11,13,15,16,20,21,25,42,82,83,85,98,101,0])]
noncomputable def s9_G7x22:=[([w80,w30,w1,w3,w0,w4,w2],[9,10,11,15,16,19,22,50,82,83,90,93,0]),([w30,w1,w3,w0,w4,w2,w218],[2,5,9,11,15,19,20,22,23,28,56,82,84,90,93,0]),([w24,w1,w3,w0,w4,w2,w15],[2,9,10,16,25,27,64,82,84,85,91,93,95,101,0]),([w80,w8,w1,w3,w0,w4,w2],[1,2,9,10,15,16,19,71,82,89,90,93,98,100,101,0]),([w114,w8,w1,w3,w0,w4,w2],[1,9,11,15,20,25,26,82,84,90,93,98,101,0]),([w25,w1,w3,w9,w0,w4],[1,2,9,10,16,20,21,22,23,25,27,33,82,83,93])]
noncomputable def s9_G7x23:=[([w26,w1,w42,w3,w0,w4,w2],[2,5,9,10,11,16,19,21,25,51,82,85,89,93,100,0]),([w1,w3,w0,w44,w4],[2,5,6,9,13,16,18,20,23,27,31,80,82,85,0]),([w1,w39,w3,w0,w4,w2],[6,9,10,11,13,16,18,19,21,22,23,80,82,83,84,93,100,116,0]),([w146,w1,w3,w9,w0,w4,w2],[2,5,9,10,15,16,17,20,22,23,27,31,63,82,84,93,95,98,101,0]),([w33,w1,w3,w9,w0,w4,w2],[5,9,10,11,20,22,23,27,82,83,84,93,98,101,0])]
noncomputable def s9_G7x24:=[([w145,w1,w3,w0,w20,w4,w2],[1,3,5,11,13,16,17,19,20,23,25,41,82,84,90,92,0]),([w1,w3,w12,w4,w2],[1,2,5,13,16,20,22,23,25,47,84,85,86,0]),([w1,w3,w9,w0,w4,w21,w2],[2,5,6,9,10,17,20,21,23,25,53,63,82,83,85,90,93,98,0]),([w11,w1,w3,w0,w4,w2,w15],[2,10,20,22,25,47,80,82,84,85,90,99,0]),([w27,w1,w3,w0,w4,w2,w15],[1,2,9,11,18,20,22,25,27,64,82,84,87,91,94,109,0]),([w8,w1,w3,w9,w0,w4],[1,2,6,9,10,15,16,17,18,19,20,21,22,23,72,80,82,83,98,0]),([w1,w3,w9,w0,w6,w4,w2],[2,9,10,20,25,27,31,33,36,82,83,84,86,87,93,98,0])]
noncomputable def s9_G7x25:=[([w8,w1,w3,w51,w0,w4,w2],[1,2,6,11,13,15,20,22,24,82,83,84,85]),([w1,w3,w9,w0,w4,w63,w2],[1,10,15,17,19,20,27,31,82,83,93,0]),([w1,w42,w3,w5,w4,w2],[1,2,13,16,18,19,20,22,23,24,25,32,49,82,84,85,86,93,0]),([w30,w1,w3,w5,w0,w4,w2],[2,5,9,16,19,20,22,23,25,50,82,84,89,93,113,0]),([w8,w1,w3,w5,w0,w4,w2],[1,2,6,9,16,18,19,20,22,32,42,71,80,82,83,84,86,87,91,93,98,100,101,0]),([w1,w3,w5,w0,w73,w2],[1,2,5,9,11,16,20,21,22,23,27,42,46,82,84,93,0])]
noncomputable def s9_G7x26:=[([w8,w1,w65,w3,w0,w4,w2],[2,5,6,9,11,15,16,20,22,27,71,83,84,100,101,0]),([w320,w1,w3,w0,w2],[1,2,5,9,10,11,16,17,19,21,22,32,82,83,86]),([w14,w1,w3,w0,w6,w4,w2],[1,2,5,9,13,19,23,25,31,33,36,41,56,82,84,86,87,93,95,98,0])]
noncomputable def s9_G7x27:=[([w45,w1,w3,w5,w4,w2],[1,2,6,9,10,18,20,22,23,27,41,82,84,86,91,93,106,0]),([w1,w3,w0,w4,w31,w2],[2,5,10,11,19,20,25,36,41,47,82,83,86,98,0]),([w8,w60,w1,w3,w0,w4,w2],[2,6,13,15,18,20,31,80,82,83,84,85,0]),([w1,w3,w0,w61,w20,w4,w2],[1,2,3,5,9,16,19,20,23,82,84,90,101,0]),([w59,w1,w3,w4,w2],[1,5,11,13,17,19,20,21,22,25,82,85,86,0]),([w1,w3,w0,w4,w21,w2,w96],[1,2,5,6,9,10,13,17,25,32,33,63,82,90,112,0]),([w1,w3,w5,w0,w4,w2,w15],[1,2,9,16,18,20,22,25,27,42,67,80,82,84,86,87,91,93,101,106,0]),([w8,w1,w262,w3,w0,w4,w2],[2,5,11,20,21,22,82,83,84,100])]
noncomputable def s9_G7x28:=[([w8,w1,w3,w0,w23,w4,w2],[1,2,3,6,10,11,13,16,22,80,82,83,84,90,100,0]),([w1,w42,w0,w20,w4,w2],[1,2,3,9,11,16,17,18,19,20,21,23,25,27,51,82,84,97,0]),([w30,w11,w1,w3,w0,w4,w2],[1,6,9,19,20,23,82,85,90,101,113,0]),([w1,w3,w0,w6,w4,w37,w2],[1,2,5,9,13,19,23,25,31,33,36,41,56,82,83,84,86,87,98,112,115,118,0])]
noncomputable def s9_G7x29:=[([w27,w1,w3,w23,w4,w2],[1,2,9,10,11,15,16,17,20,25,32,82,83,84,86,109]),([w60,w1,w3,w9,w0,w4,w2],[2,10,17,20,23,24,25,27,31,47,82,83,85,87,93,0]),([w19,w1,w3,w5,w4,w2],[1,2,13,16,18,19,20,22,23,24,27,32,41,59,82,84,85,86,0]),([w27,w1,w3,w0,w66,w4,w2],[2,5,9,10,11,15,20,27,64,82,93,94,0]),([w1,w3,w0,w279,w4,w2],[1,2,6,9,10,16,19,22,23,82,83,84,0]),([w1,w3,w54,w0,w4,w2],[5,6,9,10,15,16,17,19,21,33,54,83,84,93,0]),([w1,w3,w0,w282,w4,w2],[1,2,5,9,11,15,16,17,27,32,82,83,86,0])]
noncomputable def s9_G7x30:=[([w1,w3,w0,w44,w4,w2],[2,5,6,9,11,13,16,18,20,27,80,82,83,85,98,100,0]),([w1,w3,w0,w164,w4,w2],[1,2,5,9,10,11,16,21,23,27,41,54,82,83,97,0]),([w1,w3,w0,w209,w4,w2],[1,2,6,9,11,16,17,18,23,27,32,82,84,92,0]),([w1,w3,w469,w0,w4,w2],[1,2,6,9,16,17,20,23,27,82,83,84,0])]
noncomputable def s9_G7x31:=[([w27,w45,w1,w3,w4,w2],[2,9,10,11,16,20,21,24,27,32,41,82,84,109]),([w11,w1,w3,w9,w0,w4,w2],[1,9,10,17,18,19,20,21,23,27,63,65,82,83,84,87,90,93,98,99,0]),([w26,w24,w1,w3,w0,w4,w2],[5,9,10,13,16,19,23,32,41,64,70,82,84,85,90,93,95,101,0]),([w1,w3,w9,w0,w4,w96],[2,10,16,17,21,22,23,27,33,69,72,82,83,93,0]),([w26,w25,w1,w3,w0,w4],[10,16,17,19,22,23,25,33,62,70,82,83,0])]
noncomputable def s9_G7x32:=[([w334,w1,w3,w0,w4,w2],[2,5,6,9,10,11,16,23,24,26,27,82,83,85,86,0]),([w27,w1,w3,w9,w0,w4,w2],[2,5,9,10,11,15,16,20,27,32,77,82,93,0]),([w28,w1,w3,w9,w0,w4,w2],[2,5,9,10,15,17,20,21,23,27,33,63,82,84,93,94,98,0]),([w25,w1,w3,w9,w0,w4,w2],[1,2,10,15,16,20,25,27,82,83,93,98,104,0])]
noncomputable def s9_G7x33:=[([w1,w70,w3,w9,w0,w4,w2],[1,2,9,10,11,15,16,18,20,21,23,27,53,54,82,83,84,87,88,93,98,0]),([w116,w1,w3,w9,w0,w4,w2],[2,5,6,9,10,11,13,15,16,20,21,25,65,82,83,93,98,0]),([w1,w3,w194,w0,w4,w2],[1,2,9,10,11,17,18,21,22,27,28,32,82,84,98,99,0]),([w1,w3,w99,w0,w4,w2],[2,5,9,10,16,21,22,23,27,31,82,83,84,93,0])]
noncomputable def s9_G7x34:=[([w1,w3,w51,w9,w0,w4,w2],[1,2,6,10,11,17,20,21,23,24,82,83,85,93,0]),([w38,w1,w3,w9,w0,w4,w2],[2,5,6,10,11,17,20,21,23,82,83,84,93,0]),([w1,w3,w5,w23,w4,w2],[1,2,9,10,16,17,20,22,23,25,41,82,84,85,86,91,106,0]),([w1,w3,w0,w83,w4,w2],[2,5,6,9,16,17,18,20,21,27,31,82,83,84,98,0]),([w1,w3,w0,w492,w4,w2],[1,2,9,10,11,15,16,19,23,24,25,26,42,82,83,85,0]),([w1,w3,w5,w9,w0,w4,w2],[2,5,9,10,16,17,20,23,27,42,63,82,83,86,91,93,98,0]),([w1,w3,w16,w9,w0,w4,w2],[2,5,9,10,15,16,17,20,23,27,31,33,63,82,83,84,91,93,98,0]),([w1,w3,w9,w0,w4,w2],[5,9,10,16,19,20,21,23,27,31,82,83,84,93,0]),([w1,w3,w201,w0,w4,w2],[1,2,5,9,15,16,20,21,22,23,27,83,84,86,93,0])]
noncomputable def s9_G7x35:=[([w1,w3,w448,w0,w4,w2],[1,2,5,6,8,9,10,11,16,19,22,23,24,25,26,80,82,85]),([w1,w3,w269,w0,w4,w2],[2,5,13,14,16,17,19,20,21,31,82,83,85,0]),([w1,w76,w3,w0,w4,w2],[1,2,10,16,18,20,21,22,25,31,82,83,84,105,0]),([w399,w1,w3,w0,w4,w2],[1,2,6,9,10,16,23,24,26,27,31,82,85]),([w27,w1,w42,w3,w4,w2],[1,2,10,11,13,16,19,20,21,25,32,41,82,85,0]),([w1,w3,w0,w93,w4,w2],[1,6,9,10,15,16,17,23,27,32,36,82,83,86,90,92,98,0]),([w19,w27,w1,w3,w4,w2],[1,2,10,11,13,16,18,19,20,21,27,32,61,82,85,86]),([w153,w1,w3,w0,w4,w2],[1,2,6,9,11,16,17,18,23,27,41,54,82,83,84,0]),([w1,w3,w0,w4,w111,w2],[5,9,11,13,16,19,20,25,80,82,85,86,98,100,0]),([w1,w3,w0,w485,w4,w2],[1,2,9,10,11,13,16,20,21,23,27,46,80,82,83,85,0]),([w1,w3,w0,w40,w4,w2],[1,2,6,9,10,11,13,16,18,22,27,33,72,80,82,83,86,100,0]),([w10,w1,w3,w0,w4,w2],[1,2,5,6,9,10,16,17,22,27,28,31,32,48,82,86,91,98,104,0]),([w24,w1,w3,w0,w6,w2],[5,9,13,15,16,19,20,23,25,31,33,36,54,82,84,85,86,95,0]),([w14,w1,w3,w0,w4,w2],[9,10,13,16,17,18,19,25,31,33,41,83,84,86,93,95,0])]
noncomputable def s9_G7x36:=[([w1,w190,w3,w0,w4,w2],[1,2,9,11,16,17,18,19,20,23,25,82,84,89,0]),([w1,w89,w3,w0,w4,w2],[2,5,6,9,10,13,16,18,19,20,31,80,82,83,84,98,100,0]),([w1,w3,w470,w0,w4,w2],[1,2,6,9,16,17,19,20,23,82,83,84,0]),([w98,w1,w3,w0,w4,w2],[2,6,9,11,13,14,16,18,19,20,22,80,82,84,88,98,100,0]),([w1,w3,w0,w66,w4,w2],[9,10,11,17,18,19,21,27,32,82,83,93,94,98,0])]
noncomputable def s9_G7x37:=[([w1,w3,w5,w0,w20,w4,w2],[1,3,9,16,17,18,19,20,22,23,27,32,82,84,87,90,91,93,96,0]),([w36,w1,w3,w0,w20,w4,w2],[1,2,3,9,11,15,16,18,19,20,23,33,54,57,82,84,87,90,92,97,0]),([w1,w3,w0,w20,w4,w2],[1,2,3,5,11,16,17,19,20,21,22,23,41,82,84,92,96,97,0]),([w80,w1,w3,w0,w4,w2],[6,9,10,11,13,15,16,18,19,22,23,27,32,82,84,89,90,93,98,0]),([w239,w8,w1,w3,w0,w4,w2],[1,2,16,26,82,83,84,85,90,98]),([w244,w1,w3,w0,w4,w2],[1,2,5,6,9,11,20,21,22,41,82,83,85,0]),([w375,w1,w3,w0,w4,w2],[1,2,5,6,13,20,21,22,33,82,83,84,0])]
noncomputable def s9_G7x38:=[([w8,w45,w1,w3,w0,w4,w2],[2,6,9,10,11,13,16,22,45,82,83,84,90,100,0]),([w45,w1,w3,w9,w0,w4,w2],[9,10,11,15,16,17,19,27,82,83,93,0]),([w116,w1,w0,w20,w4,w2],[1,2,5,6,10,11,16,19,20,21,23,25,27,41,82,97]),([w1,w3,w0,w476,w4,w2],[1,5,9,11,16,19,20,23,25,32,82,83,86,0]),([w1,w3,w0,w471,w4,w2],[1,9,16,17,19,20,23,25,82,83,84,0])]
noncomputable def s9_G7x39:=[([w1,w3,w0,w20,w4,w21,w2],[1,6,9,19,20,23,82,85,90,101,0]),([w1,w0,w20,w4,w21,w2],[1,3,5,6,9,19,20,21,23,25,27,41,53,82,85,90,93,97,0]),([w309,w30,w1,w3,w0,w4,w2],[9,11,13,16,22,27,50,82,90,93,113,0]),([w1,w3,w461,w0,w4,w2],[1,2,5,9,11,16,19,20,23,25,32,80,82,83,86,0]),([w11,w8,w1,w3,w0,w4,w2],[1,6,9,13,18,20,22,27,80,82,83,84,90,0]),([w172,w8,w1,w3,w0,w4,w2],[1,9,10,13,16,27,82,90,98,101,0]),([w41,w8,w1,w3,w0,w4,w2],[1,2,9,11,13,15,20,27,31,45,71,82,83,84,85,90,98,101,0]),([w1,w3,w158,w0,w4,w2],[1,2,9,16,18,19,20,21,22,23,27,82,83,84,90,0])]
noncomputable def s9_G7x40:=[([w1,w3,w9,w0,w23,w4,w2],[2,10,16,17,21,23,25,27,82,83,84,93,0]),([w1,w3,w0,w83,w23,w4,w2],[2,5,11,16,17,21,25,27,82,83,84]),([w1,w3,w0,w20,w6,w4,w2],[1,2,3,5,9,19,20,23,27,31,33,36,41,56,82,84,85,86,87,90,92,97,98,101,0]),([w26,w30,w1,w3,w0,w4,w2],[2,5,9,11,13,16,19,20,50,82,89,90,93,113,0]),([w27,w8,w1,w3,w0,w4,w2],[1,2,6,9,11,15,16,18,19,20,21,22,32,64,82,83,84,87,94,98,100,0]),([w25,w8,w1,w3,w0,w4,w2],[1,2,6,10,16,20,80,82,83,84,98,104,0])]
noncomputable def s9_G7x41:=[([w30,w1,w3,w0,w6,w4,w2],[1,2,9,18,19,20,23,25,31,33,36,41,50,56,82,84,85,86,87,89,90,93,98,101,0]),([w1,w3,w9,w0,w4,w15],[1,2,9,10,16,17,18,20,21,23,25,27,31,48,82,83,0]),([w8,w1,w3,w0,w6,w4,w2],[1,2,6,9,13,19,20,31,36,80,82,83,84,86,87,90,98,0]),([w253,w1,w3,w9,w0,w4,w2],[8,9,11,16,17,19,21,27,82,83,93,0]),([w1,w263,w3,w9,w0,w4,w2],[9,13,16,19,21,25,27,82,83,93,98,0])]
noncomputable def s9_G7x42:=[([w1,w42,w3,w9,w0,w4,w2],[2,3,5,9,10,11,13,16,19,20,21,25,82,83,93,98,0]),([w30,w1,w3,w0,w4,w21,w2],[1,2,9,20,23,82,85,90,97,101,0]),([w8,w1,w3,w0,w4,w21,w2],[1,2,9,13,18,20,22,25,80,82,83,84,90,93,0]),([w1,w71,w3,w9,w0,w4,w2],[2,6,10,14,20,21,82,83,84,93,98,0])]
noncomputable def s9_G7x43:=[([w88,w1,w3,w0,w4,w2],[2,5,9,11,13,16,19,20,25,36,80,82,85,98,100,0]),([w11,w1,w3,w0,w20,w4,w2],[1,2,9,20,23,82,85,90,96,97,101,0]),([w19,w30,w1,w0,w4,w2],[1,2,9,11,16,17,18,19,20,23,25,27,50,58,82,84,0]),([w182,w1,w3,w0,w4,w2],[1,2,9,11,16,17,18,19,23,25,32,82,84,89,0]),([w1,w3,w9,w0,w138,w4,w2],[2,10,11,17,20,21,23,25,27,82,83,84,93,0]),([w1,w3,w0,w34,w4,w2],[1,2,9,10,11,16,17,18,21,22,23,27,32,82,83,84,90,92,101,0]),([w1,w3,w92,w0,w4,w2],[1,2,5,9,11,17,20,22,27,47,79,82,84,99,0])]
noncomputable def s9_G7x44:=[([w8,w1,w3,w0,w4,w63,w2],[1,2,6,13,15,20,22,31,45,82,83,84,101,0]),([w30,w1,w3,w0,w4,w2],[1,2,9,11,16,17,18,19,20,23,25,80,82,84,89,0]),([w26,w1,w3,w0,w20,w4,w2],[1,11,13,16,17,19,20,23,32,41,51,82,84,90,92,93,96,0]),([w53,w30,w1,w3,w0,w4,w2],[9,16,19,22,23,28,50,82,84,90,93,113,0]),([w36,w30,w1,w3,w0,w4,w2],[2,6,9,11,15,16,18,19,20,23,33,50,54,57,82,84,87,89,90,93,0]),([w8,w1,w3,w0,w4,w2],[1,2,5,6,9,13,16,19,20,31,80,82,83,84,100,101,0]),([w376,w1,w3,w0,w4,w2],[1,2,5,15,16,17,19,20,21,22,56,82,83,84,0])]
noncomputable def s9_G7x45:=[([w1,w188,w3,w0,w4,w2],[1,2,5,6,9,17,20,27,31,41,82,83,85,0]),([w19,w1,w3,w9,w0,w4,w2],[1,9,10,11,16,18,19,20,21,23,27,58,82,83,84,93,98,100,0])]
noncomputable def s9_G7x46:=[([w341,w1,w3,w0,w4,w2],[2,9,11,16,18,20,23,27,82,86,94,109,0]),([w24,w60,w1,w3,w0,w2],[2,10,11,18,19,20,25,31,41,82,83,84,85]),([w343,w1,w3,w0,w4,w2],[1,2,6,9,16,19,20,22,23,82,83,84,0]),([w10,w1,w3,w5,w0,w4,w2],[1,2,6,9,11,16,18,20,22,27,28,32,42,48,82,86,87,91,93,98,104,0]),([w33,w1,w3,w5,w0,w2],[1,2,5,9,11,15,16,20,22,23,27,29,30,32,82,84,86,91,93,0]),([w27,w1,w3,w0,w4,w2,w528],[5,9,11,13,16,19,20,64,82,93,94,0]),([w117,w1,w3,w9,w0,w4,w2],[1,5,9,10,11,16,20,21,23,27,82,83,85,93,98,100,0]),([w1,w3,w0,w4,w37,w2],[1,2,5,9,10,11,13,21,23,27,46,82,83,86,112,115,0])]
noncomputable def s9_G7x47:=[([w1,w3,w0,w136,w4,w2],[1,2,6,9,11,16,17,20,23,27,82,84,92,96,0]),([w45,w1,w76,w3,w0,w4,w2],[2,10,11,16,25,82,83,84,105,0]),([w1,w3,w463,w0,w4,w2],[1,2,19,20,22,23,31,40,82,86,91,106,0]),([w1,w3,w0,w4,w21,w2,w15],[1,6,10,18,20,22,80,82,84,85,90,93,99,0]),([w24,w11,w1,w3,w0,w2],[1,2,5,6,9,13,16,17,20,21,22,27,33,54,82,84,0]),([w1,w3,w5,w0,w4,w2,w96],[1,2,5,6,9,16,17,19,20,22,33,63,82,86,87,91,112,0]),([w24,w27,w1,w3,w0,w2],[9,11,15,16,17,18,19,20,25,64,77,82,86,0]),([w33,w25,w1,w3,w0,w4,w2],[1,5,9,10,11,17,20,25,27,33,82,83,84,98,101,104,0])]
noncomputable def s9_G7x48:=[([w1,w265,w3,w0,w4,w2],[1,2,5,9,10,13,16,20,22,23,27,47,82,83,84,93,0]),([w11,w1,w3,w0,w4,w2,w96],[2,5,6,10,13,17,22,28,32,33,63,82,84,87,90,99,0]),([w33,w11,w1,w3,w0,w2],[1,2,5,6,9,10,11,15,17,21,22,23,27,30,32,84,99,0]),([w8,w1,w39,w3,w0,w4,w2],[2,5,6,9,11,13,15,16,19,22,71,82,83,93,100,101,116,0]),([w1,w3,w5,w0,w4,w2,w35],[1,2,6,9,16,18,19,20,22,28,42,82,86,87,90,91,93,94,100,112,0]),([w26,w1,w3,w0,w4,w73,w2],[1,2,5,10,11,13,16,19,23,32,46,82,85,93,115,0]),([w1,w3,w0,w4,w85,w2],[1,2,5,9,10,11,20,21,23,27,41,82,83,85,86,98,115,0]),([w24,w25,w1,w3,w0,w4,w2],[1,5,9,10,16,19,20,25,33,70,82,93,95,98,104,0])]
noncomputable def s9_D7:=(BN (BN (BN (BN (BN (BN (BL s9_G7x0) (BL s9_G7x1)) (BN (BL s9_G7x2) (BL s9_G7x3))) (BN (BN (BL s9_G7x4) (BL s9_G7x5)) (BN (BL s9_G7x6) (BL s9_G7x7)))) (BN (BL s9_G7x8) (BN (BL s9_G7x9) (BL s9_G7x10)))) (BN (BN (BN (BN (BL s9_G7x11) (BL s9_G7x12)) (BN (BL s9_G7x13) (BL s9_G7x14))) (BN (BN (BL s9_G7x15) (BL s9_G7x16)) (BN (BL s9_G7x17) (BL s9_G7x18)))) (BN (BN (BL s9_G7x19) (BN (BL s9_G7x20) (BL s9_G7x21))) (BN (BL s9_G7x22) (BL s9_G7x23))))) (BN (BN (BN (BN (BL s9_G7x24) (BN (BL s9_G7x25) (BL s9_G7x26))) (BN (BL s9_G7x27) (BL s9_G7x28))) (BN (BN (BN (BL s9_G7x29) (BL s9_G7x30)) (BN (BL s9_G7x31) (BL s9_G7x32))) (BN (BN (BL s9_G7x33) (BL s9_G7x34)) (BN (BL s9_G7x35) (BL s9_G7x36))))) (BN (BN (BN (BN (BL s9_G7x37) (BL s9_G7x38)) (BN (BL s9_G7x39) (BL s9_G7x40))) (BN (BN (BL s9_G7x41) (BL s9_G7x42)) (BN (BL s9_G7x43) (BL s9_G7x44)))) (BN (BN (BN (BL s9_G7x45) (BL s9_G7x46)) (BL s9_G7x47)) (BL s9_G7x48)))))
set_option maxHeartbeats 0 in theorem s9_C7x0 : K true s9_T s9_t 6 s9_D6 s9_G7x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C7x1 : K true s9_T s9_t 6 s9_D6 s9_G7x1 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C7x2 : K true s9_T s9_t 6 s9_D6 s9_G7x2 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C7x3 : K true s9_T s9_t 6 s9_D6 s9_G7x3 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C7x4 : K true s9_T s9_t 6 s9_D6 s9_G7x4 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C7x5 : K true s9_T s9_t 6 s9_D6 s9_G7x5 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C7x6 : K true s9_T s9_t 6 s9_D6 s9_G7x6 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C7x7 : K true s9_T s9_t 6 s9_D6 s9_G7x7 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C7x8 : K true s9_T s9_t 6 s9_D6 s9_G7x8 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C7x9 : K true s9_T s9_t 6 s9_D6 s9_G7x9 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C7x10 : K true s9_T s9_t 6 s9_D6 s9_G7x10 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C7x11 : K true s9_T s9_t 6 s9_D6 s9_G7x11 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C7x12 : K true s9_T s9_t 6 s9_D6 s9_G7x12 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C7x13 : K true s9_T s9_t 6 s9_D6 s9_G7x13 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C7x14 : K true s9_T s9_t 6 s9_D6 s9_G7x14 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C7x15 : K true s9_T s9_t 6 s9_D6 s9_G7x15 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C7x16 : K true s9_T s9_t 6 s9_D6 s9_G7x16 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C7x17 : K true s9_T s9_t 6 s9_D6 s9_G7x17 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C7x18 : K true s9_T s9_t 6 s9_D6 s9_G7x18 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C7x19 : K true s9_T s9_t 6 s9_D6 s9_G7x19 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C7x20 : K true s9_T s9_t 6 s9_D6 s9_G7x20 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C7x21 : K true s9_T s9_t 6 s9_D6 s9_G7x21 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C7x22 : K true s9_T s9_t 6 s9_D6 s9_G7x22 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C7x23 : K true s9_T s9_t 6 s9_D6 s9_G7x23 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C7x24 : K true s9_T s9_t 6 s9_D6 s9_G7x24 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C7x25 : K true s9_T s9_t 6 s9_D6 s9_G7x25 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C7x26 : K true s9_T s9_t 6 s9_D6 s9_G7x26 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C7x27 : K true s9_T s9_t 6 s9_D6 s9_G7x27 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C7x28 : K true s9_T s9_t 6 s9_D6 s9_G7x28 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C7x29 : K true s9_T s9_t 6 s9_D6 s9_G7x29 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C7x30 : K true s9_T s9_t 6 s9_D6 s9_G7x30 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C7x31 : K true s9_T s9_t 6 s9_D6 s9_G7x31 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C7x32 : K true s9_T s9_t 6 s9_D6 s9_G7x32 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C7x33 : K true s9_T s9_t 6 s9_D6 s9_G7x33 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C7x34 : K true s9_T s9_t 6 s9_D6 s9_G7x34 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C7x35 : K true s9_T s9_t 6 s9_D6 s9_G7x35 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C7x36 : K true s9_T s9_t 6 s9_D6 s9_G7x36 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C7x37 : K true s9_T s9_t 6 s9_D6 s9_G7x37 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C7x38 : K true s9_T s9_t 6 s9_D6 s9_G7x38 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C7x39 : K true s9_T s9_t 6 s9_D6 s9_G7x39 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C7x40 : K true s9_T s9_t 6 s9_D6 s9_G7x40 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C7x41 : K true s9_T s9_t 6 s9_D6 s9_G7x41 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C7x42 : K true s9_T s9_t 6 s9_D6 s9_G7x42 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C7x43 : K true s9_T s9_t 6 s9_D6 s9_G7x43 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C7x44 : K true s9_T s9_t 6 s9_D6 s9_G7x44 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C7x45 : K true s9_T s9_t 6 s9_D6 s9_G7x45 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C7x46 : K true s9_T s9_t 6 s9_D6 s9_G7x46 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C7x47 : K true s9_T s9_t 6 s9_D6 s9_G7x47 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C7x48 : K true s9_T s9_t 6 s9_D6 s9_G7x48 = true := by decide +kernel
theorem s9_I7 : LevelNT true s9_T 7 s9_D7 := (LN (LN (LN (LN (LN (LN (LL s9_B s9_W s9_I6 s9_C7x0) (LL s9_B s9_W s9_I6 s9_C7x1)) (LN (LL s9_B s9_W s9_I6 s9_C7x2) (LL s9_B s9_W s9_I6 s9_C7x3))) (LN (LN (LL s9_B s9_W s9_I6 s9_C7x4) (LL s9_B s9_W s9_I6 s9_C7x5)) (LN (LL s9_B s9_W s9_I6 s9_C7x6) (LL s9_B s9_W s9_I6 s9_C7x7)))) (LN (LL s9_B s9_W s9_I6 s9_C7x8) (LN (LL s9_B s9_W s9_I6 s9_C7x9) (LL s9_B s9_W s9_I6 s9_C7x10)))) (LN (LN (LN (LN (LL s9_B s9_W s9_I6 s9_C7x11) (LL s9_B s9_W s9_I6 s9_C7x12)) (LN (LL s9_B s9_W s9_I6 s9_C7x13) (LL s9_B s9_W s9_I6 s9_C7x14))) (LN (LN (LL s9_B s9_W s9_I6 s9_C7x15) (LL s9_B s9_W s9_I6 s9_C7x16)) (LN (LL s9_B s9_W s9_I6 s9_C7x17) (LL s9_B s9_W s9_I6 s9_C7x18)))) (LN (LN (LL s9_B s9_W s9_I6 s9_C7x19) (LN (LL s9_B s9_W s9_I6 s9_C7x20) (LL s9_B s9_W s9_I6 s9_C7x21))) (LN (LL s9_B s9_W s9_I6 s9_C7x22) (LL s9_B s9_W s9_I6 s9_C7x23))))) (LN (LN (LN (LN (LL s9_B s9_W s9_I6 s9_C7x24) (LN (LL s9_B s9_W s9_I6 s9_C7x25) (LL s9_B s9_W s9_I6 s9_C7x26))) (LN (LL s9_B s9_W s9_I6 s9_C7x27) (LL s9_B s9_W s9_I6 s9_C7x28))) (LN (LN (LN (LL s9_B s9_W s9_I6 s9_C7x29) (LL s9_B s9_W s9_I6 s9_C7x30)) (LN (LL s9_B s9_W s9_I6 s9_C7x31) (LL s9_B s9_W s9_I6 s9_C7x32))) (LN (LN (LL s9_B s9_W s9_I6 s9_C7x33) (LL s9_B s9_W s9_I6 s9_C7x34)) (LN (LL s9_B s9_W s9_I6 s9_C7x35) (LL s9_B s9_W s9_I6 s9_C7x36))))) (LN (LN (LN (LN (LL s9_B s9_W s9_I6 s9_C7x37) (LL s9_B s9_W s9_I6 s9_C7x38)) (LN (LL s9_B s9_W s9_I6 s9_C7x39) (LL s9_B s9_W s9_I6 s9_C7x40))) (LN (LN (LL s9_B s9_W s9_I6 s9_C7x41) (LL s9_B s9_W s9_I6 s9_C7x42)) (LN (LL s9_B s9_W s9_I6 s9_C7x43) (LL s9_B s9_W s9_I6 s9_C7x44)))) (LN (LN (LN (LL s9_B s9_W s9_I6 s9_C7x45) (LL s9_B s9_W s9_I6 s9_C7x46)) (LL s9_B s9_W s9_I6 s9_C7x47)) (LL s9_B s9_W s9_I6 s9_C7x48)))))
noncomputable def s9_G8x0:=[([w1,w3,w51,w0,w4,w2],[1,2,5,6,10,11,14,16,17,18,19,20,21,22,23,24,79,80,82,83,84,85,86,0]),([w38,w1,w3,w0,w4,w2],[1,2,5,6,9,13,16,19,20,21,22,23,31,79,80,82,83,84,86,0]),([w1,w70,w3,w0,w4,w2],[2,9,11,16,18,20,21,22,23,27,41,53,80,82,83,85,86,0]),([w116,w1,w3,w0,w4,w2],[2,5,6,9,11,13,16,17,20,21,25,65,80,82,83,85,86,0]),([w1,w3,w5,w0,w4,w2],[1,2,6,9,11,16,18,20,22,23,27,32,42,79,80,83,86,106,0]),([w36,w1,w3,w0,w4,w2],[1,6,9,10,11,15,16,18,19,20,21,23,33,57,80,83,86,0])]
noncomputable def s9_G8x1:=[([w1,w3,w0,w23,w4,w2],[1,2,9,10,16,17,19,21,22,23,25,31,41,79,80,82,83,84,86,0]),([w60,w1,w3,w0,w4,w2],[1,2,5,9,10,17,19,20,22,24,25,31,33,47,79,80,82,83,85,86,0]),([w11,w1,w3,w0,w4,w2],[1,2,9,13,17,18,20,21,22,23,27,47,65,79,80,83,84,85,86,0]),([w27,w1,w3,w0,w4,w2],[1,2,9,11,16,17,18,19,20,21,22,25,32,33,64,80,82,83,86,109,0]),([w26,w1,w3,w0,w4,w2],[1,6,9,10,13,16,17,18,19,21,22,23,31,32,62,79,80,83,86,0]),([w25,w1,w3,w0,w4,w2],[1,2,9,10,11,16,17,18,19,20,21,22,25,33,62,80,82,83,86,0])]
noncomputable def s9_G8x2:=[([w1,w3,w0,w4,w63,w2],[1,2,13,18,20,22,23,27,31,36,47,79,80,82,83,86,0]),([w1,w3,w0,w4,w2,w170],[1,2,5,6,9,10,11,16,20,23,36,45,47,48,79,80,82,83,84,86,0]),([w19,w1,w3,w0,w4,w2],[2,5,9,10,13,16,18,19,20,21,23,27,31,50,80,82,83,85,86,0]),([w1,w3,w0,w4,w21,w2],[1,2,5,6,9,13,20,21,22,23,25,47,53,80,83,84,85,86,0]),([w143,w1,w3,w0,w4,w2],[2,5,9,16,18,20,22,23,25,27,31,71,80,82,83,84,86,0]),([w1,w3,w0,w6,w4,w2],[1,2,5,9,10,13,19,23,25,31,32,33,36,56,80,83,86,110,0])]
noncomputable def s9_G8x3:=[([w45,w1,w3,w0,w4,w2],[1,2,6,9,10,11,16,18,21,22,23,27,41,79,80,82,83,84,86,0]),([w120,w1,w3,w0,w4,w2],[1,2,5,6,10,16,18,19,20,21,23,31,48,79,80,82,83,84,86,0]),([w1,w42,w3,w0,w4,w2],[2,3,5,9,10,11,13,16,18,19,20,21,22,23,25,79,80,82,83,85,86,0]),([w1,w71,w3,w0,w4,w2],[2,6,9,11,14,16,17,18,19,20,21,22,23,41,67,80,82,83,84,86,0])]
noncomputable def s9_G8x4:=[([w1,w3,w0,w4,w2,w15],[1,2,9,10,16,18,20,21,22,25,27,31,67,79,80,83,86,0]),([w24,w1,w3,w0,w4,w2],[5,9,11,13,16,19,20,22,23,25,33,54,64,80,83,84,85,86,0]),([w1,w3,w9,w0,w4,w2],[1,2,6,9,10,16,17,18,20,21,22,23,27,31,63,80,83,86,0]),([w33,w1,w3,w0,w4,w2],[1,2,5,9,17,20,22,23,27,31,32,57,80,83,84,86,0])]
noncomputable def s9_G8x5:=[([w1,w3,w0,w20,w4,w2],[1,2,3,9,11,16,17,18,19,20,21,22,23,27,41,80,82,83,86,96,0]),([w30,w1,w3,w0,w4,w2],[1,2,9,11,16,17,18,19,20,21,22,25,33,41,50,80,82,83,86,113,0]),([w8,w1,w3,w0,w4,w2],[1,2,6,9,10,13,16,18,19,21,22,31,32,48,71,80,83,86,0]),([w1,w3,w0,w4,w73,w2],[1,2,5,9,10,11,16,20,21,22,23,26,27,41,42,80,82,83,85,86,0]),([w1,w3,w0,w4,w2,w96],[1,2,6,9,10,13,16,17,18,19,21,22,32,33,63,80,82,83,86,0]),([w1,w3,w0,w4,w2,w218],[2,5,9,11,15,16,17,19,20,21,22,23,56,80,83,84,86,0])]
noncomputable def s9_D8:=(BN (BN (BN (BN (BL s9_G8x0) (BL s9_G8x1)) (BL [])) (BN (BL s9_G8x2) (BL s9_G8x3))) (BN (BL s9_G8x4) (BL s9_G8x5)))
set_option maxHeartbeats 0 in theorem s9_C8x0 : K true s9_T s9_t 7 s9_D7 s9_G8x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C8x1 : K true s9_T s9_t 7 s9_D7 s9_G8x1 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C8x2 : K true s9_T s9_t 7 s9_D7 s9_G8x2 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C8x3 : K true s9_T s9_t 7 s9_D7 s9_G8x3 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C8x4 : K true s9_T s9_t 7 s9_D7 s9_G8x4 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s9_C8x5 : K true s9_T s9_t 7 s9_D7 s9_G8x5 = true := by decide +kernel
theorem s9_I8 : LevelNT true s9_T 8 s9_D8 := (LN (LN (LN (LN (LL s9_B s9_W s9_I7 s9_C8x0) (LL s9_B s9_W s9_I7 s9_C8x1)) levelEmpty) (LN (LL s9_B s9_W s9_I7 s9_C8x2) (LL s9_B s9_W s9_I7 s9_C8x3))) (LN (LL s9_B s9_W s9_I7 s9_C8x4) (LL s9_B s9_W s9_I7 s9_C8x5)))
noncomputable def s9_G9x0:=[([w1,w3,w0,w4,w2],[1,2,5,6,9,10,16,18,20,21,22,23,27,31,32,45,79,0])]
noncomputable def s9_D9:=(BL s9_G9x0)
set_option maxHeartbeats 0 in theorem s9_C9x0 : K true s9_T s9_t 8 s9_D8 s9_G9x0 = true := by decide +kernel
theorem s9_I9 : LevelNT true s9_T 9 s9_D9 := (LL s9_B s9_W s9_I8 s9_C9x0)
theorem s9_L : LowN true s9_R s9_T 10 := lowSearchT s9_B s9_I9 48 (rfl)
def stop_T : Nat := 0x77ff66cc7700220877ff66cc77002208
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,3,7),(3,1,9),(4,3,19),(5,2,34)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
def stop_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,10,[5,4,3,0,1])]
theorem stop_Y : ∀ s ∈ stop_Z, SliceN true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) stop_B s9_B s9_L rfl,by simp⟩
def stop_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def stop_t : Tabs := (1,0,stop_C.map (mkCut true stop_Z),RE,RE)
theorem stop_W : TabsP true stop_R stop_T stop_t := ⟨cutsGoodT stop_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def stop_D9 : BTree StP := BL []
theorem stop_I9 : LevelNT true stop_T 9 stop_D9 := levelEmpty
noncomputable def stop_G10x0:=[([w1,w3,w0,w4,w2,w530],[1])]
noncomputable def stop_D10:=(BL stop_G10x0)
set_option maxHeartbeats 0 in theorem stop_C10x0 : K true stop_T stop_t 9 stop_D9 stop_G10x0 = true := by decide +kernel
theorem stop_I10 : LevelNT true stop_T 10 stop_D10 := (LL stop_B stop_W stop_I9 stop_C10x0)
theorem stop_L : LowN true stop_R stop_T 11 := lowSearchT stop_B stop_I10 47 (rfl)

def target (x : Fin 6 → Bool) : Bool := (9800001235779050999 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4,5]
def graphF : Sig := W 180778114718453491276817002818065915383
def graph : Sig := W stop_T
theorem graphF_0 : bit ⟨0, by omega⟩ graphF = true := by decide +kernel
theorem neg_graphF : neg graphF = graph := by decide +kernel
theorem nrm_graphF : nrm true graphF = graph := by
  change (if true && bit ⟨0, by omega⟩ graphF then neg graphF else graphF) = graph
  rw [graphF_0]
  simpa using neg_graphF
theorem graph_proper : proper graph := (baseOK_ok stop_B).prop
theorem graphF_proper : proper graphF := by unfold proper; decide +kernel
theorem hle01 : wiresLe ⟨1, by omega⟩ ⟨3, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle12 : wiresLe ⟨3, by omega⟩ ⟨7, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle23 : wiresLe ⟨7, by omega⟩ ⟨39, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hT0 : bit ⟨1, by omega⟩ graphF = true := by decide +kernel
theorem hT1 : bit ⟨3, by omega⟩ graphF = false := by decide +kernel
theorem hT2 : bit ⟨7, by omega⟩ graphF = true := by decide +kernel
theorem hT3 : bit ⟨39, by omega⟩ graphF = false := by decide +kernel
def sample (r : Row) (i : Fin 6) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 6 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by
  rw [←theList, List.map_ofFn]
  rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem theTable : ∀ r : Row, bit r graphF = target (sample r) := by unfold target; decide +kernel
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C)
    (i : Nat) (r : Row) : bit r ((execute C.gates theInputs).getD i zero) =
      (C.wires (List.ofFn (sample r))).getD i false := by
  rw [←b_read, execute_bits _ _ _ (fun g hg => (h g hg).1), sampled]
  rfl
theorem countP_part {α : Type} (p : α → Bool) (l : List α) :
    l.countP p + l.countP (fun x => !p x) = l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.countP_cons, List.countP_cons, List.length_cons]
    cases p x <;> simp <;> omega
theorem goal_eq (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = target x) :
    (execute C.gates theInputs).getD C.output zero = graphF := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let r : Row := ⟨j, hj⟩
  exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable r).symm)
theorem physical_true (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = target x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live true graph k theInputs.toFinset := by
  have b := baseOK_ok stop_B
  have geq := goal_eq C legal computes
  have out := get_rep (u:=true) (execute C.gates theInputs) C.output
  rw [geq] at out
  unfold Repr at out
  rw [nrm_graphF] at out
  obtain ⟨k, S, hk, run, sub⟩ := extract (u:=true) C.gates theInputs legal (by simp) graph_proper
    (out.resolve_right (fun h => h graph_proper))
  have ns : theInputs.all plainWord = true := b.plainR
  rw [nrm_map ns] at sub
  have eq : S = theInputs.toFinset := by
    ext a
    constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha
      obtain ⟨r, s, hd, iso⟩ := b.ess a (List.mem_toFinset.mp ha)
      exact raw_required run theInputs a sub r s hd iso
  exact ⟨k, hk, eq ▸ run⟩
theorem excludes (low : LowN true [0,1,2,3,4,5] stop_T 11) :
    ∀ k, k < 11 → ¬Live true graph k theInputs.toFinset := by
  intro k small run
  have steps := list_run run theInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper graph_proper)
    steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
theorem lower (t : ℕ) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 target t) : 13 ≤ t := by
  by_contra! small
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have hnot : 2 ≤ C.gates.countP isNot := two_drops_implies_two_nots
    (fun g hg => (legal g hg).1) hle01 hle12 hle23 hT0 hT1 hT2 hT3 (goal_eq C legal correct)
  have hpart := countP_part isNot C.gates
  obtain ⟨k, hk, run⟩ := physical_true C legal correct
  exact excludes stop_L k (by omega) run
end LB


namespace Main
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def tableWitness : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [3, 8]⟩, ⟨.not, [10]⟩, ⟨.and, [12, 8]⟩, ⟨.or, [13, 5]⟩, ⟨.and, [9, 14]⟩, ⟨.or, [11, 15]⟩, ⟨.not, [16]⟩, ⟨.or, [17, 7]⟩], 18⟩

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 6 LB.target 13 := by
  refine ⟨tableWitness, by simp [FanInTwo, tableWitness], by decide, ?_⟩
  decide +kernel

end Main

end PEqualNP.Outside.V_meta_128289__k13

theorem PEqualNP.Outside.V_meta_128289__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9800001235779050999 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9800001235779050999 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_128289__k13.Main.upper, PEqualNP.Outside.V_meta_128289__k13.LB.lower⟩

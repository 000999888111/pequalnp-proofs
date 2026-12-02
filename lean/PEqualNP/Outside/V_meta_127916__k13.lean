import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127916__k13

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
def sliceChkN (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) : Bool :=
  vs.all (fun v => R.contains v) &&
  (List.range 128).all (fun r => let q := rowOf vs w r
    Nat.blt q 128 && d.testBit q && (T.testBit q == !(G.testBit r))) &&
  R.all (fun i => (List.range 128).all (fun r => !((xN i).testBit (rowOf vs w r))) ||
    (List.range 128).all (fun r => (xN i).testBit (rowOf vs w r)) ||
    R'.any (fun j => (List.range 128).all (fun r => (xN i).testBit (rowOf vs w r) == (xN j).testBit r)))
theorem available_of_inv {S : Type} {bank : List (Wire S)} {a : Wire S} (h : Available true bank (inv a)) :
    Available true bank a := by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨rfl,h⟩)
  · exact Or.inr (Or.inl (inv_inv' a ▸ inv_constant h))
  · rw [inv_inv'] at h
    exact Or.inl h
theorem mkSliceN {R T E R' G E' d L vs w} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN true R' G L) (h : sliceChkN R T R' G d vs w = true) : SliceN true R T (d,L,vs) := by
  have b' := baseOK_ok hB'
  simp only [sliceChkN,Bool.and_eq_true,List.all_eq_true,List.mem_range,Bool.or_eq_true,beq_iff_eq,
    Bool.not_eq_true',List.any_eq_true,Nat.blt_eq,List.contains_eq_mem,decide_eq_true_eq] at h
  obtain ⟨⟨hv,hr⟩,hR⟩ := h
  let f : Row → Row := fun r => ⟨rowOf vs w r.val,(hr r.val r.isLt).1.1⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (rowOf vs w r.val) := bit_W _ _
  have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
    funext r
    change bit (f r) (W T) = !(bit r (W G))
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
    intro hc
    exact observe_proper b'.prop (inv_inv' (observe (W G)) ▸ inv_constant hc)
  · rw [obs]
    intro p bank hp ha
    exact hL p bank hp (available_of_inv ha)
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
def w0:=0x32323232323232323232323232323232
def w1:=0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def w2:=0x54545454545454545454545454545454
def w3:=0xcccccccccccccccccccccccccccccccc
def w4:=0x30303030303030303030303030303030
def w5:=0x50505050505050505050505050505050
def w6:=0xfafafafafafafafafafafafafafafafa
def w7:=0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
def w8:=0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def w9:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
def w10:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
def w11:=0x33223322332233223322332233223322
def w12:=0xff00ff00ff00ff00ff00ff00ff00ff00
def w13:=0xf050f050f050f050f050f050f050f050
def w14:=0xaa00aa00aa00aa00aa00aa00aa00aa
def w15:=0xffaaffaaffaaffaaffaaffaaffaaffaa
def w16:=0xb0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0
def w17:=0xeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea
def w18:=0x44444444444444444444444444444444
def w19:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def w20:=0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
def w21:=0x22222222222222222222222222222222
def w22:=0xfcccfcccfcccfcccfcccfcccfcccfccc
def w23:=0xf000f000f000f000f000f000f000f0
def w24:=0xf000f000f000f000f000f000f000f00
def w25:=0xf000f000f000f000f000f000f000f000
def w26:=0xfff0fff0fff0fff0fff0fff0fff0fff0
def w27:=0xffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0
def w28:=0xfa00fa00fa00fa00fa00fa00fa00fa
def w29:=0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa
def w30:=0x5f005f005f005f005f005f005f005f00
def w31:=0xa0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0
def w32:=0xfa00fa00fa00fa00fa00fa00fa00fa00
def w33:=0xf5f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0
def w34:=0xfaaafaaafaaafaaafaaafaaafaaafaaa
def w35:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def w36:=0x55005500550055005500550055005500
def w37:=0xaa00aa00aa00aa00aa00aa00aa00aa00
def w38:=0xf2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2
def w39:=0xcececececececececececececececece
def w40:=0xa0aa0000a0aa0000a0aa0000a0aa
def w41:=0xffff0f00ffff0f00ffff0f00ffff0f00
def w42:=0xffffccccffffccccffffccccffffcccc
def w43:=0xaaaa0000aaaa0000aaaa0000aaaa
def w44:=0xf00afaa0f00afaa0f00afaa0f00afaa
def w45:=0xffff0000ffff0000ffff0000ffff0000
def w46:=0xffffff00ffffff00ffffff00ffffff00
def w47:=0xff0fcc0cff0fcc0cff0fcc0cff0fcc0c
def w48:=0xfffff0f0fffff0f0fffff0f0fffff0f0
def w49:=0xaaffaafaaaffaafaaaffaafaaaffaafa
def w50:=0xcc00cc0ccc00cc0ccc00cc0ccc00cc0c
def w51:=0xffffaaaaffffaaaaffffaaaaffffaaaa
def w52:=0x3002322030023220300232203002322
def w53:=0xff0faa0aff0faa0aff0faa0aff0faa0a
def w54:=0xcccc0000cccc0000cccc0000cccc
def w55:=0xfff00000fff00000fff00000fff0
def w56:=0xf0f00000f0f00000f0f00000f0f0
def w57:=0xf0f0f000f0f0f000f0f0f000f0f0f00
def w58:=0xffff0000ffff0000ffff0000ffff0
def w59:=0xff0ff000ff0ff000ff0ff000ff0ff0
def w60:=0xf0f0ff00f0f0ff00f0f0ff00f0f0ff0
def w61:=0xffffcc0cffffcc0cffffcc0cffffcc0c
def w62:=0xff00f000ff00f000ff00f000ff00f0
def w63:=0xfffffff0fffffff0fffffff0fffffff0
def w64:=0xafafafaaafafafaaafafafaaafafafaa
def w65:=0xf0f0fff0f0f0fff0f0f0fff0f0f0fff0
def w66:=0xff000000ff000000ff000000ff00
def w67:=0xff00fff0ff00fff0ff00fff0ff00fff0
def w68:=0xaa00aa0aaa00aa0aaa00aa0aaa00aa0a
def w69:=0xff0fff00ff0fff00ff0fff00ff0fff00
def w70:=0xf0f00000f0f00000f0f00000f0f0000
def w71:=0xa0a0a0aaa0a0a0aaa0a0a0aaa0a0a0aa
def w72:=0xf0f0f000f0f0f000f0f0f000f0f0f000
def w73:=0xfff000f0fff000f0fff000f0fff000f0
def w74:=0xffff00f0ffff00f0ffff00f0ffff00f0
def w75:=0xffffccfcffffccfcffffccfcffffccfc
def w76:=0xfffff000fffff000fffff000fffff000
def w77:=0xf0fff000f0fff000f0fff000f0fff000
def w78:=0xcc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0c
def w79:=0xfff00000fff00000fff00000fff00000
def w80:=0xf3f3a2a2f3f3a2a2f3f3a2a2f3f3a2a2
def w81:=0xccffccfcccffccfcccffccfcccffccfc
def w82:=0xff33aa22ff33aa22ff33aa22ff33aa22
def w83:=0xff0ff000ff0ff000ff0ff000ff0ff000
def w84:=0xff000000ff000000ff000000ff0000
def w85:=0xff00f000ff00f000ff00f000ff00f000
def w86:=0xffff0c0cffff0c0cffff0c0cffff0c0c
def w87:=0xf0000000f0000000f0000000f00
def w88:=0xffff00ccffff00ccffff00ccffff00cc
def w89:=0xffffc0c0ffffc0c0ffffc0c0ffffc0c0
def w90:=0xfff00f00fff00f00fff00f00fff00f00
def w91:=0xf0000000f0000000f0000000f0000
def w92:=0xf0fff0f0f0fff0f0f0fff0f0f0fff0f0
def w93:=0xffffaaeeffffaaeeffffaaeeffffaaee
def w94:=0xffffaeaeffffaeaeffffaeaeffffaeae
def w95:=0xffffaafaffffaafaffffaafaffffaafa
def w96:=0xf0000000f0000000f0000000f0
def w97:=0xcccccc00cccccc00cccccc00cccccc
def w98:=0xc0c0ccccc0c0ccccc0c0ccccc0c0cccc
def w99:=0xf0f0f000f0f0f000f0f0f000f0f0f0
def w100:=0xcc00cccccc00cccccc00cccccc00cccc
def w101:=0xfff0f0f0fff0f0f0fff0f0f0fff0f0f0
def w102:=0xcc00cc00cc00cc00cc00cc00cc00cc
def w103:=0xf00ff000f00ff000f00ff000f00ff00
def w104:=0xc0ccccc0c0ccccc0c0ccccc0c0ccccc
def w105:=0xfff0ff00fff0ff00fff0ff00fff0ff00
def w106:=0xffffcc00ffffcc00ffffcc00ffffcc00
def w107:=0xcc00cc00cc00cc00cc00cc00cc00cc00
def w108:=0xcccc0000cccc0000cccc0000cccc0000
def w109:=0xff000000ff000000ff000000ff000000
def w110:=0xf0f00000f0f00000f0f00000f0f00000
def w111:=0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0
def w112:=0xdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdc
def w113:=0x50f050f050f050f050f050f050f050f0
def w114:=0x88888888888888888888888888888888
def w115:=0xf500f500f500f500f500f500f500f500
def w116:=0xff0aff0aff0aff0aff0aff0aff0aff0a
def w117:=0xafafaaaaafafaaaaafafaaaaafafaaaa
def w118:=0xeee0e0e0eee0e0e0eee0e0e0eee0e0e0
def w119:=0xffaaffaaaaaaaaaaffaaffaaaaaaaaaa
def w120:=0xffffffff00000000ffffffff00000000
def w121:=0xf3f3f3f3f3f0f0f0f3f3f3f3f3f0f0f0
def w122:=0xffffffffff000000ffffffffff000000
def w123:=0xffe0f0e0eee0e0e0ffe0f0e0eee0e0e0
def w124:=0xccdcccdcdddcdcdcccdcccdcdddcdcdc
def w125:=0xf0c4c0c4f5c4c4c4f0c4c0c4f5c4c4c4
def w126:=0xfafffa00fafafa00fafffa00fafafa
def w127:=0xffccccccffccccccffccccccffcccccc
def w128:=0xf0f5f0f5f5000000f0f5f0f5f5000000
def w129:=0xff0e0e0eff0e0e0eff0e0e0eff0e0e0e
def w130:=0xff0e0f0eff0e0e0eff0e0f0eff0e0e0e
def w131:=0xcfcecfcecececececfcecfcecececece
def w132:=0xcfcfcfcfcfcccccccfcfcfcfcfcccccc
def w133:=0xffffffff0f0c0c0cffffffff0f0c0c0c
def w134:=0xaaffaa00aaaaaa00aaffaa00aaaaaa
def w135:=0xffaaffaaaa000000ffaaffaaaa000000
def w136:=0xeeffee00eeeeee00eeffee00eeeeee
def w137:=0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e
def w138:=0xf0e0f0e0e0e0e0e0f0e0f0e0e0e0e0e
def w139:=0xf0f5f0f5f5f0f0f0f0f5f0f5f5f0f0f0
def w140:=0xccccccccfffcfcfcccccccccfffcfcfc
def w141:=0x550055550000000055005555000000
def w142:=0xccddccddddccccccccddccddddcccccc
def w143:=0xffaaaaaaffaaaaaaffaaaaaaffaaaaaa
def w144:=0xeeeeee00eeeeee00eeeeee00eeeeee
def w145:=0xf0a0f0a0a0a0a0a0f0a0f0a0a0a0a0a
def w146:=0xf0c0c0c0f0c0c0c0f0c0c0c0f0c0c0c
def w147:=0x33ff33ff0000000033ff33ff00000000
def w148:=0xffffffffaaaaaaaaffffffffaaaaaaaa
def w149:=0xff88cc88aa888888ff88cc88aa888888
def w150:=0x500050555050500050005055505050
def w151:=0xffaaffaaffaaaaaaffaaffaaffaaaaaa
def w152:=0x55555555550000005555555555000000
def w153:=0xffcccccc00000000ffcccccc00000000
def w154:=0xfff0f0f000000000fff0f0f0
def w155:=0xff00ffff00000000ff00ffff000000
def w156:=0x33333333330000003333333333000000
def w157:=0xffffff00aaaaaa00ffffff00aaaaaa
def w158:=0xff00ff00aa00aa00ff00ff00aa00aa00
def w159:=0xff00ff0000000000ff00ff0000000000
def w160:=0xeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaa
def w161:=0xffcccccc00000000ffcccccc
def w162:=0xff00ff0000000f00ff00ff0000000f00
def w163:=0xffeeffeeeeeeeeeeffeeffeeeeeeeeee
def w164:=0x440044554444440044004455444444
def w165:=0x33223322222222223322332222222222
def w166:=0xff00fffff0f0f000ff00fffff0f0f0
def w167:=0xff555555ff000000ff555555ff000000
def w168:=0xbbffbbffaaaaaaaabbffbbffaaaaaaaa
def w169:=0xffffffffffccccccffffffffffcccccc
def w170:=0xff00ffffcccccc00ff00ffffcccccc
def w171:=0xff223322ff222222ff223322ff222222
def w172:=0xff00cc000f000c00ff00cc000f000c00
def w173:=0xffcccccc0f0c0c0cffcccccc0f0c0c0c
def w174:=0xfffafffafafafafafffafffafafafafa
def w175:=0xffffff55aaaaaa00ffffff55aaaaaa
def w176:=0xf0f0f0f0f0000000f0f0f0f0f000000
def w177:=0xffffffffffaaaaaaffffffffffaaaaaa
def w178:=0xff0ccc0c0f0c0c0cff0ccc0c0f0c0c0c
def w179:=0xff0cff0c0f0c0c0cff0cff0c0f0c0c0c
def w180:=0xffa0f0a0aaa0a0a0ffa0f0a0aaa0a0a0
def w181:=0xffaaaaaa00000000ffaaaaaa
def w182:=0xf000f0f0f0f0f000f000f0f0f0f0f0
def w183:=0xfff0f0f0ff000000fff0f0f0ff000000
def w184:=0xfff0f0f000000000fff0f0f000000000
def w185:=0xfffffffffff0f0f0fffffffffff0f0f0
def w186:=0xff0a0f0aff0a0a0aff0a0f0aff0a0a0a
def w187:=0xffffff0000000000ffffff00000000
def w188:=0xe0e0e0eff0e0e0e0e0e0e0eff0e0e0e
def w189:=0x55555555000000005555555500000000
def w190:=0x33ff33ff3300000033ff33ff33000000
def w191:=0x55005500550000005500550055000000
def w192:=0xff000000aa000000ff000000aa000000
def w193:=0xfff0fff0f0000000fff0fff0f000000
def w194:=0xaa00ff00aa00aa00aa00ff00aa00aa00
def w195:=0xaaffffffaaaaaaaaaaffffffaaaaaaaa
def w196:=0xf0c0c0c0ffccccccf0c0c0c0ffcccccc
def w197:=0xfaaafaaaaaaaaaaafaaafaaaaaaaaaaa
def w198:=0xf000f0fff0f0f000f000f0fff0f0f0
def w199:=0x33ff33ff22aa22aa33ff33ff22aa22aa
def w200:=0xccc0c0c0fff0f0f0ccc0c0c0fff0f0f0
def w201:=0x550000000000000055000000
def w202:=0xfcc0ccc0fcc0ccc0fcc0ccc0fcc0ccc
def w203:=0xffe0e0e0ffe0e0e0ffe0e0e0ffe0e0e0
def w204:=0xbbbbbbbbaaaaaaaabbbbbbbbaaaaaaaa
def w205:=0x555555000000000055555500000000
def w206:=0xfff0fff000000000fff0fff00000000
def w207:=0xff000000fff0f0f0ff000000fff0f0f0
def w208:=0xff333333ff000000ff333333ff000000
def w209:=0xffccccccfffcfcfcffccccccfffcfcfc
def w210:=0xee0e0e0eee0e0e0eee0e0e0eee0e0e0e
def w211:=0xff0f0f0fff000000ff0f0f0fff000000
def w212:=0xffcfcfcfffccccccffcfcfcfffcccccc
def w213:=0xf0f0f0f000000000f0f0f0f000000000
def w214:=0xaaaaaaaaffaaaaaaaaaaaaaaffaaaaaa
def w215:=0xf0f0f0f000000000f0f0f0f0
def w216:=0xff0c0c0cff0c0c0cff0c0c0cff0c0c0c
def w217:=0xafafafafaaaaaaaaafafafafaaaaaaaa
def w218:=0xffffffff00eeeeeeffffffff00eeeeee
def w219:=0xff00000000000000ff000000
def w220:=0xcc00ccffcccccc00cc00ccffcccccc
def w221:=0xffc0c0c0fff0f0f0ffc0c0c0fff0f0f0
def w222:=0xfff3f3f3fff0f0f0fff3f3f3fff0f0f0
def w223:=0xccccccccfcfcfcfcccccccccfcfcfcfc
def w224:=0x30f030f030f030f030f030f030f030f0
def w225:=0xc0f0f0f0c0f0f0f0c0f0f0f0c0f0f0f0
def w226:=0xfcccccccfcccccccfcccccccfccccccc
def w227:=0xff00ff0000000000ff00ff00
def w228:=0xee00ee00ee00ee00ee00ee00ee00ee00
def w229:=0xfffffffff0f0f0f0fffffffff0f0f0f0
def w230:=0xaa00aaaaaaaaaa00aa00aaaaaaaaaa
def w231:=0x50005000500050005000500050005000
def w232:=0xf000f000ff00ff00f000f000ff00ff00
def w233:=0xffffffff33000000ffffffff33000000
def w234:=0xcf00cf00cf00cf00cf00cf00cf00cf00
def w235:=0xc0c0c0c0f0f0f0f0c0c0c0c0f0f0f0f0
def w236:=0x30303030fcfcfcfc30303030fcfcfcfc
def w237:=0x33333333cccccccc33333333cccccccc
def w238:=0x3f3f3f3f0c0c0c0c3f3f3f3f0c0c0c0c
def w239:=0xf3f0f0f0f3f0f0f0f3f0f0f0f3f0f0f0
def w240:=0xddccccccddccccccddccccccddcccccc
def w241:=0xffaaaaaaaaaaaaaaffaaaaaaaaaaaaaa
def w242:=0xf5f0f0f0f5f0f0f0f5f0f0f0f5f0f0f0
def w243:=0xa0f0f0f0a0f0f0f0a0f0f0f0a0f0f0f0
def w244:=0xfc00fc00fc00fc00fc00fc00fc00fc00
def w245:=0xcfcccccccfcccccccfcccccccfcccccc
def w246:=0xff00ff00f000f000ff00ff00f000f000
def w247:=0xf0f0f0f0fff0f0f0f0f0f0f0fff0f0f0
def w248:=0xfff0f0f0f0f0f0f0fff0f0f0f0f0f0f0
def w249:=0xf0c0c0c0f0c0c0c0f0c0c0c0f0c0c0c0
def w250:=0xf0f0f0ff0f0f0f00f0f0f0ff0f0f0f0
def w251:=0x55005500000000005500550000000000
def w252:=0xcccccccc0c0c0c0ccccccccc0c0c0c0c
def w253:=0xaaaaaaaaeeeeeeeeaaaaaaaaeeeeeeee
def w254:=0xaaaaaaaafafafafaaaaaaaaafafafafa
def w255:=0xcc00cc00ff00ff00cc00cc00ff00ff00
def w256:=0xffffffff0f000000ffffffff0f000000
def w257:=0xbfbfbfbfaaaaaaaabfbfbfbfaaaaaaaa
def w258:=0xeeeeeeee00000000eeeeeeee
def w259:=0xcccccccc00000000cccccccc
def w260:=0xffffffffee00ee00ffffffffee00ee00
def w261:=0xffffffffeeaaeeaaffffffffeeaaeeaa
def w262:=0xf3f3f3f3f0f0f0f0f3f3f3f3f0f0f0f0
def w263:=0xc0c0c0c0ccccccccc0c0c0c0cccccccc
def w264:=0xcccccccc00000000cccccccc00000000
def w265:=0xcccccccc8c8c8c8ccccccccc8c8c8c8c
def w266:=0xf000f00000000000f000f00000000000
def w267:=0xff00ff00cc00cc00ff00ff00cc00cc00
def w268:=0xffffffff55000000ffffffff55000000
def w269:=0x33333333000000003333333300000000
def w270:=0xccccccccffccccccccccccccffcccccc
def w271:=0xcfcfcfcfcccccccccfcfcfcfcccccccc
def w272:=0xffccccccccccccccffcccccccccccccc
def w273:=0xf0f0f0f000000000f0f0f0f00000000
def w274:=0xf0f0f0f0f0f0f000f0f0f0f0f0f0f0
def w275:=0xf0f0f0f000f0f0f0f0f0f0f000f0f0f0
def w276:=0xffffffffcc00cc00ffffffffcc00cc00
def w277:=0xffffffffccccccccffffffffcccccccc
def w278:=0xff00ff000f000f00ff00ff000f000f00
def w279:=0xfafafafa00000000fafafafa
def w280:=0xa0a0a0a0f0f0f0f0a0a0a0a0f0f0f0f0
def w281:=0xf000f00000000000f000f000
def w282:=0xfcfcfcfc00000000fcfcfcfc
def w283:=0x30303030f0f0f0f030303030f0f0f0f0
def w284:=0x3f3f3f3f000000003f3f3f3f00000000
def w285:=0xf0fff0ff00000000f0fff0ff00000000
def w286:=0xf000f00ff00ff000f000f00ff00ff00
def w287:=0xeeeeeeee00000000eeeeeeee00000000
def w288:=0xcfcfcfcf00000000cfcfcfcf00000000
def w289:=0xffffffffc0c0c0c0ffffffffc0c0c0c0
def w290:=0xf0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0
def w291:=0x55000000550000005500000055000000
def w292:=0xf0000000f0000000f0000000f000000
def w293:=0xffffffff0c0c0c0cffffffff0c0c0c0c
def w294:=0x33000000330000003300000033000000
def w295:=0xffffffff0f000f00ffffffff0f000f00
def w296:=0xf0000000f0000000f0000000f0000000
def w297:=0xfafafafa00000000fafafafa00000000
def w298:=0xf0f0f0f030303030f0f0f0f030303030
def w299:=0xf3f3f3f300000000f3f3f3f300000000
def w300:=0xcccccccc88888888cccccccc88888888
def w301:=0xfafafafaaaaaaaaafafafafaaaaaaaaa
def w302:=0xf0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0
def w303:=0xaaaaaaaaffaaffaaaaaaaaaaffaaffaa
def w304:=0xff00000000000000ff00000000000000
def w305:=0xfffffffff000f000fffffffff000f000
def w306:=0xaa00aa00ff00ff00aa00aa00ff00ff00
def w307:=0xeeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaa
def w308:=0x505050500000000050505050
def w309:=0x550055000000000055005500
def w310:=0x444444440000000044444444
def w311:=0xfcfcfcfc00000000fcfcfcfc00000000
def w312:=0xffffffff30303030ffffffff30303030
def w313:=0xf0f0f0f000f000f0f0f0f0f000f000f0
def w314:=0x50505050000000005050505000000000
def w315:=0x33003300330033003300330033003300
def s1_T : Nat := 0x98989898989898989898989898989898
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := rfl
def s1_Z : List SliceD := []
theorem s1_Y : ∀ s ∈ s1_Z, SliceN true s1_R s1_T s := by
  intro s hs; cases hs
def s1_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s1_t : Tabs := (0,5,s1_C.map (mkCut true s1_Z),(RN (RN (RN (RL (3,1)) (RL (4,0))) (RL (3,2))) (RN (RL (4,6)) (RL (4,5)))),RE)
theorem s1_W : TabsP true s1_R s1_T s1_t := ⟨cutsGoodT s1_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s1_D0 : BTree StP := BL []
theorem s1_I0 : LevelNT true s1_T 0 s1_D0 := levelEmpty
noncomputable def s1_G1x0 : List StP :=[([w0,w1],[1,5]),([w2,w3],[1,2])]
noncomputable def s1_D1 : BTree StP :=(BL s1_G1x0)
set_option maxHeartbeats 0 in theorem s1_C1x0 : K true s1_T s1_t 0 s1_D0 s1_G1x0 = true := by decide +kernel
theorem s1_I1 : LevelNT true s1_T 1 s1_D1 := (LL s1_B s1_W s1_I0 s1_C1x0)
noncomputable def s1_G2x0 : List StP :=[([w4,w1,w3],[3,4,2]),([w5,w1,w3],[1,2,4]),([w1,w3,w6],[0,1,2,3,5]),([w1,w3,w7],[0,3,4,1,5])]
noncomputable def s1_D2 : BTree StP :=(BL s1_G2x0)
set_option maxHeartbeats 0 in theorem s1_C2x0 : K true s1_T s1_t 1 s1_D1 s1_G2x0 = true := by decide +kernel
theorem s1_I2 : LevelNT true s1_T 2 s1_D2 := (LL s1_B s1_W s1_I1 s1_C2x0)
noncomputable def s1_G3x0 : List StP :=[([w1,w3,w8],[0,1,2,3,4,5])]
noncomputable def s1_D3 : BTree StP :=(BL s1_G3x0)
set_option maxHeartbeats 0 in theorem s1_C3x0 : K true s1_T s1_t 2 s1_D2 s1_G3x0 = true := by decide +kernel
theorem s1_I3 : LevelNT true s1_T 3 s1_D3 := (LL s1_B s1_W s1_I2 s1_C3x0)
theorem s1_L : LowN true s1_R s1_T 4 := lowSearchT s1_B s1_I3 63 (rfl)
def s2_T : Nat := 0x6060606060606060606060606060606
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := rfl
def s2_Z : List SliceD := []
theorem s2_Y : ∀ s ∈ s2_Z, SliceN true s2_R s2_T s := by
  intro s hs; cases hs
def s2_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s2_t : Tabs := (0,6,s2_C.map (mkCut true s2_Z),(RN (RN (RN (RL (1,0)) (RL (2,0))) (RL (1,5))) (RN (RN (RL (1,3)) (RL (2,3))) (RL (2,6)))),RE)
theorem s2_W : TabsP true s2_R s2_T s2_t := ⟨cutsGoodT s2_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s2_D0 : BTree StP := BL []
theorem s2_I0 : LevelNT true s2_T 0 s2_D0 := levelEmpty
noncomputable def s2_G1x0 : List StP :=[([w9,w10],[1,6]),([w6,w7],[1,6])]
noncomputable def s2_D1 : BTree StP :=(BL s2_G1x0)
set_option maxHeartbeats 0 in theorem s2_C1x0 : K true s2_T s2_t 0 s2_D0 s2_G1x0 = true := by decide +kernel
theorem s2_I1 : LevelNT true s2_T 1 s2_D1 := (LL s2_B s2_W s2_I0 s2_C1x0)
noncomputable def s2_G2x0 : List StP :=[([w9,w3,w8],[0,2,5,3,4]),([w10,w1,w8],[0,1,6,3,4]),([w1,w8,w7],[0,1,6,3,4]),([w3,w8,w6],[0,2,5,3,4])]
noncomputable def s2_D2 : BTree StP :=(BL s2_G2x0)
set_option maxHeartbeats 0 in theorem s2_C2x0 : K true s2_T s2_t 1 s2_D1 s2_G2x0 = true := by decide +kernel
theorem s2_I2 : LevelNT true s2_T 2 s2_D2 := (LL s2_B s2_W s2_I1 s2_C2x0)
noncomputable def s2_G3x0 : List StP :=[([w1,w3,w8],[0,1,2,3,4,5,6])]
noncomputable def s2_D3 : BTree StP :=(BL s2_G3x0)
set_option maxHeartbeats 0 in theorem s2_C3x0 : K true s2_T s2_t 2 s2_D2 s2_G3x0 = true := by decide +kernel
theorem s2_I3 : LevelNT true s2_T 3 s2_D3 := (LL s2_B s2_W s2_I2 s2_C3x0)
theorem s2_L : LowN true s2_R s2_T 4 := lowSearchT s2_B s2_I3 63 (rfl)
def s3_T : Nat := 0xacacacacacacacacacacacacacacacac
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := rfl
def s3_Z : List SliceD := []
theorem s3_Y : ∀ s ∈ s3_Z, SliceN true s3_R s3_T s := by
  intro s hs; cases hs
def s3_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s3_t : Tabs := (0,4,s3_C.map (mkCut true s3_Z),(RN (RN (RL (2,0)) (RL (5,1))) (RN (RL (2,6)) (RL (3,1)))),RE)
theorem s3_W : TabsP true s3_R s3_T s3_t := ⟨cutsGoodT s3_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s3_D1 : BTree StP := BL []
theorem s3_I1 : LevelNT true s3_T 1 s3_D1 := levelEmpty
noncomputable def s3_G2x0 : List StP :=[([w1,w3,w8],[1,2,3,4])]
noncomputable def s3_D2 : BTree StP :=(BL s3_G2x0)
set_option maxHeartbeats 0 in theorem s3_C2x0 : K true s3_T s3_t 1 s3_D1 s3_G2x0 = true := by decide +kernel
theorem s3_I2 : LevelNT true s3_T 2 s3_D2 := (LL s3_B s3_W s3_I1 s3_C2x0)
theorem s3_L : LowN true s3_R s3_T 3 := lowSearchT s3_B s3_I2 63 (rfl)
def s4_T : Nat := 0xead8ead8ead8ead8ead8ead8ead8ead8
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := rfl
def s4_Z : List SliceD := [(0x33333333333333333333333333333333,4,[0,3,2]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,4,[0,3,1]),(0xff00ff00ff00ff00ff00ff00ff00ff,3,[1,2,0])]
theorem s4_Y : ∀ s ∈ s4_Z, SliceN true s4_R s4_T s := by
  unfold s4_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s4_B s1_B s1_L rfl,mkSliceN (w:=4) s4_B s2_B s2_L rfl,mkSlice (w:=0) s4_B s3_B s3_L rfl,by simp⟩
def s4_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RN (RL (1,[])) (RL (0,[(3,0,2)]))))
def s4_t : Tabs := (4,11,s4_C.map (mkCut true s4_Z),(RN (RN (RN (RN (RL (3,1)) (RL (9,0))) (RL (4,0))) (RN (RN (RL (3,2)) (RL (3,10))) (RL (9,1)))) (RN (RN (RN (RL (14,12)) (RL (9,8))) (RL (4,12))) (RN (RL (13,12)) (RL (14,10))))),RE)
theorem s4_W : TabsP true s4_R s4_T s4_t := ⟨cutsGoodT s4_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s4_D2 : BTree StP := BL []
theorem s4_I2 : LevelNT true s4_T 2 s4_D2 := levelEmpty
noncomputable def s4_G3x0 : List StP :=[([w11,w1,w8,w12],[1,2,3,4,5,8]),([w1,w3,w13,w12],[1,2,3,4,5,8])]
noncomputable def s4_D3 : BTree StP :=(BL s4_G3x0)
set_option maxHeartbeats 0 in theorem s4_C3x0 : K true s4_T s4_t 2 s4_D2 s4_G3x0 = true := by decide +kernel
theorem s4_I3 : LevelNT true s4_T 3 s4_D3 := (LL s4_B s4_W s4_I2 s4_C3x0)
noncomputable def s4_G4x0 : List StP :=[([w14,w1,w3,w8,w12],[0,1,2,5,6,4,3,7,8,9,10,13]),([w5,w1,w3,w12],[1,2,6,7,3,5,10,8,4,13,15]),([w1,w3,w8,w12,w15],[0,1,5,8,2,10,3,6,7,4,11,12])]
noncomputable def s4_D4 : BTree StP :=(BL s4_G4x0)
set_option maxHeartbeats 0 in theorem s4_C4x0 : K true s4_T s4_t 3 s4_D3 s4_G4x0 = true := by decide +kernel
theorem s4_I4 : LevelNT true s4_T 4 s4_D4 := (LL s4_B s4_W s4_I3 s4_C4x0)
noncomputable def s4_G5x0 : List StP :=[([w1,w3,w8,w12],[0,1,2,3,4,5,6,7,8,12,13,14])]
noncomputable def s4_D5 : BTree StP :=(BL s4_G5x0)
set_option maxHeartbeats 0 in theorem s4_C5x0 : K true s4_T s4_t 4 s4_D4 s4_G5x0 = true := by decide +kernel
theorem s4_I5 : LevelNT true s4_T 5 s4_D5 := (LL s4_B s4_W s4_I4 s4_C5x0)
theorem s4_L : LowN true s4_R s4_T 6 := lowSearchT s4_B s4_I5 5 (rfl)
def s5_T : Nat := 0x1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := rfl
def s5_Z : List SliceD := []
theorem s5_Y : ∀ s ∈ s5_Z, SliceN true s5_R s5_T s := by
  intro s hs; cases hs
def s5_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s5_t : Tabs := (0,7,s5_C.map (mkCut true s5_Z),(RN (RN (RN (RL (1,0)) (RL (3,7))) (RN (RL (4,6)) (RL (4,5)))) (RN (RN (RL (1,5)) (RL (4,0))) (RL (3,2)))),RE)
theorem s5_W : TabsP true s5_R s5_T s5_t := ⟨cutsGoodT s5_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s5_D0 : BTree StP := BL []
theorem s5_I0 : LevelNT true s5_T 0 s5_D0 := levelEmpty
noncomputable def s5_G1x0 : List StP :=[([w1,w16],[1,7]),([w17,w8],[1,7])]
noncomputable def s5_D1 : BTree StP :=(BL s5_G1x0)
set_option maxHeartbeats 0 in theorem s5_C1x0 : K true s5_T s5_t 0 s5_D0 s5_G1x0 = true := by decide +kernel
theorem s5_I1 : LevelNT true s5_T 1 s5_D1 := (LL s5_B s5_W s5_I0 s5_C1x0)
noncomputable def s5_G2x0 : List StP :=[([w4,w1,w8],[1,7,2]),([w18,w1,w8],[0,2,6,4,3]),([w1,w19,w8],[0,1,7,5,3]),([w1,w20,w8],[2,6,1])]
noncomputable def s5_D2 : BTree StP :=(BL s5_G2x0)
set_option maxHeartbeats 0 in theorem s5_C2x0 : K true s5_T s5_t 1 s5_D1 s5_G2x0 = true := by decide +kernel
theorem s5_I2 : LevelNT true s5_T 2 s5_D2 := (LL s5_B s5_W s5_I1 s5_C2x0)
noncomputable def s5_G3x0 : List StP :=[([w1,w3,w8],[0,1,2,3,4,5,6,7])]
noncomputable def s5_D3 : BTree StP :=(BL s5_G3x0)
set_option maxHeartbeats 0 in theorem s5_C3x0 : K true s5_T s5_t 2 s5_D2 s5_G3x0 = true := by decide +kernel
theorem s5_I3 : LevelNT true s5_T 3 s5_D3 := (LL s5_B s5_W s5_I2 s5_C3x0)
theorem s5_L : LowN true s5_R s5_T 4 := lowSearchT s5_B s5_I3 63 (rfl)
def s6_T : Nat := 0x1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := rfl
def s6_Z : List SliceD := []
theorem s6_Y : ∀ s ∈ s6_Z, SliceN true s6_R s6_T s := by
  intro s hs; cases hs
def s6_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s6_t : Tabs := (0,7,s6_C.map (mkCut true s6_Z),(RN (RN (RN (RL (1,0)) (RL (4,5))) (RN (RL (2,6)) (RL (4,0)))) (RN (RN (RL (1,5)) (RL (4,6))) (RL (2,0)))),RE)
theorem s6_W : TabsP true s6_R s6_T s6_t := ⟨cutsGoodT s6_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s6_D0 : BTree StP := BL []
theorem s6_I0 : LevelNT true s6_T 0 s6_D0 := levelEmpty
noncomputable def s6_G1x0 : List StP :=[([w20,w8],[1,5])]
noncomputable def s6_D1 : BTree StP :=(BL s6_G1x0)
set_option maxHeartbeats 0 in theorem s6_C1x0 : K true s6_T s6_t 0 s6_D0 s6_G1x0 = true := by decide +kernel
theorem s6_I1 : LevelNT true s6_T 1 s6_D1 := (LL s6_B s6_W s6_I0 s6_C1x0)
noncomputable def s6_G2x0 : List StP :=[([w21,w3,w8],[0,2,3]),([w18,w1,w8],[0,2,3]),([w1,w20,w8],[2,7,1]),([w3,w20,w8],[2,3,7,4]),([w20,w8],[1,5,2,7])]
noncomputable def s6_D2 : BTree StP :=(BL s6_G2x0)
set_option maxHeartbeats 0 in theorem s6_C2x0 : K true s6_T s6_t 1 s6_D1 s6_G2x0 = true := by decide +kernel
theorem s6_I2 : LevelNT true s6_T 2 s6_D2 := (LL s6_B s6_W s6_I1 s6_C2x0)
noncomputable def s6_G3x0 : List StP :=[([w1,w3,w8],[0,1,2,3,4,5,6])]
noncomputable def s6_D3 : BTree StP :=(BL s6_G3x0)
set_option maxHeartbeats 0 in theorem s6_C3x0 : K true s6_T s6_t 2 s6_D2 s6_G3x0 = true := by decide +kernel
theorem s6_I3 : LevelNT true s6_T 3 s6_D3 := (LL s6_B s6_W s6_I2 s6_C3x0)
theorem s6_L : LowN true s6_R s6_T 4 := lowSearchT s6_B s6_I3 63 (rfl)
def s7_T : Nat := 0x3dc03dc03dc03dc03dc03dc03dc03dc
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,0,8)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := rfl
def s7_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,2,3]),(0x55555555555555555555555555555555,4,[1,2,3]),(0x33333333333333333333333333333333,4,[3,0,2])]
theorem s7_Y : ∀ s ∈ s7_Z, SliceN true s7_R s7_T s := by
  unfold s7_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s7_B s5_B s5_L rfl,mkSlice (w:=0) s7_B s6_B s6_L rfl,mkSlice (w:=0) s7_B s5_B s5_L rfl,by simp⟩
def s7_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RL (2,[])) (RL (0,[(0,1,2)]))) (RL (1,[]))) (RN (RN (RL (0,[])) (RL (0,[(0,1,2),(1,0,3)]))) (RL (0,[(3,1,2)]))))
def s7_t : Tabs := (6,16,s7_C.map (mkCut true s7_Z),(RN (RN (RN (RN (RL (2,0)) (RL (8,10))) (RN (RL (4,12)) (RL (9,11)))) (RN (RN (RL (4,0)) (RL (2,14))) (RN (RL (9,13)) (RL (6,10))))) (RN (RN (RN (RL (2,10)) (RL (9,1))) (RN (RL (7,5)) (RL (7,14)))) (RN (RN (RL (4,5)) (RL (8,12))) (RN (RL (3,11)) (RL (7,15)))))),RE)
theorem s7_W : TabsP true s7_R s7_T s7_t := ⟨cutsGoodT s7_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s7_D2 : BTree StP := BL []
theorem s7_I2 : LevelNT true s7_T 2 s7_D2 := levelEmpty
noncomputable def s7_G3x0 : List StP :=[([w1,w8,w22,w12],[1,2,3,4,6,16,5,22])]
noncomputable def s7_D3 : BTree StP :=(BL s7_G3x0)
set_option maxHeartbeats 0 in theorem s7_C3x0 : K true s7_T s7_t 2 s7_D2 s7_G3x0 = true := by decide +kernel
theorem s7_I3 : LevelNT true s7_T 3 s7_D3 := (LL s7_B s7_W s7_I2 s7_C3x0)
noncomputable def s7_G4x0 : List StP :=[([w23,w1,w3,w8,w12],[1,4,6,2,7,10,3,5,11,12,18,19]),([w24,w1,w3,w8,w12],[1,4,13,3,5,2,11,6,12,14,20,19]),([w1,w3,w25,w8,w12],[0,1,4,2,3,6,10,5,12,15,21,17,19]),([w1,w3,w8,w12,w26],[1,4,6,5,12,16,2,3,15,7,18,19])]
noncomputable def s7_D4 : BTree StP :=(BL s7_G4x0)
set_option maxHeartbeats 0 in theorem s7_C4x0 : K true s7_T s7_t 3 s7_D3 s7_G4x0 = true := by decide +kernel
theorem s7_I4 : LevelNT true s7_T 4 s7_D4 := (LL s7_B s7_W s7_I3 s7_C4x0)
noncomputable def s7_G5x0 : List StP :=[([w1,w3,w8,w12],[0,1,2,3,4,5,6,7,8,9,17,18,19])]
noncomputable def s7_D5 : BTree StP :=(BL s7_G5x0)
set_option maxHeartbeats 0 in theorem s7_C5x0 : K true s7_T s7_t 4 s7_D4 s7_G5x0 = true := by decide +kernel
theorem s7_I5 : LevelNT true s7_T 5 s7_D5 := (LL s7_B s7_W s7_I4 s7_C5x0)
theorem s7_L : LowN true s7_R s7_T 6 := lowSearchT s7_B s7_I5 5 (rfl)
def s8_T : Nat := 0x25a025a025a025a025a025a025a025a
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,3,11)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := rfl
def s8_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,4,[0,2,3]),(0x33333333333333333333333333333333,4,[0,3,2])]
theorem s8_Y : ∀ s ∈ s8_Z, SliceN true s8_R s8_T s := by
  unfold s8_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=2) s8_B s2_B s2_L rfl,mkSlice (w:=0) s8_B s5_B s5_L rfl,by simp⟩
def s8_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (0,[])) (RL (1,[(1,0,1)]))) (RL (1,[(3,1,2)]))) (RN (RN (RL (0,[(2,0,2)])) (RL (1,[(3,0,1),(2,2,3)]))) (RL (1,[(0,1,2)])))) (RN (RN (RN (RL (1,[])) (RL (0,[(1,1,2)]))) (RL (1,[(3,0,1)]))) (RN (RN (RL (0,[(2,1,2)])) (RL (1,[(0,1,2),(1,0,3)]))) (RL (0,[(1,0,2)])))))
def s8_t : Tabs := (12,21,s8_C.map (mkCut true s8_Z),(RN (RN (RN (RN (RN (RL (1,0)) (RL (9,12))) (RL (9,13))) (RN (RN (RL (9,11)) (RL (3,2))) (RL (4,0)))) (RN (RN (RN (RL (3,11)) (RL (4,8))) (RL (4,14))) (RN (RL (6,7)) (RL (3,0))))) (RN (RN (RN (RN (RL (1,5)) (RL (1,8))) (RL (4,13))) (RN (RL (6,2)) (RL (4,5)))) (RN (RN (RN (RL (4,12)) (RL (3,7))) (RL (1,13))) (RN (RL (9,8)) (RL (3,5)))))),RE)
theorem s8_W : TabsP true s8_R s8_T s8_t := ⟨cutsGoodT s8_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s8_D2 : BTree StP := BL []
theorem s8_I2 : LevelNT true s8_T 2 s8_D2 := levelEmpty
noncomputable def s8_G3x0 : List StP :=[([w1,w3,w8,w27],[1,3,4,13,6,21,17])]
noncomputable def s8_G3x1 : List StP :=[([w28,w1,w3,w8],[2,3,4,14,7,20,8]),([w9,w5,w3,w12],[3,4,5,1,15,13,6,17]),([w29,w3,w8,w12],[1,2,3,4,6,7]),([w30,w1,w3,w8],[1,2,3,4,6,7]),([w31,w1,w3,w12],[1,2,3,6,7,19,10,5,32]),([w1,w3,w8,w32],[1,2,3,4,6,7]),([w1,w3,w33,w12],[1,2,3,19,6,21]),([w3,w8,w34,w12],[1,2,3,6,21,19,4,5,33])]
noncomputable def s8_D3 : BTree StP :=(BN (BL s8_G3x0) (BL s8_G3x1))
set_option maxHeartbeats 0 in theorem s8_C3x0 : K true s8_T s8_t 2 s8_D2 s8_G3x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s8_C3x1 : K true s8_T s8_t 2 s8_D2 s8_G3x1 = true := by decide +kernel
theorem s8_I3 : LevelNT true s8_T 3 s8_D3 := (LN (LL s8_B s8_W s8_I2 s8_C3x0) (LL s8_B s8_W s8_I2 s8_C3x1))
noncomputable def s8_G4x0 : List StP :=[([w23,w1,w3,w8,w12],[1,5,7,3,9,2,4,8,12,25,26]),([w9,w1,w3,w8,w12],[0,3,4,5,6,7,1,2,13,14,22,23]),([w35,w1,w3,w8,w12],[0,3,5,4,1,13,2,15,14,6,17,22,23]),([w1,w3,w8,w12,w26],[1,5,7,4,9,2,3,19,11,8,31,23])]
noncomputable def s8_G4x1 : List StP :=[([w14,w1,w3,w8,w12],[2,5,6,4,8,1,3,9,10,11,24,23]),([w24,w1,w3,w8,w12],[1,5,8,2,4,6,12,3,11,7,9,22,23]),([w5,w1,w3,w8,w12],[0,3,4,5,1,2,13,14,15,16,22,23]),([w36,w1,w3,w8,w12],[0,2,5,1,3,6,15,4,10,8,9,27,22]),([w37,w1,w3,w8,w12],[2,5,9,1,4,6,15,3,11,8,18,22,23]),([w1,w3,w25,w8,w12],[0,1,5,2,3,6,15,4,8,9,19,28,22]),([w1,w3,w8,w6,w12],[0,3,5,4,2,14,1,16,13,7,17,22,23]),([w1,w3,w8,w12,w15],[2,5,6,3,8,1,18,4,9,29,30])]
noncomputable def s8_D4 : BTree StP :=(BN (BL s8_G4x0) (BL s8_G4x1))
set_option maxHeartbeats 0 in theorem s8_C4x0 : K true s8_T s8_t 3 s8_D3 s8_G4x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s8_C4x1 : K true s8_T s8_t 3 s8_D3 s8_G4x1 = true := by decide +kernel
theorem s8_I4 : LevelNT true s8_T 4 s8_D4 := (LN (LL s8_B s8_W s8_I3 s8_C4x0) (LL s8_B s8_W s8_I3 s8_C4x1))
noncomputable def s8_G5x0 : List StP :=[([w1,w3,w8,w12],[0,1,2,3,4,5,6,7,8,9,22,23])]
noncomputable def s8_D5 : BTree StP :=(BL s8_G5x0)
set_option maxHeartbeats 0 in theorem s8_C5x0 : K true s8_T s8_t 4 s8_D4 s8_G5x0 = true := by decide +kernel
theorem s8_I5 : LevelNT true s8_T 5 s8_D5 := (LL s8_B s8_W s8_I4 s8_C5x0)
theorem s8_L : LowN true s8_R s8_T 6 := lowSearchT s8_B s8_I5 5 (rfl)
def s9_T : Nat := 0x2afe2afe2afe2afe2afe2afe2afe2afe
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := rfl
def s9_Z : List SliceD := []
theorem s9_Y : ∀ s ∈ s9_Z, SliceN true s9_R s9_T s := by
  intro s hs; cases hs
def s9_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s9_t : Tabs := (0,10,s9_C.map (mkCut true s9_Z),(RN (RN (RN (RN (RL (1,0)) (RL (4,12))) (RL (4,0))) (RN (RL (13,15)) (RL (7,15)))) (RN (RN (RN (RL (2,0)) (RL (13,12))) (RL (11,15))) (RN (RL (2,10)) (RL (11,10))))),RE)
theorem s9_W : TabsP true s9_R s9_T s9_t := ⟨cutsGoodT s9_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s9_D3 : BTree StP := BL []
theorem s9_I3 : LevelNT true s9_T 3 s9_D3 := levelEmpty
noncomputable def s9_G4x0 : List StP :=[([w1,w3,w8,w12],[1,2,3,4,5,6,7,8,9,10])]
noncomputable def s9_D4 : BTree StP :=(BL s9_G4x0)
set_option maxHeartbeats 0 in theorem s9_C4x0 : K true s9_T s9_t 3 s9_D3 s9_G4x0 = true := by decide +kernel
theorem s9_I4 : LevelNT true s9_T 4 s9_D4 := (LL s9_B s9_W s9_I3 s9_C4x0)
theorem s9_L : LowN true s9_R s9_T 5 := lowSearchT s9_B s9_I4 5 (rfl)
def s10_T : Nat := 0x3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := rfl
def s10_Z : List SliceD := []
theorem s10_Y : ∀ s ∈ s10_Z, SliceN true s10_R s10_T s := by
  intro s hs; cases hs
def s10_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s10_t : Tabs := (0,6,s10_C.map (mkCut true s10_Z),(RN (RN (RN (RL (1,0)) (RL (3,7))) (RL (5,7))) (RN (RN (RL (2,0)) (RL (4,0))) (RL (2,6)))),RE)
theorem s10_W : TabsP true s10_R s10_T s10_t := ⟨cutsGoodT s10_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s10_D0 : BTree StP := BL []
theorem s10_I0 : LevelNT true s10_T 0 s10_D0 := levelEmpty
noncomputable def s10_G1x0 : List StP :=[([w3,w38],[1,4]),([w39,w8],[1,3])]
noncomputable def s10_D1 : BTree StP :=(BL s10_G1x0)
set_option maxHeartbeats 0 in theorem s10_C1x0 : K true s10_T s10_t 0 s10_D0 s10_G1x0 = true := by decide +kernel
theorem s10_I1 : LevelNT true s10_T 1 s10_D1 := (LL s10_B s10_W s10_I0 s10_C1x0)
noncomputable def s10_G2x0 : List StP :=[([w9,w3,w8],[0,2,3,1,5]),([w21,w3,w8],[0,4,6,1,3]),([w3,w20,w8],[4,6,2]),([w3,w8,w6],[2,3,4])]
noncomputable def s10_D2 : BTree StP :=(BL s10_G2x0)
set_option maxHeartbeats 0 in theorem s10_C2x0 : K true s10_T s10_t 1 s10_D1 s10_G2x0 = true := by decide +kernel
theorem s10_I2 : LevelNT true s10_T 2 s10_D2 := (LL s10_B s10_W s10_I1 s10_C2x0)
noncomputable def s10_G3x0 : List StP :=[([w1,w3,w8],[0,1,2,3,4,5,6])]
noncomputable def s10_D3 : BTree StP :=(BL s10_G3x0)
set_option maxHeartbeats 0 in theorem s10_C3x0 : K true s10_T s10_t 2 s10_D2 s10_G3x0 = true := by decide +kernel
theorem s10_I3 : LevelNT true s10_T 3 s10_D3 := (LL s10_B s10_W s10_I2 s10_C3x0)
theorem s10_L : LowN true s10_R s10_T 4 := lowSearchT s10_B s10_I3 63 (rfl)
def s11_T : Nat := 0xf73f2000f73f2000f73f2000f73f2
def s11_R : List Nat := [0,1,2,3,4]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8),(4,0,16)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := rfl
def s11_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,6,[4,3,1,2]),(0x55555555555555555555555555555555,6,[1,2,3,4]),(0xcccccccccccccccccccccccccccccccc,6,[2,0,4,3]),(0xffff0000ffff0000ffff0000ffff,5,[2,0,3,1]),(0x88888888888888888888888888888888,4,[2,4,3]),(0x44444444444444444444444444444444,4,[2,3,4]),(0x11111111111111111111111111111111,4,[2,3,4]),(0x5050505050505050505050505050505,4,[4,1,3]),(0x3030303030303030303030303030303,4,[0,3,4]),(0xaa00aa00aa00aa00aa00aa00aa00aa,4,[2,4,1]),(0x330033003300330033003300330033,4,[0,2,4]),(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a,3,[3,1,4])]
theorem s11_Y : ∀ s ∈ s11_Z, SliceN true s11_R s11_T s := by
  unfold s11_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSliceN (w:=1) s11_B s4_B s4_L rfl,mkSlice (w:=0) s11_B s7_B s7_L rfl,mkSlice (w:=2) s11_B s8_B s8_L rfl,mkSlice (w:=0) s11_B s9_B s9_L rfl,mkSlice (w:=3) s11_B s2_B s2_L rfl,mkSlice (w:=2) s11_B s5_B s5_L rfl,mkSlice (w:=0) s11_B s6_B s6_L rfl,mkSlice (w:=0) s11_B s5_B s5_L rfl,mkSlice (w:=0) s11_B s10_B s10_L rfl,mkSliceN (w:=1) s11_B s1_B s1_L rfl,mkSlice (w:=0) s11_B s10_B s10_L rfl,mkSliceN (w:=1) s11_B s3_B s3_L rfl,by simp⟩
def s11_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RL (0,[])) (RL (2,[(2,0,3)]))) (RL (0,[(1,0,3)]))) (RN (RN (RL (10,[])) (RL (1,[(0,2,3)]))) (RL (6,[(1,0,1)])))) (RN (RN (RN (RL (7,[])) (RL (9,[(1,1,2)]))) (RL (4,[]))) (RN (RL (2,[(2,2,3)])) (RL (10,[(1,0,2)]))))) (RN (RN (RN (RN (RL (2,[])) (RL (2,[(1,0,2),(3,3,4)]))) (RL (1,[(1,2,3)]))) (RN (RL (9,[])) (RL (9,[(3,1,2)])))) (RN (RN (RN (RL (3,[])) (RL (4,[(1,1,2)]))) (RL (10,[(2,0,2)]))) (RN (RL (2,[(3,0,2)])) (RL (11,[])))))) (RN (RN (RN (RN (RN (RL (1,[])) (RL (0,[(1,0,3),(3,1,4)]))) (RL (2,[(1,0,2)]))) (RN (RN (RL (0,[(3,0,2)])) (RL (2,[(3,0,3),(1,2,4)]))) (RL (7,[(1,0,1)])))) (RN (RN (RN (RL (6,[])) (RL (2,[(0,0,3)]))) (RL (7,[(3,0,1)]))) (RN (RL (0,[(2,0,3)])) (RL (2,[(2,0,2)]))))) (RN (RN (RN (RN (RL (5,[])) (RL (2,[(3,0,3)]))) (RL (2,[(1,2,3)]))) (RN (RL (1,[(3,2,3)])) (RL (8,[(1,0,2)])))) (RN (RN (RN (RL (8,[])) (RL (2,[(0,2,3)]))) (RL (1,[(2,2,3)]))) (RN (RL (2,[(1,0,3)])) (RL (2,[(3,2,3)])))))))
def s11_t : Tabs := (42,52,s11_C.map (mkCut true s11_Z),(RN (RN (RN (RN (RN (RN (RL (1,0)) (RL (12,24))) (RN (RL (4,22)) (RL (14,20)))) (RN (RN (RL (19,23)) (RL (8,28))) (RL (12,0)))) (RN (RN (RN (RL (7,15)) (RL (16,0))) (RL (1,25))) (RN (RN (RL (14,10)) (RL (14,24))) (RL (4,2))))) (RN (RN (RN (RN (RL (4,0)) (RL (18,2))) (RN (RL (1,21)) (RL (19,11)))) (RN (RN (RL (8,24)) (RL (6,28))) (RL (6,0)))) (RN (RN (RN (RL (19,3)) (RL (5,20))) (RL (17,25))) (RN (RN (RL (7,3)) (RL (13,20))) (RL (6,20)))))) (RN (RN (RN (RN (RN (RL (1,3)) (RL (12,20))) (RN (RL (16,20)) (RL (19,31)))) (RN (RN (RL (8,10)) (RL (18,10))) (RL (17,21)))) (RN (RN (RN (RL (16,24)) (RL (13,29))) (RL (8,0))) (RN (RN (RL (14,30)) (RL (13,24))) (RL (8,2))))) (RN (RN (RN (RN (RL (4,20)) (RL (4,28))) (RN (RL (19,27)) (RL (19,15)))) (RN (RN (RL (13,15)) (RL (16,28))) (RL (7,23)))) (RN (RN (RN (RL (14,15)) (RL (5,22))) (RL (1,11))) (RN (RN (RL (9,25)) (RL (6,22))) (RL (6,10))))))),RE)
theorem s11_W : TabsP true s11_R s11_T s11_t := ⟨cutsGoodT s11_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s11_D3 : BTree StP := BL []
theorem s11_I3 : LevelNT true s11_T 3 s11_D3 := levelEmpty
noncomputable def s11_G4x0 : List StP :=[([w40,w8,w12,w41,w42],[2,3,5,10,6,15,18,28]),([w43,w8,w12,w41,w42],[1,2,3,31,5,10,6,15,28,18]),([w44,w3,w8,w45,w46],[1,2,3,9,20,10,21,15,11,49]),([w44,w8,w12,w45,w42],[1,3,5,8,18,31,2,24,4,28,25,49]),([w1,w12,w47,w45,w48],[1,2,22,23,18,8,19,4,39]),([w49,w50,w8,w12,w45],[1,2,4,22,11,8,12,25,13,14]),([w8,w26,w51,w42,w46],[1,8,2,12,5,7,3])]
noncomputable def s11_G4x1 : List StP :=[([w52,w44,w8,w12,w45],[3,4,11,5,2,15,12,1,25,8,75]),([w8,w12,w53,w45,w42],[1,3,22,6,13,8,31,7,4]),([w8,w12,w47,w45,w51],[2,3,22,6,1,39,13,8,7,4])]
noncomputable def s11_G4x2 : List StP :=[([w54,w55,w8,w12,w51],[1,8,2,12,19,13,21,5]),([w56,w57,w1,w12,w42],[1,2,5,6,10,3,15,13,18,26]),([w56,w1,w26,w42,w46],[1,8,2,12,5,35,3]),([w58,w1,w3,w8,w12],[1,8,2,12,19,13,21,5]),([w59,w1,w3,w8,w45],[1,2,21,48,32,5,22,8,25]),([w60,w1,w3,w12,w45],[1,2,19,3,32,10,11,15,22,8,14]),([w3,w12,w53,w45,w48],[1,2,22,20,9,12,4,31,16]),([w8,w12,w45,w51,w61],[3,22,18,6,1,8,39,13,14])]
noncomputable def s11_D4 : BTree StP :=(BN (BN (BL s11_G4x0) (BL s11_G4x1)) (BL s11_G4x2))
set_option maxHeartbeats 0 in theorem s11_C4x0 : K true s11_T s11_t 3 s11_D3 s11_G4x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s11_C4x1 : K true s11_T s11_t 3 s11_D3 s11_G4x1 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s11_C4x2 : K true s11_T s11_t 3 s11_D3 s11_G4x2 = true := by decide +kernel
theorem s11_I4 : LevelNT true s11_T 4 s11_D4 := (LN (LN (LL s11_B s11_W s11_I3 s11_C4x0) (LL s11_B s11_W s11_I3 s11_C4x1)) (LL s11_B s11_W s11_I3 s11_C4x2))
noncomputable def s11_G5x0 : List StP :=[([w40,w3,w8,w12,w45,w41],[0,2,3,5,6,9,10,15,4,11,63]),([w43,w62,w3,w8,w12,w45],[2,13,18,1,4,14,8,10,39,5,56,58,63]),([w43,w3,w8,w12,w45,w41],[0,2,3,5,6,9,1,10,4,15,11,16,63]),([w55,w1,w3,w8,w12,w48],[1,8,2,12,4,5,6,37,19,21,33,18,56]),([w55,w1,w3,w8,w12,w63],[1,8,2,12,4,11,32,44,19,21,56]),([w57,w64,w3,w8,w12,w45],[2,4,5,11,6,1,8,10,12,31,26,56])]
noncomputable def s11_G5x1 : List StP :=[([w43,w3,w8,w12,w45,w63],[2,1,8,12,4,11,32,44,3,39,31,22,37]),([w56,w1,w3,w65,w12,w45],[1,2,5,6,8,41,12,7,3,4]),([w66,w1,w3,w8,w67,w45],[1,2,13,26,10,36,8,7,22,11]),([w55,w1,w3,w8,w12,w45],[1,2,5,6,13,26,10,8,37,7,4]),([w55,w1,w3,w8,w12,w46],[1,8,2,12,11,13,18,37,19,21,34,6,56]),([w62,w68,w3,w8,w12,w45],[2,4,16,13,18,1,8,10,31,6,56,58,63]),([w24,w1,w3,w8,w69,w45],[1,2,4,16,10,3,50,8,31,22,13,6,23]),([w70,w1,w3,w8,w12,w41],[1,2,5,6,3,4,15,28,11,19,10,16,37,18,94]),([w57,w1,w3,w8,w12,w45],[1,2,4,5,6,16,10,3,15,31,13,56,63])]
noncomputable def s11_G5x2 : List StP :=[([w57,w71,w3,w8,w12,w45],[2,4,5,6,1,11,10,3,15,28,13,63])]
noncomputable def s11_G5x3 : List StP :=[([w62,w1,w3,w8,w26,w45],[1,2,4,5,8,16,12,22,21,32,31,25,13,77]),([w62,w1,w8,w12,w45,w42],[1,13,26,2,31,14,10,8,4,5,28,12,56,61,73]),([w1,w3,w72,w26,w45,w46],[1,2,8,11,12,3,38,6,5,49,37,18]),([w1,w3,w8,w73,w26,w45],[1,2,4,7,8,5,12,32,25,13,6,77]),([w1,w8,w12,w45,w74,w75],[1,22,13,23,26,2,4,39,10,12,14,60,56,73]),([w1,w8,w12,w45,w42,w76],[1,3,22,26,23,8,2,12,32,31,38,14,89]),([w8,w12,w26,w45,w51,w42],[0,1,8,2,28,12,7,5,3,39,32,31,22,13])]
noncomputable def s11_G5x4 : List StP :=[([w56,w3,w12,w26,w45,w51],[2,1,8,12,16,7,32,3,39,5,22,11,13]),([w62,w1,w3,w8,w45,w63],[1,2,4,5,8,6,12,16,21,31,25,56]),([w1,w3,w26,w45,w48,w46],[1,2,18,8,12,5,34,13,4,32,11,47,49,52,59]),([w1,w8,w12,w45,w41,w42],[0,1,3,5,26,6,2,10,31,11,89,56]),([w3,w8,w26,w45,w51,w46],[0,2,1,8,12,16,5,47,6,3,39,32,11,13,51,57])]
noncomputable def s11_G5x5 : List StP :=[([w62,w1,w3,w8,w45,w46],[1,2,13,6,26,22,11,10,20,21,16,25,34,8,14,56]),([w62,w1,w3,w26,w45,w48],[1,2,22,9,4,5,8,28,12,32,11,34,57,60]),([w1,w3,w8,w77,w45,w46],[1,2,3,9,8,11,12,38,21,5,49]),([w1,w3,w8,w26,w45,w46],[1,2,8,11,12,5,38,6,3,4,32,13,49,42,57]),([w1,w8,w12,w47,w45],[0,1,2,3,4,22,8,7,23,13,10,12,14,60,78]),([w78,w8,w12,w45,w51],[0,2,3,22,20,1,39,8,13,7,10,18,16,12,4,57,58])]
noncomputable def s11_G5x6 : List StP :=[([w1,w3,w8,w79,w26,w46],[1,2,8,12,5,11,37,38,3,4,49,6]),([w1,w8,w12,w45,w74,w42],[1,22,13,23,26,2,4,31,28,10,12,14,56,58,73]),([w1,w8,w12,w45,w42,w63],[1,8,2,12,31,5,6,3,4,28,22,13,18,35]),([w3,w8,w80,w12,w45],[1,3,39,5,10,22,35,8,12,13,18,16,6,58,73]),([w3,w8,w12,w67,w45,w51],[2,13,18,10,16,7,1,8,22,11])]
noncomputable def s11_G5x7 : List StP :=[([w43,w66,w3,w8,w26,w45],[2,1,8,12,4,35,32,3,39,5,22,11,13]),([w43,w24,w3,w8,w45,w46],[0,2,1,3,10,9,11,8,14,4,22,16,13,6]),([w43,w3,w12,w26,w45,w48],[2,1,8,12,4,13,14,18,39,32,5,22,11,59]),([w56,w66,w1,w3,w26,w45],[1,2,8,12,37,32,7,19,3,4,5,22,11,13,18]),([w55,w1,w3,w12,w26,w48],[1,8,2,12,13,37,4,33,6,59]),([w55,w3,w8,w12,w45,w51],[0,2,5,13,18,10,6,1,8,39,37,7]),([w23,w57,w1,w3,w12,w45],[1,2,4,16,10,25,23,3,15,31,5,13,18,63]),([w57,w3,w8,w12,w45,w51],[2,5,6,1,39,16,8,10,12,4,28,13,57,63])]
noncomputable def s11_G5x8 : List StP :=[([w23,w1,w12,w45,w42,w48],[0,1,2,22,23,18,8,31,12,3,4,5,28,45,26,35]),([w62,w1,w81,w8,w12,w45],[1,4,16,13,8,18,2,12,5,56,58,73]),([w24,w1,w8,w45,w42,w46],[1,2,3,26,10,49,8,6,31,22,11,13,23,59,89]),([w3,w8,w12,w82,w45],[1,3,39,22,10,8,35,13,6,12,18,16,24,58,63,73,80])]
noncomputable def s11_G5x9 : List StP :=[([w66,w1,w8,w26,w45,w42],[1,8,2,12,31,7,32,3,4,5,22,13,49]),([w57,w1,w3,w12,w45,w48],[1,2,5,18,6,3,4,15,28,10,19,25,33,26,56]),([w57,w1,w3,w12,w45,w63],[1,2,10,4,16,8,13,26,19,31,25,56]),([w1,w3,w12,w83,w45,w48],[1,2,22,20,8,4,12,38,19,31,13]),([w1,w12,w26,w45,w42,w48],[1,8,2,12,31,13,5,18,4,32,28,22,49,35,59])]
noncomputable def s11_G5x10 : List StP :=[([w54,w55,w1,w8,w12,w45],[0,1,5,6,13,26,8,2,10,4,37,35]),([w54,w57,w1,w8,w12,w45],[1,5,6,2,4,16,10,3,15,31,13,56,73]),([w57,w1,w3,w12,w26,w45],[1,2,4,10,13,16,8,3,19,32,31,5,25,63])]
noncomputable def s11_G5x11 : List StP :=[([w43,w54,w8,w12,w26,w45],[1,8,2,4,12,11,37,3,39,32,31,5,22,13]),([w43,w24,w8,w12,w45,w42],[0,1,2,31,10,3,5,15,4,28,22,25,13,8,14,18,56,59]),([w43,w3,w8,w65,w12,w45],[2,5,6,1,4,8,35,12,3,39]),([w54,w1,w8,w26,w45,w46],[1,8,2,12,11,5,38,6,3,4,32,13,14,59]),([w55,w84,w1,w3,w8,w12],[1,2,13,26,10,8,21,5,37,7,4,6]),([w23,w8,w12,w45,w51,w42],[0,1,2,28,8,12,7,22,3,39,31,5,25,13,6,73]),([w1,w8,w65,w12,w45,w42],[1,5,8,31,2,12,6,7,3,4])]
noncomputable def s11_G5x12 : List StP :=[([w1,w3,w12,w79,w26,w48],[1,2,8,12,4,13,37,38,31,22,11,18]),([w1,w8,w26,w45,w42,w46],[0,1,8,2,12,49,5,13,6,3,32,31,11,42,60])]
noncomputable def s11_G5x13 : List StP :=[([w1,w3,w85,w26,w45,w48],[1,2,8,4,12,22,38,18,31,13,37,6]),([w1,w3,w12,w26,w45,w48],[1,2,8,4,12,13,38,18,32,31,5,22,11,59]),([w3,w8,w12,w45,w86,w51],[3,5,12,9,6,1,8,2,39,35,7,58,56])]
noncomputable def s11_G5x14 : List StP :=[([w87,w62,w1,w3,w8,w45],[0,1,2,21,48,5,6,10,25,9,22,11,13,86]),([w66,w62,w1,w3,w8,w45],[1,2,13,26,21,48,10,8,6,20,5,11]),([w55,w1,w8,w12,w45,w42],[1,5,13,8,18,2,12,6,31,37,35,7]),([w57,w1,w8,w12,w45,w42],[0,1,5,6,2,31,10,3,15,4,28,13,35,89,56]),([w3,w8,w12,w45,w88,w51],[3,22,10,9,20,1,2,39,48,28,12,13,58,56]),([w3,w8,w12,w45,w51,w89],[2,3,5,9,22,1,8,28,39,48,12,6,56,58])]
noncomputable def s11_G5x15 : List StP :=[([w56,w1,w3,w26,w45,w46],[0,1,2,8,12,5,11,18,3,32,16,34,13,37,42,57]),([w57,w1,w3,w26,w45,w46],[1,2,3,20,10,11,38,8,4,32,13,49,63]),([w1,w8,w12,w45,w61],[0,1,3,22,26,23,8,14,7,2,10,13,12,4,60,58]),([w1,w8,w12,w41,w42],[0,1,2,3,31,5,10,6,26,8,7,12,14,61,89,94]),([w3,w8,w12,w53,w45],[0,1,2,3,4,22,16,8,20,13,10,48,12,57,63,80]),([w3,w8,w12,w45,w51,w63],[2,1,8,12,39,16,32,44,3,4,28,22,7])]
noncomputable def s11_G5x16 : List StP :=[([w54,w8,w12,w26,w45,w51],[0,1,8,2,39,12,16,3,4,32,5,28,22,13,59]),([w66,w1,w3,w26,w45,w48],[1,2,8,12,4,13,28,18,32,5,22,34,37,59]),([w55,w1,w3,w8,w26,w46],[1,8,2,12,5,37,11,34,18,42]),([w1,w3,w12,w90,w26,w45],[1,2,11,7,10,8,13,32,5,25,18,63])]
noncomputable def s11_G5x17 : List StP :=[([w54,w1,w8,w12,w45,w63],[1,8,2,12,4,16,32,44,3,31,22,37]),([w56,w1,w8,w12,w42,w46],[0,1,8,2,12,14,18,6,35,3,5,49,61]),([w55,w70,w1,w3,w8,w12],[1,2,5,6,8,12,19,13,37,7,11,18])]
noncomputable def s11_G5x18 : List StP :=[([w54,w62,w1,w8,w12,w45],[1,13,26,2,4,16,10,8,31,5,58,73,92]),([w55,w91,w1,w3,w8,w12],[0,1,2,8,12,19,13,21,5,37,7,18,6]),([w23,w1,w3,w92,w12,w45],[1,2,4,16,8,12,22,18,44,9,3,31,5]),([w84,w1,w3,w8,w12,w74],[1,2,13,26,36,11,4,28,10,5,16,8,14,37,6]),([w62,w1,w3,w8,w12,w45],[1,2,4,16,13,26,10,8,31,5,56,58,63]),([w44,w3,w8,w12,w45],[0,1,2,3,4,5,11,8,12,15,48,18,25,75,57,63]),([w8,w12,w51,w42,w46],[0,1,8,2,3,12,13,28,6,15,10,7,5,89,91,59])]
noncomputable def s11_G5x19 : List StP :=[([w43,w3,w8,w26,w45,w46],[2,1,8,12,11,5,14,6,3,4,32,16,13,42,57]),([w23,w3,w12,w45,w51,w48],[0,2,1,22,20,18,8,39,12,3,4,5,28,16,46,9]),([w62,w1,w50,w8,w12,w45],[0,1,4,13,26,14,8,2,10,39,6,56,58]),([w3,w8,w12,w45,w88,w93],[3,22,10,9,20,12,2,39,31,13,58,73]),([w3,w8,w12,w45,w86,w94],[3,5,12,9,6,1,8,2,39,35,58,73]),([w3,w12,w26,w45,w51,w48],[2,1,8,12,39,13,5,18,4,32,28,22,16,47,59])]
noncomputable def s11_G5x20 : List StP :=[([w62,w49,w3,w8,w12,w45],[0,2,4,11,13,18,10,1,8,31,5,56,73]),([w3,w8,w12,w45,w74,w95],[2,22,13,18,20,10,4,31,16,57,73,80])]
noncomputable def s11_G5x21 : List StP :=[([w96,w57,w1,w3,w12,w45],[0,1,2,19,10,11,25,23,3,15,4,5,13,14,26]),([w56,w57,w1,w3,w12,w45],[0,1,2,5,6,19,10,11,3,15,4,13,18,26]),([w56,w1,w12,w26,w45,w42],[0,1,8,2,12,35,5,3,32,31,22,11,13,18,7,59]),([w1,w3,w8,w12,w74,w46],[1,2,11,13,8,12,18,4,36,16,34,14,6,57]),([w1,w3,w8,w67,w45,w46],[1,2,13,6,8,11,12,5,38,3,36,32,34,14,56]),([w1,w3,w8,w69,w26,w45],[1,2,4,5,8,12,16,6,3,32,31,13,42,56]),([w1,w3,w92,w12,w26,w45],[1,2,4,13,8,12,16,18,32,31,5,22,59])]
noncomputable def s11_G5x22 : List StP :=[([w43,w55,w3,w8,w12,w45],[2,5,6,13,18,1,8,10,4,37,35,7]),([w43,w57,w3,w8,w12,w45],[2,5,6,1,4,11,10,3,15,39,31,13,56,83]),([w62,w24,w1,w3,w8,w45],[1,2,4,16,5,10,25,9,31,22,13,6,57,60,86]),([w1,w3,w8,w85,w45,w63],[0,1,2,8,4,12,51,5,6,3,37]),([w1,w3,w8,w12,w79,w63],[0,1,2,8,4,12,16,32,52,3,31,22]),([w1,w3,w8,w12,w45,w63],[1,2,8,4,12,16,32,44,3,31,22,37]),([w1,w3,w8,w12,w41,w48],[1,2,4,5,8,12,6,28,11,3,33,18,42,56]),([w1,w3,w65,w12,w45,w48],[1,2,5,18,8,4,12,28,13,6,32,41,33,56])]
noncomputable def s11_G5x23 : List StP :=[([w62,w3,w8,w12,w45,w51],[2,13,18,1,39,16,10,8,4,5,28,73,58,93])]
noncomputable def s11_G5x24 : List StP :=[([w43,w8,w12,w26,w45,w42],[1,8,2,31,12,35,5,3,4,32,28,22,13,14]),([w54,w1,w12,w26,w45,w48],[1,8,2,12,4,13,38,18,32,31,5,22,11,59]),([w1,w3,w72,w12,w45,w63],[0,1,2,8,11,12,32,38,5,22,13,14,37,6]),([w1,w8,w12,w67,w45,w42],[1,13,8,14,7,2,12,18,22,11]),([w3,w8,w12,w45,w74,w51],[2,22,13,18,20,1,4,39,28,10,16,56,80])]
noncomputable def s11_D5 : BTree StP :=(BN (BN (BN (BN (BL s11_G5x0) (BN (BN (BL s11_G5x1) (BL ([] : List StP))) (BL s11_G5x2))) (BN (BN (BL s11_G5x3) (BL s11_G5x4)) (BN (BL s11_G5x5) (BL s11_G5x6)))) (BN (BN (BL s11_G5x7) (BN (BN (BL s11_G5x8) (BL s11_G5x9)) (BL s11_G5x10))) (BL s11_G5x11))) (BN (BN (BN (BN (BL s11_G5x12) (BN (BL s11_G5x13) (BL s11_G5x14))) (BN (BL s11_G5x15) (BL s11_G5x16))) (BN (BL s11_G5x17) (BL s11_G5x18))) (BN (BL s11_G5x19) (BN (BN (BN (BL s11_G5x20) (BL s11_G5x21)) (BN (BL s11_G5x22) (BL s11_G5x23))) (BL s11_G5x24)))))
set_option maxHeartbeats 0 in theorem s11_C5x0 : K true s11_T s11_t 4 s11_D4 s11_G5x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s11_C5x1 : K true s11_T s11_t 4 s11_D4 s11_G5x1 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s11_C5x2 : K true s11_T s11_t 4 s11_D4 s11_G5x2 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s11_C5x3 : K true s11_T s11_t 4 s11_D4 s11_G5x3 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s11_C5x4 : K true s11_T s11_t 4 s11_D4 s11_G5x4 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s11_C5x5 : K true s11_T s11_t 4 s11_D4 s11_G5x5 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s11_C5x6 : K true s11_T s11_t 4 s11_D4 s11_G5x6 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s11_C5x7 : K true s11_T s11_t 4 s11_D4 s11_G5x7 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s11_C5x8 : K true s11_T s11_t 4 s11_D4 s11_G5x8 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s11_C5x9 : K true s11_T s11_t 4 s11_D4 s11_G5x9 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s11_C5x10 : K true s11_T s11_t 4 s11_D4 s11_G5x10 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s11_C5x11 : K true s11_T s11_t 4 s11_D4 s11_G5x11 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s11_C5x12 : K true s11_T s11_t 4 s11_D4 s11_G5x12 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s11_C5x13 : K true s11_T s11_t 4 s11_D4 s11_G5x13 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s11_C5x14 : K true s11_T s11_t 4 s11_D4 s11_G5x14 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s11_C5x15 : K true s11_T s11_t 4 s11_D4 s11_G5x15 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s11_C5x16 : K true s11_T s11_t 4 s11_D4 s11_G5x16 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s11_C5x17 : K true s11_T s11_t 4 s11_D4 s11_G5x17 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s11_C5x18 : K true s11_T s11_t 4 s11_D4 s11_G5x18 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s11_C5x19 : K true s11_T s11_t 4 s11_D4 s11_G5x19 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s11_C5x20 : K true s11_T s11_t 4 s11_D4 s11_G5x20 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s11_C5x21 : K true s11_T s11_t 4 s11_D4 s11_G5x21 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s11_C5x22 : K true s11_T s11_t 4 s11_D4 s11_G5x22 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s11_C5x23 : K true s11_T s11_t 4 s11_D4 s11_G5x23 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s11_C5x24 : K true s11_T s11_t 4 s11_D4 s11_G5x24 = true := by decide +kernel
theorem s11_I5 : LevelNT true s11_T 5 s11_D5 := (LN (LN (LN (LN (LL s11_B s11_W s11_I4 s11_C5x0) (LN (LN (LL s11_B s11_W s11_I4 s11_C5x1) levelEmpty) (LL s11_B s11_W s11_I4 s11_C5x2))) (LN (LN (LL s11_B s11_W s11_I4 s11_C5x3) (LL s11_B s11_W s11_I4 s11_C5x4)) (LN (LL s11_B s11_W s11_I4 s11_C5x5) (LL s11_B s11_W s11_I4 s11_C5x6)))) (LN (LN (LL s11_B s11_W s11_I4 s11_C5x7) (LN (LN (LL s11_B s11_W s11_I4 s11_C5x8) (LL s11_B s11_W s11_I4 s11_C5x9)) (LL s11_B s11_W s11_I4 s11_C5x10))) (LL s11_B s11_W s11_I4 s11_C5x11))) (LN (LN (LN (LN (LL s11_B s11_W s11_I4 s11_C5x12) (LN (LL s11_B s11_W s11_I4 s11_C5x13) (LL s11_B s11_W s11_I4 s11_C5x14))) (LN (LL s11_B s11_W s11_I4 s11_C5x15) (LL s11_B s11_W s11_I4 s11_C5x16))) (LN (LL s11_B s11_W s11_I4 s11_C5x17) (LL s11_B s11_W s11_I4 s11_C5x18))) (LN (LL s11_B s11_W s11_I4 s11_C5x19) (LN (LN (LN (LL s11_B s11_W s11_I4 s11_C5x20) (LL s11_B s11_W s11_I4 s11_C5x21)) (LN (LL s11_B s11_W s11_I4 s11_C5x22) (LL s11_B s11_W s11_I4 s11_C5x23))) (LL s11_B s11_W s11_I4 s11_C5x24)))))
noncomputable def s11_G6x0 : List StP :=[([w43,w3,w8,w12,w45,w46],[0,2,3,1,8,12,13,11,6,14,15,10,18,20,4,5,16,34,63,59,56,71,57,58]),([w97,w1,w8,w12,w45],[1,2,3,4,5,6,7,8,9,10,11,12,13,58,63,59]),([w62,w1,w3,w8,w12,w45,w48],[0,1,2,4,8,12,38,18,22,31,5,11,33,13,57,60,61,59,69,70]),([w24,w70,w1,w3,w8,w12,w45],[0,1,2,4,5,3,10,15,28,19,22,11,25,34,13,8,18,61,57,59,63,66,88]),([w1,w98,w8,w12,w45],[1,2,3,4,5,6,16,8,15,10,28,12,13,18,58,59,60])]
noncomputable def s11_G6x1 : List StP :=[([w43,w3,w8,w12,w26,w45],[0,2,1,4,8,12,35,5,13,11,10,3,32,28,22,57,75,56,59,77,63]),([w43,w3,w8,w12,w45,w48],[0,2,5,22,1,8,12,4,18,14,10,6,9,3,28,11,33,57,59,75,56]),([w54,w3,w8,w12,w45,w51],[3,5,22,1,8,15,16,39,13,18,6,2,4,28,40,73,58,80,81]),([w55,w1,w3,w8,w12,w45],[0,1,2,5,6,13,26,8,37,10,7,12,4,57,61,73]),([w84,w1,w3,w8,w12,w26,w45],[0,1,2,11,8,12,13,5,38,3,4,36,32,22,14,57,59,60,63,68]),([w10,w3,w8,w12,w45,w51],[0,5,1,39,7,22,8,3,12,20,18,16,2,4,27,15,58,73,81,59]),([w57,w1,w3,w8,w12,w45],[0,1,2,4,5,6,16,3,10,8,15,28,12,13,57,63,56,58,59]),([w19,w3,w8,w12,w45,w51],[0,5,22,39,1,8,2,3,28,16,10,18,6,29,4,15,12,83,81,56,73,59])]
noncomputable def s11_G6x2 : List StP :=[([w23,w1,w3,w8,w12,w45,w46],[0,1,2,11,8,12,13,38,6,3,4,22,14,42,44,57,59,61,63,71,72]),([w99,w1,w3,w12,w45],[1,2,3,4,5,6,7,8,9,10,11,12,13,57,61,59])]
noncomputable def s11_G6x3 : List StP :=[([w56,w66,w1,w3,w8,w12,w45],[0,1,2,8,12,18,37,6,7,19,21,3,4,5,11,57,61]),([w1,w3,w72,w8,w12,w45,w46],[0,1,2,8,12,11,38,6,3,22,34,13,14,37,57,61,59])]
noncomputable def s11_G6x4 : List StP :=[([w43,w8,w12,w45,w42],[0,3,5,22,1,8,18,2,31,10,14,15,12,13,6,35,4,28,56,59,78]),([w54,w8,w12,w45,w51],[0,3,5,22,1,8,2,39,16,15,10,12,13,18,6,4,28,79,59,80,62,73,81]),([w23,w1,w8,w12,w45,w42],[0,1,2,31,22,13,7,8,23,12,10,14,3,4,5,25,60,56,78,85,61,73,59,68]),([w1,w3,w8,w26,w45,w46],[0,1,2,8,11,5,12,13,6,38,20,14,10,3,4,32,42,61,57,59,63]),([w1,w8,w12,w26,w45,w42],[0,1,8,31,2,12,7,5,13,14,10,3,4,32,22,78,89,68,59,60]),([w1,w8,w12,w45,w42,w48],[0,1,5,22,8,2,12,31,18,28,14,10,6,26,3,4,35,45,60,59,89,56,70]),([w1,w8,w12,w45,w42,w46],[0,1,3,8,26,2,10,6,14,13,12,23,31,5,11,42,59,72,89,78])]
noncomputable def s11_G6x5 : List StP :=[([w56,w3,w8,w12,w45,w51],[0,2,5,22,1,8,12,16,18,7,10,6,9,19,3,39,11,83,59,80,63]),([w1,w100,w8,w12,w45],[1,2,3,4,5,6,16,8,15,10,14,12,13,18,58,59,60]),([w1,w78,w8,w12,w45],[0,1,2,3,4,22,16,8,20,13,10,26,14,12,57,61]),([w1,w3,w8,w12,w67,w45],[0,1,2,11,13,26,7,8,10,5,12,38,22,57,60,61]),([w1,w3,w8,w12,w26,w45,w48],[0,1,2,8,12,4,5,28,22,11,34,33,13,18,57,61,59]),([w1,w3,w8,w12,w26,w45,w63],[0,1,2,8,12,4,16,32,31,5,13,37,18,6,59]),([w1,w3,w8,w12,w45,w48,w63],[0,1,2,8,12,4,5,6,28,22,11,33,13,18,61]),([w1,w3,w12,w101,w45],[1,2,3,4,5,22,7,8,9,10,33,12,13,61,59,63])]
noncomputable def s11_G6x6 : List StP :=[([w56,w1,w3,w12,w26,w45],[0,1,2,8,11,7,12,5,13,18,9,10,3,4,32,22,57,60,59,61]),([w102,w3,w8,w12,w45,w51],[0,3,9,1,39,22,10,7,8,6,12,13,16,2,24,4,5,58,63,80,73,59]),([w103,w1,w3,w8,w45],[1,2,3,4,5,6,7,8,9,10,11,12,13,57,61,59]),([w1,w3,w8,w12,w69,w45],[0,1,2,3,4,16,8,12,13,6,20,28,15,10,5,59,56,60,63]),([w1,w3,w8,w12,w79,w26,w45],[0,1,2,5,13,8,37,12,7,3,4,32,22,57,61,63,59,68]),([w1,w3,w8,w12,w26,w45,w46],[0,1,2,8,12,11,13,38,3,4,5,34,14,6,57,61,59]),([w1,w3,w8,w12,w45,w48,w46],[0,1,2,8,12,18,38,6,14,3,4,5,11,34,33,57,61]),([w1,w3,w8,w12,w45,w46,w63],[0,1,2,8,12,11,13,18,3,4,5,16,34,14,6,57])]
noncomputable def s11_G6x7 : List StP :=[([w54,w1,w8,w12,w45],[1,3,5,6,8,4,16,2,15,10,12,13,18,31,58,59,60]),([w23,w84,w1,w3,w8,w12,w45],[0,1,2,11,13,22,8,12,38,21,3,4,5,25,14,6,57,61,63,59,64,65,85]),([w104,w1,w8,w12,w45],[1,2,3,4,5,6,7,8,15,10,11,12,13,18,58,59,57])]
noncomputable def s11_G6x8 : List StP :=[([w56,w1,w8,w12,w45,w42],[0,1,5,22,8,2,12,18,35,6,7,10,26,3,31,11,60,59,82,78,61]),([w66,w1,w3,w8,w26,w45],[0,1,2,8,4,7,12,13,5,6,20,10,3,32,22,11,61,63,59,57]),([w24,w1,w3,w8,w45,w46],[0,1,2,3,9,11,10,38,8,6,5,20,14,12,4,22,13,61,57,63,59]),([w24,w1,w8,w12,w45,w42],[0,1,2,31,3,5,10,26,8,7,14,12,4,22,25,13,61,89,88,59,56,60,73,68]),([w1,w3,w12,w26,w45,w48],[0,1,2,8,4,13,5,18,12,28,9,33,10,32,22,11,60,63,59,57]),([w3,w8,w12,w45,w51,w46],[0,2,3,9,1,8,10,6,16,13,12,38,20,39,5,11,47,63,59,80,91])]
noncomputable def s11_G6x9 : List StP :=[([w66,w1,w8,w12,w45,w42],[0,1,3,8,2,12,13,31,6,7,26,10,23,4,5,14,43,61,59,84,78,73]),([w1,w3,w8,w85,w12,w45,w48],[0,1,2,8,12,4,38,18,22,3,31,5,33,37,57,61,59]),([w1,w3,w8,w12,w45,w88],[0,1,3,22,10,9,20,28,8,35,12,13,2,4,61,58,60,84,63]),([w1,w3,w8,w12,w45,w86],[0,1,3,5,6,12,9,35,8,7,2,4,61,58,60,82,63]),([w1,w3,w8,w105,w45],[1,2,3,5,6,11,8,7,15,10,34,12,13,57,59,60]),([w1,w25,w8,w12,w45,w42],[0,1,8,31,2,12,3,22,14,26,23,7,10,4,32,5,13,60,89,90,59,78]),([w3,w8,w12,w45,w51,w48],[0,2,5,22,1,8,12,39,18,28,38,10,6,9,3,4,16,46,57,59,81,73,69])]
noncomputable def s11_G6x10 : List StP :=[([w54,w1,w8,w12,w26,w45],[0,1,8,4,2,12,16,5,13,37,10,3,32,31,22,60,79,74,59,61,68]),([w54,w1,w8,w12,w45,w48],[0,1,5,22,8,2,12,4,18,38,10,6,26,3,31,11,33,60,59,79,56]),([w54,w1,w8,w12,w45,w46],[0,1,3,8,2,12,13,11,6,38,26,10,23,4,5,34,14,61,59,74,73]),([w62,w1,w3,w8,w12,w45],[0,1,2,4,13,26,16,22,8,10,28,12,5,57,73,61,59,86,87]),([w1,w3,w8,w65,w12,w45],[0,1,2,4,5,6,7,8,12,13,10,38,3,61,63,57]),([w1,w3,w8,w92,w12,w45],[0,1,2,4,5,22,16,8,12,18,9,28,10,3,59,56,60,63])]
noncomputable def s11_G6x11 : List StP :=[([w43,w54,w8,w12,w45],[0,3,5,6,1,8,2,4,15,11,10,12,13,18,31,16,58,59,74,75])]
noncomputable def s11_G6x12 : List StP :=[([w96,w1,w3,w8,w12,w45,w46],[0,1,2,13,8,12,11,18,3,22,16,34,14,6,7,57,61,63,71,72]),([w56,w1,w3,w8,w12,w45,w46],[0,1,2,8,12,18,11,6,3,5,16,38,37,41,42,57,61]),([w91,w1,w3,w8,w12,w26,w45],[0,1,2,4,8,12,16,3,32,31,5,22,13,37,57,60,63,59,68]),([w57,w1,w3,w8,w12,w45,w46],[0,1,2,3,10,11,8,38,6,29,4,5,34,13,14,63,57,59,71]),([w1,w3,w8,w12,w101,w45],[1,2,4,5,22,7,8,12,38,10,3,61,59,63]),([w1,w3,w8,w12,w26,w45],[0,1,2,4,8,7,12,5,13,11,10,3,32,22,57,61,59,63,68])]
noncomputable def s11_G6x13 : List StP :=[([w87,w1,w3,w8,w12,w45,w48],[0,1,2,5,8,12,4,6,28,10,3,22,33,18,7,57,61,69]),([w43,w24,w3,w8,w12,w45],[0,2,1,4,11,10,3,5,8,15,14,12,18,28,22,25,13,63,57,75,59]),([w66,w1,w3,w8,w12,w45,w48],[0,1,2,8,12,18,4,6,28,3,36,5,38,37,57,61,59]),([w23,w3,w8,w12,w45,w51],[0,2,1,39,16,8,22,13,20,12,28,10,3,4,5,25,83,80,63,57,73,59]),([w1,w3,w8,w12,w45,w74],[0,1,2,22,13,26,20,4,8,28,10,12,11,57,60,63,56]),([w1,w3,w8,w12,w45,w48],[0,1,2,5,22,8,4,12,18,28,9,38,10,6,3,11,33,57,60,59,61]),([w1,w3,w8,w12,w45,w63],[0,1,2,8,4,5,6,12,16,13,26,28,10,3,22,37,56,58,63]),([w8,w12,w45,w51,w42],[0,3,5,18,22,1,8,2,28,10,6,12,13,7,39,31,73,59,89])]
noncomputable def s11_G6x14 : List StP :=[([w55,w1,w3,w8,w12,w26,w45],[0,1,2,8,12,37,5,13,7,4,32,18,6,57,61,59]),([w70,w1,w3,w8,w12,w26,w45],[0,1,2,4,8,12,5,28,13,3,32,22,11,41,34,61,59,57,63,68]),([w1,w3,w8,w12,w105,w45],[1,2,3,11,8,7,12,13,38,15,10,5,57,59,60]),([w1,w3,w8,w12,w45,w41],[0,1,2,3,5,6,9,11,10,8,16,12,4,61,63,57]),([w1,w3,w8,w12,w45,w89],[0,1,2,3,5,9,22,28,8,14,10,6,4,12,60,57,61,70]),([w1,w3,w8,w12,w45,w106],[1,2,3,22,9,20,8,14,13,4,10,60,63,72,58]),([w1,w3,w8,w12,w45,w76],[0,1,2,3,22,9,20,8,38,12,14,10,4,32,57,61,63]),([w1,w3,w8,w12,w45,w46],[0,1,2,3,8,9,10,11,6,38,20,13,14,12,4,5,34,61,63,59,57])]
noncomputable def s11_G6x15 : List StP :=[([w43,w66,w3,w8,w12,w45],[0,2,3,1,8,12,13,4,6,35,15,10,18,20,5,28,11,36,63,59,76,75,57]),([w23,w1,w3,w12,w45,w48],[0,1,2,4,22,20,38,8,18,13,9,12,28,10,3,5,11,57,61,60,59]),([w24,w1,w3,w8,w12,w45,w48],[0,1,2,4,8,12,5,28,10,18,3,22,11,34,44,61,57,59,69]),([w3,w8,w12,w26,w45,w51],[0,2,1,39,8,12,7,5,13,16,10,3,4,32,22,63,80,56,59,81,57])]
noncomputable def s11_D6 : BTree StP :=(BN (BN (BN (BN (BL s11_G6x0) (BN (BN (BL s11_G6x1) (BL s11_G6x2)) (BL s11_G6x3))) (BL s11_G6x4)) (BN (BN (BL s11_G6x5) (BL s11_G6x6)) (BL s11_G6x7))) (BN (BN (BN (BL s11_G6x8) (BL s11_G6x9)) (BL s11_G6x10)) (BN (BL s11_G6x11) (BN (BN (BL s11_G6x12) (BL s11_G6x13)) (BN (BL s11_G6x14) (BL s11_G6x15))))))
set_option maxHeartbeats 0 in theorem s11_C6x0 : K true s11_T s11_t 5 s11_D5 s11_G6x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s11_C6x1 : K true s11_T s11_t 5 s11_D5 s11_G6x1 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s11_C6x2 : K true s11_T s11_t 5 s11_D5 s11_G6x2 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s11_C6x3 : K true s11_T s11_t 5 s11_D5 s11_G6x3 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s11_C6x4 : K true s11_T s11_t 5 s11_D5 s11_G6x4 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s11_C6x5 : K true s11_T s11_t 5 s11_D5 s11_G6x5 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s11_C6x6 : K true s11_T s11_t 5 s11_D5 s11_G6x6 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s11_C6x7 : K true s11_T s11_t 5 s11_D5 s11_G6x7 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s11_C6x8 : K true s11_T s11_t 5 s11_D5 s11_G6x8 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s11_C6x9 : K true s11_T s11_t 5 s11_D5 s11_G6x9 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s11_C6x10 : K true s11_T s11_t 5 s11_D5 s11_G6x10 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s11_C6x11 : K true s11_T s11_t 5 s11_D5 s11_G6x11 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s11_C6x12 : K true s11_T s11_t 5 s11_D5 s11_G6x12 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s11_C6x13 : K true s11_T s11_t 5 s11_D5 s11_G6x13 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s11_C6x14 : K true s11_T s11_t 5 s11_D5 s11_G6x14 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s11_C6x15 : K true s11_T s11_t 5 s11_D5 s11_G6x15 = true := by decide +kernel
theorem s11_I6 : LevelNT true s11_T 6 s11_D6 := (LN (LN (LN (LN (LL s11_B s11_W s11_I5 s11_C6x0) (LN (LN (LL s11_B s11_W s11_I5 s11_C6x1) (LL s11_B s11_W s11_I5 s11_C6x2)) (LL s11_B s11_W s11_I5 s11_C6x3))) (LL s11_B s11_W s11_I5 s11_C6x4)) (LN (LN (LL s11_B s11_W s11_I5 s11_C6x5) (LL s11_B s11_W s11_I5 s11_C6x6)) (LL s11_B s11_W s11_I5 s11_C6x7))) (LN (LN (LN (LL s11_B s11_W s11_I5 s11_C6x8) (LL s11_B s11_W s11_I5 s11_C6x9)) (LL s11_B s11_W s11_I5 s11_C6x10)) (LN (LL s11_B s11_W s11_I5 s11_C6x11) (LN (LN (LL s11_B s11_W s11_I5 s11_C6x12) (LL s11_B s11_W s11_I5 s11_C6x13)) (LN (LL s11_B s11_W s11_I5 s11_C6x14) (LL s11_B s11_W s11_I5 s11_C6x15))))))
noncomputable def s11_G7x0 : List StP :=[([w56,w1,w3,w8,w12,w45],[0,1,2,5,6,8,11,12,7,9,18,10,3,4,19,57,60,59,61]),([w66,w1,w3,w8,w12,w45],[0,1,2,3,8,4,12,13,7,6,9,20,10,5,11,21,61,63,59,57]),([w102,w1,w3,w8,w12,w45],[0,1,3,4,7,9,6,10,8,12,11,13,22,23,2,5,24,60,58,61,53,54,55,59]),([w24,w1,w3,w8,w12,w45],[0,1,2,4,16,10,3,5,8,9,14,12,22,25,13,61,63,57,53,54,59]),([w70,w1,w3,w8,w12,w45],[0,1,2,5,6,3,4,8,28,15,10,12,13,14,19,11,18,59,57,60,66,67,61,53,54,55]),([w1,w107,w3,w8,w12,w45],[0,1,3,4,8,13,14,2,22,16,26,23,5,10,30,60,63,58,55,59]),([w1,w3,w25,w8,w12,w45],[0,1,2,4,8,12,16,3,22,14,9,20,10,5,13,32,57,61,63,59])]
noncomputable def s11_G7x1 : List StP :=[([w54,w1,w3,w8,w12,w45],[0,1,3,5,6,8,4,15,16,13,9,2,14,17,58,60,61,55]),([w54,w1,w8,w12,w45],[0,1,3,5,6,8,4,16,2,15,10,12,13,9,14,58,60,61,62,55,59]),([w10,w1,w3,w8,w12,w45],[0,1,4,5,7,6,8,3,12,20,26,11,2,15,27,61,58,60,53,54,55,59]),([w1,w19,w3,w8,w12,w45],[0,1,4,5,6,8,28,3,2,11,10,26,15,12,29,61,57,55,59]),([w1,w108,w3,w8,w12,w45],[0,1,3,5,9,6,2,4,16,8,10,20,12,13,28,31,58,60,61,59,53,54]),([w1,w3,w8,w109,w12,w45],[0,1,2,3,4,5,22,7,8,9,10,12,13,11,6,34,61,59,63,57,53,54,55]),([w3,w8,w12,w45,w51],[0,2,3,5,9,22,28,16,1,8,10,12,13,6,4,63,73,53,59,54])]
noncomputable def s11_G7x2 : List StP :=[([w43,w3,w8,w12,w45],[0,2,3,5,6,1,4,8,9,14,10,11,12,13,15,7,56,57,58,54,59,53]),([w23,w1,w3,w8,w12,w45],[0,1,2,4,16,8,22,13,20,12,14,10,3,5,25,57,60,61,53,54,55,59]),([w84,w1,w3,w8,w12,w45],[0,1,2,3,9,5,11,22,8,14,10,16,12,13,21,4,6,59,61,63,64,65,57,53,54,55]),([w1,w3,w110,w8,w12,w45],[0,1,2,5,6,3,11,8,7,15,10,12,13,4,18,33,57,59,60,61,53,54,55]),([w1,w3,w8,w12,w26,w45],[0,1,2,4,8,7,12,5,13,11,10,3,32,22,57,61,63,68,60,59]),([w1,w3,w8,w12,w45,w48],[0,1,2,5,22,8,4,12,18,28,9,14,10,6,3,11,33,57,60,59,69,70,61]),([w1,w3,w8,w12,w45,w46],[0,1,2,3,8,9,10,11,6,14,20,16,13,12,4,5,34,61,63,59,71,72,57]),([w1,w8,w12,w45,w42],[0,1,3,5,26,22,31,8,2,7,10,14,12,13,6,4,56,73,55,59])]
noncomputable def s11_D7 : BTree StP :=(BN (BN (BL s11_G7x0) (BL s11_G7x1)) (BL s11_G7x2))
set_option maxHeartbeats 0 in theorem s11_C7x0 : K true s11_T s11_t 6 s11_D6 s11_G7x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s11_C7x1 : K true s11_T s11_t 6 s11_D6 s11_G7x1 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s11_C7x2 : K true s11_T s11_t 6 s11_D6 s11_G7x2 = true := by decide +kernel
theorem s11_I7 : LevelNT true s11_T 7 s11_D7 := (LN (LN (LL s11_B s11_W s11_I6 s11_C7x0) (LL s11_B s11_W s11_I6 s11_C7x1)) (LL s11_B s11_W s11_I6 s11_C7x2))
noncomputable def s11_G8x0 : List StP :=[([w1,w3,w8,w12,w45],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,53,54,55])]
noncomputable def s11_D8 : BTree StP :=(BL s11_G8x0)
set_option maxHeartbeats 0 in theorem s11_C8x0 : K true s11_T s11_t 7 s11_D7 s11_G8x0 = true := by decide +kernel
theorem s11_I8 : LevelNT true s11_T 8 s11_D8 := (LL s11_B s11_W s11_I7 s11_C8x0)
theorem s11_L : LowN true s11_R s11_T 9 := lowSearchT s11_B s11_I8 48 (rfl)
def s12_T : Nat := 0x2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c
def s12_R : List Nat := [0,1,2]
def s12_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := rfl
def s12_Z : List SliceD := []
theorem s12_Y : ∀ s ∈ s12_Z, SliceN true s12_R s12_T s := by
  intro s hs; cases hs
def s12_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s12_t : Tabs := (0,5,s12_C.map (mkCut true s12_Z),(RN (RN (RN (RL (2,0)) (RL (5,4))) (RL (2,6))) (RN (RL (5,7)) (RL (5,1)))),RE)
theorem s12_W : TabsP true s12_R s12_T s12_t := ⟨cutsGoodT s12_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s12_D0 : BTree StP := BL []
theorem s12_I0 : LevelNT true s12_T 0 s12_D0 := levelEmpty
noncomputable def s12_G1x0 : List StP :=[([w3,w111],[1,2]),([w112,w8],[1,5])]
noncomputable def s12_D1 : BTree StP :=(BL s12_G1x0)
set_option maxHeartbeats 0 in theorem s12_C1x0 : K true s12_T s12_t 0 s12_D0 s12_G1x0 = true := by decide +kernel
theorem s12_I1 : LevelNT true s12_T 1 s12_D1 := (LL s12_B s12_W s12_I0 s12_C1x0)
noncomputable def s12_G2x0 : List StP :=[([w21,w3,w8],[3,4,2]),([w5,w3,w8],[0,1,2,3,5]),([w35,w3,w8],[1,2,4]),([w3,w20,w8],[0,3,4,1,5])]
noncomputable def s12_D2 : BTree StP :=(BL s12_G2x0)
set_option maxHeartbeats 0 in theorem s12_C2x0 : K true s12_T s12_t 1 s12_D1 s12_G2x0 = true := by decide +kernel
theorem s12_I2 : LevelNT true s12_T 2 s12_D2 := (LL s12_B s12_W s12_I1 s12_C2x0)
noncomputable def s12_G3x0 : List StP :=[([w1,w3,w8],[0,1,2,3,4,5])]
noncomputable def s12_D3 : BTree StP :=(BL s12_G3x0)
set_option maxHeartbeats 0 in theorem s12_C3x0 : K true s12_T s12_t 2 s12_D2 s12_G3x0 = true := by decide +kernel
theorem s12_I3 : LevelNT true s12_T 3 s12_D3 := (LL s12_B s12_W s12_I2 s12_C3x0)
theorem s12_L : LowN true s12_R s12_T 4 := lowSearchT s12_B s12_I3 63 (rfl)
def s13_T : Nat := 0x98b098b098b098b098b098b098b098b0
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,3,11)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := rfl
def s13_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,4,[3,1,0]),(0xff00ff00ff00ff00ff00ff00ff00ff00,4,[0,1,2]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,3,[1,2,3])]
theorem s13_Y : ∀ s ∈ s13_Z, SliceN true s13_R s13_T s := by
  unfold s13_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSliceN (w:=4) s13_B s12_B s12_L rfl,mkSlice (w:=8) s13_B s1_B s1_L rfl,mkSlice (w:=1) s13_B s3_B s3_L rfl,by simp⟩
def s13_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (1,[])) (RL (2,[]))) (RN (RL (0,[])) (RL (0,[(0,0,2)]))))
def s13_t : Tabs := (4,13,s13_C.map (mkCut true s13_Z),(RN (RN (RN (RN (RL (4,0)) (RL (12,8))) (RN (RL (7,6)) (RL (5,6)))) (RN (RN (RL (11,9)) (RL (5,1))) (RL (11,3)))) (RN (RN (RN (RL (4,6)) (RL (12,13))) (RL (11,10))) (RN (RN (RL (5,13)) (RL (11,8))) (RL (7,3))))),RE)
theorem s13_W : TabsP true s13_R s13_T s13_t := ⟨cutsGoodT s13_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s13_D2 : BTree StP := BL []
theorem s13_I2 : LevelNT true s13_T 2 s13_D2 := levelEmpty
noncomputable def s13_G3x0 : List StP :=[([w113,w37,w1,w3],[2,3,1,11,4,6]),([w114,w37,w3,w8],[1,4,7,8,3])]
noncomputable def s13_D3 : BTree StP :=(BL s13_G3x0)
set_option maxHeartbeats 0 in theorem s13_C3x0 : K true s13_T s13_t 2 s13_D2 s13_G3x0 = true := by decide +kernel
theorem s13_I3 : LevelNT true s13_T 3 s13_D3 := (LL s13_B s13_W s13_I2 s13_C3x0)
noncomputable def s13_G4x0 : List StP :=[([w21,w1,w3,w8,w12],[1,4,7,8,5,11,2,3,6,10,12]),([w114,w1,w3,w8,w12],[0,1,4,8,7,10,2,5,3,13]),([w37,w1,w3,w8],[0,1,2,3,8,4,7,5,6,16,17,14])]
noncomputable def s13_D4 : BTree StP :=(BL s13_G4x0)
set_option maxHeartbeats 0 in theorem s13_C4x0 : K true s13_T s13_t 3 s13_D3 s13_G4x0 = true := by decide +kernel
theorem s13_I4 : LevelNT true s13_T 4 s13_D4 := (LL s13_B s13_W s13_I3 s13_C4x0)
noncomputable def s13_G5x0 : List StP :=[([w1,w3,w8,w12],[0,1,2,3,4,5,6,7,8,9,10,14,15,16])]
noncomputable def s13_D5 : BTree StP :=(BL s13_G5x0)
set_option maxHeartbeats 0 in theorem s13_C5x0 : K true s13_T s13_t 4 s13_D4 s13_G5x0 = true := by decide +kernel
theorem s13_I5 : LevelNT true s13_T 5 s13_D5 := (LL s13_B s13_W s13_I4 s13_C5x0)
theorem s13_L : LowN true s13_R s13_T 6 := lowSearchT s13_B s13_I5 5 (rfl)
def s14_T : Nat := 0x2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e
def s14_R : List Nat := [0,1,2]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := rfl
def s14_Z : List SliceD := []
theorem s14_Y : ∀ s ∈ s14_Z, SliceN true s14_R s14_T s := by
  intro s hs; cases hs
def s14_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s14_t : Tabs := (0,4,s14_C.map (mkCut true s14_Z),(RN (RN (RL (1,0)) (RL (5,7))) (RN (RL (2,0)) (RL (5,4)))),RE)
theorem s14_W : TabsP true s14_R s14_T s14_t := ⟨cutsGoodT s14_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s14_D1 : BTree StP := BL []
theorem s14_I1 : LevelNT true s14_T 1 s14_D1 := levelEmpty
noncomputable def s14_G2x0 : List StP :=[([w1,w3,w8],[1,2,3,4])]
noncomputable def s14_D2 : BTree StP :=(BL s14_G2x0)
set_option maxHeartbeats 0 in theorem s14_C2x0 : K true s14_T s14_t 1 s14_D1 s14_G2x0 = true := by decide +kernel
theorem s14_I2 : LevelNT true s14_T 2 s14_D2 := (LL s14_B s14_W s14_I1 s14_C2x0)
theorem s14_L : LowN true s14_R s14_T 3 := lowSearchT s14_B s14_I2 63 (rfl)
def s15_T : Nat := 0x7f207f207f207f207f207f207f207f2
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
theorem s15_B : baseOK s15_T s15_R s15_E = true := rfl
def s15_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,4,[2,0,3]),(0x33333333333333333333333333333333,4,[0,2,3]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,3,[3,1,2]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,3,[3,0,1])]
theorem s15_Y : ∀ s ∈ s15_Z, SliceN true s15_R s15_T s := by
  unfold s15_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=2) s15_B s5_B s5_L rfl,mkSlice (w:=0) s15_B s10_B s10_L rfl,mkSliceN (w:=1) s15_B s3_B s3_L rfl,mkSlice (w:=0) s15_B s14_B s14_L rfl,by simp⟩
def s15_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (0,[])) (RL (0,[(3,0,1),(2,2,3)]))) (RL (1,[(2,0,2)]))) (RN (RL (3,[])) (RL (1,[(2,0,1)])))) (RN (RN (RN (RL (2,[])) (RL (1,[(2,0,1),(1,2,3)]))) (RL (0,[(3,0,1)]))) (RN (RL (1,[])) (RL (0,[(0,1,2)])))))
def s15_t : Tabs := (10,19,s15_C.map (mkCut true s15_Z),(RN (RN (RN (RN (RN (RL (1,0)) (RL (5,12))) (RL (8,12))) (RN (RL (7,3)) (RL (5,0)))) (RN (RN (RN (RL (4,0)) (RL (6,2))) (RL (4,13))) (RN (RL (10,11)) (RL (1,13))))) (RN (RN (RN (RN (RL (1,3)) (RL (7,11))) (RL (9,11))) (RN (RL (7,15)) (RL (10,2)))) (RN (RN (RL (4,12)) (RL (10,14))) (RN (RL (8,0)) (RL (9,13)))))),RE)
theorem s15_W : TabsP true s15_R s15_T s15_t := ⟨cutsGoodT s15_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s15_D2 : BTree StP := BL []
theorem s15_I2 : LevelNT true s15_T 2 s15_D2 := levelEmpty
noncomputable def s15_G3x0 : List StP :=[([w9,w3,w8,w115],[2,3,12,1,4,5,6,7,28]),([w9,w3,w8,w116],[2,3,12,1,15,4,6,7,29]),([w1,w3,w8,w115],[1,2,3,4,5,6,15,28]),([w1,w3,w8,w116],[2,15,19,4,6,7,29])]
noncomputable def s15_D3 : BTree StP :=(BL s15_G3x0)
set_option maxHeartbeats 0 in theorem s15_C3x0 : K true s15_T s15_t 2 s15_D2 s15_G3x0 = true := by decide +kernel
theorem s15_I3 : LevelNT true s15_T 3 s15_D3 := (LL s15_B s15_W s15_I2 s15_C3x0)
noncomputable def s15_G4x0 : List StP :=[([w14,w1,w3,w8,w12],[2,3,5,10,4,7,1,6,8,11,24]),([w9,w1,w3,w8,w12],[0,2,4,3,6,12,1,5,13,25,26,21]),([w9,w3,w8,w12],[0,2,4,14,1,7,3,12,10,5,22,21,25,26]),([w24,w1,w3,w8,w12],[1,2,7,10,3,5,4,8,9,15]),([w37,w1,w3,w8,w12],[2,3,16,10,1,4,5,6,7,17,27]),([w1,w3,w8,w12,w26],[1,2,7,10,9,3,4,8,16,12,18]),([w3,w8,w6,w12],[2,4,14,1,5,16,7,10,3,21,22])]
noncomputable def s15_D4 : BTree StP :=(BL s15_G4x0)
set_option maxHeartbeats 0 in theorem s15_C4x0 : K true s15_T s15_t 3 s15_D3 s15_G4x0 = true := by decide +kernel
theorem s15_I4 : LevelNT true s15_T 4 s15_D4 := (LL s15_B s15_W s15_I3 s15_C4x0)
noncomputable def s15_G5x0 : List StP :=[([w1,w3,w8,w12],[0,1,2,3,4,5,6,7,8,9,10,20,21,22,23])]
noncomputable def s15_D5 : BTree StP :=(BL s15_G5x0)
set_option maxHeartbeats 0 in theorem s15_C5x0 : K true s15_T s15_t 4 s15_D4 s15_G5x0 = true := by decide +kernel
theorem s15_I5 : LevelNT true s15_T 5 s15_D5 := (LL s15_B s15_W s15_I4 s15_C5x0)
theorem s15_L : LowN true s15_R s15_T 6 := lowSearchT s15_B s15_I5 5 (rfl)
def s16_T : Nat := 0x6a6a6a6a6a6a6a6a6a6a6a6a6a6a6a6a
def s16_R : List Nat := [0,1,2]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
theorem s16_B : baseOK s16_T s16_R s16_E = true := rfl
def s16_Z : List SliceD := []
theorem s16_Y : ∀ s ∈ s16_Z, SliceN true s16_R s16_T s := by
  intro s hs; cases hs
def s16_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s16_t : Tabs := (0,8,s16_C.map (mkCut true s16_Z),(RN (RN (RN (RL (1,0)) (RL (6,2))) (RN (RL (3,7)) (RL (3,2)))) (RN (RN (RL (6,7)) (RL (6,4))) (RN (RL (5,7)) (RL (5,4))))),RE)
theorem s16_W : TabsP true s16_R s16_T s16_t := ⟨cutsGoodT s16_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s16_D0 : BTree StP := BL []
theorem s16_I0 : LevelNT true s16_T 0 s16_D0 := levelEmpty
noncomputable def s16_G1x0 : List StP :=[([w1,w19],[1,2])]
noncomputable def s16_D1 : BTree StP :=(BL s16_G1x0)
set_option maxHeartbeats 0 in theorem s16_C1x0 : K true s16_T s16_t 0 s16_D0 s16_G1x0 = true := by decide +kernel
theorem s16_I1 : LevelNT true s16_T 1 s16_D1 := (LL s16_B s16_W s16_I0 s16_C1x0)
noncomputable def s16_G2x0 : List StP :=[([w10,w1,w3],[0,1,7]),([w4,w1,w8],[0,1,8]),([w1,w19],[1,2,3,5]),([w1,w19,w3],[1,2,4]),([w1,w19,w8],[1,2,3])]
noncomputable def s16_D2 : BTree StP :=(BL s16_G2x0)
set_option maxHeartbeats 0 in theorem s16_C2x0 : K true s16_T s16_t 1 s16_D1 s16_G2x0 = true := by decide +kernel
theorem s16_I2 : LevelNT true s16_T 2 s16_D2 := (LL s16_B s16_W s16_I1 s16_C2x0)
noncomputable def s16_G3x0 : List StP :=[([w1,w3,w8],[0,1,2,3,4,5,6])]
noncomputable def s16_D3 : BTree StP :=(BL s16_G3x0)
set_option maxHeartbeats 0 in theorem s16_C3x0 : K true s16_T s16_t 2 s16_D2 s16_G3x0 = true := by decide +kernel
theorem s16_I3 : LevelNT true s16_T 3 s16_D3 := (LL s16_B s16_W s16_I2 s16_C3x0)
theorem s16_L : LowN true s16_R s16_T 4 := lowSearchT s16_B s16_I3 63 (rfl)
def s17_T : Nat := 0x7f2ff2207f2ff2207f2ff2207f2ff22
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,16,20),(3,0,8),(4,4,20)]
theorem s17_B : baseOK s17_T s17_R s17_E = true := rfl
def s17_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,6,[4,3,1,2]),(0xffff0000ffff0000ffff0000ffff0000,6,[0,1,2,3]),(0x88888888888888888888888888888888,4,[2,3,4]),(0x11111111111111111111111111111111,4,[3,2,4]),(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0,4,[3,4,1]),(0x30303030303030303030303030303030,4,[0,3,4]),(0xf0f00000f0f00000f0f00000f0f0000,3,[3,0,1])]
theorem s17_Y : ∀ s ∈ s17_Z, SliceN true s17_R s17_T s := by
  unfold s17_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSliceN (w:=1) s17_B s13_B s13_L rfl,mkSlice (w:=16) s17_B s15_B s15_L rfl,mkSlice (w:=3) s17_B s12_B s12_L rfl,mkSlice (w:=0) s17_B s16_B s16_L rfl,mkSliceN (w:=5) s17_B s1_B s1_L rfl,mkSlice (w:=4) s17_B s10_B s10_L rfl,mkSlice (w:=16) s17_B s14_B s14_L rfl,by simp⟩
def s17_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RL (2,[])) (RL (0,[]))) (RN (RL (1,[])) (RL (5,[])))) (RN (RN (RL (3,[])) (RL (6,[]))) (RL (4,[]))))
def s17_t : Tabs := (7,20,s17_C.map (mkCut true s17_Z),(RN (RN (RN (RN (RN (RL (1,0)) (RL (26,30))) (RL (23,19))) (RN (RL (11,27)) (RL (24,28)))) (RN (RN (RN (RL (8,0)) (RL (12,28))) (RL (5,4))) (RN (RL (20,16)) (RL (24,16))))) (RN (RN (RN (RN (RL (1,3)) (RL (12,0))) (RL (25,27))) (RN (RL (20,4)) (RL (11,3)))) (RN (RN (RN (RL (23,31)) (RL (8,4))) (RL (5,7))) (RN (RL (26,27)) (RL (25,29)))))),RE)
theorem s17_W : TabsP true s17_R s17_T s17_t := ⟨cutsGoodT s17_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s17_D5 : BTree StP := BL []
theorem s17_I5 : LevelNT true s17_T 5 s17_D5 := levelEmpty
noncomputable def s17_G6x0 : List StP :=[([w23,w1,w3,w8,w12,w45],[1,2,5,6,3,13,8,11,12,10,14,15,16,17,7,4,18,26,24,27]),([w1,w3,w25,w8,w12,w45],[1,2,5,6,3,7,8,9,14,10,19,11,12,15,4,13,20,26,24,22,21])]
noncomputable def s17_D6 : BTree StP :=(BL s17_G6x0)
set_option maxHeartbeats 0 in theorem s17_C6x0 : K true s17_T s17_t 5 s17_D5 s17_G6x0 = true := by decide +kernel
theorem s17_I6 : LevelNT true s17_T 6 s17_D6 := (LL s17_B s17_W s17_I5 s17_C6x0)
noncomputable def s17_G7x0 : List StP :=[([w1,w3,w8,w12,w45],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,21,22,23,24,25])]
noncomputable def s17_D7 : BTree StP :=(BL s17_G7x0)
set_option maxHeartbeats 0 in theorem s17_C7x0 : K true s17_T s17_t 6 s17_D6 s17_G7x0 = true := by decide +kernel
theorem s17_I7 : LevelNT true s17_T 7 s17_D7 := (LL s17_B s17_W s17_I6 s17_C7x0)
theorem s17_L : LowN true s17_R s17_T 8 := lowSearchT s17_B s17_I7 48 (rfl)
def s18_T : Nat := 0xf7372000f7372000f7372000f7372
def s18_R : List Nat := [0,1,2,3,4]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8),(4,0,16)]
theorem s18_B : baseOK s18_T s18_R s18_E = true := rfl
def s18_Z : List SliceD := [(0x55555555555555555555555555555555,6,[1,2,3,4]),(0xff00ff00ff00ff00ff00ff00ff00ff,6,[0,1,4,2]),(0x44444444444444444444444444444444,4,[2,3,4]),(0x11111111111111111111111111111111,4,[2,3,4]),(0x5050505050505050505050505050505,4,[4,1,3]),(0x3030303030303030303030303030303,4,[0,3,4]),(0xcc00cc00cc00cc00cc00cc00cc00cc,4,[4,0,2]),(0x330033003300330033003300330033,4,[0,2,4]),(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a,3,[3,1,4]),(0xaa00aa00aa00aa00aa00aa00aa00aa,3,[2,1,4]),(0xff000000ff000000ff000000ff,3,[2,0,1])]
theorem s18_Y : ∀ s ∈ s18_Z, SliceN true s18_R s18_T s := by
  unfold s18_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s18_B s7_B s7_L rfl,mkSlice (w:=0) s18_B s15_B s15_L rfl,mkSlice (w:=2) s18_B s5_B s5_L rfl,mkSlice (w:=0) s18_B s6_B s6_L rfl,mkSlice (w:=0) s18_B s5_B s5_L rfl,mkSlice (w:=0) s18_B s10_B s10_L rfl,mkSlice (w:=2) s18_B s5_B s5_L rfl,mkSlice (w:=0) s18_B s10_B s10_L rfl,mkSliceN (w:=1) s18_B s3_B s3_L rfl,mkSliceN (w:=1) s18_B s3_B s3_L rfl,mkSlice (w:=0) s18_B s14_B s14_L rfl,by simp⟩
def s18_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (2,[])) (RL (1,[(1,2,3)]))) (RN (RL (3,[])) (RL (5,[(1,0,2)])))) (RN (RN (RL (5,[])) (RL (8,[]))) (RN (RL (10,[])) (RL (2,[(1,0,1)]))))) (RN (RN (RN (RL (1,[])) (RL (6,[]))) (RN (RL (7,[])) (RL (1,[(3,2,3)])))) (RN (RN (RL (0,[])) (RL (1,[(1,0,2)]))) (RN (RL (4,[])) (RL (9,[]))))))
def s18_t : Tabs := (16,27,s18_C.map (mkCut true s18_Z),(RN (RN (RN (RN (RN (RL (1,0)) (RL (16,20))) (RN (RL (19,27)) (RL (14,24)))) (RN (RN (RL (8,0)) (RL (5,20))) (RL (5,7)))) (RN (RN (RN (RL (4,0)) (RL (19,3))) (RN (RL (6,22)) (RL (16,11)))) (RN (RN (RL (14,15)) (RL (1,25))) (RL (1,21))))) (RN (RN (RN (RN (RL (1,3)) (RL (12,24))) (RN (RL (8,10)) (RL (13,24)))) (RN (RN (RL (9,25)) (RL (16,0))) (RL (13,29)))) (RN (RN (RN (RL (4,20)) (RL (14,28))) (RL (14,10))) (RN (RN (RL (19,23)) (RL (18,10))) (RL (13,15)))))),RE)
theorem s18_W : TabsP true s18_R s18_T s18_t := ⟨cutsGoodT s18_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s18_D2 : BTree StP := BL []
theorem s18_I2 : LevelNT true s18_T 2 s18_D2 := levelEmpty
noncomputable def s18_G3x0 : List StP :=[([w26,w51,w42,w48],[1,11,2,13,3,27])]
noncomputable def s18_D3 : BTree StP :=(BL s18_G3x0)
set_option maxHeartbeats 0 in theorem s18_C3x0 : K true s18_T s18_t 2 s18_D2 s18_G3x0 = true := by decide +kernel
theorem s18_I3 : LevelNT true s18_T 3 s18_D3 := (LL s18_B s18_W s18_I2 s18_C3x0)
noncomputable def s18_G4x0 : List StP :=[([w55,w1,w3,w26,w48],[1,7,2,13,12,22,5]),([w1,w3,w79,w26,w48],[1,2,7,13,3,4,24,21,11,6,17]),([w1,w26,w45,w42,w48],[0,1,5,8,7,2,13,4,11,19]),([w3,w26,w45,w51,w48],[0,2,5,8,1,7,13,4,21,6]),([w8,w12,w51,w42,w48],[0,1,7,2,16,5,9,3,17]),([w8,w26,w45,w51,w42],[0,1,7,2,13,19,3,21,11,5,12,9])]
noncomputable def s18_D4 : BTree StP :=(BL s18_G4x0)
set_option maxHeartbeats 0 in theorem s18_C4x0 : K true s18_T s18_t 3 s18_D3 s18_G4x0 = true := by decide +kernel
theorem s18_I4 : LevelNT true s18_T 4 s18_D4 := (LL s18_B s18_W s18_I3 s18_C4x0)
noncomputable def s18_G5x0 : List StP :=[([w54,w8,w12,w45,w51],[3,5,1,7,2,6,16,21,12,17,9,10,4,19,32,34,40]),([w1,w3,w8,w79,w26,w45],[0,1,2,12,7,22,13,19,3,4,5,9,24,30,37,35,38]),([w1,w3,w8,w26,w45,w63],[1,2,7,13,4,6,11,5,22,17,24,9,34]),([w1,w8,w12,w45,w42,w48],[0,1,5,7,9,2,13,11,17,3,4,19,25]),([w1,w8,w26,w45,w42],[0,1,7,11,19,2,13,5,12,9,10,3,4,30,42,33]),([w117,w3,w8,w12,w45],[1,2,3,4,5,6,7,8,9,10,11,12,13,34,35])]
noncomputable def s18_G5x1 : List StP :=[([w55,w1,w3,w8,w26,w45],[0,1,2,7,13,19,12,22,4,5,17,9,23,41]),([w91,w1,w3,w8,w26,w45],[1,2,4,7,13,6,23,3,11,5,22,9,30,35,37,38,36]),([w1,w3,w26,w45,w48],[0,1,2,5,8,7,4,12,13,11,14,10,6,30,35,33]),([w3,w8,w12,w45,w51,w48],[0,2,5,9,1,7,13,21,17,3,4,6,26]),([w3,w8,w26,w45,w51],[0,2,1,21,7,19,13,5,12,9,10,3,4,35,43,40]),([w8,w12,w45,w51,w42],[0,3,5,17,9,1,7,2,10,19,12,13,21,11,34,28])]
noncomputable def s18_D5 : BTree StP :=(BN (BL s18_G5x0) (BL s18_G5x1))
set_option maxHeartbeats 0 in theorem s18_C5x0 : K true s18_T s18_t 4 s18_D4 s18_G5x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C5x1 : K true s18_T s18_t 4 s18_D4 s18_G5x1 = true := by decide +kernel
theorem s18_I5 : LevelNT true s18_T 5 s18_D5 := (LN (LL s18_B s18_W s18_I4 s18_C5x0) (LL s18_B s18_W s18_I4 s18_C5x1))
noncomputable def s18_G6x0 : List StP :=[([w54,w1,w8,w12,w45],[0,1,3,5,7,4,6,2,12,10,8,9,13,11,30,32,33,28]),([w70,w1,w3,w8,w12,w45],[0,1,2,5,9,3,4,7,12,14,10,11,13,6,8,15,34,35,30,28]),([w1,w3,w8,w12,w45,w48],[0,1,2,5,7,9,4,8,16,14,17,11,10,3,6,18,30,35,34,36]),([w1,w3,w8,w26,w45],[0,1,2,4,19,7,13,5,12,9,10,3,30,35,33]),([w1,w8,w12,w45,w42],[0,1,3,5,8,9,7,11,2,19,10,12,13,20,4,28,37,30,34]),([w3,w8,w12,w45,w51],[0,2,3,5,8,9,1,6,7,19,10,12,13,14,4,34,38,28,32,39])]
noncomputable def s18_D6 : BTree StP :=(BL s18_G6x0)
set_option maxHeartbeats 0 in theorem s18_C6x0 : K true s18_T s18_t 5 s18_D5 s18_G6x0 = true := by decide +kernel
theorem s18_I6 : LevelNT true s18_T 6 s18_D6 := (LL s18_B s18_W s18_I5 s18_C6x0)
noncomputable def s18_G7x0 : List StP :=[([w1,w3,w8,w12,w45],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,28,29,30,31])]
noncomputable def s18_D7 : BTree StP :=(BL s18_G7x0)
set_option maxHeartbeats 0 in theorem s18_C7x0 : K true s18_T s18_t 6 s18_D6 s18_G7x0 = true := by decide +kernel
theorem s18_I7 : LevelNT true s18_T 7 s18_D7 := (LL s18_B s18_W s18_I6 s18_C7x0)
theorem s18_L : LowN true s18_R s18_T 8 := lowSearchT s18_B s18_I7 48 (rfl)
def s19_T : Nat := 0x2a4a6a002a4a6a002a4a6a002a4a6a
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,5,13),(4,6,22)]
theorem s19_B : baseOK s19_T s19_R s19_E = true := rfl
def s19_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,6,[0,3,2,4])]
theorem s19_Y : ∀ s ∈ s19_Z, SliceN true s19_R s19_T s := by
  unfold s19_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=2) s19_B s8_B s8_L rfl,by simp⟩
def s19_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s19_t : Tabs := (1,14,s19_C.map (mkCut true s19_Z),(RN (RN (RN (RN (RL (1,0)) (RL (9,13))) (RN (RL (6,22)) (RL (19,23)))) (RN (RN (RL (5,7)) (RL (6,2))) (RL (14,15)))) (RN (RN (RN (RL (3,7)) (RL (14,12))) (RN (RL (9,25)) (RL (21,23)))) (RN (RN (RL (5,13)) (RL (17,16))) (RL (19,27))))),RE)
theorem s19_W : TabsP true s19_R s19_T s19_t := ⟨cutsGoodT s19_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s19_D5 : BTree StP := BL []
theorem s19_I5 : LevelNT true s19_T 5 s19_D5 := levelEmpty
noncomputable def s19_G6x0 : List StP :=[([w1,w3,w8,w12,w45],[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15])]
noncomputable def s19_D6 : BTree StP :=(BL s19_G6x0)
set_option maxHeartbeats 0 in theorem s19_C6x0 : K true s19_T s19_t 5 s19_D5 s19_G6x0 = true := by decide +kernel
theorem s19_I6 : LevelNT true s19_T 6 s19_D6 := (LL s19_B s19_W s19_I5 s19_C6x0)
theorem s19_L : LowN true s19_R s19_T 7 := lowSearchT s19_B s19_I6 48 (rfl)
def s20_T : Nat := 0x1af01af01af01af01af01af01af01af0
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,8,9),(1,12,14),(2,0,4),(3,1,9)]
theorem s20_B : baseOK s20_T s20_R s20_E = true := rfl
def s20_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,4,[0,2,3]),(0x33333333333333333333333333333333,4,[2,0,3]),(0xff00ff00ff00ff00ff00ff00ff00ff00,4,[0,1,2])]
theorem s20_Y : ∀ s ∈ s20_Z, SliceN true s20_R s20_T s := by
  unfold s20_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=2) s20_B s12_B s12_L rfl,mkSlice (w:=0) s20_B s16_B s16_L rfl,mkSlice (w:=8) s20_B s5_B s5_L rfl,by simp⟩
def s20_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RL (2,[])) (RL (0,[(1,0,1)]))) (RL (1,[]))) (RN (RN (RL (0,[])) (RL (0,[(1,0,1),(0,2,3)]))) (RL (0,[(2,0,1)]))))
def s20_t : Tabs := (6,14,s20_C.map (mkCut true s20_Z),(RN (RN (RN (RN (RL (4,0)) (RL (12,13))) (RN (RL (12,14)) (RL (5,1)))) (RN (RN (RL (5,13)) (RL (5,0))) (RL (11,10)))) (RN (RN (RN (RL (11,15)) (RL (11,3))) (RN (RL (6,14)) (RL (4,1)))) (RN (RN (RL (9,8)) (RL (6,0))) (RL (9,1))))),RE)
theorem s20_W : TabsP true s20_R s20_T s20_t := ⟨cutsGoodT s20_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s20_D2 : BTree StP := BL []
theorem s20_I2 : LevelNT true s20_T 2 s20_D2 := levelEmpty
noncomputable def s20_G3x0 : List StP :=[([w1,w3,w8,w32],[1,2,3,6,9,5,20])]
noncomputable def s20_D3 : BTree StP :=(BL s20_G3x0)
set_option maxHeartbeats 0 in theorem s20_C3x0 : K true s20_T s20_t 2 s20_D2 s20_G3x0 = true := by decide +kernel
theorem s20_I3 : LevelNT true s20_T 3 s20_D3 := (LL s20_B s20_W s20_I2 s20_C3x0)
noncomputable def s20_G4x0 : List StP :=[([w9,w1,w3,w8,w12],[3,5,10,9,1,6,4,2,11,12,18,17]),([w5,w1,w3,w8,w12],[3,5,6,2,4,13,1,11,7,9,16,17]),([w35,w1,w3,w8,w12],[3,5,6,1,4,13,12,8,7,9,14,16,17]),([w1,w3,w8,w6,w12],[0,3,5,13,6,2,9,1,14,4,19,15,17])]
noncomputable def s20_D4 : BTree StP :=(BL s20_G4x0)
set_option maxHeartbeats 0 in theorem s20_C4x0 : K true s20_T s20_t 3 s20_D3 s20_G4x0 = true := by decide +kernel
theorem s20_I4 : LevelNT true s20_T 4 s20_D4 := (LL s20_B s20_W s20_I3 s20_C4x0)
noncomputable def s20_G5x0 : List StP :=[([w1,w3,w8,w12],[0,1,2,3,4,5,6,7,8,9,15,16,17])]
noncomputable def s20_D5 : BTree StP :=(BL s20_G5x0)
set_option maxHeartbeats 0 in theorem s20_C5x0 : K true s20_T s20_t 4 s20_D4 s20_G5x0 = true := by decide +kernel
theorem s20_I5 : LevelNT true s20_T 5 s20_D5 := (LL s20_B s20_W s20_I4 s20_C5x0)
theorem s20_L : LowN true s20_R s20_T 6 := lowSearchT s20_B s20_I5 5 (rfl)
def s21_T : Nat := 0xeac8eac8eac8eac8eac8eac8eac8eac8
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s21_B : baseOK s21_T s21_R s21_E = true := rfl
def s21_Z : List SliceD := []
theorem s21_Y : ∀ s ∈ s21_Z, SliceN true s21_R s21_T s := by
  intro s hs; cases hs
def s21_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s21_t : Tabs := (0,6,s21_C.map (mkCut true s21_Z),(RN (RN (RN (RL (3,1)) (RL (6,2))) (RL (3,2))) (RN (RN (RL (14,12)) (RL (14,10))) (RL (13,12)))),RE)
theorem s21_W : TabsP true s21_R s21_T s21_t := ⟨cutsGoodT s21_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s21_D2 : BTree StP := BL []
theorem s21_I2 : LevelNT true s21_T 2 s21_D2 := levelEmpty
noncomputable def s21_G3x0 : List StP :=[([w1,w3,w8,w12],[1,2,3,4,5,6])]
noncomputable def s21_D3 : BTree StP :=(BL s21_G3x0)
set_option maxHeartbeats 0 in theorem s21_C3x0 : K true s21_T s21_t 2 s21_D2 s21_G3x0 = true := by decide +kernel
theorem s21_I3 : LevelNT true s21_T 3 s21_D3 := (LL s21_B s21_W s21_I2 s21_C3x0)
theorem s21_L : LowN true s21_R s21_T 4 := lowSearchT s21_B s21_I3 5 (rfl)
def stop_T : Nat := 0x7f3f7f550e0e0e007f3f7f550e0e0e
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,16,24),(4,8,24),(5,0,32)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
def stop_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff0000,9,[1,2,5,0,3]),(0x55555555555555555555555555555555,8,[1,2,4,5,3]),(0xff00ff00ff00ff00ff00ff00ff00ff00,8,[1,2,5,0,4]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,7,[5,4,3,1,0]),(0x44444444444444444444444444444444,6,[3,5,2,4]),(0x50505050505050505050505050505050,6,[4,1,5,3]),(0x55005500550055005500550055005500,6,[1,2,4,5]),(0x33003300330033003300330033003300,6,[2,5,0,4]),(0xcccc0000cccc0000cccc0000cccc0000,6,[3,0,2,5]),(0x33330000333300003333000033330000,6,[2,5,0,3]),(0xf0f00000f0f00000f0f00000f0f00000,6,[5,1,3,0]),(0xff000000ff000000ff000000ff0000,5,[5,0,1,2]),(0xff000000ff000000ff000000ff,5,[5,0,1,2]),(0xcccccccc00000000cccccccc00000000,4,[2,3,4,0]),(0xf0f0f0f000000000f0f0f0f000000000,4,[1,3,4,0]),(0x40404040404040404040404040404040,4,[4,5,3]),(0x10101010101010101010101010101010,4,[5,3,4]),(0x1010101010101010101010101010101,4,[5,3,4]),(0x50005000500050005000500050005000,4,[4,1,5]),(0x5000500050005000500050005000500,4,[1,4,5]),(0x30003000300030003000300030003000,4,[5,0,4]),(0x3000300030003000300030003000300,4,[0,5,4]),(0x44440000444400004444000044440000,4,[3,5,2]),(0x5050000050500000505000005050000,4,[1,3,5]),(0xc0c00000c0c00000c0c00000c0c00000,4,[3,5,0]),(0x30300000303000003030000030300000,4,[5,0,3]),(0x3030000030300000303000003030000,4,[0,5,3]),(0x30303030000000003030303,4,[0,3,4]),(0x330033000000000033003300,4,[4,2,0]),(0xf000f00000000000f000f00,4,[1,0,4]),(0x333300000000000033330000,4,[3,2,0]),(0xf0f0000000000000f0f0000,4,[1,0,3]),(0x44004400440044004400440044004400,3,[5,2,4]),(0x5500000055000000550000005500,3,[5,1,2]),(0xcc00cc0000000000cc00cc00,3,[0,2,4]),(0xcccc000000000000cccc0000,3,[0,2,3])]
theorem stop_Y : ∀ s ∈ stop_Z, SliceN true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=16) stop_B s11_B s11_L rfl,mkSlice (w:=0) stop_B s17_B s17_L rfl,mkSlice (w:=8) stop_B s18_B s18_L rfl,mkSlice (w:=4) stop_B s19_B s19_L rfl,mkSliceN (w:=2) stop_B s13_B s13_L rfl,mkSlice (w:=4) stop_B s20_B s20_L rfl,mkSlice (w:=8) stop_B s15_B s15_L rfl,mkSlice (w:=8) stop_B s7_B s7_L rfl,mkSliceN (w:=18) stop_B s4_B s4_L rfl,mkSlice (w:=16) stop_B s7_B s7_L rfl,mkSlice (w:=20) stop_B s8_B s8_L rfl,mkSlice (w:=16) stop_B s9_B s9_L rfl,mkSlice (w:=0) stop_B s9_B s9_L rfl,mkSliceN (w:=34) stop_B s21_B s21_L rfl,mkSliceN (w:=36) stop_B s21_B s21_L rfl,mkSlice (w:=6) stop_B s12_B s12_L rfl,mkSlice (w:=4) stop_B s16_B s16_L rfl,mkSlice (w:=0) stop_B s16_B s16_L rfl,mkSlice (w:=12) stop_B s5_B s5_L rfl,mkSlice (w:=8) stop_B s10_B s10_L rfl,mkSlice (w:=12) stop_B s5_B s5_L rfl,mkSlice (w:=8) stop_B s6_B s6_L rfl,mkSliceN (w:=18) stop_B s1_B s1_L rfl,mkSlice (w:=16) stop_B s10_B s10_L rfl,mkSlice (w:=22) stop_B s2_B s2_L rfl,mkSlice (w:=20) stop_B s5_B s5_L rfl,mkSlice (w:=16) stop_B s6_B s6_L rfl,mkSlice (w:=0) stop_B s16_B s16_L rfl,mkSlice (w:=8) stop_B s5_B s5_L rfl,mkSlice (w:=8) stop_B s10_B s10_L rfl,mkSlice (w:=16) stop_B s5_B s5_L rfl,mkSlice (w:=16) stop_B s10_B s10_L rfl,mkSliceN (w:=10) stop_B s3_B s3_L rfl,mkSlice (w:=8) stop_B s14_B s14_L rfl,mkSliceN (w:=10) stop_B s3_B s3_L rfl,mkSliceN (w:=18) stop_B s3_B s3_L rfl,by simp⟩
def stop_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RL (0,[])) (RL (7,[(1,2,3)]))) (RN (RL (0,[(1,2,3)])) (RL (0,[(0,1,2),(1,4,5)])))) (RN (RN (RL (11,[])) (RL (8,[(3,0,2)]))) (RN (RL (6,[(2,0,2)])) (RL (2,[(1,2,3),(1,2,4),(3,4,5)]))))) (RN (RN (RN (RL (3,[])) (RL (0,[(0,2,4),(1,3,5)]))) (RN (RL (33,[])) (RL (2,[(1,1,4),(1,2,3)])))) (RN (RN (RL (0,[(2,1,3)])) (RL (6,[(1,0,2)]))) (RN (RL (7,[(3,2,3)])) (RL (0,[(1,0,4),(2,1,2),(2,5,6)])))))) (RN (RN (RN (RN (RL (16,[])) (RL (6,[(1,2,3)]))) (RN (RL (13,[])) (RL (0,[(1,2,3),(1,2,4)])))) (RN (RN (RL (10,[])) (RL (35,[]))) (RN (RL (0,[(1,1,4)])) (RL (0,[(1,2,4),(1,3,4),(3,3,5)]))))) (RN (RN (RN (RL (5,[])) (RL (0,[(1,0,4),(2,1,2)]))) (RN (RL (4,[(2,0,1)])) (RL (21,[(1,0,1)])))) (RN (RN (RL (31,[])) (RL (4,[(0,0,1),(0,0,3)]))) (RN (RL (27,[(0,1,2)])) (RL (2,[(1,0,4),(1,1,4),(1,2,3)]))))))) (RN (RN (RN (RN (RN (RL (2,[])) (RL (2,[(1,0,4)]))) (RN (RL (22,[])) (RL (2,[(1,2,3),(1,4,5)])))) (RN (RN (RL (6,[])) (RL (0,[(1,2,3),(3,4,5)]))) (RN (RL (0,[(2,1,4)])) (RL (0,[(1,0,4),(1,2,3),(3,4,6)]))))) (RN (RN (RN (RL (29,[])) (RL (19,[(1,0,1)]))) (RN (RL (0,[(1,2,4)])) (RL (2,[(1,0,4),(1,2,3)])))) (RN (RN (RL (0,[(2,2,3)])) (RL (0,[(1,2,4),(3,3,5)]))) (RN (RL (0,[(3,2,4),(1,3,5)])) (RL (2,[(1,0,4),(1,2,3),(1,2,4)])))))) (RN (RN (RN (RN (RL (27,[])) (RL (0,[(1,2,3),(0,4,5)]))) (RN (RL (0,[(1,2,3),(2,4,5)])) (RL (2,[(1,0,4),(1,1,4)])))) (RN (RN (RL (8,[])) (RL (15,[(0,0,2)]))) (RN (RL (6,[(3,2,3)])) (RL (2,[(1,1,4),(1,2,3),(1,2,4)]))))) (RN (RN (RN (RL (21,[])) (RL (28,[(1,0,1)]))) (RN (RL (20,[])) (RL (8,[(0,0,3)])))) (RN (RN (RL (0,[(0,1,4)])) (RL (0,[(1,3,4),(1,2,5)]))) (RL (17,[(0,1,2)]))))))) (RN (RN (RN (RN (RN (RN (RL (1,[])) (RL (0,[(1,3,4)]))) (RN (RL (2,[(1,2,3)])) (RL (2,[(1,1,4),(1,2,4)])))) (RN (RN (RL (0,[(3,2,4)])) (RL (2,[(1,0,4),(2,1,4)]))) (RN (RL (0,[(1,0,4)])) (RL (0,[(1,1,4),(1,2,3),(3,4,6)]))))) (RN (RN (RN (RL (17,[])) (RL (2,[(1,2,3),(2,4,5)]))) (RN (RL (2,[(3,2,4)])) (RL (2,[(3,2,4),(1,0,5)])))) (RN (RN (RL (0,[(3,3,4)])) (RL (0,[(2,2,3),(1,2,4)]))) (RN (RL (0,[(0,3,4)])) (RL (31,[(1,0,2)])))))) (RN (RN (RN (RN (RL (9,[])) (RL (2,[(1,2,4)]))) (RN (RL (14,[])) (RL (2,[(1,2,3),(1,2,4)])))) (RN (RN (RL (15,[])) (RL (18,[(1,0,1)]))) (RN (RL (0,[(2,2,4)])) (RL (2,[(1,2,3),(1,2,4),(0,4,5)]))))) (RN (RN (RN (RL (19,[])) (RL (0,[(1,3,4),(2,2,5)]))) (RN (RL (8,[(2,0,3)])) (RL (0,[(2,0,4),(1,2,3),(3,4,6)])))) (RN (RN (RL (18,[])) (RL (0,[(2,2,3),(1,4,5)]))) (RN (RL (25,[])) (RL (2,[(1,0,4),(1,1,4),(1,2,3),(1,2,4)]))))))) (RN (RN (RN (RN (RN (RL (7,[])) (RL (2,[(1,1,4)]))) (RN (RL (30,[])) (RL (0,[(1,2,4),(1,3,5)])))) (RN (RN (RL (28,[])) (RL (2,[(1,2,3),(3,4,5)]))) (RN (RL (2,[(2,1,4)])) (RL (20,[(1,0,1)]))))) (RN (RN (RN (RL (0,[(2,1,2)])) (RL (29,[(1,0,2)]))) (RN (RL (34,[])) (RL (0,[(1,2,3),(1,3,4)])))) (RN (RN (RL (23,[])) (RL (2,[(1,2,3),(0,4,5)]))) (RN (RL (16,[(0,1,2)])) (RL (0,[(1,0,4),(0,1,2),(1,4,6)])))))) (RN (RN (RN (RN (RL (4,[])) (RL (12,[]))) (RN (RL (26,[])) (RL (10,[(1,0,3)])))) (RN (RN (RL (24,[])) (RL (32,[]))) (RN (RL (4,[(0,0,3)])) (RL (2,[(1,0,4),(1,1,4),(1,2,4)]))))) (RN (RN (RN (RL (0,[(0,1,2)])) (RL (4,[(0,0,3),(2,2,4)]))) (RN (RL (12,[(1,0,1)])) (RL (0,[(2,1,4),(1,2,3),(3,4,6)])))) (RN (RN (RL (0,[(0,2,4)])) (RL (2,[(1,0,4),(1,2,4)]))) (RL (4,[(0,0,1)]))))))))
def stop_t : Tabs := (126,118,stop_C.map (mkCut true stop_Z),(RN (RN (RN (RN (RN (RN (RN (RL (1,0)) (RL (9,57))) (RN (RL (9,13)) (RL (11,27)))) (RN (RN (RL (40,56)) (RL (24,16))) (RN (RL (2,4)) (RL (45,25))))) (RN (RN (RN (RL (37,5)) (RL (9,27))) (RN (RL (44,60)) (RL (44,56)))) (RN (RN (RL (3,39)) (RL (11,25))) (RL (1,4))))) (RN (RN (RN (RN (RL (17,25)) (RL (43,47))) (RN (RL (1,13)) (RL (38,60)))) (RN (RN (RL (51,55)) (RL (19,23))) (RN (RL (26,25)) (RL (37,29))))) (RN (RN (RN (RL (10,8)) (RL (28,61))) (RN (RL (2,7)) (RL (10,58)))) (RN (RN (RL (53,21)) (RL (41,57))) (RL (38,4)))))) (RN (RN (RN (RN (RN (RL (2,0)) (RL (54,22))) (RN (RL (18,22)) (RL (11,29)))) (RN (RN (RL (44,46)) (RL (33,5))) (RN (RL (2,8)) (RL (28,5))))) (RN (RN (RN (RL (42,46)) (RL (9,8))) (RN (RL (10,0)) (RL (24,14)))) (RN (RN (RL (45,47)) (RL (1,8))) (RL (32,8))))) (RN (RN (RN (RN (RL (24,56)) (RL (45,61))) (RN (RL (30,62)) (RL (33,25)))) (RN (RN (RL (32,0)) (RL (30,46))) (RL (9,5)))) (RN (RN (RN (RL (26,58)) (RL (3,6))) (RN (RL (45,13)) (RL (45,56)))) (RN (RN (RL (17,57)) (RL (41,25))) (RL (24,60))))))) (RN (RN (RN (RN (RN (RN (RL (1,5)) (RL (48,56))) (RN (RL (1,7)) (RL (24,8)))) (RN (RN (RL (10,14)) (RL (51,59))) (RN (RL (52,60)) (RL (43,25))))) (RN (RN (RN (RL (30,31)) (RL (38,7))) (RN (RL (18,16)) (RL (28,60)))) (RN (RN (RL (42,58)) (RL (37,13))) (RL (30,22))))) (RN (RN (RN (RN (RL (38,46)) (RL (9,29))) (RN (RL (54,55)) (RL (38,58)))) (RN (RN (RL (24,58)) (RL (40,8))) (RN (RL (50,58)) (RL (24,7))))) (RN (RN (RN (RL (17,21)) (RL (37,7))) (RN (RL (9,0)) (RL (33,0)))) (RN (RN (RL (38,6)) (RL (28,12))) (RL (36,4)))))) (RN (RN (RN (RN (RN (RL (9,25)) (RL (11,15))) (RN (RL (53,61)) (RL (10,56)))) (RN (RN (RL (19,27)) (RL (35,7))) (RN (RL (26,56)) (RL (30,47))))) (RN (RN (RN (RL (30,14)) (RL (10,27))) (RN (RL (3,0)) (RL (28,15)))) (RN (RN (RL (49,57)) (RL (44,12))) (RL (36,5))))) (RN (RN (RN (RN (RL (53,55)) (RL (33,39))) (RN (RL (28,29)) (RL (42,56)))) (RN (RN (RL (28,20)) (RL (28,13))) (RL (28,56)))) (RN (RN (RN (RL (38,39)) (RL (24,12))) (RN (RL (24,57)) (RL (28,25)))) (RN (RN (RL (26,27)) (RL (41,56))) (RL (43,59)))))))),RE)
theorem stop_W : TabsP true stop_R stop_T stop_t := ⟨cutsGoodT stop_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def stop_D3 : BTree StP := BL []
theorem stop_I3 : LevelNT true stop_T 3 stop_D3 := levelEmpty
noncomputable def stop_G4x0 : List StP :=[([w3,w118,w109,w119,w120],[1,2,3,98,23,32,12,9,27,117]),([w3,w121,w109,w119,w122],[1,10,2,3,72,103,11,26,97]),([w3,w109,w119,w123,w120],[1,2,3,98,23,32,12,9,19,117]),([w124,w109,w119,w101,w120],[1,3,23,32,62,80,19,105,4,9]),([w125,w8,w109,w119,w120],[1,2,3,4,23,40,12,9,19,103])]
noncomputable def stop_G4x1 : List StP :=[([w126,w8,w119,w127,w120],[2,3,19,76,16,89,23,62,18]),([w3,w8,w128,w109,w119],[1,10,2,3,4,23,117,30,49,89]),([w3,w109,w129,w119,w120],[32,23,19,16,2,4,11,26,98,53,61]),([w3,w109,w130,w119,w120],[32,23,19,16,2,4,11,26,98,53,61]),([w131,w8,w109,w119,w122],[34,3,53,19,103,23,9,117,16,4]),([w132,w8,w109,w119,w122],[1,10,2,3,72,103,117,19,89]),([w8,w109,w119,w127,w133],[1,2,7,23,25,89,12,30,63,94])]
noncomputable def stop_G4x2 : List StP :=[([w134,w3,w8,w135,w122],[1,2,3,19,117,11,76]),([w136,w3,w8,w119,w122],[2,98,7,103,30,16,18,26,9,117]),([w137,w3,w109,w119,w122],[2,7,19,23,103,18,16,25,4,9,117,61,26]),([w138,w3,w109,w119,w122],[2,63,19,23,103,18,16,25,4,9,117,61,104]),([w3,w139,w109,w119,w122],[1,10,2,3,11,103,19,4,117,104]),([w140,w109,w119,w101,w120],[1,3,23,53,61,80,19,105,89,74])]
noncomputable def stop_G4x3 : List StP :=[([w141,w134,w3,w8,w122],[2,3,19,1,117,7,10,11,98,87]),([w126,w3,w8,w119,w122],[2,3,19,98,9,7,16,18,103]),([w142,w8,w109,w119,w122],[1,10,2,3,11,103,19,4,117,104])]
noncomputable def stop_D4 : BTree StP :=(BN (BN (BL stop_G4x0) (BL stop_G4x1)) (BN (BL stop_G4x2) (BL stop_G4x3)))
set_option maxHeartbeats 0 in theorem stop_C4x0 : K true stop_T stop_t 3 stop_D3 stop_G4x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C4x1 : K true stop_T stop_t 3 stop_D3 stop_G4x1 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C4x2 : K true stop_T stop_t 3 stop_D3 stop_G4x2 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C4x3 : K true stop_T stop_t 3 stop_D3 stop_G4x3 = true := by decide +kernel
theorem stop_I4 : LevelNT true stop_T 4 stop_D4 := (LN (LN (LL stop_B stop_W stop_I3 stop_C4x0) (LL stop_B stop_W stop_I3 stop_C4x1)) (LN (LL stop_B stop_W stop_I3 stop_C4x2) (LL stop_B stop_W stop_I3 stop_C4x3)))
noncomputable def stop_G5x0 : List StP :=[([w134,w3,w8,w143,w119,w120],[2,3,27,98,23,9,18,4,76,32,115,129]),([w144,w3,w8,w109,w119,w120],[2,32,23,27,16,30,98,41,34,3,4,53,179,148,162]),([w136,w3,w8,w109,w119,w120],[0,2,32,23,19,16,30,98,34,3,4,80,53,179,148,162]),([w145,w3,w8,w109,w119,w122],[0,3,23,103,19,9,117,40,1,2,45,4,18,87,104,138,187]),([w146,w8,w109,w119,w127,w120],[0,1,23,89,53,2,12,30,16,34,3,18,94,104,19,138]),([w147,w3,w8,w109,w143,w148],[2,3,8,4,16,18,9,32,71,25,89,98,7,115,60,129]),([w3,w8,w109,w149,w119,w120],[2,3,97,23,94,11,1,18,32,60,30,26,19,162,132])]
noncomputable def stop_G5x1 : List StP :=[([w150,w3,w8,w109,w119,w120],[2,3,4,23,12,30,1,19,45,18,32,103,9,234,162]),([w134,w3,w8,w119,w151,w120],[2,3,19,23,9,18,76,115,129]),([w152,w3,w8,w109,w119,w120],[1,2,3,4,9,6,11,26,19,76,23,105,135]),([w1,w12,w153,w127,w101,w122],[1,2,11,6,16,3,113,91,107,7,23,30,19,135])]
noncomputable def stop_G5x2 : List StP :=[([w154,w1,w12,w127,w101,w122],[1,53,3,107,23,6,19,7,2,11,113,21,135]),([w155,w156,w1,w3,w8,w109],[1,2,109,117,7,39,40,3,49,32,86,92,19]),([w157,w3,w8,w158,w143,w120],[2,3,27,4,98,32,6,16,71,11]),([w137,w1,w3,w109,w159,w122],[0,2,32,19,11,103,17,8,23,4,7,9,61,86,26]),([w152,w3,w160,w8,w109,w120],[1,2,3,4,7,32,9,6,41,11,76,53,15])]
noncomputable def stop_G5x3 : List StP :=[([w161,w1,w12,w127,w101,w122],[1,53,2,107,23,18,6,3,7,19,8,135]),([w1,w140,w109,w159,w101,w120],[0,1,3,27,80,71,49,69,16,89,22,6]),([w1,w140,w109,w162,w101,w120],[1,3,23,6,53,19,80,105,49,11,91,20,22,74]),([w3,w109,w119,w163,w101,w120],[0,23,2,80,9,105,18,19,1,3,4,53,32,12,30,148])]
noncomputable def stop_G5x4 : List StP :=[([w164,w8,w109,w119,w127,w120],[2,23,18,89,12,30,1,3,44,4,53,60,104,19]),([w150,w3,w109,w119,w101,w120],[0,3,23,80,30,105,19,1,2,45,4,18,107,32,9,179]),([w165,w3,w109,w119,w101,w120],[23,2,80,18,9,105,3,1,44,4,107,32,30,19]),([w3,w20,w109,w119,w101,w120],[0,32,23,2,80,30,12,18,16,1,3,4,53,117,27,234]),([w12,w143,w127,w101,w120,w148],[2,3,27,107,16,18,6,9,25,7,53,47,118])]
noncomputable def stop_G5x5 : List StP :=[([w166,w1,w3,w8,w109,w122],[1,10,3,7,11,6,62,103,86,19,65,117,104]),([w152,w1,w12,w127,w101,w120],[2,11,3,7,9,6,19,1,91,107,53,27,135]),([w1,w12,w167,w127,w101,w120],[1,2,11,3,107,7,9,53,19,58,142]),([w168,w3,w8,w109,w143,w120],[2,3,32,15,6,27,4,11,64,98,60,16,111])]
noncomputable def stop_G5x6 : List StP :=[([w99,w157,w1,w12,w127,w120],[2,3,27,76,16,100,9,18,89,20,6]),([w126,w3,w8,w109,w119,w120],[0,2,3,32,23,16,19,98,62,4,18,129,148]),([w155,w1,w3,w8,w109,w169],[1,10,2,21,109,117,7,15,3,65,23]),([w170,w1,w3,w8,w109,w122],[1,10,2,7,19,6,30,86,103,65,18,117,104]),([w137,w152,w3,w109,w12,w120],[1,7,32,19,16,9,11,8,4,76,5,15,17]),([w3,w8,w109,w171,w119,w120],[2,3,32,23,16,11,4,9,41,44,97,30,19,138,162])]
noncomputable def stop_G5x7 : List StP :=[([w137,w3,w109,w119,w120],[0,2,4,32,23,19,12,16,11,40,30,17,18,9,162,234]),([w1,w8,w109,w172,w173,w120],[1,2,89,7,9,94,11,53,43]),([w8,w6,w109,w119,w127,w120],[40,23,2,3,89,19,9,104,12,1,57,4,18,133])]
noncomputable def stop_G5x8 : List StP :=[([w164,w3,w8,w109,w119,w120],[2,4,23,12,18,30,19,1,3,44,32,103,60,162]),([w138,w3,w109,w119,w120],[0,2,4,32,23,19,12,16,11,40,30,17,18,9,162,234]),([w152,w3,w8,w34,w109,w120],[1,2,3,4,7,40,9,19,26,6,112,102]),([w8,w34,w109,w127,w120,w148],[2,16,3,89,19,35,12,9,104,1,25,4,7,60,133]),([w8,w109,w149,w119,w127,w120],[2,23,89,12,11,1,3,18,98,53,60,30,104,19,162,207]),([w8,w109,w119,w127,w174,w120],[0,23,3,89,19,9,12,1,57,2,4,18,40,104,135])]
noncomputable def stop_G5x9 : List StP :=[([w134,w3,w8,w119,w120,w122],[2,3,19,98,18,32,17,11,66,1,76,23,103,129]),([w157,w1,w3,w8,w159,w122],[2,3,27,32,103,11,41,98,9,109,7,231]),([w175,w1,w3,w8,w12,w120],[2,3,27,4,76,16,109,9,18,5,81]),([w176,w3,w8,w109,w119,w122],[0,1,3,32,2,103,117,19,45,25,94,23,62,11,104,138]),([w1,w12,w127,w101,w120,w177],[2,3,27,6,18,7,9,1,25,107,53,23,16,142])]
noncomputable def stop_G5x10 : List StP :=[([w154,w3,w109,w119,w101,w120],[0,1,3,32,80,23,19,105,2,25,107,62,16,17,11,179]),([w1,w3,w109,w159,w129,w120],[0,32,19,2,4,11,26,8,23,98,7,60,61,6]),([w1,w8,w109,w178,w127,w120],[1,2,7,9,53,11,89,12,3,94]),([w1,w8,w109,w179,w127,w120],[1,2,7,9,53,6,11,89,12,3,94,8]),([w1,w109,w12,w173,w101,w120],[1,3,7,53,23,19,2,33,70,80,24,60,133]),([w3,w8,w109,w180,w119,w120],[3,18,98,23,19,41,9,1,57,2,32,12,148]),([w3,w109,w180,w119,w101,w120],[3,23,19,80,9,105,1,57,2,18,98,107,32])]
noncomputable def stop_G5x11 : List StP :=[([w181,w147,w1,w3,w8,w109],[2,3,4,32,16,41,21,8,109,7,22,133]),([w181,w3,w8,w109,w119,w120],[2,3,4,32,16,11,26,19,9,105,138,162]),([w182,w146,w1,w109,w127,w120],[1,7,9,53,2,89,12,6,3,18,94]),([w1,w132,w8,w109,w159,w122],[0,1,2,3,10,7,11,103,19,41,89,92]),([w1,w12,w127,w183,w101,w120],[1,3,27,7,53,23,6,2,37,89,107,16,142])]
noncomputable def stop_G5x12 : List StP :=[([w1,w12,w127,w101,w148,w122],[2,3,113,107,18,9,6,1,25,7,16,135,244])]
noncomputable def stop_G5x13 : List StP :=[([w134,w1,w3,w8,w119,w122],[2,3,27,98,9,18,103,17,48,87]),([w134,w3,w8,w119,w122],[0,2,3,19,98,9,18,7,103,10,12,11,26,41,1,129,135]),([w145,w8,w109,w119,w127,w120],[0,23,3,89,12,19,9,1,2,45,4,18,40,104,162,207]),([w3,w8,w34,w109,w148,w122],[2,3,7,16,19,103,9,35,26,1,25,4,87,60,117,132]),([w3,w8,w109,w119,w163,w122],[0,2,23,103,9,18,19,32,1,3,4,53,87,117,30,104,129,135]),([w3,w8,w109,w119,w122,w177],[2,3,19,18,103,7,9,1,25,4,87,23,60,117,104,231]),([w131,w8,w109,w119,w120],[0,34,3,4,53,23,94,19,16,9,17,18,40,72,30,162,234,179])]
noncomputable def stop_G5x14 : List StP :=[([w141,w3,w8,w109,w119,w122],[0,2,3,103,19,1,9,45,25,4,7,23,110,104,105,179,135]),([w157,w1,w3,w8,w158,w122],[2,3,27,98,47,7,18,16,6,1,17,231]),([w1,w12,w127,w184,w101,w122],[1,3,27,6,16,2,114,91,107,7,23,62,11,135]),([w3,w8,w109,w119,w122,w169],[1,10,2,11,103,26,3,97,23,78,117,30,19,138]),([w3,w8,w109,w119,w122,w185],[1,10,3,19,103,117,2,94,23,83,62,11,104,129])]
noncomputable def stop_G5x15 : List StP :=[([w1,w3,w121,w109,w159,w122],[0,1,2,3,10,7,11,103,26,19,97,92]),([w3,w8,w109,w186,w119,w120],[3,18,32,23,16,4,19,26,2,98,62,179,148,162,187])]
noncomputable def stop_G5x16 : List StP :=[([w1,w3,w118,w109,w159,w120],[0,1,2,3,98,11,71,27,16,7,12,6]),([w1,w8,w109,w159,w127,w133],[0,1,2,11,89,53,7,12,19,3,100,94,106,23,8]),([w3,w160,w8,w109,w148,w122],[2,3,7,16,27,103,9,35,41,1,25,4,87,60,101,132]),([w3,w20,w8,w109,w119,w122],[0,2,7,16,23,103,30,41,18,26,3,4,9,129]),([w3,w8,w109,w135,w119,w122],[0,2,3,19,103,11,1,45,98,7,23,60,9,117,104,129,135])]
noncomputable def stop_G5x17 : List StP :=[([w187,w3,w12,w143,w101,w148],[2,3,27,80,16,18,6,9,25,7,115,116,47]),([w188,w1,w3,w109,w12,w120],[2,32,15,9,19,16,18,8,4,89,5,98]),([w165,w3,w8,w109,w119,w122],[2,23,103,18,9,26,3,32,1,44,4,87,117,30,19]),([w156,w3,w8,w109,w119,w122],[0,1,2,40,3,103,11,26,97,32,23,117,61,30,19,129]),([w189,w1,w12,w127,w101,w122],[2,11,3,6,19,1,48,107,7,23,9,16,135]),([w152,w3,w8,w109,w119,w122],[1,39,2,3,11,103,19,26,4,23,117]),([w3,w8,w6,w109,w119,w122],[3,7,16,23,103,9,19,26,117,4,18]),([w3,w8,w109,w119,w174,w122],[0,3,19,103,23,9,2,40,1,57,4,18,87,117,104,135])]
noncomputable def stop_D5 : BTree StP :=(BN (BN (BN (BN (BL stop_G5x0) (BN (BL stop_G5x1) (BN (BL stop_G5x2) (BL stop_G5x3)))) (BL stop_G5x4)) (BN (BN (BN (BN (BL stop_G5x5) (BL stop_G5x6)) (BL stop_G5x7)) (BL stop_G5x8)) (BL stop_G5x9))) (BN (BN (BN (BL stop_G5x10) (BL stop_G5x11)) (BN (BL stop_G5x12) (BN (BL stop_G5x13) (BL stop_G5x14)))) (BN (BL stop_G5x15) (BN (BL stop_G5x16) (BL stop_G5x17)))))
set_option maxHeartbeats 0 in theorem stop_C5x0 : K true stop_T stop_t 4 stop_D4 stop_G5x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C5x1 : K true stop_T stop_t 4 stop_D4 stop_G5x1 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C5x2 : K true stop_T stop_t 4 stop_D4 stop_G5x2 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C5x3 : K true stop_T stop_t 4 stop_D4 stop_G5x3 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C5x4 : K true stop_T stop_t 4 stop_D4 stop_G5x4 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C5x5 : K true stop_T stop_t 4 stop_D4 stop_G5x5 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C5x6 : K true stop_T stop_t 4 stop_D4 stop_G5x6 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C5x7 : K true stop_T stop_t 4 stop_D4 stop_G5x7 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C5x8 : K true stop_T stop_t 4 stop_D4 stop_G5x8 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C5x9 : K true stop_T stop_t 4 stop_D4 stop_G5x9 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C5x10 : K true stop_T stop_t 4 stop_D4 stop_G5x10 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C5x11 : K true stop_T stop_t 4 stop_D4 stop_G5x11 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C5x12 : K true stop_T stop_t 4 stop_D4 stop_G5x12 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C5x13 : K true stop_T stop_t 4 stop_D4 stop_G5x13 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C5x14 : K true stop_T stop_t 4 stop_D4 stop_G5x14 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C5x15 : K true stop_T stop_t 4 stop_D4 stop_G5x15 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C5x16 : K true stop_T stop_t 4 stop_D4 stop_G5x16 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C5x17 : K true stop_T stop_t 4 stop_D4 stop_G5x17 = true := by decide +kernel
theorem stop_I5 : LevelNT true stop_T 5 stop_D5 := (LN (LN (LN (LN (LL stop_B stop_W stop_I4 stop_C5x0) (LN (LL stop_B stop_W stop_I4 stop_C5x1) (LN (LL stop_B stop_W stop_I4 stop_C5x2) (LL stop_B stop_W stop_I4 stop_C5x3)))) (LL stop_B stop_W stop_I4 stop_C5x4)) (LN (LN (LN (LN (LL stop_B stop_W stop_I4 stop_C5x5) (LL stop_B stop_W stop_I4 stop_C5x6)) (LL stop_B stop_W stop_I4 stop_C5x7)) (LL stop_B stop_W stop_I4 stop_C5x8)) (LL stop_B stop_W stop_I4 stop_C5x9))) (LN (LN (LN (LL stop_B stop_W stop_I4 stop_C5x10) (LL stop_B stop_W stop_I4 stop_C5x11)) (LN (LL stop_B stop_W stop_I4 stop_C5x12) (LN (LL stop_B stop_W stop_I4 stop_C5x13) (LL stop_B stop_W stop_I4 stop_C5x14)))) (LN (LL stop_B stop_W stop_I4 stop_C5x15) (LN (LL stop_B stop_W stop_I4 stop_C5x16) (LL stop_B stop_W stop_I4 stop_C5x17)))))
noncomputable def stop_G6x0 : List StP :=[([w181,w1,w3,w8,w109,w159,w120],[0,2,3,4,32,11,26,27,16,9,6,86,105,133,146,162]),([w134,w1,w3,w8,w109,w119,w120],[0,2,3,23,27,9,18,98,12,4,32,6,66,135,146]),([w99,w152,w1,w3,w109,w12,w120],[3,7,9,1,19,2,11,4,26,6,91,5,32,105,27,129,146]),([w157,w1,w107,w3,w8,w109,w120],[2,7,32,16,3,6,9,8,18,98,12,4,43,15,201]),([w156,w1,w3,w8,w109,w159,w122],[0,1,2,7,40,6,3,103,11,26,97,32,23,61,30,19,105,129]),([w190,w1,w3,w8,w109,w120,w122],[1,2,3,16,21,17,8,64,7,15,97,87,105,135]),([w191,w152,w1,w3,w8,w109,w120],[2,3,4,7,9,11,26,19,27,16,105,129,235]),([w1,w3,w8,w192,w12,w120,w177],[0,2,3,27,88,87,18,4,6,26,9,1,25,5,98,23,16,105,135]),([w1,w3,w8,w109,w159,w122,w185],[0,1,3,10,19,7,103,6,11,2,94,23,83,62,104,92,105,129])]
noncomputable def stop_G6x1 : List StP :=[([w161,w1,w8,w109,w12,w127,w122],[0,1,40,2,7,23,18,6,104,92,19,3,89,87,61,101,17,8,135]),([w134,w3,w8,w109,w119,w120],[0,2,3,23,19,98,9,18,32,12,40,30,11,1,4,76,135,179,148,146,162,137]),([w157,w1,w3,w25,w8,w109,w120],[3,7,32,47,27,98,12,16,6,2,35,37,4,40,201]),([w193,w1,w3,w8,w109,w120,w122],[1,2,3,16,21,17,8,71,7,106,94,87,104,92,129]),([w152,w1,w8,w109,w12,w127,w120],[0,2,7,9,11,1,3,89,6,104,19,91,4,20,53,27,133,153]),([w194,w1,w195,w3,w8,w109,w120],[2,3,4,7,12,47,27,18,6,1,37,16,129]),([w1,w3,w8,w6,w109,w159,w122],[0,3,27,103,7,23,9,26,106,2,40,1,57,4,18,86,41]),([w1,w3,w8,w109,w159,w122,w169],[0,1,2,10,11,7,103,6,26,3,97,23,78,30,19,105,138]),([w1,w8,w34,w109,w127,w120],[0,2,7,9,3,89,27,35,104,40,6,12,69,1,4,181,165,135,205])]
noncomputable def stop_G6x2 : List StP :=[([w152,w1,w3,w8,w109,w159,w122],[0,2,3,11,103,26,19,1,7,4,32,23,110,9,105,47,27,129,159]),([w1,w3,w8,w109,w159,w122,w177],[0,2,3,27,32,103,11,26,18,1,4,7,23,60,9,105,47,159]),([w3,w20,w8,w109,w119,w120],[0,2,4,32,23,27,94,9,16,26,18,30,11,1,3,53,162,179,135])]
noncomputable def stop_G6x3 : List StP :=[([w97,w1,w8,w109,w119,w120],[2,23,3,4,27,94,9,18,6,17,30,11,1,89,179,135]),([w97,w8,w109,w119,w120],[1,2,23,16,4,3,19,94,9,18,17,53,30,11,89,179,135]),([w157,w1,w3,w8,w109,w158,w120],[0,2,3,9,16,6,27,98,18,12,11,1,4,7,23,60,173,201,202]),([w152,w3,w8,w109,w12,w143,w120],[2,3,7,32,11,1,9,19,4,75,76,89,5,88,110,6,27,71,135]),([w1,w196,w8,w109,w12,w120],[1,2,3,106,40,23,27,89,6,18,17,12,9,16,20,138,142,194,204]),([w1,w8,w109,w12,w127,w120,w177],[0,2,3,27,7,9,18,53,16,6,1,4,89,20,12,23,233]),([w3,w8,w197,w109,w120],[1,2,3,4,7,12,9,19,10,18,15,16,17,69,179,135])]
noncomputable def stop_G6x4 : List StP :=[([w154,w1,w140,w109,w12,w101,w120],[0,1,53,3,23,6,80,19,105,11,49,25,22,24,16,86,17,21,165]),([w198,w1,w3,w8,w109,w120],[1,3,94,64,23,6,11,16,8,9,32,30,69,2,179,148,135]),([w99,w1,w3,w109,w119,w120],[3,23,27,4,2,9,18,26,6,98,30,11,1,80,179,135]),([w165,w3,w8,w109,w119,w120],[0,2,4,23,12,18,9,3,32,16,30,17,11,1,44,19,162,179,135]),([w152,w1,w3,w25,w8,w109,w120],[0,3,4,7,41,47,19,1,2,6,37,45,89,32,27,129,148]),([w1,w195,w8,w109,w12,w127,w120],[2,7,9,18,3,27,89,12,6,1,4,20,16,138,153]),([w1,w3,w160,w8,w109,w120,w122],[0,2,3,27,32,6,17,11,7,64,1,4,35,15,87,23,105,153,162]),([w1,w3,w8,w109,w158,w120,w177],[2,3,27,4,9,16,6,18,26,11,1,5,98,7,23,60,105,159,217]),([w1,w3,w8,w109,w119,w120,w122],[0,2,3,27,6,17,11,64,1,4,18,7,23,103,105,66,187,129,159,217,220]),([w3,w8,w109,w119,w120,w122],[0,1,2,3,10,19,17,11,16,26,41,18,4,23,103,179,135,137,187,192,217,220])]
noncomputable def stop_G6x5 : List StP :=[([w154,w1,w140,w8,w109,w12,w120],[1,11,40,23,3,94,6,17,19,49,25,22,24,16,86,21,165,203]),([w157,w1,w3,w8,w12,w120,w177],[2,3,27,6,18,7,9,4,32,16,76,109,5,98,201]),([w190,w1,w3,w8,w109,w120],[1,2,3,97,41,7,6,16,8,39,21,18,32,179,206,135]),([w152,w1,w107,w3,w8,w109,w120],[0,2,4,7,11,26,1,3,6,9,15,43,32,105,8,133,162]),([w1,w168,w3,w8,w109,w120],[0,2,3,4,15,9,12,11,27,16,6,17,1,179,206,178,213]),([w1,w3,w20,w8,w109,w159,w122],[0,2,7,103,23,6,32,30,41,18,26,1,3,4,53,9,86,27,129]),([w3,w8,w6,w109,w119,w120],[0,3,4,40,23,19,2,9,26,16,94,69,30,1,57,18,179,148,132])]
noncomputable def stop_G6x6 : List StP :=[([w199,w1,w3,w8,w109,w120],[2,3,4,32,15,9,6,12,11,8,16,17,178,162,179,213]),([w1,w107,w3,w8,w109,w120,w177],[2,3,6,4,8,26,18,7,9,1,43,98,32,15,40,23,105,133,162]),([w195,w3,w8,w109,w12,w143,w120],[2,3,7,32,27,9,18,16,4,6,89,5,98,88,60,71,129,146])]
noncomputable def stop_G6x7 : List StP :=[([w154,w187,w1,w3,w109,w12,w101],[1,3,32,6,23,7,19,80,11,2,25,65,107,22,24,62,16,86,105,21,135]),([w99,w157,w1,w3,w109,w12,w120],[0,3,7,32,9,16,27,2,18,6,4,98,80,81,230]),([w157,w1,w3,w8,w12,w120,w122],[0,2,3,27,32,6,17,11,16,98,7,18,76,109,87,66,201]),([w157,w1,w8,w109,w12,w127,w120],[0,2,7,9,53,18,16,3,27,6,89,98,107,58,233]),([w1,w200,w3,w109,w12,w120],[1,2,3,15,32,23,11,80,6,93,13,12,16,24,205,129,142,165]),([w1,w3,w25,w8,w109,w120,w177],[3,27,4,41,2,6,35,7,47,1,37,89,98,32,40,23,129,148]),([w3,w8,w109,w119,w174,w120],[0,3,4,23,19,9,12,2,40,16,98,11,17,30,1,57,18,179,148,135]),([w131,w8,w12,w119,w45,w120],[0,34,3,4,5,53,23,16,19,41,47,24,18,21,67,42,98,40,28,162,203])]
noncomputable def stop_G6x8 : List StP :=[([w97,w1,w109,w12,w101,w120,w148],[2,3,27,6,80,71,18,9,16,1,25,4,107,7,24,60,47,197,135]),([w99,w3,w109,w12,w143,w120,w148],[3,27,2,32,9,18,16,4,6,64,25,5,98,7,60,47,71,135,129]),([w157,w3,w8,w12,w143,w120,w148],[0,2,3,27,98,16,6,18,9,4,25,5,7,32,88,95,47]),([w1,w25,w8,w109,w127,w120,w148],[0,2,6,3,89,27,12,35,9,16,1,37,25,4,7,60,104,47,133,165]),([w3,w8,w109,w158,w143,w120,w148],[0,2,3,27,4,16,9,6,18,11,64,1,5,98,32,115,23,60,47,111,129,217])]
noncomputable def stop_G6x9 : List StP :=[([w99,w1,w109,w12,w127,w120,w148],[0,2,3,27,6,89,18,9,16,104,1,25,4,20,107,7,60,47,159,135,194]),([w1,w8,w109,w158,w127,w120,w148],[2,3,89,27,12,11,9,16,18,6,1,4,23,60,104,47,225]),([w107,w3,w8,w109,w143,w120,w148],[0,2,3,6,4,16,8,18,9,32,64,25,43,98,7,88,40,60,111,162]),([w3,w25,w8,w109,w143,w120,w148],[3,27,4,16,2,6,32,9,71,35,37,25,89,98,7,88,40,60,47,129,148])]
noncomputable def stop_G6x10 : List StP :=[([w1,w109,w12,w127,w101,w120,w148],[0,2,3,27,6,107,18,9,16,1,25,89,80,7,58,60,47,159,135,243]),([w8,w109,w12,w143,w127,w120,w148],[0,2,3,27,53,9,18,16,89,6,25,4,20,7,108,12,60,114,47,138,135])]
noncomputable def stop_G6x11 : List StP :=[([w189,w1,w109,w12,w127,w101,w120],[0,2,11,3,6,107,19,1,53,9,89,80,7,48,58,16,47,159,135]),([w152,w3,w8,w109,w12,w120,w148],[2,3,16,19,4,6,1,9,11,26,45,46,76,5,7,60,105,47,129]),([w1,w3,w109,w119,w101,w120],[0,3,23,27,80,2,9,71,18,6,12,30,11,1,4,148,135,179,223]),([w3,w8,w34,w109,w120,w148],[0,2,3,4,16,19,40,9,12,35,17,69,10,7,60,179,148,135,132]),([w3,w8,w192,w12,w143,w120,w148],[2,3,27,98,16,9,18,4,6,64,25,5,32,88,23,17,47,111,115]),([w3,w109,w12,w143,w101,w120,w148],[0,3,27,2,32,9,18,16,6,111,25,4,80,7,88,60,47,36,129,135]),([w3,w109,w119,w101,w120],[0,1,3,23,32,19,80,2,9,105,18,12,30,16,11,4,179,135,148,234,223])]
noncomputable def stop_G6x12 : List StP :=[([w201,w157,w1,w3,w8,w12,w120],[0,2,3,27,4,76,16,9,109,18,98,12,5,81,7,32,6]),([w97,w8,w109,w12,w143,w120,w148],[2,3,27,53,9,18,16,4,6,71,25,89,5,98,7,88,60,47,138,135]),([w99,w1,w3,w109,w158,w120,w148],[3,27,4,2,98,11,9,16,18,6,26,1,80,23,60,47,129]),([w155,w1,w3,w8,w109,w122],[0,1,10,2,3,8,103,7,21,26,6,86,47,41,18,65,23,159,129]),([w202,w1,w8,w109,w127,w120],[1,2,7,9,16,89,35,12,6,19,53,104,27,21,3,94,165,179,135,178]),([w152,w3,w20,w8,w109,w12,w120],[0,2,7,32,9,27,1,16,4,18,75,41,8,3,76,5,53,15,133]),([w1,w3,w118,w109,w12,w120],[0,1,2,3,7,32,9,27,98,11,6,71,12,15,16,81,142,178,148]),([w1,w3,w109,w12,w203,w120],[1,3,7,32,27,23,2,11,6,12,71,9,15,16,4,58,133,142,129,132]),([w204,w3,w109,w12,w101,w120],[1,3,15,32,60,2,11,27,6,80,105,12,16,4,24,142,129,197,205])]
noncomputable def stop_G6x13 : List StP :=[([w205,w36,w3,w8,w109,w143,w120],[2,3,32,6,11,19,4,64,1,98,7,23,16,27,71,110,187]),([w182,w1,w8,w109,w127,w120],[0,1,7,9,40,3,89,8,12,6,11,16,104,69,2,4,133,138,135,181]),([w206,w1,w8,w109,w127,w120],[1,2,16,89,3,8,104,21,106,6,47,12,18,53,4,7,165,135,162,204]),([w199,w1,w3,w8,w109,w120,w148],[2,3,4,8,12,18,9,16,6,25,32,15,103,60,138]),([w1,w3,w109,w207,w12,w101,w120],[1,3,7,32,23,6,19,2,80,107,24,16,11,105,21,133,142]),([w1,w3,w109,w12,w208,w101,w120],[1,3,7,32,30,2,6,11,43,80,74,17,19,105,50,142,133]),([w1,w3,w109,w12,w167,w101,w120],[0,1,3,7,32,9,19,2,11,6,80,102,17,105,129,142]),([w3,w8,w109,w143,w119,w120],[0,2,3,32,23,6,27,4,9,18,64,71,40,30,11,98,135,179,148,162,217])]
noncomputable def stop_G6x14 : List StP :=[([w1,w3,w109,w12,w129,w120],[0,7,32,19,9,16,2,11,6,4,26,8,15,112,5,98,165,199,148]),([w1,w8,w109,w207,w12,w127,w120],[1,7,40,11,23,3,6,19,2,25,89,107,94,58,16,21,133,142]),([w1,w8,w109,w207,w12,w209,w120],[1,7,40,11,23,6,3,19,49,25,89,80,24,16,21,133,142]),([w1,w8,w109,w12,w167,w127,w120],[0,1,2,7,9,40,11,3,19,6,89,101,17,104,133,142]),([w1,w12,w143,w127,w101,w120],[0,2,11,3,27,7,6,23,53,107,9,1,58,159,205,135])]
noncomputable def stop_G6x15 : List StP :=[([w97,w152,w1,w8,w109,w12,w120],[2,7,9,3,11,1,19,4,41,6,91,89,5,53,27,133,135]),([w152,w1,w3,w109,w12,w101,w120],[0,3,7,1,2,9,11,19,105,6,71,91,4,32,102,27,129,135]),([w1,w3,w210,w109,w12,w120],[2,7,32,19,16,11,4,30,6,17,8,97,15,9,5,133,199,178,179]),([w1,w109,w12,w127,w184,w101,w120],[0,1,3,27,6,16,107,23,2,53,37,89,80,7,58,83,86,11,159,135])]
noncomputable def stop_G6x16 : List StP :=[([w97,w99,w1,w109,w12,w120,w148],[2,3,27,6,4,18,98,9,16,1,25,89,5,80,7,60,17,47,227,135]),([w157,w1,w3,w109,w12,w101,w120],[3,7,32,27,9,2,16,18,6,25,98,80,107,24,105,232]),([w152,w3,w8,w6,w109,w12,w120],[3,7,40,9,19,4,6,26,57,1,37,45,46,5,16,41,112,129]),([w1,w8,w109,w12,w211,w212,w120],[1,2,7,9,40,6,18,3,43,89,72,17,66,165,199]),([w3,w8,w109,w119,w163,w120],[0,2,4,23,32,30,94,19,16,26,18,9,11,1,3,53,162,179,135])]
noncomputable def stop_G6x17 : List StP :=[([w97,w157,w1,w8,w109,w12,w120],[2,7,53,16,9,3,19,18,6,4,98,80,81,12,228]),([w97,w1,w8,w109,w158,w120,w148],[2,3,4,27,94,11,9,16,18,6,1,89,23,60,17,47,138]),([w99,w3,w109,w119,w120],[1,3,23,16,4,19,2,26,9,18,98,32,30,11,80,179,135]),([w187,w1,w3,w12,w143,w101,w120],[0,2,11,3,27,6,80,32,7,71,1,24,23,36,111,159,135]),([w1,w3,w8,w109,w119,w151,w120],[2,3,23,27,9,4,18,26,98,32,6,105,135,146]),([w1,w213,w109,w12,w127,w101,w120],[0,1,3,27,7,53,23,6,16,107,2,37,89,80,63,58,11,159,135]),([w3,w8,w109,w119,w151,w120],[0,2,3,23,19,4,9,18,32,26,40,41,30,11,1,98,115,135,179,148,162,217,146])]
noncomputable def stop_G6x18 : List StP :=[([w182,w1,w3,w109,w101,w120],[1,3,7,10,8,94,9,6,11,71,12,23,15,16,69,2,4,179,135,132]),([w198,w1,w3,w109,w101,w120],[1,3,23,32,8,80,9,6,71,11,12,30,16,69,2,17,179,135,148]),([w1,w195,w3,w109,w12,w101,w120],[3,7,27,9,2,18,80,6,71,1,25,4,107,24,16,129,146]),([w1,w8,w109,w119,w127,w120],[0,2,23,3,89,27,12,9,18,6,104,30,11,1,4,135,211,179,225]),([w3,w160,w8,w109,w120,w148],[0,2,3,4,16,27,32,9,94,35,26,11,10,7,60,162,178,135,179]),([w3,w8,w109,w119,w127,w120],[0,1,2,23,10,30,18,97,12,9,26,16,11,3,4,89,179,162,135]),([w8,w109,w119,w127,w120],[0,1,2,23,40,3,89,19,9,12,18,104,30,16,11,4,179,135,162,207,225])]
noncomputable def stop_G6x19 : List StP :=[([w154,w1,w3,w109,w159,w101,w120],[0,1,3,80,27,71,32,6,23,11,2,25,107,62,16,86,17,21,165]),([w154,w1,w3,w109,w162,w101,w120],[0,1,3,80,6,32,23,19,105,11,2,91,25,107,62,16,86,17,21,165]),([w1,w8,w109,w12,w153,w127,w122],[0,1,2,40,11,6,7,3,23,104,43,89,87,78,30,16,101,86,95,19,135]),([w214,w3,w8,w109,w12,w120,w148],[2,3,16,27,4,6,18,9,32,26,25,5,48,88,60,105,47,129,135])]
noncomputable def stop_G6x20 : List StP :=[([w215,w146,w1,w109,w12,w127,w120],[1,7,53,23,2,6,89,12,72,3,55,18,20,94,40,106,16,11,19,21,142]),([w97,w1,w8,w109,w12,w120,w177],[2,3,27,7,9,18,53,16,6,1,4,89,5,98,23,105,228]),([w137,w1,w3,w109,w12,w120,w122],[0,2,32,19,11,16,6,7,17,26,8,4,15,87,23,66,153,133]),([w1,w3,w8,w109,w159,w148,w122],[0,2,3,27,103,16,11,26,9,18,1,4,7,23,60,6,105,47,135,220]),([w1,w3,w109,w12,w101,w120,w177],[0,3,27,2,7,18,9,32,16,6,1,25,4,80,23,102,105,232]),([w1,w3,w12,w127,w101,w120,w122],[1,2,11,6,16,7,12,105,15,91,3,107,23,101,113,180,135,238]),([w1,w12,w127,w101,w120,w122],[0,1,2,11,3,27,6,16,107,7,75,23,135,238,133,165])]
noncomputable def stop_G6x21 : List StP :=[([w99,w1,w109,w12,w216,w127,w120],[1,7,9,53,6,2,19,34,37,3,18,20,16,8,133,142]),([w147,w1,w3,w8,w109,w148],[0,2,3,4,8,12,9,18,16,15,6,17,21,39,1,7,179,178,135,206,219]),([w36,w3,w8,w109,w143,w120,w177],[2,3,32,6,27,4,18,7,9,1,43,89,23,60,16,17,71,173,135]),([w1,w3,w8,w34,w109,w120,w122],[0,2,3,27,40,6,17,7,69,64,35,1,4,106,87,23,102,132,148]),([w1,w3,w109,w158,w101,w120,w148],[3,27,80,2,71,11,6,18,9,16,1,4,107,23,60,47,223]),([w217,w8,w109,w12,w127,w120],[1,2,106,40,9,3,27,6,69,89,12,18,16,104,4,20,165,142,194,204])]
noncomputable def stop_G6x22 : List StP :=[([w161,w1,w3,w8,w109,w12,w122],[1,10,2,7,19,23,18,6,17,92,65,22,87,61,104,105,66,8,147]),([w154,w1,w3,w8,w109,w12,w122],[1,10,3,7,11,23,6,17,19,39,25,65,87,86,104,105,66,21,147]),([w154,w1,w3,w109,w12,w101,w122],[0,1,32,3,7,23,6,19,11,105,2,25,80,22,87,102,86,17,21,135]),([w99,w146,w1,w109,w12,w127,w120],[1,7,9,53,6,2,89,19,34,37,3,70,18,99,20,12,16,8,133,158]),([w99,w1,w3,w109,w12,w120,w177],[3,27,2,7,9,18,32,16,6,1,4,89,5,98,23,105,230]),([w152,w3,w8,w109,w12,w120,w177],[2,3,19,7,9,32,16,18,1,75,4,76,89,5,110,105,129])]
noncomputable def stop_G6x23 : List StP :=[([w215,w1,w109,w12,w127,w101,w120],[0,1,40,7,23,3,6,19,107,2,89,94,56,12,58,16,11,21,133,142,159,135]),([w161,w99,w1,w3,w109,w12,w120],[1,19,2,32,23,18,97,6,17,47,3,20,7,12,61,8,159,147]),([w161,w1,w109,w12,w127,w101,w120],[0,1,53,2,23,18,6,107,47,19,3,89,7,58,61,105,8,159,133,135]),([w154,w1,w109,w12,w127,w101,w120],[0,1,53,3,23,6,19,107,11,2,25,80,7,58,16,86,104,21,159,133,142,135,197]),([w138,w3,w12,w119,w45,w120],[0,2,4,5,32,23,19,16,11,12,58,67,47,35,8,40,17,28,162,234,203]),([w1,w3,w8,w109,w12,w120,w218],[2,32,19,16,98,6,26,11,9,8,3,80,81,7,30,47,133,142,147]),([w1,w3,w109,w159,w101,w120,w148],[3,27,80,2,71,11,16,18,1,4,107,23,60,9,6,47,132,223]),([w1,w8,w109,w12,w173,w120],[0,1,2,3,7,9,11,89,27,53,94,6,16,104,20,133,240,193])]
noncomputable def stop_G6x24 : List StP :=[([w219,w137,w1,w3,w109,w12,w120],[0,2,32,19,16,23,11,17,8,86,26,4,65,7,61,66,142,133,203]),([w137,w3,w12,w119,w45,w120],[0,2,4,5,32,23,19,16,11,12,58,67,47,35,8,40,17,28,162,234,203])]
noncomputable def stop_G6x25 : List StP :=[([w161,w99,w1,w109,w12,w127,w120],[1,2,53,18,23,6,89,104,47,19,3,20,107,7,61,17,8,133,135]),([w161,w1,w3,w109,w12,w101,w120],[1,19,32,23,2,18,12,6,105,47,3,97,7,58,61,8,159,147]),([w161,w1,w25,w8,w109,w127,w120],[1,40,2,6,89,23,35,104,47,12,19,37,3,7,61,17,8,162]),([w146,w1,w8,w109,w159,w127,w120],[0,1,89,23,6,2,53,12,30,16,104,19,34,3,18,7,94,8,138]),([w1,w3,w20,w109,w159,w101,w120],[0,2,80,23,6,11,71,9,27,32,1,3,4,7,53,12,30,8,178,148]),([w1,w3,w109,w12,w183,w101,w120],[0,1,3,7,32,23,19,6,2,37,80,16,102,11,105,129,142]),([w1,w132,w8,w109,w12,w120,w122],[0,1,2,3,10,11,19,7,6,17,41,89,87,62,16,66,142,148]),([w1,w8,w12,w127,w183,w120],[0,1,2,3,27,89,7,6,40,23,18,12,106,16,104,162,193,242])]
noncomputable def stop_G6x26 : List StP :=[([w220,w1,w3,w8,w109,w120],[1,2,97,41,23,6,19,16,30,18,32,9,11,27,3,162,135,179,211]),([w187,w1,w3,w8,w109,w119],[2,3,27,4,12,23,9,18,7,6,30,11,1,103,179,135]),([w187,w3,w8,w109,w119],[1,2,3,10,23,4,12,19,9,18,30,16,11,103,179,135]),([w147,w1,w8,w109,w127,w120],[1,2,16,89,101,3,8,21,22,6,18,53,39,4,7,162,135,206,133]),([w1,w3,w8,w109,w159,w120,w177],[2,3,27,4,26,11,32,18,16,1,98,7,23,6,105,159,217]),([w1,w8,w109,w12,w211,w127,w120],[1,2,7,9,40,3,6,18,43,89,17,11,104,54,142,133])]
noncomputable def stop_G6x27 : List StP :=[([w97,w1,w8,w109,w12,w148,w122],[2,3,27,7,16,9,18,6,17,71,1,25,4,103,60,104,47,135,138]),([w187,w1,w3,w8,w109,w158,w148],[2,3,27,4,12,11,9,16,18,6,1,7,23,60,17,47,129]),([w189,w1,w8,w109,w12,w127,w122],[0,2,11,1,48,3,19,7,6,104,89,87,23,9,16,101,17,47,135]),([w1,w3,w109,w12,w221,w120],[1,3,7,32,2,11,30,6,80,13,12,16,23,4,24,205,129,133,142]),([w1,w3,w109,w12,w101,w148,w122],[0,3,27,2,7,16,9,18,6,105,1,25,80,87,60,102,17,47,111,135,237])]
noncomputable def stop_G6x28 : List StP :=[([w99,w1,w3,w109,w12,w148,w122],[3,27,2,7,16,9,18,6,17,64,1,25,4,103,60,105,47,135,129]),([w187,w1,w8,w109,w12,w127,w148],[2,3,27,16,6,18,89,12,9,1,25,4,20,7,23,60,104,47,138,135]),([w187,w3,w8,w109,w12,w143,w148],[0,2,3,27,7,16,6,11,4,9,18,89,5,98,88,23,60,95,47,129,135]),([w147,w1,w3,w109,w101,w120],[1,3,16,80,8,2,71,21,15,6,12,18,32,4,7,178,135]),([w152,w3,w8,w109,w12,w148,w122],[1,39,2,3,11,19,16,6,17,64,4,103,60,9,105,47,129]),([w1,w3,w109,w12,w208,w222,w120],[1,3,7,32,30,6,2,11,43,80,72,74,17,66,129,142,165]),([w1,w3,w109,w12,w184,w101,w122],[0,1,3,32,19,6,7,2,23,105,37,80,87,83,62,16,102,86,95,11,135]),([w1,w8,w109,w12,w173,w127,w120],[1,2,7,9,53,11,6,89,12,3,20,94,133,135,239])]
noncomputable def stop_G6x29 : List StP :=[([w147,w1,w3,w8,w109,w143,w120],[0,2,3,8,4,32,15,6,11,71,1,89,98,7,88,21,129,213]),([w189,w1,w3,w109,w12,w101,w122],[0,3,1,32,19,2,11,7,6,105,80,87,23,9,16,102,17,47,135]),([w1,w223,w109,w12,w101,w120],[1,3,7,32,27,23,49,6,94,69,71,16,15,4,24,133,205,147]),([w1,w140,w109,w12,w101,w120],[0,1,3,22,53,23,27,49,6,80,69,71,16,89,24,205,142,133,165,194]),([w1,w8,w12,w127,w101,w120,w122],[1,3,27,6,16,7,12,104,106,2,91,107,23,102,114,135,133,238])]
noncomputable def stop_G6x30 : List StP :=[([w154,w1,w8,w109,w12,w127,w120],[1,11,40,23,3,6,12,104,19,2,25,7,94,58,16,86,21,133,154,142]),([w157,w1,w3,w8,w12,w148,w122],[0,2,3,27,98,9,18,6,16,17,7,48,87,103,95,231]),([w145,w3,w8,w109,w119,w120],[0,3,4,23,12,19,18,40,16,9,17,30,1,2,45,179,148,135,137]),([w1,w3,w8,w109,w158,w148,w122],[0,2,3,27,17,9,16,6,18,11,64,1,4,7,23,103,60,105,47,135,220]),([w1,w8,w109,w12,w127,w120,w133],[0,1,2,11,53,7,6,89,19,12,3,100,20,94,106,16,8,194,135]),([w3,w8,w109,w119,w101,w120],[0,1,3,23,10,19,9,94,41,12,30,16,2,4,80,179,148,135])]
noncomputable def stop_G6x31 : List StP :=[([w224,w1,w8,w109,w127,w120],[1,7,9,40,3,89,101,8,18,6,69,16,2,4,133,165]),([w152,w1,w3,w8,w109,w159,w120],[0,2,3,4,11,26,19,1,9,6,7,32,23,110,105,27,135,159]),([w1,w3,w25,w8,w109,w148,w122],[0,3,27,103,9,2,6,35,41,7,16,1,37,25,4,106,87,60,104,47,132]),([w1,w3,w8,w109,w119,w122],[0,2,3,27,103,23,7,9,18,6,26,41,30,11,1,4,135,187,179,159]),([w3,w8,w109,w119,w122],[0,1,10,2,3,19,103,23,9,18,26,41,30,11,4,135,179,187])]
noncomputable def stop_G6x32 : List StP :=[([w99,w1,w12,w127,w101,w120],[1,3,27,7,6,16,9,89,107,104,75,23,2,58,133,135,204,194]),([w155,w1,w3,w8,w109,w120,w122],[1,2,3,10,21,8,17,16,6,7,103,86,104,105,66,129]),([w176,w1,w3,w8,w109,w159,w122],[0,1,3,7,32,6,2,103,19,41,45,25,94,23,62,11,104,92,138]),([w1,w107,w3,w8,w109,w148,w122],[0,2,3,6,7,16,103,9,18,26,8,1,25,4,43,15,87,60,105,206]),([w1,w3,w121,w109,w12,w120,w122],[0,1,2,3,10,11,19,7,6,17,26,97,87,83,16,66,142,148]),([w1,w109,w12,w153,w127,w101,w120],[0,1,2,11,6,16,107,23,3,53,43,89,80,7,58,78,86,19,159,165,135])]
noncomputable def stop_G6x33 : List StP :=[([w219,w157,w1,w3,w8,w12,w120],[2,3,32,16,27,109,9,18,98,12,6,4,81,7,17,66]),([w181,w1,w107,w3,w8,w109,w120],[0,2,4,32,11,26,16,3,6,8,43,7,23,105,133,153]),([w181,w1,w3,w25,w8,w109,w120],[3,4,32,41,27,16,6,2,21,37,89,7,40,23,92,133,205]),([w220,w1,w8,w109,w127,w120],[1,2,23,40,89,30,18,6,104,19,12,9,16,11,27,3,17,162,135,179,211]),([w187,w1,w3,w109,w12,w101,w148],[0,3,27,2,16,6,18,80,9,7,1,25,4,107,24,23,60,105,47,135,129]),([w1,w8,w109,w12,w127,w183,w120],[0,1,2,7,40,23,3,19,6,37,89,56,16,101,11,41,133,142]),([w1,w8,w109,w12,w127,w148,w122],[0,2,3,27,7,16,9,18,6,104,1,25,89,87,60,101,17,64,47,135,241]),([w3,w8,w109,w159,w143,w120,w148],[2,3,27,4,16,11,64,32,18,98,115,23,60,9,6,47,111,129,132,217])]
noncomputable def stop_G6x34 : List StP :=[([w144,w1,w3,w8,w109,w159,w120],[0,2,32,27,98,23,6,16,30,41,11,3,4,7,53,8,179,229,148]),([w157,w1,w3,w8,w109,w159,w120],[0,2,3,32,27,98,16,6,9,18,12,11,4,7,23,173,201,202]),([w137,w1,w3,w109,w159,w120],[0,2,4,32,19,17,11,23,6,16,8,97,30,40,9,7,162,148,142,165]),([w1,w3,w8,w192,w12,w148,w122],[2,3,27,98,9,18,16,6,17,64,1,4,7,87,103,105,135,236]),([w1,w8,w6,w109,w159,w127,w120],[0,3,89,27,104,2,40,23,9,6,1,57,4,18,7,12,69,181]),([w1,w8,w109,w159,w127,w120,w148],[2,3,89,27,11,104,12,16,18,1,4,23,60,9,6,47,159,225]),([w3,w8,w109,w12,w143,w148,w122],[2,3,7,27,9,18,16,6,95,25,4,103,60,17,114,47,113,116,135,129])]
noncomputable def stop_D6 : BTree StP :=(BN (BN (BN (BN (BN (BN (BL stop_G6x0) (BL stop_G6x1)) (BN (BL stop_G6x2) (BL stop_G6x3))) (BN (BN (BL stop_G6x4) (BL stop_G6x5)) (BN (BL stop_G6x6) (BL stop_G6x7)))) (BN (BN (BL stop_G6x8) (BL stop_G6x9)) (BN (BL stop_G6x10) (BL stop_G6x11)))) (BN (BN (BN (BN (BL stop_G6x12) (BL stop_G6x13)) (BN (BL stop_G6x14) (BL stop_G6x15))) (BN (BN (BL stop_G6x16) (BL stop_G6x17)) (BN (BL stop_G6x18) (BL stop_G6x19)))) (BN (BL stop_G6x20) (BN (BL stop_G6x21) (BL stop_G6x22))))) (BN (BN (BN (BL stop_G6x23) (BN (BL stop_G6x24) (BL stop_G6x25))) (BN (BN (BL stop_G6x26) (BL stop_G6x27)) (BL stop_G6x28))) (BN (BL stop_G6x29) (BN (BN (BL stop_G6x30) (BN (BL stop_G6x31) (BL stop_G6x32))) (BN (BL stop_G6x33) (BL stop_G6x34))))))
set_option maxHeartbeats 0 in theorem stop_C6x0 : K true stop_T stop_t 5 stop_D5 stop_G6x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C6x1 : K true stop_T stop_t 5 stop_D5 stop_G6x1 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C6x2 : K true stop_T stop_t 5 stop_D5 stop_G6x2 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C6x3 : K true stop_T stop_t 5 stop_D5 stop_G6x3 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C6x4 : K true stop_T stop_t 5 stop_D5 stop_G6x4 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C6x5 : K true stop_T stop_t 5 stop_D5 stop_G6x5 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C6x6 : K true stop_T stop_t 5 stop_D5 stop_G6x6 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C6x7 : K true stop_T stop_t 5 stop_D5 stop_G6x7 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C6x8 : K true stop_T stop_t 5 stop_D5 stop_G6x8 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C6x9 : K true stop_T stop_t 5 stop_D5 stop_G6x9 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C6x10 : K true stop_T stop_t 5 stop_D5 stop_G6x10 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C6x11 : K true stop_T stop_t 5 stop_D5 stop_G6x11 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C6x12 : K true stop_T stop_t 5 stop_D5 stop_G6x12 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C6x13 : K true stop_T stop_t 5 stop_D5 stop_G6x13 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C6x14 : K true stop_T stop_t 5 stop_D5 stop_G6x14 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C6x15 : K true stop_T stop_t 5 stop_D5 stop_G6x15 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C6x16 : K true stop_T stop_t 5 stop_D5 stop_G6x16 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C6x17 : K true stop_T stop_t 5 stop_D5 stop_G6x17 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C6x18 : K true stop_T stop_t 5 stop_D5 stop_G6x18 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C6x19 : K true stop_T stop_t 5 stop_D5 stop_G6x19 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C6x20 : K true stop_T stop_t 5 stop_D5 stop_G6x20 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C6x21 : K true stop_T stop_t 5 stop_D5 stop_G6x21 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C6x22 : K true stop_T stop_t 5 stop_D5 stop_G6x22 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C6x23 : K true stop_T stop_t 5 stop_D5 stop_G6x23 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C6x24 : K true stop_T stop_t 5 stop_D5 stop_G6x24 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C6x25 : K true stop_T stop_t 5 stop_D5 stop_G6x25 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C6x26 : K true stop_T stop_t 5 stop_D5 stop_G6x26 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C6x27 : K true stop_T stop_t 5 stop_D5 stop_G6x27 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C6x28 : K true stop_T stop_t 5 stop_D5 stop_G6x28 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C6x29 : K true stop_T stop_t 5 stop_D5 stop_G6x29 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C6x30 : K true stop_T stop_t 5 stop_D5 stop_G6x30 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C6x31 : K true stop_T stop_t 5 stop_D5 stop_G6x31 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C6x32 : K true stop_T stop_t 5 stop_D5 stop_G6x32 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C6x33 : K true stop_T stop_t 5 stop_D5 stop_G6x33 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C6x34 : K true stop_T stop_t 5 stop_D5 stop_G6x34 = true := by decide +kernel
theorem stop_I6 : LevelNT true stop_T 6 stop_D6 := (LN (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I5 stop_C6x0) (LL stop_B stop_W stop_I5 stop_C6x1)) (LN (LL stop_B stop_W stop_I5 stop_C6x2) (LL stop_B stop_W stop_I5 stop_C6x3))) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x4) (LL stop_B stop_W stop_I5 stop_C6x5)) (LN (LL stop_B stop_W stop_I5 stop_C6x6) (LL stop_B stop_W stop_I5 stop_C6x7)))) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x8) (LL stop_B stop_W stop_I5 stop_C6x9)) (LN (LL stop_B stop_W stop_I5 stop_C6x10) (LL stop_B stop_W stop_I5 stop_C6x11)))) (LN (LN (LN (LN (LL stop_B stop_W stop_I5 stop_C6x12) (LL stop_B stop_W stop_I5 stop_C6x13)) (LN (LL stop_B stop_W stop_I5 stop_C6x14) (LL stop_B stop_W stop_I5 stop_C6x15))) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x16) (LL stop_B stop_W stop_I5 stop_C6x17)) (LN (LL stop_B stop_W stop_I5 stop_C6x18) (LL stop_B stop_W stop_I5 stop_C6x19)))) (LN (LL stop_B stop_W stop_I5 stop_C6x20) (LN (LL stop_B stop_W stop_I5 stop_C6x21) (LL stop_B stop_W stop_I5 stop_C6x22))))) (LN (LN (LN (LL stop_B stop_W stop_I5 stop_C6x23) (LN (LL stop_B stop_W stop_I5 stop_C6x24) (LL stop_B stop_W stop_I5 stop_C6x25))) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x26) (LL stop_B stop_W stop_I5 stop_C6x27)) (LL stop_B stop_W stop_I5 stop_C6x28))) (LN (LL stop_B stop_W stop_I5 stop_C6x29) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x30) (LN (LL stop_B stop_W stop_I5 stop_C6x31) (LL stop_B stop_W stop_I5 stop_C6x32))) (LN (LL stop_B stop_W stop_I5 stop_C6x33) (LL stop_B stop_W stop_I5 stop_C6x34))))))
noncomputable def stop_G7x0 : List StP :=[([w99,w1,w3,w109,w12,w127,w120],[0,1,7,9,2,11,32,6,26,15,16,97,3,4,89,20,12,133,198,135,129,200]),([w1,w225,w3,w109,w12,w120],[1,2,3,7,10,9,27,4,11,12,6,15,16,17,5,133,135,129]),([w1,w8,w226,w109,w12,w120],[1,2,3,7,40,9,27,4,11,12,6,15,16,17,5,133,135,129])]
noncomputable def stop_G7x1 : List StP :=[([w227,w137,w1,w3,w12,w45,w120],[2,4,32,19,16,18,23,6,17,28,8,21,67,40,12,9,5,31,7,162,156,123,140]),([w97,w99,w1,w109,w12,w120],[0,1,7,30,2,11,3,27,6,53,16,4,17,9,89,5,80,133,135,159,179]),([w137,w1,w3,w159,w12,w45,w120],[0,2,4,32,19,11,17,8,5,23,16,58,67,97,14,40,9,7,59,6,162,148,203]),([w1,w3,w228,w8,w109,w120],[1,2,3,4,7,6,10,47,27,41,11,97,15,16,178,135,129]),([w1,w3,w8,w109,w158,w120],[1,2,3,4,23,6,12,11,27,47,16,17,30,135,129,137,138,148,152]),([w1,w3,w8,w109,w12,w143,w120,w177],[0,2,3,27,6,18,7,9,4,32,89,5,88,23,16,17,71,159,213,173]),([w1,w3,w8,w109,w12,w127,w120,w122],[0,1,2,10,11,7,6,26,15,3,97,87,23,16,17,54,104,138,135,142,214]),([w1,w213,w8,w109,w12,w127,w120],[0,1,3,27,6,89,16,2,7,23,18,53,12,104,4,20,56,106,11,162,193,135,154,122]),([w1,w8,w6,w109,w12,w127,w120],[0,7,9,3,27,6,89,2,40,104,16,69,12,1,57,4,18,20,142,193,133,122,135]),([w1,w8,w109,w12,w127,w120,w229],[1,40,3,27,6,89,106,11,9,12,21,16,104,2,4,20,7,56,142,194,133,122,135,204]),([w1,w8,w109,w12,w127,w120,w122],[0,1,2,40,11,3,27,6,7,104,16,106,64,89,87,23,101,17,135,205,138,214,133,122])]
noncomputable def stop_G7x2 : List StP :=[([w97,w1,w25,w8,w109,w120],[1,7,47,3,27,4,41,40,2,6,35,16,30,21,37,89,133,135,179,165]),([w99,w1,w3,w109,w12,w143,w120],[0,3,7,30,27,2,11,6,32,4,64,9,40,1,5,17,71,96,159,132,135,179,199]),([w36,w1,w3,w8,w109,w120,w122],[2,3,11,1,6,17,7,16,19,64,39,41,27,91,4,87,23,135,187,129,165,153]),([w1,w3,w160,w8,w109,w120],[0,2,3,4,7,9,27,41,35,32,6,97,15,10,11,1,178,138,135,174,181]),([w1,w3,w8,w109,w119,w120],[0,2,3,4,23,12,27,9,18,6,17,30,11,1,179,137,135,148,211,146,152,184]),([w3,w8,w109,w119,w120],[0,1,2,3,4,23,12,16,19,9,18,17,32,30,11,179,135,137,152])]
noncomputable def stop_G7x3 : List StP :=[([w230,w3,w8,w109,w159,w120],[2,3,4,11,26,1,23,19,16,6,9,24,32,30,8,7,179,135,137,152]),([w187,w1,w3,w8,w109,w159],[0,1,2,3,7,6,11,4,27,12,23,16,9,32,30,17,129,135,138]),([w231,w1,w3,w8,w109,w120],[3,4,7,12,1,2,39,16,19,6,9,35,32,17,69,27,18,40,133,148,135]),([w1,w214,w3,w8,w109,w12,w120],[0,2,3,23,11,4,27,6,26,47,32,40,41,30,1,5,159,135,129,142,133,187]),([w1,w3,w232,w8,w109,w120],[1,2,3,4,39,6,10,23,26,27,18,94,9,16,21,165,135,129]),([w1,w3,w8,w109,w12,w143,w120,w122],[0,2,3,11,27,6,7,32,93,1,4,23,17,95,96,64,71,28,159,135,129,187]),([w1,w3,w8,w109,w12,w120,w233],[1,2,3,11,97,41,27,6,7,40,16,106,20,15,162,135,132,174,142]),([w217,w3,w8,w109,w12,w120],[0,1,2,3,106,10,27,4,9,6,12,69,18,39,16,17,5,165,129,148,142])]
noncomputable def stop_G7x4 : List StP :=[([w182,w1,w3,w8,w109,w120],[0,1,3,4,7,12,9,8,10,6,11,15,16,17,69,2,133,129,132,142]),([w99,w1,w3,w20,w109,w12,w120],[0,7,9,2,6,27,32,4,16,11,17,15,26,8,1,3,5,80,53,133,181,199,142,179]),([w187,w1,w8,w109,w12,w127,w120],[0,1,2,11,3,27,6,7,40,89,16,12,39,4,20,23,26,100,162,135,193,142,122]),([w206,w1,w3,w8,w109,w120],[0,1,2,3,4,16,26,8,21,39,6,47,94,18,32,7,165,129,148,161]),([w1,w107,w3,w8,w109,w120,w122],[0,1,2,10,11,3,6,7,17,8,64,39,16,41,4,43,87,23,179,135,132]),([w1,w3,w234,w8,w109,w120],[1,2,3,4,7,6,10,9,11,41,8,13,97,15,16,133,135,129])]
noncomputable def stop_G7x5 : List StP :=[([w97,w36,w1,w8,w109,w120],[2,7,9,3,4,11,41,1,6,19,16,30,27,91,89,135,181,138,165,122,167]),([w1,w3,w25,w8,w109,w120,w122],[0,1,3,10,27,2,6,7,17,21,71,39,16,26,35,37,4,87,23,179,135,148]),([w1,w3,w8,w109,w207,w12,w120],[0,1,3,7,11,10,6,94,27,23,39,21,12,16,2,4,24,129,133,132,146,148,141]),([w1,w3,w8,w109,w159,w122],[0,1,2,3,10,7,11,103,27,26,23,6,9,41,30,4,86,135,179,187]),([w1,w3,w8,w109,w12,w208,w120],[0,1,2,3,7,10,30,6,17,11,71,13,16,4,19,66,138,129,174,142,148]),([w1,w3,w8,w109,w12,w167,w120],[0,1,2,3,7,10,9,11,6,19,17,26,41,15,27,4,66,129,138,187,212])]
noncomputable def stop_G7x6 : List StP :=[([w205,w1,w3,w8,w109,w12,w143,w120],[0,2,3,11,6,7,27,9,4,32,19,1,89,5,88,12,23,71,159,196,187]),([w97,w1,w8,w109,w12,w143,w120],[0,2,7,30,11,3,27,6,53,4,71,9,40,1,89,5,88,17,159,183,135,179,165]),([w187,w36,w1,w3,w8,w109,w120],[2,3,11,1,6,4,7,12,16,19,39,27,91,65,23,17,129,135,138,173]),([w187,w1,w3,w8,w109,w12,w143,w120],[0,2,3,11,27,6,7,32,4,1,65,89,5,98,88,23,93,159,135,129,187]),([w1,w235,w3,w109,w12,w120],[0,1,2,3,7,10,30,11,4,6,12,13,16,17,5,132,138,141])]
noncomputable def stop_G7x7 : List StP :=[([w97,w1,w8,w109,w12,w120,w148],[0,2,3,27,6,4,18,9,16,94,17,11,47,1,89,5,7,60,138,181,135,167,165,154,179,174]),([w99,w1,w3,w109,w12,w120,w148],[0,3,27,2,6,4,18,9,16,26,98,11,47,1,5,80,7,60,129,132,179,135,198,146,148]),([w157,w1,w3,w8,w109,w12,w120,w148],[0,2,3,27,6,18,98,9,16,12,25,4,81,7,32,60,47,173,147,159,202]),([w189,w1,w3,w109,w12,w101,w120],[0,3,2,11,6,80,1,9,19,32,41,12,47,27,71,4,7,48,24,16,129,148,197,135,147]),([w1,w3,w8,w192,w109,w12,w120,w148],[0,2,3,9,16,27,18,98,6,12,1,25,4,81,23,60,47,129,148,159,138,135,173,174,157,210]),([w1,w3,w8,w109,w12,w120,w148,w122],[0,2,3,27,6,16,17,11,18,64,1,4,7,9,95,105,66,129,187,135,151]),([w1,w3,w8,w109,w12,w120,w148,w177],[0,2,3,27,6,4,18,26,9,16,25,5,98,7,32,60,105,47,159,217,151]),([w1,w3,w109,w12,w101,w120,w148],[0,3,27,2,6,80,18,9,16,71,12,11,47,1,4,7,24,60,148,197,205,135,129,178,222,223])]
noncomputable def stop_G7x8 : List StP :=[([w152,w1,w3,w8,w109,w12,w120],[0,2,3,7,9,11,4,6,1,26,19,75,41,27,15,5,32,187,179,142,135,209]),([w1,w3,w8,w32,w109,w120],[1,2,3,4,7,6,10,47,27,26,69,94,35,15,16,165,132,135]),([w1,w3,w109,w12,w127,w101,w120],[0,1,7,32,2,11,9,6,12,15,23,16,3,97,80,58,107,165,205,135,129,221]),([w1,w8,w109,w12,w143,w127,w120],[0,2,7,62,11,3,27,6,53,89,9,40,64,1,4,20,12,108,159,174,135,194,204]),([w1,w109,w12,w127,w101,w120],[0,1,7,53,23,2,11,3,27,6,107,9,16,89,80,58,135,205,221,165])]
noncomputable def stop_G7x9 : List StP :=[([w236,w1,w8,w12,w45,w120],[1,3,49,4,5,7,9,40,6,41,27,69,42,35,20,16,129,123]),([w237,w1,w8,w12,w45,w120],[1,2,3,4,5,22,78,10,6,41,27,18,21,42,20,16,129,154]),([w238,w1,w8,w12,w45,w120],[1,2,3,4,5,52,61,6,41,27,38,32,33,14,42,20,129,140]),([w36,w3,w8,w109,w143,w120],[0,2,3,7,30,32,6,11,4,1,16,19,64,71,40,27,98,135,132,148,159,174,183]),([w1,w3,w213,w109,w12,w101,w120],[0,1,3,27,7,6,80,16,2,71,23,18,32,12,15,4,63,24,11,129,148,133,135,142]),([w1,w3,w239,w109,w12,w120],[1,2,3,7,10,11,97,105,27,9,6,15,16,20,165,135,148]),([w1,w240,w8,w109,w12,w120],[1,2,3,7,9,10,11,4,27,12,6,16,93,5,135,174,142,193,207]),([w3,w8,w109,w12,w143,w120,w148],[0,2,3,27,32,9,16,6,4,18,64,40,11,47,71,5,98,7,88,60,137,129,159,132,138,174,226,135])]
noncomputable def stop_G7x10 : List StP :=[([w99,w36,w1,w3,w109,w120],[3,7,9,1,6,2,4,11,26,19,16,15,27,91,80,132,135,129,133,198]),([w5,w1,w8,w109,w12,w127,w120],[7,62,3,6,1,2,89,19,12,53,69,9,26,27,45,4,18,20,40,133,205,194,142,122,135]),([w189,w1,w8,w109,w12,w127,w120],[0,2,11,3,6,89,1,9,19,40,26,12,47,27,4,20,7,48,16,162,194,207,154,135]),([w1,w107,w3,w109,w101,w120],[0,1,7,32,2,80,11,3,6,8,12,9,15,71,23,16,4,43,165,135,178]),([w1,w3,w8,w34,w109,w120],[0,2,3,4,7,9,27,26,35,40,6,94,15,10,69,1,132,165,135,129]),([w1,w3,w8,w109,w12,w241,w120],[2,3,23,11,4,27,6,12,47,93,30,1,5,159,129,138,135]),([w1,w3,w242,w109,w12,w120],[1,2,3,7,10,11,4,27,9,12,6,15,23,16,93,5,165,135,148]),([w1,w3,w109,w12,w143,w101,w120],[0,3,7,27,2,11,6,23,32,71,9,15,40,1,4,80,88,36,159,148,135,197,205]),([w3,w8,w109,w12,w241,w120],[1,2,3,23,10,11,4,27,6,12,47,96,30,16,5,129,135,138])]
noncomputable def stop_G7x11 : List StP :=[([w36,w1,w8,w109,w127,w120],[2,7,9,11,89,3,12,1,6,16,19,26,27,91,4,135,174,193,204,207]),([w243,w1,w3,w109,w12,w120],[1,2,3,7,9,27,4,11,32,6,26,16,71,15,5,133,135,129]),([w1,w3,w111,w109,w12,w120],[0,1,2,3,7,10,9,27,4,11,12,6,15,16,17,5,133,129,132,141]),([w1,w3,w25,w109,w101,w120],[1,3,7,10,27,94,6,47,102,2,21,35,15,23,16,71,37,4,165,135,148]),([w1,w3,w8,w244,w109,w120],[1,2,3,4,7,6,12,11,47,27,10,15,16,17,133,148,135]),([w1,w245,w8,w109,w12,w120],[1,2,3,7,9,10,11,89,41,27,6,16,20,165,135,148]),([w1,w8,w109,w12,w127,w120,w148],[0,2,3,27,6,89,18,9,16,12,11,104,47,1,4,20,7,60,207,174,194,135,142,193,138,153,225]),([w204,w3,w8,w109,w12,w120],[0,1,2,3,15,60,10,11,4,27,12,6,16,17,5,129,174,138,142])]
noncomputable def stop_G7x12 : List StP :=[([w144,w1,w3,w8,w109,w12,w120],[0,2,7,32,27,9,16,6,94,11,17,15,40,8,3,4,81,178,141,129,165,181,167]),([w99,w1,w109,w12,w127,w120],[0,1,7,9,2,11,53,3,27,6,89,16,26,4,20,12,135,193,194,198,200,133]),([w137,w1,w3,w109,w12,w120],[0,2,7,32,19,16,11,4,30,6,12,8,15,40,9,17,5,165,148,141,162]),([w145,w3,w8,w12,w119,w45,w120],[0,3,4,5,23,12,58,19,18,40,16,47,67,35,42,17,28,1,2,45,148,125,147,137]),([w1,w3,w25,w8,w109,w143,w120],[0,3,7,27,2,6,4,32,92,35,71,40,97,9,15,21,1,37,98,88,181,148,135,129]),([w1,w3,w8,w109,w158,w120,w148],[0,2,3,4,27,12,6,9,16,11,18,17,47,1,23,60,129,132,138,211,148,152,189,135,137]),([w1,w3,w8,w109,w12,w120,w122,w177],[0,2,3,27,6,32,16,11,17,18,7,1,4,87,9,104,105,66,187,218,159])]
noncomputable def stop_G7x13 : List StP :=[([w157,w1,w3,w8,w109,w12,w120],[0,2,3,7,32,9,16,27,6,18,98,12,15,40,11,4,81,173,142,179,201,187]),([w36,w1,w3,w109,w101,w120],[3,7,1,6,2,80,11,9,19,71,16,12,15,23,27,91,4,148,135,165,205]),([w1,w107,w3,w8,w109,w143,w120],[0,2,7,11,3,6,4,32,30,8,64,40,15,9,71,1,43,98,88,178,135,129,174])]
noncomputable def stop_G7x14 : List StP :=[([w99,w1,w107,w3,w109,w120],[1,7,2,4,11,26,3,6,32,9,8,15,16,43,80,133,135,179,181]),([w187,w1,w3,w109,w12,w101,w120],[0,1,3,27,2,11,6,7,32,80,16,12,15,4,24,23,41,129,135,148,197]),([w1,w195,w3,w8,w109,w12,w120],[0,2,3,7,9,27,4,6,12,18,16,15,93,11,1,5,129,138,173,146,147,187]),([w1,w107,w3,w8,w109,w120,w148],[0,2,4,12,3,6,8,18,9,16,17,11,1,43,7,60,178,179,135,174]),([w1,w107,w8,w109,w127,w120],[0,1,2,7,10,9,6,11,97,101,3,8,15,16,4,43,135,174,179]),([w1,w3,w20,w109,w12,w101,w120],[0,7,2,6,80,32,30,11,27,16,71,12,8,23,9,1,3,4,53,24,142,178,148,132]),([w1,w3,w8,w109,w246,w120],[1,2,3,4,39,6,12,23,10,11,27,9,16,17,165,129,135]),([w1,w3,w8,w109,w12,w120,w122,w185],[0,1,3,10,19,6,11,7,17,2,63,94,87,62,16,104,105,66,21,129,142,135]),([w1,w3,w247,w109,w12,w120],[1,2,3,63,32,11,80,64,27,9,6,39,23,16,24,165,135,148]),([w1,w3,w109,w12,w248,w120],[1,2,3,56,10,11,4,27,9,12,6,39,23,16,105,5,165,135,129]),([w1,w249,w8,w109,w12,w127,w120],[1,7,40,9,6,2,89,3,12,106,33,13,16,104,49,4,18,20,19,142,133,193,194,122,135])]
noncomputable def stop_G7x15 : List StP :=[([w219,w1,w3,w8,w7,w109,w12,w120],[1,10,23,18,19,47,17,6,26,2,3,49,4,65,35,7,61,41,66,8,179,142,147]),([w97,w1,w109,w12,w101,w120],[0,1,7,2,11,3,27,9,53,6,80,16,71,23,30,4,24,12,165,135,159,197]),([w99,w1,w3,w25,w109,w120],[1,3,7,6,47,27,4,2,10,26,35,16,15,21,37,94,133,135,129,132,169]),([w250,w1,w3,w12,w45,w120],[1,2,3,25,56,4,5,10,6,11,26,27,14,42,24,16,129,154]),([w1,w3,w25,w8,w109,w127,w120],[1,7,10,47,2,6,97,35,12,15,16,26,21,37,3,4,89,179,205,122,148]),([w1,w3,w25,w8,w109,w120,w148],[0,3,4,27,12,2,6,9,16,35,17,47,21,1,37,7,60,179,148,135]),([w1,w3,w8,w109,w159,w101,w120],[0,1,3,27,23,6,94,10,9,71,12,30,16,2,4,80,7,179,148,135]),([w1,w3,w8,w109,w12,w120,w122,w169],[0,1,2,10,11,6,19,7,17,3,97,22,87,30,16,104,105,66,8,138,142,135]),([w1,w3,w109,w12,w184,w101,w120],[0,1,3,27,6,80,16,23,71,2,18,32,12,86,4,7,24,83,11,129,165,148,135,142]),([w1,w25,w8,w109,w127,w120],[0,1,7,47,40,2,6,3,89,27,12,35,16,104,21,37,4,135,205,179,122])]
noncomputable def stop_G7x16 : List StP :=[([w97,w1,w8,w109,w12,w120,w122],[0,1,2,11,3,27,6,40,7,17,16,71,39,4,23,26,66,95,138,135,178,133]),([w146,w1,w8,w109,w12,w127,w120],[0,1,7,9,6,53,2,89,12,19,16,8,33,26,34,3,18,20,94,142,204,194,122,133,135]),([w1,w3,w20,w8,w109,w12,w120,w122],[0,2,6,7,32,27,17,11,64,15,16,1,3,4,53,87,23,41,66,8,153,138,178,129,135]),([w1,w3,w8,w109,w12,w120,w177],[0,2,3,27,7,32,6,9,18,4,16,26,41,15,40,11,1,5,98,23,187,133,142,159,213,173]),([w1,w3,w109,w12,w101,w120,w122],[0,1,3,32,27,2,11,6,7,105,16,15,71,80,87,23,102,17,135,178,129,216,142])]
noncomputable def stop_G7x17 : List StP :=[([w201,w1,w3,w8,w109,w12,w120,w148],[0,2,3,27,4,6,18,26,9,16,1,25,5,12,23,60,41,47,159,187,129,138,148,135,174,189,192]),([w99,w1,w3,w109,w12,w120,w122],[0,1,3,27,2,11,6,32,7,17,16,64,15,4,23,95,41,66,129,135,181,199]),([w156,w1,w3,w8,w109,w12,w120,w122],[0,1,2,6,3,40,7,17,11,15,26,16,43,97,87,30,19,41,66,138,142,129,154]),([w251,w1,w3,w8,w109,w120],[2,3,4,11,26,1,23,19,16,6,9,94,32,30,27,7,179,135,152]),([w152,w1,w3,w8,w109,w12,w120,w122],[0,2,3,11,6,1,19,17,7,64,91,4,32,87,9,41,27,66,187,135,209]),([w1,w3,w8,w6,w109,w12,w120,w122],[0,3,27,6,2,40,7,17,69,64,39,16,1,57,4,18,87,23,41,66,132,142,129,135])]
noncomputable def stop_G7x18 : List StP :=[([w219,w1,w3,w8,w109,w12,w120,w148],[0,2,3,16,27,6,17,18,9,64,1,25,4,65,23,60,41,47,66,132,138,135,187,147,148,174]),([w99,w1,w3,w109,w12,w101,w120],[0,1,3,7,27,6,9,32,16,23,15,133,148,129,135,142]),([w1,w252,w8,w12,w45,w120,w148],[2,3,4,5,27,6,9,16,94,11,26,81,14,42,47,29,38,1,7,60,123,129,146]),([w1,w3,w8,w7,w109,w12,w120,w122],[1,10,7,6,18,19,17,39,26,21,2,3,49,4,87,23,16,41,66,8,179,142]),([w253,w3,w8,w12,w45,w120,w148],[2,4,5,16,19,6,32,9,11,94,8,35,26,81,10,47,29,38,7,53,60,138,156,154,126]),([w254,w3,w8,w12,w45,w120,w148],[2,3,4,5,16,27,6,40,9,11,12,17,81,14,42,10,47,29,38,57,7,60,129,155,146]),([w3,w8,w12,w119,w163,w45,w120],[0,2,4,5,23,32,19,47,16,94,24,18,26,82,67,21,8,1,3,53,162,125,154])]
noncomputable def stop_G7x19 : List StP :=[([w1,w255,w3,w8,w109,w120],[1,2,3,4,15,9,6,10,11,41,8,13,97,16,129,135,138]),([w1,w3,w8,w109,w159,w119,w120],[2,3,4,27,23,12,11,9,17,18,30,1,6,47,179,135,137]),([w1,w3,w8,w109,w12,w120,w256],[1,2,3,11,94,64,27,6,7,32,16,15,24,39,148,135,165]),([w257,w3,w8,w12,w45,w120],[1,2,3,4,5,6,39,8,38,60,21,12,18,75,13,17,129,140]),([w3,w8,w34,w12,w45,w120,w148],[0,2,3,4,5,16,19,40,9,35,26,54,69,94,81,42,10,47,29,36,38,7,60,129,146,125]),([w3,w8,w109,w159,w119,w120],[2,3,4,19,1,23,26,11,10,94,9,18,30,16,6,47,179,135,137])]
noncomputable def stop_G7x20 : List StP :=[([w258,w1,w3,w8,w109,w12,w120],[2,32,19,16,11,4,6,7,26,62,8,12,3,5,22,15,162,178,132,142,135,181]),([w181,w1,w3,w8,w109,w12,w120],[0,2,3,32,16,11,4,6,23,26,27,92,41,40,30,5,7,159,133,142,147,141,187])]
noncomputable def stop_G7x21 : List StP :=[([w215,w1,w3,w109,w12,w101,w120],[0,1,3,10,7,6,12,27,71,11,23,21,16,15,2,4,24,56,133,148,147,135,165]),([w161,w1,w3,w8,w109,w12,w120],[0,1,2,19,10,23,12,6,93,18,47,8,16,11,3,20,7,61,162,138,174,142,147,179]),([w154,w1,w3,w8,w109,w12,w120],[0,1,3,11,10,23,12,6,93,27,21,16,86,2,25,7,24,165,129,148,147,141]),([w154,w1,w3,w109,w12,w101,w120],[0,1,3,32,6,23,80,27,11,71,21,12,16,86,2,25,7,24,17,165,148,129,135,142]),([w1,w3,w8,w109,w12,w211,w120],[0,1,2,3,7,10,9,6,27,17,18,64,15,16,4,11,66,129,165,148,142,141]),([w1,w3,w8,w109,w12,w183,w120],[0,1,2,3,7,10,27,6,23,41,18,39,16,71,4,11,50,129,133,132,215,148]),([w1,w3,w109,w159,w101,w120],[0,1,3,27,80,2,11,71,23,6,16,9,12,32,30,4,7,135,165,179,148])]
noncomputable def stop_G7x22 : List StP :=[([w259,w1,w235,w12,w45,w120],[1,2,4,5,10,7,3,6,35,61,12,11,13,16,42,20,17,52,128,129]),([w10,w1,w235,w12,w45,w120],[1,4,5,7,6,3,2,26,19,32,61,16,13,14,15,42,20,94,49,128,129]),([w1,w3,w8,w109,w159,w120,w122],[0,1,2,3,11,27,17,16,6,64,41,32,4,7,23,66,103,179,135,187,160]),([w1,w3,w8,w109,w12,w148,w122],[0,2,3,27,7,16,9,6,17,18,64,39,11,41,47,1,4,87,103,60,187,129,135,153,219,138,220]),([w1,w3,w8,w12,w45,w120,w260],[1,2,3,4,81,6,8,38,11,15,94,47,26,32,14,19,28,7,206,123,135]),([w1,w3,w8,w12,w45,w120,w261],[2,3,4,5,27,6,32,15,9,35,94,16,26,81,11,42,1,7,162,123,154]),([w1,w3,w262,w109,w12,w120],[1,2,3,15,83,10,11,4,27,12,6,16,17,5,165,129,148,141])]
noncomputable def stop_G7x23 : List StP :=[([w215,w1,w263,w12,w45,w120],[1,3,4,5,10,25,7,2,6,18,12,69,14,42,24,16,17,56,129,128]),([w137,w1,w264,w12,w45,w120],[2,4,5,6,53,16,11,26,7,19,9,8,14,98,15,165,153,203,123]),([w224,w1,w3,w8,w109,w120],[0,1,3,4,7,9,8,41,16,18,6,69,97,32,15,2,133,178,129]),([w1,w265,w8,w12,w45,w120,w148],[2,3,4,5,27,6,9,16,94,11,26,81,14,42,47,29,38,1,7,60,123,129,146]),([w1,w3,w266,w8,w109,w120],[0,1,3,4,41,27,2,7,9,10,6,18,97,15,16,21,39,11,133,135,129,132]),([w1,w3,w8,w109,w267,w120],[1,2,3,4,15,9,6,12,10,11,27,16,17,138,135,179,174]),([w1,w8,w109,w12,w153,w127,w120],[0,1,2,11,6,89,16,23,104,3,47,53,13,12,4,20,7,78,19,162,194,174,154,122,135])]
noncomputable def stop_G7x24 : List StP :=[([w176,w1,w3,w8,w109,w12,w120,w122],[0,1,3,6,2,32,7,17,19,39,41,18,94,87,62,16,11,26,66,129,142,138,147]),([w189,w1,w3,w8,w109,w12,w122],[0,2,3,11,1,10,6,19,17,7,9,64,39,41,47,27,4,23,16,66,129,138,159,187,208,135]),([w1,w3,w8,w109,w12,w101,w120,w122],[0,1,3,10,19,7,6,41,39,2,94,87,23,16,17,50,105,129,135,142,216]),([w1,w3,w8,w109,w12,w120,w268],[1,2,3,11,4,27,6,26,7,16,39,75,41,5,23,135,187,133,142])]
noncomputable def stop_G7x25 : List StP :=[([w219,w1,w3,w8,w6,w109,w12,w120],[3,2,40,16,23,19,17,47,6,64,1,57,37,4,65,18,7,41,66,142,181,129,147,135]),([w269,w1,w3,w109,w12,w101,w120],[0,1,2,6,3,15,80,32,11,71,30,13,12,16,4,7,22,24,19,142,165,205,129,135,148]),([w147,w1,w3,w8,w109,w120],[0,1,2,3,4,16,41,8,21,15,6,97,18,32,39,7,138,129,135,206,161]),([w147,w1,w3,w8,w12,w45,w148],[0,2,3,4,5,8,9,58,35,12,16,15,17,47,21,33,13,39,66,29,38,1,7,60,206,147,123]),([w1,w223,w8,w109,w12,w120],[0,1,3,49,7,40,61,27,4,6,94,69,16,17,5,132,133,129,141]),([w1,w270,w8,w109,w12,w120],[1,2,3,22,9,40,11,89,41,27,6,16,20,135,174,194,224]),([w1,w271,w8,w109,w12,w120],[1,2,3,52,9,10,11,4,27,12,6,16,17,5,165,129,148,141]),([w1,w8,w109,w12,w272,w120],[1,2,3,52,9,10,11,4,27,12,6,16,104,5,129,135,138])]
noncomputable def stop_G7x26 : List StP :=[([w215,w1,w8,w109,w12,w127,w120],[0,1,40,3,6,7,11,89,27,12,23,21,16,26,2,25,4,20,39,133,193,142,135,194,122,141,195]),([w99,w1,w3,w109,w159,w120],[0,1,3,27,4,26,2,11,23,6,16,9,32,30,80,7,179,135]),([w273,w1,w8,w109,w12,w127,w120],[0,1,3,6,2,39,89,40,9,27,26,18,12,16,25,4,20,7,11,162,204,154,135,174,122,194]),([w1,w168,w3,w8,w12,w45,w120],[0,2,3,4,5,15,9,11,27,12,58,16,14,42,17,66,38,1,206,147]),([w3,w160,w8,w12,w45,w120,w148],[0,2,3,4,5,16,27,32,9,35,24,94,26,11,82,42,10,47,29,38,7,60,138,123,154]),([w3,w8,w6,w12,w119,w45,w120],[0,3,4,5,40,23,19,2,47,16,26,58,21,81,94,67,33,42,28,1,57,18,132,148,147])]
noncomputable def stop_G7x27 : List StP :=[([w161,w1,w8,w109,w12,w127,w120],[0,1,2,40,6,23,18,89,26,19,47,8,12,16,11,3,20,7,61,17,162,174,133,142,135,138,122,194]),([w274,w1,w3,w109,w12,w120],[1,2,3,7,10,9,27,4,11,12,6,15,16,17,5,133,135,129]),([w165,w3,w8,w12,w119,w45,w120],[0,2,4,5,23,18,12,58,47,3,32,16,67,21,13,42,17,28,1,44,19,162,154,125]),([w1,w3,w275,w109,w12,w120],[1,2,3,7,9,27,4,11,32,6,26,16,41,15,5,133,135,129]),([w1,w3,w8,w6,w109,w159,w120],[0,3,4,27,26,23,6,2,40,9,69,16,94,30,1,57,18,7,132,165,129,142]),([w1,w3,w8,w109,w159,w127,w120],[0,1,2,11,23,6,97,10,30,26,12,9,16,3,4,89,7,162,179,135,211,122]),([w1,w3,w8,w109,w159,w120,w148],[0,2,3,4,27,26,11,16,6,9,94,18,1,23,60,47,179,137,135,151,152]),([w1,w8,w109,w159,w127,w120],[0,1,2,11,89,3,27,104,23,6,16,9,12,53,30,4,7,135,162,179,207,211])]
noncomputable def stop_G7x28 : List StP :=[([w219,w1,w3,w20,w8,w109,w12,w120],[0,2,32,27,16,23,6,17,30,26,18,1,3,4,65,7,53,86,41,66,8,142,181,129,154,135]),([w199,w1,w3,w8,w12,w45,w120],[0,2,3,4,5,32,15,9,16,8,11,12,58,13,14,17,66,162,154,123]),([w1,w3,w8,w109,w159,w143,w120],[0,2,3,11,27,4,23,6,32,9,64,40,71,30,1,98,7,88,135,132,138,148,162,137,184,178]),([w1,w3,w8,w12,w45,w148,w276],[2,3,4,5,9,18,12,27,6,15,16,81,14,42,39,47,29,38,1,60,138,156,154]),([w1,w3,w109,w12,w101,w120,w277],[1,32,2,11,6,80,15,19,71,30,8,12,16,3,4,7,52,24,142,197,205,129,148,135]),([w3,w8,w12,w119,w174,w45,w120],[0,3,4,5,23,19,47,2,40,16,12,58,11,67,98,81,14,42,17,28,1,57,18,148,147,125])]
noncomputable def stop_G7x29 : List StP :=[([w97,w1,w8,w109,w159,w120],[0,1,2,11,4,41,3,27,23,6,16,9,53,30,89,7,179,135]),([w99,w1,w3,w109,w12,w120,w277],[1,2,11,6,4,26,16,15,19,30,32,8,3,5,80,7,52,179,199,198,142]),([w99,w1,w3,w12,w101,w120],[1,3,27,7,6,16,4,80,9,26,71,75,15,12,23,2,24,129,148,133,169]),([w99,w1,w8,w109,w12,w127,w120],[0,1,7,9,3,27,6,40,89,16,26,2,4,20,12,99,133,135,193,194,122,199,200]),([w187,w1,w3,w8,w109,w12,w148],[0,2,3,27,16,6,4,12,18,9,7,39,11,47,1,5,23,60,17,129,138,159,173,147,135,187]),([w199,w1,w3,w8,w12,w45,w120,w148],[0,2,3,4,5,8,58,35,98,9,16,25,32,15,60,90,17,123,125]),([w3,w20,w8,w12,w119,w45,w120],[0,2,4,5,32,23,27,47,16,41,24,18,8,67,12,21,82,1,3,53,162,125,154])]
noncomputable def stop_G7x30 : List StP :=[([w1,w3,w20,w8,w109,w159,w120],[0,2,4,41,23,6,11,27,32,9,16,97,30,8,1,3,7,53,162,179,142,135,137,178]),([w1,w3,w8,w109,w278,w120],[1,2,3,4,7,6,12,9,27,11,32,16,15,17,133,135,129]),([w1,w8,w109,w12,w127,w101,w120],[0,1,7,40,9,3,27,6,12,23,16,2,89,107,94,58,165,205,135,221,138]),([w3,w8,w197,w12,w45,w120],[0,1,2,3,4,5,7,10,9,19,12,18,58,21,42,15,16,17,66,129,146])]
noncomputable def stop_D7 : BTree StP :=(BN (BN (BN (BN (BN (BN (BL stop_G7x0) (BL stop_G7x1)) (BN (BL stop_G7x2) (BL stop_G7x3))) (BN (BN (BL stop_G7x4) (BL stop_G7x5)) (BL stop_G7x6))) (BL stop_G7x7)) (BN (BN (BN (BN (BL stop_G7x8) (BL stop_G7x9)) (BN (BL stop_G7x10) (BL stop_G7x11))) (BN (BN (BL stop_G7x12) (BL stop_G7x13)) (BN (BL stop_G7x14) (BL stop_G7x15)))) (BN (BL stop_G7x16) (BL stop_G7x17)))) (BN (BN (BN (BN (BL stop_G7x18) (BL stop_G7x19)) (BN (BL stop_G7x20) (BL stop_G7x21))) (BN (BL stop_G7x22) (BL stop_G7x23))) (BN (BN (BL stop_G7x24) (BL stop_G7x25)) (BN (BN (BN (BL stop_G7x26) (BL stop_G7x27)) (BL stop_G7x28)) (BN (BN (BL stop_G7x29) (BL stop_G7x30)) (BL ([] : List StP)))))))
set_option maxHeartbeats 0 in theorem stop_C7x0 : K true stop_T stop_t 6 stop_D6 stop_G7x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C7x1 : K true stop_T stop_t 6 stop_D6 stop_G7x1 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C7x2 : K true stop_T stop_t 6 stop_D6 stop_G7x2 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C7x3 : K true stop_T stop_t 6 stop_D6 stop_G7x3 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C7x4 : K true stop_T stop_t 6 stop_D6 stop_G7x4 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C7x5 : K true stop_T stop_t 6 stop_D6 stop_G7x5 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C7x6 : K true stop_T stop_t 6 stop_D6 stop_G7x6 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C7x7 : K true stop_T stop_t 6 stop_D6 stop_G7x7 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C7x8 : K true stop_T stop_t 6 stop_D6 stop_G7x8 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C7x9 : K true stop_T stop_t 6 stop_D6 stop_G7x9 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C7x10 : K true stop_T stop_t 6 stop_D6 stop_G7x10 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C7x11 : K true stop_T stop_t 6 stop_D6 stop_G7x11 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C7x12 : K true stop_T stop_t 6 stop_D6 stop_G7x12 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C7x13 : K true stop_T stop_t 6 stop_D6 stop_G7x13 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C7x14 : K true stop_T stop_t 6 stop_D6 stop_G7x14 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C7x15 : K true stop_T stop_t 6 stop_D6 stop_G7x15 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C7x16 : K true stop_T stop_t 6 stop_D6 stop_G7x16 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C7x17 : K true stop_T stop_t 6 stop_D6 stop_G7x17 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C7x18 : K true stop_T stop_t 6 stop_D6 stop_G7x18 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C7x19 : K true stop_T stop_t 6 stop_D6 stop_G7x19 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C7x20 : K true stop_T stop_t 6 stop_D6 stop_G7x20 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C7x21 : K true stop_T stop_t 6 stop_D6 stop_G7x21 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C7x22 : K true stop_T stop_t 6 stop_D6 stop_G7x22 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C7x23 : K true stop_T stop_t 6 stop_D6 stop_G7x23 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C7x24 : K true stop_T stop_t 6 stop_D6 stop_G7x24 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C7x25 : K true stop_T stop_t 6 stop_D6 stop_G7x25 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C7x26 : K true stop_T stop_t 6 stop_D6 stop_G7x26 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C7x27 : K true stop_T stop_t 6 stop_D6 stop_G7x27 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C7x28 : K true stop_T stop_t 6 stop_D6 stop_G7x28 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C7x29 : K true stop_T stop_t 6 stop_D6 stop_G7x29 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C7x30 : K true stop_T stop_t 6 stop_D6 stop_G7x30 = true := by decide +kernel
theorem stop_I7 : LevelNT true stop_T 7 stop_D7 := (LN (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x0) (LL stop_B stop_W stop_I6 stop_C7x1)) (LN (LL stop_B stop_W stop_I6 stop_C7x2) (LL stop_B stop_W stop_I6 stop_C7x3))) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x4) (LL stop_B stop_W stop_I6 stop_C7x5)) (LL stop_B stop_W stop_I6 stop_C7x6))) (LL stop_B stop_W stop_I6 stop_C7x7)) (LN (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x8) (LL stop_B stop_W stop_I6 stop_C7x9)) (LN (LL stop_B stop_W stop_I6 stop_C7x10) (LL stop_B stop_W stop_I6 stop_C7x11))) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x12) (LL stop_B stop_W stop_I6 stop_C7x13)) (LN (LL stop_B stop_W stop_I6 stop_C7x14) (LL stop_B stop_W stop_I6 stop_C7x15)))) (LN (LL stop_B stop_W stop_I6 stop_C7x16) (LL stop_B stop_W stop_I6 stop_C7x17)))) (LN (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x18) (LL stop_B stop_W stop_I6 stop_C7x19)) (LN (LL stop_B stop_W stop_I6 stop_C7x20) (LL stop_B stop_W stop_I6 stop_C7x21))) (LN (LL stop_B stop_W stop_I6 stop_C7x22) (LL stop_B stop_W stop_I6 stop_C7x23))) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x24) (LL stop_B stop_W stop_I6 stop_C7x25)) (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x26) (LL stop_B stop_W stop_I6 stop_C7x27)) (LL stop_B stop_W stop_I6 stop_C7x28)) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x29) (LL stop_B stop_W stop_I6 stop_C7x30)) levelEmpty)))))
noncomputable def stop_G8x0 : List StP :=[([w258,w1,w3,w8,w12,w45,w120],[0,2,4,5,6,32,19,16,11,26,7,8,62,14,12,3,22,15,123,141,138,135]),([w279,w1,w3,w8,w12,w45,w120],[2,3,4,5,6,40,16,11,26,7,27,23,14,42,15,12,39,132,142,125,146,122,126]),([w280,w1,w3,w8,w12,w45,w120],[1,3,4,5,7,10,9,27,12,6,11,24,42,15,17,2,129,128,146])]
noncomputable def stop_G8x1 : List StP :=[([w281,w1,w3,w8,w12,w45,w120],[1,3,4,10,7,2,5,6,12,9,27,11,14,42,15,16,17,33,24,39,132,158,125,122,126]),([w215,w273,w1,w3,w12,w45,w120],[0,1,3,4,5,26,54,2,25,10,11,63,18,21,27,14,6,42,24,12,16,7,39,129,154]),([w282,w1,w3,w8,w12,w45,w120],[1,4,18,5,19,21,10,7,6,12,8,23,20,16,17,3,49,22,15,128,133,141]),([w1,w107,w3,w8,w109,w120],[0,1,2,4,7,12,11,10,39,3,6,9,8,16,17,43,122,178,179,135,119]),([w1,w3,w20,w8,w159,w12,w45,w120],[0,2,4,5,23,32,27,41,11,29,8,24,16,30,14,20,12,1,3,7,53,59,6,162,125,154,123,182]),([w1,w3,w25,w8,w109,w120],[0,1,3,4,7,12,47,27,10,2,6,35,15,16,17,21,37,179,148,122,135,119,181]),([w1,w3,w8,w278,w12,w45,w120],[0,1,2,3,4,7,9,27,11,32,12,24,16,14,42,15,58,17,5,129,135,128])]
noncomputable def stop_G8x2 : List StP :=[([w283,w1,w3,w8,w12,w45,w120],[1,3,4,5,7,10,9,6,12,11,21,24,15,13,42,16,17,2,19,72,125,132,124]),([w284,w1,w3,w8,w12,w45,w120],[0,1,2,3,4,5,6,39,26,38,35,30,66,33,13,42,32,12,25,7,61,11,19,140,129,124,126]),([w1,w3,w8,w285,w12,w45,w120],[1,2,3,4,5,6,8,38,41,21,7,18,75,13,15,12,86,39,132,154]),([w1,w3,w8,w6,w159,w12,w45,w120],[0,3,4,27,2,40,26,5,23,69,29,16,81,58,14,42,12,30,1,57,18,7,59,6,129,165,132,147]),([w1,w3,w8,w109,w12,w127,w120],[0,1,2,7,10,9,11,6,12,64,15,16,3,4,20,89,174,122,133,142,138,148,135,119,185]),([w1,w8,w109,w12,w127,w120],[0,1,2,7,9,40,11,3,27,6,89,12,16,26,4,20,185,174,135,122,168])]
noncomputable def stop_G8x3 : List StP :=[([w286,w1,w3,w8,w12,w45,w120],[1,2,3,4,7,10,9,18,6,41,27,36,13,21,42,15,12,16,5,129,135,128]),([w224,w1,w3,w8,w12,w45,w120],[0,1,3,4,5,7,9,8,38,50,41,18,69,13,20,32,15,12,2,133,146,123]),([w1,w3,w111,w8,w12,w45,w120],[1,3,4,5,6,7,8,9,10,12,13,15,16,17,2,129,140]),([w1,w3,w287,w8,w12,w45,w120],[1,2,3,4,5,6,8,38,11,26,7,62,14,75,13,12,15,123,129,147])]
noncomputable def stop_G8x4 : List StP :=[([w36,w1,w3,w8,w109,w120],[0,2,3,4,7,12,9,11,1,6,19,16,15,17,27,75,137,132,148,122,174,135,124]),([w1,w19,w3,w12,w45,w120,w229],[1,4,5,6,38,3,56,12,30,2,11,21,75,33,13,14,42,9,17,49,18,7,72,125,142,129]),([w1,w3,w288,w8,w12,w45,w120],[1,2,3,4,5,6,38,11,26,62,47,14,75,13,42,12,29,7,78,19,165,147,126]),([w1,w3,w266,w8,w12,w45,w120],[0,1,3,4,27,2,5,7,41,9,10,18,58,21,42,15,12,16,66,39,6,11,146,138,126]),([w1,w3,w8,w109,w12,w143,w120],[0,2,3,7,30,11,27,6,32,4,64,40,9,71,1,5,12,88,137,159,132,148,174,183,129,184,135])]
noncomputable def stop_G8x5 : List StP :=[([w5,w1,w3,w8,w109,w12,w120],[0,3,7,30,4,6,12,1,19,2,32,69,9,17,27,45,18,5,40,129,148,133,146,122]),([w189,w1,w3,w8,w109,w12,w120],[0,2,3,11,4,6,26,19,1,9,10,12,47,27,5,7,48,16,129,138,137,147,135]),([w1,w264,w8,w7,w12,w45,w120],[0,1,4,5,6,38,49,7,9,26,21,3,19,8,75,13,18,42,12,2,15,125,165,123]),([w1,w3,w8,w109,w12,w120,w148],[0,2,3,27,4,6,12,18,9,16,17,11,47,1,5,7,60,137,129,138,148,174,132,135,151,152]),([w1,w3,w8,w12,w45,w120,w289],[1,2,3,4,5,6,8,38,11,41,39,30,75,13,14,12,7,140,129]),([w1,w3,w8,w12,w45,w120,w276],[0,1,2,3,4,5,6,8,38,11,41,15,75,14,12,39,19,7,138,154,123,125]),([w1,w3,w262,w12,w45,w120],[0,1,2,3,4,5,6,15,83,10,8,11,12,13,14,16,17,139,138,126])]
noncomputable def stop_G8x6 : List StP :=[([w1,w255,w3,w8,w12,w45,w120],[0,1,2,3,4,15,9,10,11,66,41,8,13,36,14,12,16,5,138,135,129]),([w1,w3,w290,w8,w12,w45,w120,w148],[3,4,5,27,6,18,9,16,12,41,35,81,42,47,29,38,1,2,7,60,128,129,146,131])]
noncomputable def stop_G8x7 : List StP :=[([w227,w1,w3,w20,w8,w12,w45,w120],[0,2,4,32,27,23,6,41,16,66,67,18,8,21,12,9,28,1,3,5,31,7,53,162,163,123,132,164,129,148]),([w291,w1,w3,w8,w109,w12,w120],[0,2,3,7,9,1,27,11,4,6,16,64,71,75,15,5,32,12,76,135,137,132,148,174,175,129,122,176]),([w1,w3,w290,w8,w12,w45,w120],[1,3,4,5,6,7,8,9,38,41,18,35,75,13,15,12,2,129,128,146])]
noncomputable def stop_G8x8 : List StP :=[([w292,w1,w3,w8,w109,w12,w120],[0,1,3,7,9,32,2,11,27,12,6,71,16,15,4,70,24,165,135,148,129,122,149,171]),([w189,w1,w3,w213,w8,w12,w45],[3,4,5,6,1,7,2,9,41,8,10,18,19,23,14,15,12,47,29,25,56,16,77,129,128,126]),([w1,w19,w8,w12,w45,w120,w277],[0,1,4,5,6,38,2,52,12,30,3,19,8,75,33,13,14,42,17,49,18,7,125,140,129]),([w1,w264,w8,w12,w45,w120,w277],[0,1,2,4,5,6,38,11,26,3,52,78,19,8,14,75,13,42,12,7,15,125,129,126]),([w1,w3,w213,w8,w109,w12,w120],[0,1,3,27,4,6,41,16,2,7,18,32,23,12,15,5,56,39,11,132,138,146,122,135]),([w1,w3,w8,w6,w109,w12,w120],[0,3,7,9,27,4,6,26,2,40,16,69,12,15,1,57,18,5,165,132,129,142,122]),([w1,w3,w8,w159,w12,w119,w45,w120],[0,2,3,4,27,5,23,11,12,29,58,35,17,42,30,1,59,47,28,129,154,137]),([w1,w3,w8,w12,w45,w120,w293],[1,2,4,5,6,19,38,11,26,15,8,14,75,12,3,7,52,138,131,124]),([w3,w8,w159,w12,w119,w45,w120],[0,2,3,4,19,1,11,5,23,10,26,29,58,35,12,42,30,16,59,47,28,129,154,137])]
noncomputable def stop_G8x9 : List StP :=[([w99,w1,w3,w109,w12,w120],[0,1,3,7,9,27,2,11,32,6,4,26,16,15,5,12,129,132,133,170,135,169,171]),([w294,w1,w3,w8,w109,w12,w120],[0,1,2,7,30,40,3,27,11,12,6,64,16,9,4,20,73,135,174,133,165,122,129,124,168]),([w1,w3,w213,w8,w12,w45,w148],[3,4,5,27,6,2,12,16,18,9,7,23,41,14,42,81,15,47,29,38,1,25,39,60,132,128,146,123,125]),([w1,w3,w8,w12,w45,w120,w295],[1,2,3,4,24,11,27,82,38,12,7,6,86,75,14,42,15,17,39,132,142,125,139])]
noncomputable def stop_G8x10 : List StP :=[([w187,w1,w3,w8,w109,w12,w120],[0,1,2,3,11,27,6,7,4,16,12,32,39,65,5,23,17,129,138,135,172,173,161]),([w1,w235,w3,w8,w12,w45,w120],[0,1,3,4,5,6,7,38,30,12,75,13,42,17,2,19,132,142,126,125]),([w1,w3,w20,w8,w109,w12,w120],[0,2,7,9,4,6,27,32,41,11,16,15,12,8,1,3,5,53,174,122,132,142,138,148,135,181]),([w1,w3,w296,w8,w109,w12,w120],[0,1,3,7,10,9,2,27,11,4,6,26,39,16,5,12,80,133,135,129,132,122,139,169]),([w1,w3,w109,w12,w101,w120],[0,1,3,7,32,27,23,2,11,6,80,71,12,9,15,16,4,24,148,165,135,186,171,169])]
noncomputable def stop_G8x11 : List StP :=[([w215,w1,w3,w8,w12,w45,w120,w148],[0,3,4,5,12,58,27,16,11,6,21,17,42,38,1,2,25,7,9,129,155,146,131,126]),([w227,w1,w3,w8,w12,w45,w120,w148],[2,3,4,18,16,6,27,26,9,28,12,21,13,42,29,38,1,5,31,23,60,47,129,155,135,166]),([w97,w1,w8,w109,w12,w120],[0,1,2,7,30,11,3,27,40,6,4,41,16,9,5,12,122,133,165,138,135,167,124,168]),([w1,w3,w8,w297,w12,w45,w120],[1,2,3,4,5,6,8,38,41,69,7,35,23,75,13,15,12,39,132,154]),([w1,w3,w8,w159,w12,w45,w120,w148],[0,2,3,4,27,5,16,11,26,58,9,35,12,42,29,38,1,23,60,6,47,90,129,154,137,152])]
noncomputable def stop_G8x12 : List StP :=[([w215,w1,w252,w8,w12,w45,w120],[1,4,5,6,3,8,40,7,11,12,21,23,16,24,26,13,15,2,25,62,132,125,146,126]),([w1,w3,w298,w8,w12,w45,w120],[1,3,4,5,6,7,8,9,38,41,18,85,75,13,15,12,2,129,123]),([w1,w3,w8,w299,w12,w45,w120],[1,2,3,4,5,6,8,38,41,15,18,75,13,14,12,7,84,11,129,154,131]),([w1,w3,w8,w109,w12,w120,w229],[0,1,3,10,27,4,6,41,39,11,9,21,12,16,2,5,7,56,165,129,148,142,122]),([w1,w3,w8,w109,w12,w120,w122],[0,1,2,3,10,11,27,6,7,17,64,39,16,41,4,87,23,66,129,135,138,187,188,148,161,141]),([w1,w3,w8,w267,w12,w45,w120],[0,1,2,3,4,15,9,10,11,27,12,5,24,14,42,16,17,20,154,140,138,125,126])]
noncomputable def stop_G8x13 : List StP :=[([w259,w4,w1,w8,w12,w45,w120],[0,1,4,5,18,21,7,9,40,3,19,6,41,8,13,42,32,20,24,12,16,2,52,125,129,123]),([w259,w269,w1,w8,w12,w45,w120],[0,1,2,4,5,41,50,3,22,10,19,18,8,61,21,13,42,16,6,20,12,7,15,125,129,126]),([w227,w1,w3,w8,w6,w12,w45,w120],[3,4,2,40,23,6,26,27,16,66,29,68,21,13,42,12,30,28,1,57,18,5,31,7,129,165,132,156]),([w10,w269,w1,w8,w12,w45,w120],[0,1,4,5,2,15,61,19,3,6,41,8,38,32,13,42,33,14,20,26,66,49,7,125,140,129]),([w147,w1,w3,w8,w12,w45,w120],[0,1,2,3,4,5,8,38,50,41,21,15,18,13,20,32,12,39,7,138,147,123]),([w1,w3,w213,w12,w45,w120,w229],[0,1,3,4,5,6,8,38,41,2,56,11,84,18,21,75,13,14,12,7,39,129,154]),([w1,w223,w8,w12,w45,w120],[0,1,3,49,4,5,6,7,8,38,61,12,69,75,13,35,17,126,129,141]),([w1,w271,w8,w12,w45,w120],[0,1,2,3,4,5,6,52,9,10,8,11,12,13,14,16,17,139,138,126])]
noncomputable def stop_G8x14 : List StP :=[([w1,w235,w3,w12,w45,w120],[0,1,2,3,4,5,6,7,38,30,11,12,75,13,14,42,17,126,129,141]),([w1,w300,w3,w8,w12,w45,w120,w148],[2,4,5,6,3,9,16,11,12,26,35,24,13,42,47,29,38,1,7,60,19,125,155,138,126,154]),([w1,w3,w8,w301,w12,w45,w120],[2,3,4,5,7,9,27,12,6,18,16,81,21,42,15,17,38,1,132,154,126,146])]
noncomputable def stop_G8x15 : List StP :=[([w259,w1,w3,w8,w12,w45,w120,w148],[0,2,4,5,18,12,58,16,19,9,8,6,21,17,47,29,38,1,3,7,60,123,138,126,154]),([w215,w1,w3,w213,w12,w45,w120],[1,3,4,5,6,8,38,2,41,18,7,11,21,12,40,23,13,14,15,24,25,56,129,128,122]),([w215,w1,w223,w8,w12,w45,w120],[1,4,5,40,6,3,7,12,11,27,21,23,24,16,42,15,17,49,25,39,132,125,146,122]),([w99,w1,w3,w8,w109,w12,w120],[0,1,3,7,9,27,6,10,4,26,16,15,2,5,12,70,133,129,132,169,148,135]),([w1,w3,w302,w8,w12,w45,w120],[1,3,4,5,6,7,8,38,30,12,2,75,33,13,14,17,18,132,142]),([w1,w3,w8,w246,w12,w45,w120],[0,1,2,3,4,39,10,23,11,27,12,5,9,14,42,20,81,16,17,24,147,148])]
noncomputable def stop_G8x16 : List StP :=[([w1,w3,w8,w34,w12,w45,w120],[0,2,3,4,5,7,9,27,35,26,54,40,69,42,15,12,10,36,1,132,165,146]),([w1,w3,w8,w244,w12,w45,w120],[0,1,2,3,4,7,10,11,27,5,12,47,30,66,14,42,16,17,20,158,148])]
noncomputable def stop_G8x17 : List StP :=[([w1,w253,w3,w8,w12,w45,w120],[0,2,4,5,6,7,19,9,11,26,8,32,14,12,10,1,22,123,122,154,124,126]),([w1,w3,w8,w109,w12,w101,w120],[0,1,3,7,10,27,9,6,12,71,23,15,16,2,4,80,24,165,148,129,135,169,142,186])]
noncomputable def stop_G8x18 : List StP :=[([w215,w1,w3,w8,w109,w12,w120],[0,1,3,10,4,6,7,12,11,27,23,21,16,15,17,2,25,5,39,132,133,129,122,146,135]),([w219,w1,w3,w8,w109,w12,w120],[0,1,2,3,10,23,11,27,17,6,47,64,41,30,16,4,7,28,65,135,129,138,159,160,148,122,141,150,161]),([w273,w1,w3,w8,w109,w12,w120],[0,1,3,4,6,2,39,26,27,10,9,18,12,16,25,5,7,11,165,129,148,122,142,135,137]),([w5,w3,w8,w12,w45,w120,w148],[3,4,5,19,6,1,9,12,2,16,32,69,17,14,42,24,47,29,38,45,18,7,60,129,125,147,131]),([w189,w3,w8,w12,w45,w120,w148],[2,3,4,5,19,6,11,1,10,26,9,16,35,12,42,24,47,29,38,48,60,129,154,126]),([w1,w254,w3,w8,w12,w45,w120],[0,2,3,4,5,6,7,8,9,11,41,40,13,14,15,12,10,1,132,146,125,140]),([w1,w303,w3,w8,w12,w45,w120],[2,3,4,5,6,23,8,11,41,47,75,10,67,13,14,12,1,129,138,137,177]),([w1,w263,w8,w12,w45,w120],[0,1,2,3,4,5,6,7,8,9,10,35,12,33,13,39,16,17,122,147,131]),([w1,w252,w8,w12,w45,w120],[0,1,2,3,4,5,6,7,8,9,38,11,41,75,13,14,15,26,122,146,147]),([w1,w3,w8,w32,w12,w45,w120],[0,1,2,3,4,7,10,27,81,47,26,69,35,30,54,42,12,16,5,146,165]),([w1,w3,w8,w304,w109,w12,w120],[0,1,2,3,23,10,11,27,4,6,12,47,30,16,5,7,17,87,129,135,138,137,122,136]),([w217,w3,w8,w12,w45,w120],[0,1,2,3,4,5,6,39,8,38,9,21,12,18,75,13,17,139,138,131])]
noncomputable def stop_G8x19 : List StP :=[([w215,w1,w3,w8,w12,w45,w148],[3,4,5,12,58,25,9,7,16,27,11,23,6,42,15,47,21,29,38,1,2,63,60,128,132,146,126,125,131]),([w251,w1,w3,w8,w12,w45,w120],[0,2,3,4,11,1,5,23,26,19,10,47,58,8,67,14,12,16,28,7,6,147,138,152]),([w1,w3,w8,w12,w45,w120,w305],[1,2,3,4,5,6,8,38,11,41,39,47,75,13,14,12,7,148,125])]
noncomputable def stop_G8x20 : List StP :=[([w230,w3,w8,w159,w12,w45,w120],[0,2,3,4,11,1,26,19,5,23,10,29,58,8,14,12,30,16,7,59,6,129,154,137,152]),([w306,w1,w3,w8,w12,w45,w120],[1,2,3,4,23,10,27,47,18,26,6,66,21,67,42,12,16,5,129,135,138]),([w1,w3,w17,w8,w12,w45,w120],[2,3,4,5,7,9,27,6,26,10,21,16,24,33,42,15,12,1,18,79,132,142,126]),([w1,w3,w307,w8,w12,w45,w120],[2,3,4,5,7,9,27,12,6,18,16,24,21,42,17,38,1,123,129,124,122,126])]
noncomputable def stop_G8x21 : List StP :=[([w308,w1,w3,w8,w12,w45,w120,w148],[0,3,4,5,2,12,58,27,9,16,11,6,17,14,42,47,29,38,1,18,7,60,128,129,146,131,126]),([w309,w1,w3,w8,w12,w45,w120,w148],[2,3,4,18,5,12,27,6,9,16,21,13,17,42,47,29,38,1,24,23,60,155,137,156,157,129,135]),([w215,w189,w1,w3,w8,w12,w45],[3,4,5,6,1,10,25,12,7,9,19,11,23,8,24,15,17,47,21,29,2,39,16,125,132,126]),([w1,w19,w20,w8,w12,w45,w120],[4,5,7,9,6,2,53,16,3,41,27,8,13,39,33,14,42,24,12,1,34,19,123,132,142,131]),([w1,w264,w20,w8,w12,w45,w120],[0,2,4,5,6,7,9,53,16,3,11,41,27,8,13,14,42,24,26,1,15,19,123,141,122])]
noncomputable def stop_G8x22 : List StP :=[([w310,w1,w3,w8,w12,w45,w120,w148],[0,2,4,5,18,12,58,19,9,16,8,6,21,17,47,29,38,1,3,7,60,123,138,153,154,126]),([w308,w1,w3,w8,w12,w45,w120],[3,4,5,6,1,2,7,12,9,27,11,38,24,14,42,32,15,17,18,40,39,133,146,123,122,126]),([w309,w1,w3,w8,w12,w45,w120],[2,3,4,1,5,6,23,12,18,27,29,38,13,21,42,30,17,47,7,32,24,135,129,148,138,137,140]),([w1,w19,w3,w8,w12,w45,w120,w148],[4,5,6,12,9,16,2,3,24,17,33,13,14,42,47,29,38,1,49,18,7,60,19,125,140,132,146]),([w1,w264,w3,w8,w12,w45,w120,w148],[2,4,5,6,3,16,11,26,9,35,12,24,13,42,47,29,38,1,7,60,19,78,125,155,129,153,147,126])]
noncomputable def stop_G8x23 : List StP :=[([w215,w10,w1,w3,w12,w45,w120],[1,4,5,7,19,32,2,26,54,11,15,21,8,23,33,14,40,16,6,24,12,3,18,56,125,128,133,126]),([w215,w1,w19,w3,w12,w45,w120],[1,4,5,10,7,2,6,3,11,12,21,23,33,15,16,13,14,42,24,17,49,25,56,19,125,132,126]),([w227,w1,w3,w8,w159,w45,w120],[1,2,3,4,26,11,27,5,38,58,6,28,23,29,14,33,13,42,32,12,30,31,59,129,154,122]),([w4,w1,w3,w8,w109,w12,w120],[0,1,7,9,4,6,3,40,18,41,21,16,13,15,12,2,34,5,19,133,129,132,165,141,122]),([w269,w1,w3,w8,w109,w12,w120],[0,1,2,4,6,3,15,41,11,10,30,13,12,16,5,7,22,19,129,174,122,142,135,137]),([w1,w3,w8,w311,w12,w45,w120],[1,2,3,4,5,6,8,38,11,41,7,23,75,13,14,12,15,128,129,147]),([w1,w3,w8,w7,w109,w12,w120],[0,1,7,10,30,4,6,12,18,19,21,8,9,16,17,2,3,49,5,133,148,129,141,122,179]),([w1,w3,w8,w12,w45,w120,w312],[1,3,4,18,5,6,8,21,38,26,62,47,75,13,12,29,7,165,147])]
noncomputable def stop_G8x24 : List StP :=[([w1,w107,w3,w8,w12,w45,w120,w148],[0,2,4,3,5,18,12,9,16,8,24,21,17,47,66,29,38,1,51,13,20,7,60,138,123,154,126,155]),([w1,w3,w111,w12,w45,w120],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,141,129,126]),([w204,w3,w8,w12,w45,w120],[0,1,2,3,4,5,6,15,60,10,8,11,12,13,14,16,17,141,129,126])]
noncomputable def stop_G8x25 : List StP :=[([w182,w1,w3,w8,w12,w45,w120],[0,1,3,4,5,7,10,9,8,58,12,11,13,15,16,17,66,69,2,129,158,128]),([w206,w1,w3,w8,w12,w45,w120],[0,1,2,3,4,5,8,38,54,21,26,39,47,18,13,32,24,12,7,148,154]),([w18,w3,w8,w12,w45,w120,w148],[2,4,5,6,1,60,35,12,16,27,40,11,8,17,24,47,29,38,3,44,7,74,125,138,126,154]),([w1,w3,w234,w8,w12,w45,w120],[0,1,2,3,4,7,10,9,11,24,41,8,13,36,14,15,12,16,5,180,129]),([w1,w3,w25,w8,w12,w45,w120,w148],[0,3,4,27,2,5,12,9,16,35,54,47,81,17,21,42,29,38,1,55,33,7,24,60,129,128,146,148,126]),([w1,w3,w313,w8,w12,w45,w120],[1,3,4,5,6,7,8,9,38,41,33,18,75,13,15,12,2,129,146,125])]
noncomputable def stop_G8x26 : List StP :=[([w314,w1,w3,w8,w12,w45,w120],[3,4,5,6,1,2,7,41,19,10,9,18,8,21,15,12,39,16,11,138,146]),([w1,w3,w8,w109,w12,w120,w277],[0,1,2,10,11,4,6,26,15,19,30,8,12,16,3,5,7,52,138,174,142,179,122]),([w1,w3,w8,w158,w12,w45,w120],[0,1,2,3,4,23,11,27,81,12,47,38,67,58,14,42,17,75,5,91,135,137,129,138,140,148,152])]
noncomputable def stop_G8x27 : List StP :=[([w227,w1,w3,w8,w7,w12,w45,w120],[1,4,10,23,6,18,26,19,28,21,29,8,30,12,16,2,3,49,5,31,7,162,125,153,155]),([w231,w1,w3,w8,w12,w45,w120],[0,3,4,7,1,2,5,12,19,9,38,69,54,39,35,8,32,17,36,18,24,40,147,148]),([w1,w3,w160,w8,w12,w45,w120],[0,2,3,4,5,7,9,27,35,50,41,32,11,42,20,15,12,10,1,123,122,124,125]),([w1,w3,w232,w8,w12,w45,w120],[0,1,2,3,4,39,10,23,27,18,26,66,21,82,9,42,12,16,5,129,135,123]),([w1,w3,w8,w109,w159,w120],[0,1,2,3,4,11,26,27,23,6,16,9,24,32,30,7,179,137,135,124,119]),([w1,w3,w8,w158,w12,w45,w120,w148],[0,2,3,4,27,81,12,9,16,11,47,35,58,17,42,29,38,1,5,23,60,137,129,189,138,182,156,132,148,152,135]),([w1,w3,w8,w12,w119,w45,w120],[0,2,3,4,5,23,27,12,47,18,58,67,21,42,17,28,1,137,125,147,190,140,148,182,152,191]),([w3,w8,w12,w119,w45,w120],[0,1,2,3,4,5,23,10,19,47,12,18,58,67,21,42,16,17,28,125,135,152,190,137,191])]
noncomputable def stop_G8x28 : List StP :=[([w137,w1,w3,w12,w45,w120],[0,2,4,5,6,7,32,19,16,11,12,30,8,14,15,40,9,17,139,126,148]),([w1,w3,w228,w8,w12,w45,w120],[0,1,2,3,4,7,10,11,27,24,41,47,30,66,42,14,12,16,5,123,135,125]),([w1,w3,w213,w8,w12,w45,w120,w148],[3,4,5,27,6,2,16,41,18,12,81,14,42,38,1,7,9,11,83,138,146,123])]
noncomputable def stop_D8 : BTree StP :=(BN (BN (BN (BN (BN (BL stop_G8x0) (BL stop_G8x1)) (BN (BN (BL stop_G8x2) (BL stop_G8x3)) (BL stop_G8x4))) (BN (BL stop_G8x5) (BL stop_G8x6))) (BN (BN (BN (BL stop_G8x7) (BN (BL stop_G8x8) (BL stop_G8x9))) (BN (BL ([] : List StP)) (BN (BL stop_G8x10) (BL stop_G8x11)))) (BN (BL stop_G8x12) (BL stop_G8x13)))) (BN (BN (BN (BN (BL stop_G8x14) (BL stop_G8x15)) (BN (BL stop_G8x16) (BN (BL stop_G8x17) (BL stop_G8x18)))) (BN (BL stop_G8x19) (BN (BL stop_G8x20) (BN (BL stop_G8x21) (BL stop_G8x22))))) (BN (BL stop_G8x23) (BN (BN (BN (BL stop_G8x24) (BL stop_G8x25)) (BL stop_G8x26)) (BN (BL stop_G8x27) (BL stop_G8x28))))))
set_option maxHeartbeats 0 in theorem stop_C8x0 : K true stop_T stop_t 7 stop_D7 stop_G8x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C8x1 : K true stop_T stop_t 7 stop_D7 stop_G8x1 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C8x2 : K true stop_T stop_t 7 stop_D7 stop_G8x2 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C8x3 : K true stop_T stop_t 7 stop_D7 stop_G8x3 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C8x4 : K true stop_T stop_t 7 stop_D7 stop_G8x4 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C8x5 : K true stop_T stop_t 7 stop_D7 stop_G8x5 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C8x6 : K true stop_T stop_t 7 stop_D7 stop_G8x6 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C8x7 : K true stop_T stop_t 7 stop_D7 stop_G8x7 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C8x8 : K true stop_T stop_t 7 stop_D7 stop_G8x8 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C8x9 : K true stop_T stop_t 7 stop_D7 stop_G8x9 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C8x10 : K true stop_T stop_t 7 stop_D7 stop_G8x10 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C8x11 : K true stop_T stop_t 7 stop_D7 stop_G8x11 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C8x12 : K true stop_T stop_t 7 stop_D7 stop_G8x12 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C8x13 : K true stop_T stop_t 7 stop_D7 stop_G8x13 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C8x14 : K true stop_T stop_t 7 stop_D7 stop_G8x14 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C8x15 : K true stop_T stop_t 7 stop_D7 stop_G8x15 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C8x16 : K true stop_T stop_t 7 stop_D7 stop_G8x16 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C8x17 : K true stop_T stop_t 7 stop_D7 stop_G8x17 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C8x18 : K true stop_T stop_t 7 stop_D7 stop_G8x18 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C8x19 : K true stop_T stop_t 7 stop_D7 stop_G8x19 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C8x20 : K true stop_T stop_t 7 stop_D7 stop_G8x20 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C8x21 : K true stop_T stop_t 7 stop_D7 stop_G8x21 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C8x22 : K true stop_T stop_t 7 stop_D7 stop_G8x22 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C8x23 : K true stop_T stop_t 7 stop_D7 stop_G8x23 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C8x24 : K true stop_T stop_t 7 stop_D7 stop_G8x24 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C8x25 : K true stop_T stop_t 7 stop_D7 stop_G8x25 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C8x26 : K true stop_T stop_t 7 stop_D7 stop_G8x26 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C8x27 : K true stop_T stop_t 7 stop_D7 stop_G8x27 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C8x28 : K true stop_T stop_t 7 stop_D7 stop_G8x28 = true := by decide +kernel
theorem stop_I8 : LevelNT true stop_T 8 stop_D8 := (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I7 stop_C8x0) (LL stop_B stop_W stop_I7 stop_C8x1)) (LN (LN (LL stop_B stop_W stop_I7 stop_C8x2) (LL stop_B stop_W stop_I7 stop_C8x3)) (LL stop_B stop_W stop_I7 stop_C8x4))) (LN (LL stop_B stop_W stop_I7 stop_C8x5) (LL stop_B stop_W stop_I7 stop_C8x6))) (LN (LN (LN (LL stop_B stop_W stop_I7 stop_C8x7) (LN (LL stop_B stop_W stop_I7 stop_C8x8) (LL stop_B stop_W stop_I7 stop_C8x9))) (LN levelEmpty (LN (LL stop_B stop_W stop_I7 stop_C8x10) (LL stop_B stop_W stop_I7 stop_C8x11)))) (LN (LL stop_B stop_W stop_I7 stop_C8x12) (LL stop_B stop_W stop_I7 stop_C8x13)))) (LN (LN (LN (LN (LL stop_B stop_W stop_I7 stop_C8x14) (LL stop_B stop_W stop_I7 stop_C8x15)) (LN (LL stop_B stop_W stop_I7 stop_C8x16) (LN (LL stop_B stop_W stop_I7 stop_C8x17) (LL stop_B stop_W stop_I7 stop_C8x18)))) (LN (LL stop_B stop_W stop_I7 stop_C8x19) (LN (LL stop_B stop_W stop_I7 stop_C8x20) (LN (LL stop_B stop_W stop_I7 stop_C8x21) (LL stop_B stop_W stop_I7 stop_C8x22))))) (LN (LL stop_B stop_W stop_I7 stop_C8x23) (LN (LN (LN (LL stop_B stop_W stop_I7 stop_C8x24) (LL stop_B stop_W stop_I7 stop_C8x25)) (LL stop_B stop_W stop_I7 stop_C8x26)) (LN (LL stop_B stop_W stop_I7 stop_C8x27) (LL stop_B stop_W stop_I7 stop_C8x28))))))
noncomputable def stop_G9x0 : List StP :=[([w215,w1,w3,w8,w12,w45,w120],[0,1,3,4,5,10,6,7,12,11,8,21,23,24,16,13,15,17,2,9,25,128,129,130,131,122,126,125,132,133,134]),([w227,w1,w3,w8,w12,w45,w120],[0,1,2,3,4,10,23,18,6,26,27,28,29,21,13,12,16,8,30,5,7,31,129,135,122,136,137,121,126,131,138]),([w273,w1,w3,w8,w12,w45,w120],[0,1,3,4,5,6,26,2,9,27,38,39,35,28,33,32,12,8,25,7,11,139,138,131,122,126,120,134]),([w1,w3,w8,w159,w12,w45,w120],[0,1,2,3,4,11,27,26,5,23,10,29,58,14,42,12,30,16,7,6,59,125,137,150,121,122,126,131,120]),([w1,w3,w8,w12,w45,w120,w277],[0,1,2,4,5,6,38,11,26,15,19,30,8,14,32,12,3,7,52,126,141,125,122,138,140,131])]
noncomputable def stop_G9x1 : List StP :=[([w4,w1,w3,w8,w12,w45,w120],[0,1,4,5,7,9,6,3,40,41,18,21,16,24,15,12,13,42,2,34,19,126,129,141,122,131]),([w269,w1,w3,w8,w12,w45,w120],[0,1,2,4,5,6,41,3,15,11,38,30,28,42,13,14,32,12,7,22,19,126,129,141,122,131,120]),([w1,w3,w8,w7,w12,w45,w120],[0,1,4,5,6,7,38,30,12,18,19,21,8,32,9,17,2,3,49,141,131,122,125]),([w1,w3,w8,w109,w12,w120],[0,1,2,3,7,10,9,27,4,11,12,6,15,16,17,5,121,122,137,119])]
noncomputable def stop_G9x2 : List StP :=[([w259,w1,w3,w8,w12,w45,w120],[0,1,2,4,5,10,6,7,12,18,9,8,19,20,21,16,17,3,15,22,122,123,124,125,126,127]),([w10,w1,w3,w8,w12,w45,w120],[0,1,4,5,7,6,26,2,19,32,9,15,8,16,20,14,12,33,3,18,34,122,131,124]),([w5,w1,w3,w8,w12,w45,w120],[0,3,4,5,6,7,30,12,1,19,2,32,21,8,9,33,17,18,40,45,131,125,143,129,122,126]),([w189,w1,w3,w8,w12,w45,w120],[0,2,3,4,5,6,11,26,19,1,9,10,8,14,12,29,47,7,16,48,125,137,145,126,120,129,122,131]),([w1,w19,w3,w8,w12,w45,w120],[0,1,4,5,6,7,38,30,12,2,3,33,13,14,42,32,9,17,18,19,49,122,146,147,126,124,131]),([w1,w264,w3,w8,w12,w45,w120],[0,1,2,4,5,6,38,11,26,3,7,9,14,13,42,32,12,15,19,52,122,147,126,124,123,131]),([w1,w3,w8,w12,w45,w120,w229],[0,1,3,4,5,6,8,38,41,39,11,9,21,13,32,12,2,7,56,139,123,129,131,140,122,126,130])]
noncomputable def stop_G9x3 : List StP :=[([w24,w1,w3,w8,w12,w45,w120],[0,1,3,4,7,9,32,2,24,12,27,6,35,13,16,15,17,21,8,36,33,5,37,139,123,121,131,140,122,126]),([w315,w1,w3,w8,w12,w45,w120],[1,2,4,7,30,40,3,20,12,6,8,11,16,33,14,9,17,13,5,43,122,126,142,133,141]),([w36,w1,w3,w8,w12,w45,w120],[0,2,3,4,7,9,11,12,19,1,5,38,8,36,14,20,15,17,32,24,46,137,144,122,126,131,132]),([w1,w3,w213,w8,w12,w45,w120],[0,1,3,4,5,6,8,38,41,2,7,18,23,13,14,32,15,12,39,11,56,128,129,134,131,122,138,126,132,130]),([w1,w3,w8,w6,w12,w45,w120],[0,3,4,5,7,9,27,6,26,2,40,16,21,54,33,42,15,12,1,18,57,139,123,137,126,131,122]),([w1,w3,w8,w12,w45,w120,w148],[0,2,3,4,5,27,6,12,18,9,16,21,24,17,42,47,29,38,1,7,60,126,151,131,137,120,122,152])]
noncomputable def stop_G9x4 : List StP :=[([w18,w1,w3,w8,w12,w45,w120],[0,2,4,5,6,7,11,12,30,1,27,40,8,9,14,17,3,32,44,122,126,125,124]),([w1,w107,w3,w8,w12,w45,w120],[0,1,2,4,7,10,11,12,30,5,3,8,50,15,9,14,16,17,13,20,51,122,124,123,125,131]),([w1,w3,w20,w8,w12,w45,w120],[0,2,4,5,7,9,6,41,27,32,11,16,8,24,15,14,12,1,3,53,141,123,137,128,126,131]),([w1,w3,w25,w8,w12,w45,w120],[0,1,3,4,7,10,27,9,12,5,2,35,39,54,42,16,17,21,33,24,55,125,148,149,121,126,122,131,128])]
noncomputable def stop_D9 : BTree StP :=(BN (BN (BL stop_G9x0) (BL stop_G9x1)) (BN (BL stop_G9x2) (BN (BL ([] : List StP)) (BN (BL stop_G9x3) (BL stop_G9x4)))))
set_option maxHeartbeats 0 in theorem stop_C9x0 : K true stop_T stop_t 8 stop_D8 stop_G9x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C9x1 : K true stop_T stop_t 8 stop_D8 stop_G9x1 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C9x2 : K true stop_T stop_t 8 stop_D8 stop_G9x2 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C9x3 : K true stop_T stop_t 8 stop_D8 stop_G9x3 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C9x4 : K true stop_T stop_t 8 stop_D8 stop_G9x4 = true := by decide +kernel
theorem stop_I9 : LevelNT true stop_T 9 stop_D9 := (LN (LN (LL stop_B stop_W stop_I8 stop_C9x0) (LL stop_B stop_W stop_I8 stop_C9x1)) (LN (LL stop_B stop_W stop_I8 stop_C9x2) (LN levelEmpty (LN (LL stop_B stop_W stop_I8 stop_C9x3) (LL stop_B stop_W stop_I8 stop_C9x4)))))
noncomputable def stop_G10x0 : List StP :=[([w1,w3,w8,w12,w45,w120],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,119,120,121])]
noncomputable def stop_D10 : BTree StP :=(BL stop_G10x0)
set_option maxHeartbeats 0 in theorem stop_C10x0 : K true stop_T stop_t 9 stop_D9 stop_G10x0 = true := by decide +kernel
theorem stop_I10 : LevelNT true stop_T 10 stop_D10 := (LL stop_B stop_W stop_I9 stop_C10x0)
theorem stop_L : LowN true stop_R stop_T 11 := lowSearchT stop_B stop_I10 47 (rfl)

def target (x : Fin 6 → Bool) : Bool := (18410926935546917361 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4,5]
def graphF : Sig := W 339621657339799653820033721345862922737
def graph : Sig := W stop_T
theorem graphF_0 : bit ⟨0, by omega⟩ graphF = true := by decide +kernel
theorem nrm_graphF : nrm true graphF = graph := by
  have heq : neg graphF = graph := by decide +kernel
  change (if true && bit ⟨0, by omega⟩ graphF then neg graphF else graphF) = graph
  rw [graphF_0]
  simpa using heq
theorem graph_proper : proper graph := (baseOK_ok stop_B).prop
theorem graphF_proper : proper graphF := by unfold proper; decide +kernel
theorem hle01 : wiresLe ⟨0, by omega⟩ ⟨1, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle12 : wiresLe ⟨1, by omega⟩ ⟨5, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle23 : wiresLe ⟨5, by omega⟩ ⟨37, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hT0 : bit ⟨0, by omega⟩ graphF = true := by decide +kernel
theorem hT1 : bit ⟨1, by omega⟩ graphF = false := by decide +kernel
theorem hT2 : bit ⟨5, by omega⟩ graphF = true := by decide +kernel
theorem hT3 : bit ⟨37, by omega⟩ graphF = false := by decide +kernel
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

def tableWitness : Circuit := ⟨[⟨.not, [2]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [9, 5]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [8, 11]⟩, ⟨.or, [11, 10]⟩, ⟨.not, [13]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [0, 15]⟩, ⟨.and, [16, 12]⟩, ⟨.or, [17, 14]⟩], 18⟩

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 6 LB.target 13 := by
  refine ⟨tableWitness, by simp [FanInTwo, tableWitness], by decide, ?_⟩
  decide +kernel

end Main

end PEqualNP.Outside.V_meta_127916__k13

theorem PEqualNP.Outside.V_meta_127916__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18410926935546917361 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18410926935546917361 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127916__k13.Main.upper, PEqualNP.Outside.V_meta_127916__k13.LB.lower⟩

import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129695__k13

open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 64
def zero : Sig := 0
def one : Sig := BitVec.allOnes 64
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
def bit (i : Fin 64) (a : Sig) : Bool := a.getLsbD i.val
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
abbrev Row := Fin 64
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
def W (a : Nat) : Sig := BitVec.ofNat 64 a
def full : Nat := 0xffffffffffffffff
def xN : Nat → Nat
  | 0 => 0xaaaaaaaaaaaaaaaa
  | 1 => 0xcccccccccccccccc
  | 2 => 0xf0f0f0f0f0f0f0f0
  | 3 => 0xff00ff00ff00ff00
  | 4 => 0xffff0000ffff0000
  | 5 => 0xffffffff00000000
  | _ => 0x0000000000000000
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
theorem W_inj {a b : Nat} (ha : a < 2^64) (hb : b < 2^64) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this
def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
abbrev SliceD := Nat × Nat × List Nat
def SliceN (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  Slice u (rootsW R) (W T) (W s.1) s.2.1 ∧ ∀ v ∈ s.2.2, v ∈ R
def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2^64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2^64 ∧ plainWord (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all plainWord = true ∧
  (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)
theorem BaseP.lt {T R} (h : BaseP T R) : T < 2^64 := h.1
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
  (List.range 64).all (fun r => let q := rowOf vs w r
    Nat.blt q 64 && d.testBit q && (T.testBit q == G.testBit r)) &&
  R.all (fun i => (List.range 64).all (fun r => !((xN i).testBit (rowOf vs w r))) ||
    (List.range 64).all (fun r => (xN i).testBit (rowOf vs w r)) ||
    R'.any (fun j => (List.range 64).all (fun r => (xN i).testBit (rowOf vs w r) == (xN j).testBit r)))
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
def sepOK (T : Nat) (p : Nat × Nat) : Bool := Nat.blt p.1 64 && Nat.blt p.2 64 && T.testBit p.1 && !(T.testBit p.2)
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
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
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
    ∃ (hp : p < 64) (hn : n < 64), H.owns (W a) ⟨p,hp⟩ ⟨n,hn⟩ := by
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
theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k+1) (lt : ∀ x ∈ l, x < 2^64) (q : KwD)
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
    have fw : ∀ p n, findW l p n < 2^64 := by
      intro p n
      unfold findW
      cases hf : l.find? (fun x => Nat.testBit x p && !(Nat.testBit x n)) with
      | none => exact Nat.two_pow_pos 64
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
    let v := Nat.land (Nat.xor (Nat.shiftRight x 13) (Nat.xor (Nat.shiftRight x 29) (Nat.xor (Nat.shiftRight x 43) (Nat.shiftRight x 59)))) 63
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
  | [x] => Nat.blt x (2^64)
  | x::y::l => Nat.blt x y && asc (y::l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2^64 := by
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
      have sub : ∀ x ∈ kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb, x < 2^64 := by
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
        · have l1 : p.1 < 2^64 := lt _ ((pm _).mpr (Or.inl rfl))
          have l2 : p.2.1 < 2^64 := lt _ ((pm _).mpr (Or.inr (Or.inl rfl)))
          have la : Nat.land p.1 p.2.1 < 2^64 := Nat.lt_of_le_of_lt (Nat.and_le_left) l1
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
      (Nat.land (Nat.xor (Nat.shiftRight x 13) (Nat.xor (Nat.shiftRight x 29)
        (Nat.xor (Nat.shiftRight x 43) (Nat.shiftRight x 59)))) 63)) 63) fun acc' =>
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
    (hr1 : ∀ r : Row, wiresLe r ⟨63, by omega⟩ w0)
    (hT0 : bit ⟨0, by omega⟩ T = true) (hT1 : bit ⟨63, by omega⟩ T = false)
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
  have hrw1 : ∀ r : Row, wiresLe r ⟨63, by omega⟩ w1 :=
    fun r => mono_exec gs1 w0 hleg1 h1not (hr1 r)
  have h_eq : h = neg T := by
    have h01_ne : bit ⟨0, by omega⟩ h ≠ bit ⟨63, by omega⟩ h := by
      intro heq
      have hle_all : wiresLe ⟨0, by omega⟩ ⟨63, by omega⟩ (w1 ++ [neg h]) :=
        wiresLe_append_not (h0w1 ⟨63, by omega⟩) (by rw [bit_neg, bit_neg, heq]; exact id)
      have hfinal := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_all outIdx
      rw [hout2, hT0, hT1] at hfinal
      exact Bool.noConfusion (hfinal rfl)
    have hle_h : bit ⟨0, by omega⟩ h = true → bit ⟨63, by omega⟩ h = true := by
      cases hi : g.inputs with
      | nil => simp [h, hi, bit_zero]
      | cons idx _ =>
        simp only [h, hi, List.map_cons, List.headD_cons]
        exact h0w1 ⟨63, by omega⟩ idx
    have hh0 : bit ⟨0, by omega⟩ h = false := by
      cases hb : bit ⟨0, by omega⟩ h
      · rfl
      · exact False.elim (h01_ne (hb.trans (hle_h hb).symm))
    have hh1 : bit ⟨63, by omega⟩ h = true := by
      cases hb : bit ⟨63, by omega⟩ h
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
    · have hle_r : wiresLe r ⟨63, by omega⟩ (w1 ++ [neg h]) :=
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
    have := congrArg (bit ⟨63, by omega⟩) h_eq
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
-- Generic verifier adapted from b-chase's V_meta_127691__k13 (Apache-2.0).
-- All row-specific search states, hints and circuit gates are regenerated.
theorem phaseSlice {R T R' G E' d L vs w} {flip : Bool}
    (hB : baseOK G R' E' = true) (hL : LowN true R' G L)
    (h : sliceChk R (if flip then Nat.xor T full else T) R' G d vs w = true) :
    SliceN true R T (d,L,vs) := by
  have b := baseOK_ok hB
  simp only [sliceChk, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    beq_iff_eq, Bool.not_eq_true', List.any_eq_true, Nat.blt_eq, List.contains_eq_mem,
    decide_eq_true_eq] at h
  obtain ⟨⟨hv,hr⟩,hR⟩ := h
  let f : Row → Row := fun r => ⟨rowOf vs w r.val,(hr r.val r.isLt).1.1⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (rowOf vs w r.val) := bit_W _ _
  let v := restrictRows f (observe (W T))
  have e : (if flip then inv v else v) = observe (W G) := by
    funext r
    have eq := (hr r.val r.isLt).2
    change (if flip then Nat.xor T full else T).testBit (f r).val = G.testBit r.val at eq
    have hf : full.testBit (f r).val = true := by rw [← bit_W (f r) full, W_full, bit_one]
    have obs : v r = T.testBit (f r).val := bit_W _ _
    change (if flip then inv v else v) r = bit r (W G)
    rw [bit_W, ← eq]
    cases flip
    · exact obs
    · change Bool.not (v r) = (Nat.xor T full).testBit (f r).val
      rw [obs, tb_xor, hf]
      cases T.testBit (f r).val <;> rfl
  refine ⟨⟨f,rootsW R',?_,?_,?_,?_⟩,hv⟩
  · intro r
    rw [fe]
    exact (hr r.val r.isLt).1.2
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rcases hR i hi with (h | h) | ⟨j,hj,h⟩
    · exact Or.inr (Or.inl ⟨false,funext fun r => (fe r _).trans (h r.val r.isLt)⟩)
    · exact Or.inr (Or.inl ⟨true,funext fun r => (fe r _).trans (h r.val r.isLt)⟩)
    · have eq : restrictRows f (observe (W (xN i))) = observe (W (xN j)) := by
        funext r
        exact (fe r _).trans ((h r.val r.isLt).trans (bit_W r _).symm)
      rw [eq]
      exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj))
  · intro hc
    apply observe_proper b.prop
    rw [← e]
    cases flip
    · exact hc
    · exact inv_constant hc
  · intro p bank run hit
    apply hL p bank run
    rw [← e]
    cases flip
    · exact hit
    · exact avail_inv rfl hit

theorem lowProjected {R T E d L vs k}
    (hB : baseOK T R E = true) (sl : SliceN true R T (d,L,vs))
    (h : k < L + sumc d (R.map xN)) : LowN true R T (k+1) := by
  have root := baseOK_ok hB
  obtain ⟨⟨f,roots,dom,rest,nc,lo⟩,_⟩ := sl
  apply lowOf hB
  intro j hj live
  have run := list_run live (rootsW R) root.nodup rfl
  have supply' : supply true (roots.map observe)
      (((rootsW R).map observe).map (restrictRows f)) := by
    intro v hv
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ha
    exact rest w hw
  have cost' : sumc d (R.map xN) ≤ mass (((rootsW R).map observe).map (restrictRows f)) := by
    simpa only [rootsW, RF, List.map_map, Function.comp_def] using sumc_ok dom (R.map xN)
  have bound := projected_bound f run nc Reach.start supply' lo
  change L + mass (((rootsW R).map observe).map (restrictRows f)) ≤ 0+j at bound
  omega

def w0 : Nat := 0x0000aaaa0000aaaa
def w1 : Nat := 0x0000cccc0000cccc
def w2 : Nat := 0x0000f0f00000f0f0
def w3 : Nat := 0x0000ff000000ff00
def w4 : Nat := 0x00aa00aa00aa00aa
def w5 : Nat := 0x00cc00cc00cc00cc
def w6 : Nat := 0x00cccccc00cccccc
def w7 : Nat := 0x00ee00ee00ee00ee
def w8 : Nat := 0x00f000f000f000f0
def w9 : Nat := 0x00f000f0f0f0f0f0
def w10 : Nat := 0x00ff000000ff0000
def w11 : Nat := 0x00ff00ff00000000
def w12 : Nat := 0x0a0a0a0a0a0a0a0a
def w13 : Nat := 0x0aaa0aaa0aaa0aaa
def w14 : Nat := 0x0c0c0c0c0c0c0c0c
def w15 : Nat := 0x0ccc0ccc0ccc0ccc
def w16 : Nat := 0x0eee0eee0eee0eee
def w17 : Nat := 0x0f000f000f000f00
def w18 : Nat := 0x0f000f00ff00ff00
def w19 : Nat := 0x0f0f0f0f00000000
def w20 : Nat := 0x0fff0fff00000000
def w21 : Nat := 0x10f010f010f010f0
def w22 : Nat := 0x2222222222222222
def w23 : Nat := 0x3030303030303030
def w24 : Nat := 0x3300330033003300
def w25 : Nat := 0x3330333000000000
def w26 : Nat := 0x3333333300000000
def w27 : Nat := 0x33ff33ff00000000
def w28 : Nat := 0x3f3f3f3f00000000
def w29 : Nat := 0x8888888888888888
def w30 : Nat := 0xaa00aa00aa00aa00
def w31 : Nat := 0xaaaa0000aaaa0000
def w32 : Nat := 0xaaaaaaaaaaaaaaaa
def w33 : Nat := 0xaaeeaaeeaaeeaaee
def w34 : Nat := 0xaaffaaffaaaaaaaa
def w35 : Nat := 0xafffafffaaaaaaaa
def w36 : Nat := 0xc0c0c0c0c0c0c0c0
def w37 : Nat := 0xc0c0c0c0f0f0f0f0
def w38 : Nat := 0xc0f0c0f0c0f0c0f0
def w39 : Nat := 0xcc00cc00cc00cc00
def w40 : Nat := 0xccc0ccc000000000
def w41 : Nat := 0xccc0ccc0fff0fff0
def w42 : Nat := 0xcccc0000cccc0000
def w43 : Nat := 0xccccc0c0ccccc0c0
def w44 : Nat := 0xcccccccc00000000
def w45 : Nat := 0xcccccccccccccccc
def w46 : Nat := 0xe000e000eeeeeeee
def w47 : Nat := 0xe0e0e0e0e0e0e0e0
def w48 : Nat := 0xe0e0e0e0eeeeeeee
def w49 : Nat := 0xeaeaeaeaeaeaeaea
def w50 : Nat := 0xee00ee00ee00ee00
def w51 : Nat := 0xee00ee00eeeeeeee
def w52 : Nat := 0xeeaaeeaaeeaaeeaa
def w53 : Nat := 0xeee0eee0eee0eee0
def w54 : Nat := 0xeeeeeeeeaaaaaaaa
def w55 : Nat := 0xeeeeeeeeeeeeeeee
def w56 : Nat := 0xf000f00000000000
def w57 : Nat := 0xf000f000f000f000
def w58 : Nat := 0xf000f000f0f0f0f0
def w59 : Nat := 0xf000f000ff00ff00
def w60 : Nat := 0xf0f00000f0f00000
def w61 : Nat := 0xf0f0f0f000000000
def w62 : Nat := 0xf0f0f0f0f0f0f0f0
def w63 : Nat := 0xf0fff0ff00000000
def w64 : Nat := 0xf300f300f300f300
def w65 : Nat := 0xf333f33300000000
def w66 : Nat := 0xf333f333f000f000
def w67 : Nat := 0xf8f8f8f8f8f8f8f8
def w68 : Nat := 0xfcccfccc00000000
def w69 : Nat := 0xfcccfcccf000f000
def w70 : Nat := 0xfcccfcccfcccfccc
def w71 : Nat := 0xfcfcccccf0f00000
def w72 : Nat := 0xfcfcfcfcfcfcfcfc
def w73 : Nat := 0xff000000ff000000
def w74 : Nat := 0xff005500ff005500
def w75 : Nat := 0xff00ff0000000000
def w76 : Nat := 0xff00ff00ff00ff00
def w77 : Nat := 0xff00ffaaff00ffaa
def w78 : Nat := 0xff0fff0f00000000
def w79 : Nat := 0xff33ff3300000000
def w80 : Nat := 0xffccffccffccffcc
def w81 : Nat := 0xfff0fff000000000
def w82 : Nat := 0xfff0fff0fff0fff0
def w83 : Nat := 0xffff0000ffff0000
def w84 : Nat := 0xfffff0f0fffff0f0
def w85 : Nat := 0xffffffff00000000
def s0_T : Nat := 0x6666666666666666
def s0_R : List Nat := [0,1]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
theorem s0_B : baseOK s0_T s0_R s0_E = true := rfl
def s0_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s0_Y : ∀ q ∈ s0_Z, SliceN true s0_R s0_T q := by
  intro q h; cases h
def s0_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s0_t : Tabs := (0,4,s0_C.map (mkCut true s0_Z),(RN (RN (RL (1,0)) (RL (2,0))) (RN (RL (1,3)) (RL (2,3)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s0_W : TabsP true s0_R s0_T s0_t := ⟨cutsGoodT s0_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s0_D1 : BTree StP := BL []
theorem s0_I1 : LevelNT true s0_T 1 s0_D1 := levelEmpty
noncomputable def s0_G2x0 : List StP := [([w32,w45],[1,4,3,2])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s0_G2x0_ok : K true s0_T s0_t 1 s0_D1 s0_G2x0 = true := rfl
noncomputable def s0_D2 : BTree StP := (BL s0_G2x0)
theorem s0_I2 : LevelNT true s0_T 2 s0_D2 := (LL s0_B s0_W s0_I1 s0_G2x0_ok)
theorem s0_L : LowN true s0_R s0_T 3 := lowSearchT s0_B s0_I2 0 rfl
def s1_T : Nat := 0x2828282828282828
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s1_slice : SliceN true s1_R s1_T (0x00000000000000aa,3,[1,2]) := mkSlice (w := 1) s1_B s0_B s0_L rfl
theorem s1_L : LowN true s1_R s1_T 4 := lowProjected (k := 3) s1_B s1_slice (by decide)
def s2_T : Nat := 0x8282828282828282
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s2_slice : SliceN true s2_R s2_T (0x00000000000000aa,3,[1,2]) := phaseSlice (w := 1) (flip := true) s0_B s0_L rfl
theorem s2_L : LowN true s2_R s2_T 4 := lowProjected (k := 3) s2_B s2_slice (by decide)
def s3_T : Nat := 0xbcbcbcbcbcbcbcbc
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s3_slice : SliceN true s3_R s3_T (0x0000000000000055,3,[1,2]) := mkSlice (w := 0) s3_B s0_B s0_L rfl
theorem s3_L : LowN true s3_R s3_T 4 := lowProjected (k := 3) s3_B s3_slice (by decide)
def s4_T : Nat := 0x1990199019901990
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,0,8)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := rfl
def s4_Z : List SliceD := [(0x000000000000cccc,4,[0,2,3]),(0x000000000000aaaa,4,[1,2,3]),(0x0000000000000f0f,4,[3,0,1]),(0x000000000000f0f0,4,[3,0,1]),(0x00000000000000ff,4,[2,0,1]),(0x000000000000ff00,4,[2,0,1])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s4_Y : ∀ q ∈ s4_Z, SliceN true s4_R s4_T q := by
  unfold s4_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 2) s4_B s1_B s1_L rfl,mkSlice (w := 1) s4_B s1_B s1_L rfl,mkSlice (w := 0) s4_B s2_B s2_L rfl,phaseSlice (w := 4) (flip := true) s3_B s3_L rfl,mkSlice (w := 0) s4_B s2_B s2_L rfl,phaseSlice (w := 8) (flip := true) s3_B s3_L rfl,by simp⟩
def s4_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RL (0,[])) (RL (4,[]))) (RL (2,[]))) (RN (RN (RL (1,[])) (RL (5,[]))) (RL (3,[]))))
def s4_t : Tabs := (6,9,s4_C.map (mkCut true s4_Z),(RN (RN (RN (RN (RL (4,0)) (RL (11,15))) (RL (7,15))) (RN (RL (4,6)) (RL (8,9)))) (RN (RN (RL (4,5)) (RL (8,0))) (RN (RL (7,5)) (RL (8,10))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s4_W : TabsP true s4_R s4_T s4_t := ⟨cutsGoodT s4_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s4_D4 : BTree StP := BL []
theorem s4_I4 : LevelNT true s4_T 4 s4_D4 := levelEmpty
noncomputable def s4_G5x0 : List StP := [([w29,w32,w45,w62,w76],[1,9,6,5,3,2,7,8,4,10,11,12,13,14,15])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s4_G5x0_ok : K true s4_T s4_t 4 s4_D4 s4_G5x0 = true := rfl
noncomputable def s4_D5 : BTree StP := (BL s4_G5x0)
theorem s4_I5 : LevelNT true s4_T 5 s4_D5 := (LL s4_B s4_W s4_I4 s4_G5x0_ok)
noncomputable def s4_G6x0 : List StP := [([w32,w45,w62,w76],[2,3,1,9,6,5,7,8,4,10,11,12,13,14,15,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s4_G6x0_ok : K true s4_T s4_t 5 s4_D5 s4_G6x0 = true := rfl
noncomputable def s4_D6 : BTree StP := (BL s4_G6x0)
theorem s4_I6 : LevelNT true s4_T 6 s4_D6 := (LL s4_B s4_W s4_I5 s4_G6x0_ok)
theorem s4_L : LowN true s4_R s4_T 7 := lowSearchT s4_B s4_I6 0 rfl
def s5_T : Nat := 0x0606060606060606
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s5_slice : SliceN true s5_R s5_T (0x000000000000000f,3,[0,1]) := mkSlice (w := 0) s5_B s0_B s0_L rfl
theorem s5_L : LowN true s5_R s5_T 4 := lowProjected (k := 3) s5_B s5_slice (by decide)
def s6_T : Nat := 0x2e2e2e2e2e2e2e2e
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := rfl
def s6_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s6_Y : ∀ q ∈ s6_Z, SliceN true s6_R s6_T q := by
  intro q h; cases h
def s6_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s6_t : Tabs := (0,6,s6_C.map (mkCut true s6_Z),(RN (RN (RN (RL (1,0)) (RL (2,6))) (RL (1,7))) (RN (RN (RL (1,4)) (RL (5,6))) (RL (2,0)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s6_W : TabsP true s6_R s6_T s6_t := ⟨cutsGoodT s6_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s6_D1 : BTree StP := BL []
theorem s6_I1 : LevelNT true s6_T 1 s6_D1 := levelEmpty
noncomputable def s6_G2x0 : List StP := [([w32,w45,w62],[1,4,5,6,2,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s6_G2x0_ok : K true s6_T s6_t 1 s6_D1 s6_G2x0 = true := rfl
noncomputable def s6_D2 : BTree StP := (BL s6_G2x0)
theorem s6_I2 : LevelNT true s6_T 2 s6_D2 := (LL s6_B s6_W s6_I1 s6_G2x0_ok)
theorem s6_L : LowN true s6_R s6_T 3 := lowSearchT s6_B s6_I2 0 rfl
def s7_T : Nat := 0x88bc88bc88bc88bc
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,2,10)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := rfl
def s7_Z : List SliceD := [(0x0000000000005555,4,[1,2,3]),(0x00000000000000ff,4,[0,1,2]),(0x000000000000f0f0,3,[3,1,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s7_Y : ∀ q ∈ s7_Z, SliceN true s7_R s7_T q := by
  unfold s7_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s7_B s5_B s5_L rfl,mkSlice (w := 0) s7_B s3_B s3_L rfl,phaseSlice (w := 4) (flip := true) s6_B s6_L rfl,by simp⟩
def s7_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (1,[]))) (RN (RL (1,[(3,0,1)])) (RL (2,[]))))
def s7_t : Tabs := (4,22,s7_C.map (mkCut true s7_Z),(RN (RN (RN (RN (RN (RL (2,0)) (RL (5,1))) (RL (4,6))) (RN (RN (RL (4,0)) (RL (11,13))) (RL (3,10)))) (RN (RN (RN (RL (2,6)) (RL (7,1))) (RL (2,1))) (RN (RL (7,6)) (RL (4,13))))) (RN (RN (RN (RN (RL (2,10)) (RL (5,13))) (RL (4,1))) (RN (RN (RL (4,12)) (RL (15,12))) (RL (4,8)))) (RN (RN (RN (RL (3,0)) (RL (7,13))) (RL (3,1))) (RN (RL (11,10)) (RL (5,0)))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s7_W : TabsP true s7_R s7_T s7_t := ⟨cutsGoodT s7_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s7_D2 : BTree StP := BL []
theorem s7_I2 : LevelNT true s7_T 2 s7_D2 := levelEmpty
noncomputable def s7_G3x0 : List StP := [([w32,w45,w62,0xffc0ffc0ffc0ffc0],[1,20,5,2,10,16,13,15,14]),([0xbabababababababa,w45,w62,w76],[1,3,2,6,10,11,4])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s7_G3x0_ok : K true s7_T s7_t 2 s7_D2 s7_G3x0 = true := rfl
noncomputable def s7_D3 : BTree StP := (BL s7_G3x0)
theorem s7_I3 : LevelNT true s7_T 3 s7_D3 := (LL s7_B s7_W s7_I2 s7_G3x0_ok)
noncomputable def s7_G4x0 : List StP := [([0x4444444444444444,w45,w62,w76],[5,6,2,3,8,7,4,22,1,23,24]),([w32,w36,w45,w62,w76],[8,2,7,6,1,4,9,3,21,5,25,0]),([w23,w32,w45,w62,w76],[7,2,6,8,1,9,5,4,3,19,23,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s7_G4x0_ok : K true s7_T s7_t 3 s7_D3 s7_G4x0 = true := rfl
noncomputable def s7_D4 : BTree StP := (BL s7_G4x0)
theorem s7_I4 : LevelNT true s7_T 4 s7_D4 := (LL s7_B s7_W s7_I3 s7_G4x0_ok)
noncomputable def s7_G5x0 : List StP := [([w32,w45,w62,w76],[1,7,3,2,18,17,9,12,8,23,25,26,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s7_G5x0_ok : K true s7_T s7_t 4 s7_D4 s7_G5x0 = true := rfl
noncomputable def s7_D5 : BTree StP := (BL s7_G5x0)
theorem s7_I5 : LevelNT true s7_T 5 s7_D5 := (LL s7_B s7_W s7_I4 s7_G5x0_ok)
theorem s7_L : LowN true s7_R s7_T 6 := lowSearchT s7_B s7_I5 0 rfl
def s8_T : Nat := 0x6a6a6a6a6a6a6a6a
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s8_slice : SliceN true s8_R s8_T (0x00000000000000cc,3,[0,2]) := mkSlice (w := 2) s8_B s0_B s0_L rfl
theorem s8_L : LowN true s8_R s8_T 4 := lowProjected (k := 3) s8_B s8_slice (by decide)
def s9_T : Nat := 0x2c2c2c2c2c2c2c2c
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s9_slice : SliceN true s9_R s9_T (0x00000000000000aa,3,[1,2]) := mkSlice (w := 1) s9_B s0_B s0_L rfl
theorem s9_L : LowN true s9_R s9_T 4 := lowProjected (k := 3) s9_B s9_slice (by decide)
def s10_T : Nat := 0x2ce02ce02ce02ce0
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,2,10)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := rfl
def s10_Z : List SliceD := [(0x000000000000aaaa,4,[2,1,3]),(0x0000000000004444,3,[2,3]),(0x000000000000ff00,4,[0,1,2])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s10_Y : ∀ q ∈ s10_Z, SliceN true s10_R s10_T q := by
  unfold s10_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 1) s10_B s8_B s8_L rfl,mkSlice (w := 2) s10_B s0_B s0_L rfl,mkSlice (w := 8) s10_B s9_B s9_L rfl,by simp⟩
def s10_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RL (1,[])))
def s10_t : Tabs := (3,6,s10_C.map (mkCut true s10_Z),(RN (RN (RN (RL (5,1)) (RL (10,2))) (RL (6,4))) (RN (RN (RL (5,4)) (RL (11,9))) (RL (6,14)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s10_W : TabsP true s10_R s10_T s10_t := ⟨cutsGoodT s10_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s10_D4 : BTree StP := BL []
theorem s10_I4 : LevelNT true s10_T 4 s10_D4 := levelEmpty
noncomputable def s10_G5x0 : List StP := [([w32,w45,w62,w76],[1,2,3,6,4,5,8,9,7])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s10_G5x0_ok : K true s10_T s10_t 4 s10_D4 s10_G5x0 = true := rfl
noncomputable def s10_D5 : BTree StP := (BL s10_G5x0)
theorem s10_I5 : LevelNT true s10_T 5 s10_D5 := (LL s10_B s10_W s10_I4 s10_G5x0_ok)
theorem s10_L : LowN true s10_R s10_T 6 := lowSearchT s10_B s10_I5 0 rfl
def s11_T : Nat := 0x0ae00ae00ae00ae0
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := rfl
def s11_Z : List SliceD := [(0x0000000000003333,4,[0,2,3]),(0x000000000000cccc,4,[0,2,3]),(0x0000000000002222,3,[2,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s11_Y : ∀ q ∈ s11_Z, SliceN true s11_R s11_T q := by
  unfold s11_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s11_B s1_B s1_L rfl,mkSlice (w := 2) s11_B s9_B s9_L rfl,mkSlice (w := 1) s11_B s0_B s0_L rfl,by simp⟩
def s11_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RL (1,[])))
def s11_t : Tabs := (3,17,s11_C.map (mkCut true s11_Z),(RN (RN (RN (RN (RN (RL (5,4)) (RL (11,10))) (RL (6,10))) (RN (RL (5,1)) (RL (6,12)))) (RN (RN (RL (9,1)) (RL (9,3))) (RN (RL (5,13)) (RL (9,15))))) (RN (RN (RN (RL (6,4)) (RL (6,14))) (RN (RL (9,13)) (RL (9,0)))) (RN (RN (RL (9,10)) (RL (9,8))) (RN (RL (6,2)) (RL (6,0)))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s11_W : TabsP true s11_R s11_T s11_t := ⟨cutsGoodT s11_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s11_D2 : BTree StP := BL []
theorem s11_I2 : LevelNT true s11_T 2 s11_D2 := levelEmpty
noncomputable def s11_G3x0 : List StP := [([w13,w45,w62,w76],[1,2,8,10,3,5,4]),([0xaaa0aaa0aaa0aaa0,w45,w62,w76],[1,2,8,6,10,7,4]),([w8,w17,w32,w45],[1,2,8,5,3,9,14,11,4])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s11_G3x0_ok : K true s11_T s11_t 2 s11_D2 s11_G3x0 = true := rfl
noncomputable def s11_D3 : BTree StP := (BL s11_G3x0)
theorem s11_I3 : LevelNT true s11_T 3 s11_D3 := (LL s11_B s11_W s11_I2 s11_G3x0_ok)
noncomputable def s11_G4x0 : List StP := [([w32,w45,w57,w62,w76],[1,2,8,3,5,4,14,11,6,7,9,20,19,0]),([w32,w45,w62,w76,w82],[1,2,12,6,7,4,15,13,9,5,3,20,19,0]),([w8,w32,w45,w62,w76],[12,2,1,6,3,5,7,4,15,11,18,19,0]),([w17,w32,w45,w62,w76],[1,2,12,5,7,6,3,4,16,13,19,18,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s11_G4x0_ok : K true s11_T s11_t 3 s11_D3 s11_G4x0 = true := rfl
noncomputable def s11_D4 : BTree StP := (BL s11_G4x0)
theorem s11_I4 : LevelNT true s11_T 4 s11_D4 := (LL s11_B s11_W s11_I3 s11_G4x0_ok)
noncomputable def s11_G5x0 : List StP := [([w32,w45,w62,w76],[8,10,1,17,3,2,6,20,19,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s11_G5x0_ok : K true s11_T s11_t 4 s11_D4 s11_G5x0 = true := rfl
noncomputable def s11_D5 : BTree StP := (BL s11_G5x0)
theorem s11_I5 : LevelNT true s11_T 5 s11_D5 := (LL s11_B s11_W s11_I4 s11_G5x0_ok)
theorem s11_L : LowN true s11_R s11_T 6 := lowSearchT s11_B s11_I5 0 rfl
def s12_T : Nat := 0x88fa88fa88fa88fa
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := rfl
def s12_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s12_Y : ∀ q ∈ s12_Z, SliceN true s12_R s12_T q := by
  intro q h; cases h
def s12_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s12_t : Tabs := (0,11,s12_C.map (mkCut true s12_Z),(RN (RN (RN (RN (RL (1,0)) (RL (4,14))) (RL (3,9))) (RN (RN (RL (1,9)) (RL (11,14))) (RL (4,2)))) (RN (RN (RN (RL (1,2)) (RL (6,0))) (RL (4,0))) (RN (RL (3,0)) (RL (4,12))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s12_W : TabsP true s12_R s12_T s12_t := ⟨cutsGoodT s12_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s12_D2 : BTree StP := BL []
theorem s12_I2 : LevelNT true s12_T 2 s12_D2 := levelEmpty
noncomputable def s12_G3x0 : List StP := [([w32,w45,w62,w76],[1,6,8,3,2,4,11,7,10,5,9])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s12_G3x0_ok : K true s12_T s12_t 2 s12_D2 s12_G3x0 = true := rfl
noncomputable def s12_D3 : BTree StP := (BL s12_G3x0)
theorem s12_I3 : LevelNT true s12_T 3 s12_D3 := (LL s12_B s12_W s12_I2 s12_G3x0_ok)
theorem s12_L : LowN true s12_R s12_T 4 := lowSearchT s12_B s12_I3 0 rfl
def s13_T : Nat := 0x9a9a9a9a9a9a9a9a
def s13_R : List Nat := [0,1,2]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s13_slice : SliceN true s13_R s13_T (0x0000000000000033,3,[0,2]) := mkSlice (w := 0) s13_B s0_B s0_L rfl
theorem s13_L : LowN true s13_R s13_T 4 := lowProjected (k := 3) s13_B s13_slice (by decide)
def s14_T : Nat := 0x9ada9ada9ada9ada
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4),(3,6,14)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := rfl
def s14_Z : List SliceD := [(0x0000000000000033,3,[0,2]),(0x000000000000f0f0,4,[3,0,1]),(0x000000000000ff00,4,[0,1,2])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_Y : ∀ q ∈ s14_Z, SliceN true s14_R s14_T q := by
  unfold s14_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s14_B s0_B s0_L rfl,phaseSlice (w := 4) (flip := true) s9_B s9_L rfl,mkSlice (w := 8) s14_B s13_B s13_L rfl,by simp⟩
def s14_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RL (1,[])))
def s14_t : Tabs := (3,6,s14_C.map (mkCut true s14_Z),(RN (RN (RN (RL (6,2)) (RL (9,13))) (RL (7,5))) (RN (RN (RL (6,14)) (RL (12,14))) (RL (9,8)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_W : TabsP true s14_R s14_T s14_t := ⟨cutsGoodT s14_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s14_D4 : BTree StP := BL []
theorem s14_I4 : LevelNT true s14_T 4 s14_D4 := levelEmpty
noncomputable def s14_G5x0 : List StP := [([w32,w45,w62,w76],[6,4,5,3,1,2,7,8,9])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_G5x0_ok : K true s14_T s14_t 4 s14_D4 s14_G5x0 = true := rfl
noncomputable def s14_D5 : BTree StP := (BL s14_G5x0)
theorem s14_I5 : LevelNT true s14_T 5 s14_D5 := (LL s14_B s14_W s14_I4 s14_G5x0_ok)
theorem s14_L : LowN true s14_R s14_T 6 := lowSearchT s14_B s14_I5 0 rfl
def s15_T : Nat := 0xa88aa88aa88aa88a
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,1,9)]
theorem s15_B : baseOK s15_T s15_R s15_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s15_slice : SliceN true s15_R s15_T (0x0000000000003333,4,[0,2,3]) := mkSlice (w := 0) s15_B s2_B s2_L rfl
theorem s15_L : LowN true s15_R s15_T 5 := lowProjected (k := 4) s15_B s15_slice (by decide)
def s16_T : Nat := 0x2cdc2cdc2cdc2cdc
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,4,12)]
theorem s16_B : baseOK s16_T s16_R s16_E = true := rfl
def s16_Z : List SliceD := [(0x0000000000003333,4,[2,0,3]),(0x000000000000f0f0,4,[3,1,0]),(0x000000000000aaaa,4,[1,2,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s16_Y : ∀ q ∈ s16_Z, SliceN true s16_R s16_T q := by
  unfold s16_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s16_B s2_B s2_L rfl,phaseSlice (w := 4) (flip := true) s13_B s13_L rfl,mkSlice (w := 1) s16_B s8_B s8_L rfl,by simp⟩
def s16_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RL (1,[])))
def s16_t : Tabs := (3,7,s16_C.map (mkCut true s16_Z),(RN (RN (RN (RL (2,0)) (RL (10,8))) (RN (RL (4,5)) (RL (13,12)))) (RN (RN (RL (4,0)) (RL (11,15))) (RL (4,12)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s16_W : TabsP true s16_R s16_T s16_t := ⟨cutsGoodT s16_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s16_D4 : BTree StP := BL []
theorem s16_I4 : LevelNT true s16_T 4 s16_D4 := levelEmpty
noncomputable def s16_G5x0 : List StP := [([w32,w45,w62,w76],[1,4,2,6,5,3,7,9,10,8])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s16_G5x0_ok : K true s16_T s16_t 4 s16_D4 s16_G5x0 = true := rfl
noncomputable def s16_D5 : BTree StP := (BL s16_G5x0)
theorem s16_I5 : LevelNT true s16_T 5 s16_D5 := (LL s16_B s16_W s16_I4 s16_G5x0_ok)
theorem s16_L : LowN true s16_R s16_T 6 := lowSearchT s16_B s16_I5 0 rfl
def s17_T : Nat := 0x08fa08fa08fa08fa
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
theorem s17_B : baseOK s17_T s17_R s17_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s17_slice : SliceN true s17_R s17_T (0x000000000000cccc,3,[0,2,3]) := mkSlice (w := 2) s17_B s6_B s6_L rfl
theorem s17_L : LowN true s17_R s17_T 4 := lowProjected (k := 3) s17_B s17_slice (by decide)
def s18_T : Nat := 0x0ad5e0d00ad5e0d0
def s18_R : List Nat := [0,1,2,3,4]
def s18_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,0,4),(3,4,12),(4,0,16)]
theorem s18_B : baseOK s18_T s18_R s18_E = true := rfl
def s18_Z : List SliceD := [(0x0000000033333333,7,[0,3,2,4]),(0x00000000f0f0f0f0,6,[4,3,0,1]),(0x00000000aaaaaaaa,6,[1,3,2,4]),(0x0000000003030303,4,[4,0,3]),(0x00000000ff00ff00,6,[0,1,2,4]),(0x0000000000ff00ff,4,[2,1,4,0]),(0x00000000ffff0000,6,[3,2,0,1]),(0x000000000000ffff,5,[2,1,0,3]),(0x000000000000f0f0,4,[0,3,1]),(0x00000000cccccccc,6,[0,2,4,3]),(0x0000000022002200,3,[2,4]),(0x0000000030303030,4,[4,0,3]),(0x0000000044444444,3,[2,4,3]),(0x00000000aaaa0000,4,[1,3,2]),(0x0000000055555555,4,[2,1,4,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s18_Y : ∀ q ∈ s18_Z, SliceN true s18_R s18_T q := by
  unfold s18_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s18_B s4_B s4_L rfl,phaseSlice (w := 4) (flip := true) s7_B s7_L rfl,mkSlice (w := 1) s18_B s10_B s10_L rfl,mkSlice (w := 0) s18_B s2_B s2_L rfl,mkSlice (w := 8) s18_B s11_B s11_L rfl,mkSlice (w := 0) s18_B s12_B s12_L rfl,phaseSlice (w := 16) (flip := true) s14_B s14_L rfl,mkSlice (w := 0) s18_B s15_B s15_L rfl,phaseSlice (w := 4) (flip := true) s5_B s5_L rfl,mkSlice (w := 2) s18_B s16_B s16_L rfl,mkSlice (w := 9) s18_B s0_B s0_L rfl,phaseSlice (w := 4) (flip := true) s3_B s3_L rfl,mkSlice (w := 2) s18_B s6_B s6_L rfl,mkSlice (w := 17) s18_B s9_B s9_L rfl,mkSlice (w := 0) s18_B s17_B s17_L rfl,by simp⟩
def s18_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RL (0,[])) (RL (6,[(0,0,1),(3,4,2)]))) (RL (10,[]))) (RN (RN (RL (6,[])) (RL (0,[(0,2,3),(3,4,1)]))) (RL (9,[(0,1,2)])))) (RN (RN (RN (RL (4,[])) (RL (2,[(0,2,3)]))) (RL (1,[(0,1,2)]))) (RN (RN (RL (8,[])) (RL (2,[(0,1,3)]))) (RL (13,[]))))) (RN (RN (RN (RN (RL (2,[])) (RL (0,[(0,2,3),(3,4,0)]))) (RL (11,[]))) (RN (RN (RL (2,[(2,1,2)])) (RL (0,[(0,1,3)]))) (RL (6,[(0,0,2)])))) (RN (RN (RN (RL (0,[(0,0,2),(3,4,1)])) (RL (4,[(0,2,3)]))) (RL (7,[(2,0,1)]))) (RN (RL (0,[(0,0,1)])) (RL (0,[(0,1,2),(3,4,0)])))))) (RN (RN (RN (RN (RN (RL (1,[])) (RL (6,[(0,0,1)]))) (RL (9,[(0,0,3)]))) (RN (RN (RL (7,[])) (RL (1,[(3,0,1)]))) (RL (0,[(0,2,3)])))) (RN (RN (RN (RL (0,[(1,0,1)])) (RL (4,[(0,2,3),(3,4,0)]))) (RL (6,[(2,1,3)]))) (RN (RL (6,[(0,1,2)])) (RL (4,[(3,1,2)]))))) (RN (RN (RN (RN (RL (3,[])) (RL (1,[(3,0,2)]))) (RL (12,[]))) (RN (RN (RL (1,[(2,1,2)])) (RL (0,[(0,1,3),(3,4,0)]))) (RL (0,[(0,0,3)])))) (RN (RN (RN (RL (5,[])) (RL (14,[]))) (RL (2,[(3,0,2)]))) (RN (RL (9,[])) (RL (1,[(3,1,2)])))))))
def s18_t : Tabs := (45,34,s18_C.map (mkCut true s18_Z),(RN (RN (RN (RN (RN (RN (RL (4,0)) (RL (15,9))) (RL (13,9))) (RN (RL (14,30)) (RL (18,2)))) (RN (RN (RL (23,19)) (RL (14,10))) (RN (RL (18,26)) (RL (25,17))))) (RN (RN (RN (RL (16,0)) (RL (25,24))) (RN (RL (7,5)) (RL (23,30)))) (RN (RN (RL (13,5)) (RL (20,28))) (RN (RL (18,19)) (RL (7,19)))))) (RN (RN (RN (RN (RN (RL (14,12)) (RL (25,29))) (RL (16,17))) (RN (RL (4,5)) (RL (23,17)))) (RN (RN (RL (4,12)) (RL (20,21))) (RN (RL (16,24)) (RL (6,2))))) (RN (RN (RN (RL (23,21)) (RL (7,3))) (RN (RL (13,29)) (RL (23,31)))) (RN (RN (RL (13,12)) (RL (6,0))) (RN (RL (25,9)) (RL (13,28))))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s18_W : TabsP true s18_R s18_T s18_t := ⟨cutsGoodT s18_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s18_D5 : BTree StP := BL []
theorem s18_I5 : LevelNT true s18_T 5 s18_D5 := levelEmpty
noncomputable def s18_G6x0 : List StP := [([0x5f005f005f005f00,w32,w45,w62,w76,w83],[19,2,21,9,10,4,3,7,5,1,28,6,42,45,41,46,43,44]),([w23,w30,w32,w62,w76,w83],[12,33,6,11,14,18,3,26,10,2,1,4,8,54,58,55,52,53,56,57]),([w30,w32,w45,w60,w62,w76,w83],[11,1,3,17,16,10,6,4,2,22,23,8,7,27,24,5,12,31,44,59,60,51,42]),([w13,w32,w45,w62,w76,w83],[2,1,6,12,29,4,5,8,3,16,21,66,65,42,67,44,40]),([0x0a0aaaaa0a0aaaaa,w32,w45,w62,w76,w83],[2,1,6,9,16,11,20,22,13,7,3,44,70,69,72,42]),([0x0f00ff000f00ff00,w32,w45,w62,w76,w83],[8,2,17,16,15,5,25,23,4,28,1,6,42,76,75,73,37,74]),([0x00aaaaaa00aaaaaa,w32,w45,w62,w76,w83],[13,4,2,7,1,5,9,19,3,17,47,74,79,78])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s18_G6x0_ok : K true s18_T s18_t 5 s18_D5 s18_G6x0 = true := rfl
noncomputable def s18_D6 : BTree StP := (BL s18_G6x0)
theorem s18_I6 : LevelNT true s18_T 6 s18_D6 := (LL s18_B s18_W s18_I5 s18_G6x0_ok)
noncomputable def s18_G7x0 : List StP := [([0xa0a0a0a0a0a0a0a0,w32,w45,w62,w76,w83],[7,9,2,13,1,4,12,18,21,3,19,38,37,47,48,39,0]),([w30,w32,w45,w62,w76,w83],[30,11,3,9,10,6,15,13,5,8,7,27,51,61,55,49,50,38,44,0]),([w31,w32,w45,w62,w76,w83],[1,14,2,11,18,5,12,10,8,32,9,17,63,47,62]),([w23,w32,w62,w76,w83],[18,8,14,7,9,24,2,4,3,1,26,50,36,58,64,47,56,0]),([w32,w45,w57,w62,w76,w83],[9,8,2,15,4,1,14,5,12,29,3,38,39,47,68,37,0]),([w32,w45,w60,w62,w76,w83],[22,4,23,20,2,7,3,1,16,13,5,44,36,60,73,71,0]),([w32,w45,w62,w73,w76,w83],[19,20,15,34,25,11,2,1,6,7,14,47,77,39,79,50,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s18_G7x0_ok : K true s18_T s18_t 6 s18_D6 s18_G7x0 = true := rfl
noncomputable def s18_D7 : BTree StP := (BL s18_G7x0)
theorem s18_I7 : LevelNT true s18_T 7 s18_D7 := (LL s18_B s18_W s18_I6 s18_G7x0_ok)
noncomputable def s18_G8x0 : List StP := [([w32,w45,w62,w76,w83],[10,2,1,6,9,15,13,5,3,8,4,35,37,39,36,43,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s18_G8x0_ok : K true s18_T s18_t 7 s18_D7 s18_G8x0 = true := rfl
noncomputable def s18_D8 : BTree StP := (BL s18_G8x0)
theorem s18_I8 : LevelNT true s18_T 8 s18_D8 := (LL s18_B s18_W s18_I7 s18_G8x0_ok)
theorem s18_L : LowN true s18_R s18_T 9 := lowSearchT s18_B s18_I8 0 rfl
def s19_T : Nat := 0x0aba0aba0aba0aba
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,4,12)]
theorem s19_B : baseOK s19_T s19_R s19_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s19_slice : SliceN true s19_R s19_T (0x0000000000003333,3,[0,2,3]) := mkSlice (w := 0) s19_B s6_B s6_L rfl
theorem s19_L : LowN true s19_R s19_T 4 := lowProjected (k := 3) s19_B s19_slice (by decide)
def s20_T : Nat := 0x00888f8a00888f8a
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8),(4,1,17)]
theorem s20_B : baseOK s20_T s20_R s20_E = true := rfl
def s20_Z : List SliceD := [(0x00000000cccccccc,4,[0,2,3,4]),(0x00000000aaaaaaaa,4,[4,3,2,1]),(0x000000000f0f0f0f,4,[0,1,3,4]),(0x000000000c0c0c0c,3,[0,3,4]),(0x000000000000ffff,4,[0,1,3,2])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s20_Y : ∀ q ∈ s20_Z, SliceN true s20_R s20_T q := by
  unfold s20_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 2) s20_B s19_B s19_L rfl,phaseSlice (w := 1) (flip := true) s12_B s12_L rfl,mkSlice (w := 0) s20_B s17_B s17_L rfl,mkSlice (w := 2) s20_B s6_B s6_L rfl,mkSlice (w := 0) s20_B s12_B s12_L rfl,by simp⟩
def s20_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RL (0,[])) (RL (4,[]))) (RL (2,[]))) (RN (RL (1,[])) (RL (3,[]))))
def s20_t : Tabs := (5,72,s20_C.map (mkCut true s20_Z),(RN (RN (RN (RN (RN (RN (RN (RL (8,0)) (RL (9,0))) (RL (11,27))) (RN (RL (7,2)) (RL (15,6)))) (RN (RN (RL (15,27)) (RL (3,14))) (RN (RL (7,6)) (RL (3,27))))) (RN (RN (RN (RN (RL (1,17)) (RL (10,0))) (RL (1,16))) (RN (RL (19,5)) (RL (1,12)))) (RN (RN (RL (15,13)) (RL (8,26))) (RN (RL (15,5)) (RL (7,21)))))) (RN (RN (RN (RN (RN (RL (1,0)) (RL (9,24))) (RL (19,16))) (RN (RL (15,31)) (RL (19,4)))) (RN (RN (RL (19,17)) (RL (7,0))) (RN (RL (19,18)) (RL (7,16))))) (RN (RN (RN (RN (RL (8,12)) (RL (19,14))) (RL (3,4))) (RN (RL (3,2)) (RL (1,25)))) (RN (RN (RL (7,14)) (RL (10,24))) (RN (RL (3,5)) (RL (8,16))))))) (RN (RN (RN (RN (RN (RN (RL (1,5)) (RL (9,13))) (RL (19,6))) (RN (RL (7,27)) (RL (15,12)))) (RN (RN (RL (8,14)) (RL (3,21))) (RN (RL (10,14)) (RL (7,12))))) (RN (RN (RN (RN (RL (8,24)) (RL (19,2))) (RL (1,24))) (RN (RL (23,31)) (RL (1,13)))) (RN (RN (RL (15,14)) (RL (8,27))) (RN (RL (1,4)) (RL (8,2)))))) (RN (RN (RN (RN (RN (RL (7,5)) (RL (9,25))) (RL (19,31))) (RN (RL (7,13)) (RL (1,6)))) (RN (RN (RL (3,0)) (RL (7,4))) (RN (RL (10,2)) (RL (7,17))))) (RN (RN (RN (RN (RL (19,27)) (RL (23,27))) (RL (3,13))) (RN (RL (3,17)) (RL (3,25)))) (RN (RN (RL (8,4)) (RL (10,26))) (RN (RL (9,27)) (RL (8,25)))))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s20_W : TabsP true s20_R s20_T s20_t := ⟨cutsGoodT s20_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s20_D2 : BTree StP := BL []
theorem s20_I2 : LevelNT true s20_T 2 s20_D2 := levelEmpty
noncomputable def s20_G3x0 : List StP := [([w29,w32,w76,0xffff7070ffff7070],[1,8,2,7,12,21,32]),([w29,w62,w77,w83],[2,35,4,3,38,36,18,8]),([w0,w29,w76,w84],[3,4,1,7,2,12,18,20,46]),([0x7777707077777070,w32,w76,w83],[3,7,8,1,2,32,21,46]),([w32,w45,w74,w84],[3,1,18,4,2,12,17,10]),([0x88888a8a88888a8a,w76,w83,w84],[3,1,8,59,51,30,43,6])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s20_G3x0_ok : K true s20_T s20_t 2 s20_D2 s20_G3x0 = true := rfl
noncomputable def s20_D3 : BTree StP := (BL s20_G3x0)
theorem s20_I3 : LevelNT true s20_T 3 s20_D3 := (LL s20_B s20_W s20_I2 s20_G3x0_ok)
noncomputable def s20_G4x0 : List StP := [([w29,w32,w67,w76,w83],[1,8,5,33,3,39,11,30,7,6]),([0x7070707070707070,w29,w32,w76,w83],[5,1,8,7,2,6,31,12,11,32,0]),([w12,w29,w62,w76,w83],[11,8,6,44,1,22,19,3,30,37]),([w4,w29,w62,w76,w83],[4,7,6,50,2,5,11,8,9]),([w0,w29,w62,w76,w83],[4,7,1,35,2,8,3,37,6,0]),([w32,w45,w67,w76,w83],[3,1,6,2,31,33,39,23,41,10,40,16,5]),([w32,w45,0xf0fcf0fcf0fcf0fc,w76,w83],[3,1,6,2,31,23,5,41,10,40,42,16,9]),([0xa0aaa0aaa0aaa0aa,w45,w62,w76,w83],[3,1,6,2,4,19,12,17,15,10,20,16,5]),([w32,0xc0ccc0ccc0ccc0cc,w62,w76,w83],[3,1,6,2,4,19,12,17,15,10,20,16,5])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s20_G4x0_ok : K true s20_T s20_t 3 s20_D3 s20_G4x0 = true := rfl
noncomputable def s20_G4x1 : List StP := [([w32,w45,w62,w76,0xffff00ccffff00cc],[3,1,2,24,5,57,23,17,42,4,18,9])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s20_G4x1_ok : K true s20_T s20_t 3 s20_D3 s20_G4x1 = true := rfl
noncomputable def s20_G4x2 : List StP := [([w32,w45,w62,w77,w83],[4,15,2,1,6,8,53,38,10,56,36,18,0]),([w32,w45,w62,w74,w83],[3,1,6,2,4,5,12,17,15,10,62,24,16,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s20_G4x2_ok : K true s20_T s20_t 3 s20_D3 s20_G4x2 = true := rfl
noncomputable def s20_G4x3 : List StP := [([w1,w32,w45,w76,w84],[3,1,2,26,23,28,4,15]),([w32,w43,w76,w83,w84],[3,1,4,25,9,15,34,20,21,10,18,16,2,5])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s20_G4x3_ok : K true s20_T s20_t 3 s20_D3 s20_G4x3 = true := rfl
noncomputable def s20_G4x4 : List StP := [([w29,w32,w76,w83,w84],[1,8,4,3,2,9,12,21,7,5,0]),([w2,w29,w32,w76,w83],[1,8,2,5,7,11,4,6,9,12]),([w22,w32,w76,w83,w84],[1,4,12,7,2,9,3,29,21,58,51,18,5]),([w0,w32,w45,w76,w84],[1,7,4,2,34,3,21,60,18,71,20,10,0]),([0x3333303033333030,w32,w76,w83,w84],[3,1,8,4,9,29,21,2,34,52,43,45,0]),([w3,w32,w45,w76,w84],[3,14,4,2,13,7,1,10]),([w32,w43,w62,w76,w83],[3,4,1,6,2,25,5,15,10,20,61,16,9])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s20_G4x4_ok : K true s20_T s20_t 3 s20_D3 s20_G4x4 = true := rfl
noncomputable def s20_D4 : BTree StP := (BN (BN (BN (BN (BN (BN (BL s20_G4x0) (BL s20_G4x1)) (BL s20_G4x2)) (BL [])) (BL [])) (BL s20_G4x3)) (BL s20_G4x4))
theorem s20_I4 : LevelNT true s20_T 4 s20_D4 := (LN (LN (LN (LN (LN (LN (LL s20_B s20_W s20_I3 s20_G4x0_ok) (LL s20_B s20_W s20_I3 s20_G4x1_ok)) (LL s20_B s20_W s20_I3 s20_G4x2_ok)) levelEmpty) levelEmpty) (LL s20_B s20_W s20_I3 s20_G4x3_ok)) (LL s20_B s20_W s20_I3 s20_G4x4_ok))
noncomputable def s20_G5x0 : List StP := [([w29,w32,w62,w76,w83],[2,1,22,5,19,3,11,13,7,6,12,74,73,0]),([w29,w32,w45,w62,w76,w83],[2,1,8,5,33,3,7,4,6,9,73,75,0]),([w22,w32,w62,w76,w83],[5,44,22,7,1,6,11,13,2,50,35,3,9,76,74,0]),([w12,w32,w45,w62,w76,w83],[4,1,6,8,11,5,7,25,3,2,17,22,19,0]),([w30,w32,w45,w62,w76,w83],[4,2,5,13,66,68,3,14,8,12,17,15,1,6,10,24,9]),([w4,w32,w45,w62,w76,w83],[13,7,6,2,5,4,14,3,8,1,65,10,24,9,0]),([w0,w32,w45,w62,w76,w83],[11,7,1,4,2,8,27,6,3,5,64,0]),([w32,w39,w45,w62,w76,w83],[3,6,14,2,26,48,5,13,28,20,1,4,9]),([w5,w32,w45,w62,w76,w83],[3,2,5,14,6,13,23,1,4,28,10,69,47,16,9,75,77,0]),([w32,w45,w62,w76,w82,w83],[3,6,4,25,11,5,22,7,49,29,16,2,9,1]),([w17,w32,w45,w62,w76,w83],[3,4,5,6,2,22,11,7,1,12,17,49,29,54,19,74,73,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s20_G5x0_ok : K true s20_T s20_t 4 s20_D4 s20_G5x0 = true := rfl
noncomputable def s20_G5x1 : List StP := [([w32,w45,w62,w76,w83,0xffffff00ffffff00],[3,2,4,14,6,13,7,67,10,47,9,63,8,1,5]),([w3,w32,w45,w62,w76,w83],[3,4,2,14,13,7,5,1,6,70,10,24,8,55,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s20_G5x1_ok : K true s20_T s20_t 4 s20_D4 s20_G5x1 = true := rfl
noncomputable def s20_G5x2 : List StP := [([w1,w32,w45,w62,w76,w83],[3,2,1,26,23,28,6,5,4,48,15,11,45,0]),([w32,w45,w76,w83,w84],[3,4,1,8,27,9,7,2,11,26,14,13,5,77,75,0]),([w32,w45,w62,w76,w83,w84],[3,1,11,8,25,4,27,72,36,9,19,2,5,73,75,0]),([w2,w32,w45,w76,w83],[3,1,6,7,8,5,2,11,13,14,27,9,76,77,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s20_G5x2_ok : K true s20_T s20_t 4 s20_D4 s20_G5x2 = true := rfl
noncomputable def s20_D5 : BTree StP := (BN (BN (BN (BN (BN (BN (BL s20_G5x0) (BL [])) (BL [])) (BL s20_G5x1)) (BL [])) (BL [])) (BL s20_G5x2))
theorem s20_I5 : LevelNT true s20_T 5 s20_D5 := (LN (LN (LN (LN (LN (LN (LL s20_B s20_W s20_I4 s20_G5x0_ok) levelEmpty) levelEmpty) (LL s20_B s20_W s20_I4 s20_G5x1_ok)) levelEmpty) levelEmpty) (LL s20_B s20_W s20_I4 s20_G5x2_ok))
noncomputable def s20_G6x0 : List StP := [([w32,w45,w62,w76,w83],[3,4,7,1,22,6,19,14,11,2,5,27,26,13,76,74,77,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s20_G6x0_ok : K true s20_T s20_t 5 s20_D5 s20_G6x0 = true := rfl
noncomputable def s20_D6 : BTree StP := (BL s20_G6x0)
theorem s20_I6 : LevelNT true s20_T 6 s20_D6 := (LL s20_B s20_W s20_I5 s20_G6x0_ok)
theorem s20_L : LowN true s20_R s20_T 7 := lowSearchT s20_B s20_I6 0 rfl
def s21_T : Nat := 0x1a1a1a1a1a1a1a1a
def s21_R : List Nat := [0,1,2]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
theorem s21_B : baseOK s21_T s21_R s21_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s21_slice : SliceN true s21_R s21_T (0x0000000000000033,3,[0,2]) := mkSlice (w := 0) s21_B s0_B s0_L rfl
theorem s21_L : LowN true s21_R s21_T 4 := lowProjected (k := 3) s21_B s21_slice (by decide)
def s22_T : Nat := 0x1af01af01af01af0
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,8,9),(1,12,14),(2,0,4),(3,1,9)]
theorem s22_B : baseOK s22_T s22_R s22_E = true := rfl
def s22_Z : List SliceD := [(0x000000000000cccc,4,[0,2,3]),(0x0000000000002222,3,[2,3]),(0x000000000000ff00,4,[0,1,2])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s22_Y : ∀ q ∈ s22_Z, SliceN true s22_R s22_T q := by
  unfold s22_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 2) s22_B s9_B s9_L rfl,mkSlice (w := 1) s22_B s0_B s0_L rfl,mkSlice (w := 8) s22_B s21_B s21_L rfl,by simp⟩
def s22_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RL (1,[])))
def s22_t : Tabs := (3,7,s22_C.map (mkCut true s22_Z),(RN (RN (RN (RL (6,2)) (RL (9,10))) (RN (RL (9,1)) (RL (12,14)))) (RN (RN (RL (6,14)) (RL (12,13))) (RL (9,8)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s22_W : TabsP true s22_R s22_T s22_t := ⟨cutsGoodT s22_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s22_D4 : BTree StP := BL []
theorem s22_I4 : LevelNT true s22_T 4 s22_D4 := levelEmpty
noncomputable def s22_G5x0 : List StP := [([w32,w45,w62,w76],[2,1,4,7,5,6,3,9,10,8])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s22_G5x0_ok : K true s22_T s22_t 4 s22_D4 s22_G5x0 = true := rfl
noncomputable def s22_D5 : BTree StP := (BL s22_G5x0)
theorem s22_I5 : LevelNT true s22_T 5 s22_D5 := (LL s22_B s22_W s22_I4 s22_G5x0_ok)
theorem s22_L : LowN true s22_R s22_T 6 := lowSearchT s22_B s22_I5 0 rfl
def s23_T : Nat := 0x02cc02cc02cc02cc
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,9,13),(3,1,9)]
theorem s23_B : baseOK s23_T s23_R s23_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s23_slice : SliceN true s23_R s23_T (0x0000000000000f0f,4,[0,1,3]) := mkSlice (w := 0) s23_B s9_B s9_L rfl
theorem s23_L : LowN true s23_R s23_T 5 := lowProjected (k := 4) s23_B s23_slice (by decide)
def s24_T : Nat := 0x02ee02ee02ee02ee
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
theorem s24_B : baseOK s24_T s24_R s24_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s24_slice : SliceN true s24_R s24_T (0x0000000000000f0f,3,[0,1,3]) := mkSlice (w := 0) s24_B s6_B s6_L rfl
theorem s24_L : LowN true s24_R s24_T 4 := lowProjected (k := 3) s24_B s24_slice (by decide)
def s25_T : Nat := 0x02ccee0002ccee00
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,25,29),(3,1,9),(4,2,18)]
theorem s25_B : baseOK s25_T s25_R s25_E = true := rfl
def s25_Z : List SliceD := [(0x00000000aaaaaaaa,6,[1,2,3,4]),(0x00000000f0f0f0f0,6,[1,0,3,4]),(0x0000000005050505,4,[1,3,4]),(0x0000000004040404,3,[3,4]),(0x00000000ffff0000,5,[0,1,2,3]),(0x000000000f0f0f0f,6,[0,1,3,4]),(0x00000000ff00ff00,4,[0,1,2,4])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_Y : ∀ q ∈ s25_Z, SliceN true s25_R s25_T q := by
  unfold s25_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 1) s25_B s22_B s22_L rfl,mkSlice (w := 4) s25_B s11_B s11_L rfl,mkSlice (w := 0) s25_B s1_B s1_L rfl,mkSlice (w := 2) s25_B s0_B s0_L rfl,mkSlice (w := 16) s25_B s23_B s23_L rfl,mkSlice (w := 0) s25_B s10_B s10_L rfl,mkSlice (w := 8) s25_B s24_B s24_L rfl,by simp⟩
def s25_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RL (0,[])) (RL (0,[(0,0,3)]))) (RN (RL (5,[(0,0,2)])) (RL (1,[(0,2,3)])))) (RN (RN (RL (3,[])) (RL (1,[(0,0,3)]))) (RN (RL (1,[])) (RL (1,[(3,2,3)]))))) (RN (RN (RN (RL (2,[])) (RL (0,[(2,0,2)]))) (RN (RL (6,[])) (RL (1,[(0,2,3),(3,4,0)])))) (RN (RN (RL (5,[(3,0,2)])) (RL (5,[(0,1,3)]))) (RL (1,[(0,0,2)]))))) (RN (RN (RN (RN (RL (1,[(3,0,1)])) (RL (5,[(1,2,3),(0,4,1)]))) (RN (RL (4,[(0,0,3)])) (RL (5,[(0,2,3)])))) (RN (RN (RL (4,[(2,0,1)])) (RL (0,[(0,0,3),(0,2,3)]))) (RN (RL (0,[(0,0,2)])) (RL (5,[(3,2,3)]))))) (RN (RN (RN (RL (1,[(3,0,1),(3,4,2)])) (RL (1,[(2,0,2)]))) (RN (RL (5,[])) (RL (0,[(3,2,3)])))) (RN (RN (RL (1,[(0,1,2)])) (RL (0,[(0,2,3)]))) (RL (4,[]))))))
def s25_t : Tabs := (30,46,s25_C.map (mkCut true s25_Z),(RN (RN (RN (RN (RN (RN (RL (9,8)) (RL (13,4))) (RL (25,27))) (RN (RN (RL (18,16)) (RL (18,27))) (RL (19,17)))) (RN (RN (RN (RL (18,2)) (RL (14,12))) (RL (14,8))) (RN (RN (RL (18,17)) (RL (25,16))) (RL (18,20))))) (RN (RN (RN (RN (RL (25,29)) (RL (14,2))) (RL (9,5))) (RN (RN (RL (9,1)) (RL (22,16))) (RL (10,24)))) (RN (RN (RN (RL (10,26)) (RL (18,6))) (RL (25,1))) (RN (RL (25,24)) (RL (9,24)))))) (RN (RN (RN (RN (RN (RL (10,8)) (RL (13,12))) (RL (9,0))) (RN (RN (RL (10,12)) (RL (18,30))) (RL (9,29)))) (RN (RN (RN (RL (10,2)) (RL (18,3))) (RL (22,2))) (RN (RN (RL (18,26)) (RL (25,26))) (RL (9,17))))) (RN (RN (RN (RN (RL (13,29)) (RL (14,6))) (RL (9,12))) (RN (RN (RL (13,1)) (RL (25,8))) (RL (18,0)))) (RN (RN (RN (RL (13,8)) (RL (18,24))) (RL (25,17))) (RN (RL (13,5)) (RL (10,30))))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_W : TabsP true s25_R s25_T s25_t := ⟨cutsGoodT s25_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s25_D3 : BTree StP := BL []
theorem s25_I3 : LevelNT true s25_T 3 s25_D3 := levelEmpty
noncomputable def s25_G4x0 : List StP := [([w6,w22,w62,w76,w83],[11,4,5,6,2,1,13,10,21,20,8,19,12]),([0x22ff222222ff2222,w45,w62,w76,w83],[1,9,6,7,4,2,20,8,18,10,21,19,12,23])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_G4x0_ok : K true s25_T s25_t 3 s25_D3 s25_G4x0 = true := rfl
noncomputable def s25_D4 : BTree StP := (BL s25_G4x0)
theorem s25_I4 : LevelNT true s25_T 4 s25_D4 := (LL s25_B s25_W s25_I3 s25_G4x0_ok)
noncomputable def s25_G5x0 : List StP := [([w45,0xdd00dd00dd00dd00,w62,w76,w83],[4,9,37,3,7,33,34,5,15,45,51,50]),([w22,w45,w62,w73,w76,w83],[3,1,2,15,6,5,11,13,8,10,28,12,22,14,7,30,51,48,0]),([w10,w22,w45,w62,w76,w83],[3,1,2,9,6,7,14,5,13,8,18,31,10,12,26,23,49,48,0]),([w30,w45,w62,w73,w76,w83],[2,3,1,17,15,6,5,8,18,10,9,35,22,14,7,55,54,56]),([w32,w45,w62,w76,0xff330000ff330000,w83],[1,2,6,3,24,17,15,8,10,12,5,22,7,58,59]),([w32,0xcc00cccccc00cccc,w45,w62,w76,w83],[1,6,7,3,4,11,9,13,8,2,29,12,23,49,47,59])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_G5x0_ok : K true s25_T s25_t 4 s25_D4 s25_G5x0 = true := rfl
noncomputable def s25_G5x1 : List StP := [([w32,0xcc000000cc000000,w45,w62,w76,w83],[1,3,2,6,5,4,11,13,8,17,14,7,10,12,49,47,59]),([0x33ff000033ff0000,w32,w45,w62,w76,w83],[1,2,3,11,9,15,24,4,13,8,6,10,12,7,32,58,59]),([w32,w39,w42,w62,w76,w83],[1,2,11,9,4,13,20,8,10,21,27,29,43,40,19,12,23,51,63,64]),([0x3300ff003300ff00,w32,w45,w62,w76,w83],[1,9,3,5,4,2,14,11,13,8,41,10,42,49,47,59]),([w32,w42,w45,w62,w73,w76],[1,5,2,6,4,11,38,20,8,44,28,39,22,10,21,27,26,19,12,14,57,68,69]),([w6,w32,w45,w62,w76,w83],[1,3,11,4,5,6,17,2,73,49,47,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_G5x1_ok : K true s25_T s25_t 4 s25_D4 s25_G5x1 = true := rfl
noncomputable def s25_D5 : BTree StP := (BN (BL s25_G5x0) (BL s25_G5x1))
theorem s25_I5 : LevelNT true s25_T 5 s25_D5 := (LN (LL s25_B s25_W s25_I4 s25_G5x0_ok) (LL s25_B s25_W s25_I4 s25_G5x1_ok))
noncomputable def s25_G6x0 : List StP := [([w22,w45,w62,w76,w83],[4,16,3,1,2,5,9,14,13,15,51,48,52,0]),([w30,w45,w62,w76,w83],[4,2,3,36,1,9,5,14,46,18,15,51,54,56,53,57,0]),([w32,w39,w45,w62,w76,w83],[4,1,3,16,7,9,5,24,2,51,61,60,57,62,0]),([w5,w32,w45,w62,w76,w83],[4,1,3,5,16,2,17,9,15,24,51,57,66,65,62,0]),([w32,w42,w45,w62,w76,w83],[16,1,3,14,4,2,51,62,67,63,57,0]),([w32,w45,w62,w73,w76,w83],[1,2,3,25,6,5,16,15,17,7,71,62,70,72,51,57,0]),([w10,w32,w45,w62,w76,w83],[1,2,3,25,6,7,4,16,5,57,75,62,74,51,76,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_G6x0_ok : K true s25_T s25_t 5 s25_D5 s25_G6x0 = true := rfl
noncomputable def s25_D6 : BTree StP := (BL s25_G6x0)
theorem s25_I6 : LevelNT true s25_T 6 s25_D6 := (LL s25_B s25_W s25_I5 s25_G6x0_ok)
noncomputable def s25_G7x0 : List StP := [([w32,w45,w62,w76,w83],[1,2,6,7,25,3,5,11,4,59,47,62,58,51,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_G7x0_ok : K true s25_T s25_t 6 s25_D6 s25_G7x0 = true := rfl
noncomputable def s25_D7 : BTree StP := (BL s25_G7x0)
theorem s25_I7 : LevelNT true s25_T 7 s25_D7 := (LL s25_B s25_W s25_I6 s25_G7x0_ok)
theorem s25_L : LowN true s25_R s25_T 8 := lowSearchT s25_B s25_I7 0 rfl
def s26_T : Nat := 0xaadfffccaadfffcc
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,20,21),(1,0,2),(2,17,21),(3,0,8),(4,0,16)]
theorem s26_B : baseOK s26_T s26_R s26_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s26_slice : SliceN true s26_R s26_T (0x0000000033333333,6,[3,0,4,2]) := mkSlice (w := 0) s26_B s14_B s14_L rfl
theorem s26_L : LowN true s26_R s26_T 7 := lowProjected (k := 6) s26_B s26_slice (by decide)
def s27_T : Nat := 0xa8a8affca8a8affc
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,0,8),(4,2,18)]
theorem s27_B : baseOK s27_T s27_R s27_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_slice : SliceN true s27_R s27_T (0x0000000033333333,6,[0,2,3,4]) := mkSlice (w := 0) s27_B s7_B s7_L rfl
theorem s27_L : LowN true s27_R s27_T 7 := lowProjected (k := 6) s27_B s27_slice (by decide)
def s28_T : Nat := 0x03aa03aa03aa03aa
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
theorem s28_B : baseOK s28_T s28_R s28_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s28_slice : SliceN true s28_R s28_T (0x0000000000000f0f,3,[0,3,1]) := mkSlice (w := 0) s28_B s6_B s6_L rfl
theorem s28_L : LowN true s28_R s28_T 4 := lowProjected (k := 3) s28_B s28_slice (by decide)
def s29_T : Nat := 0x3e3e3e3e3e3e3e3e
def s29_R : List Nat := [0,1,2]
def s29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s29_B : baseOK s29_T s29_R s29_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s29_slice : SliceN true s29_R s29_T (0x0000000000000055,3,[1,2]) := mkSlice (w := 0) s29_B s0_B s0_L rfl
theorem s29_L : LowN true s29_R s29_T 4 := lowProjected (k := 3) s29_B s29_slice (by decide)
def s30_T : Nat := 0x08f008f008f008f0
def s30_R : List Nat := [0,1,2,3]
def s30_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
theorem s30_B : baseOK s30_T s30_R s30_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s30_slice : SliceN true s30_R s30_T (0x000000000000aaaa,4,[1,2,3]) := mkSlice (w := 1) s30_B s9_B s9_L rfl
theorem s30_L : LowN true s30_R s30_T 5 := lowProjected (k := 4) s30_B s30_slice (by decide)
def s31_T : Nat := 0x0389ff000389ff00
def s31_R : List Nat := [0,1,2,3,4]
def s31_E : List (Nat × Nat × Nat) := [(0,16,17),(1,16,18),(2,16,20),(3,0,8),(4,0,16)]
theorem s31_B : baseOK s31_T s31_R s31_E = true := rfl
def s31_Z : List SliceD := [(0x00000000aaaaaaaa,6,[1,2,3,4]),(0x0000000055555555,4,[3,1,2,4]),(0x0000000011111111,3,[3,4,2]),(0x00000000c0c0c0c0,4,[0,3,4]),(0x0000000000ff0000,4,[2,0,1]),(0x000000000f0f0f0f,6,[0,3,4,1]),(0x00000000f0f0f0f0,5,[0,1,3,4]),(0x00000000aaaa0000,4,[1,2,3]),(0x000000000c0c0c0c,4,[0,3,4]),(0x0000000033333333,4,[3,0,4,2])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s31_Y : ∀ q ∈ s31_Z, SliceN true s31_R s31_T q := by
  unfold s31_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 1) s31_B s22_B s22_L rfl,mkSlice (w := 0) s31_B s28_B s28_L rfl,mkSlice (w := 0) s31_B s6_B s6_L rfl,mkSlice (w := 6) s31_B s9_B s9_L rfl,phaseSlice (w := 16) (flip := true) s29_B s29_L rfl,mkSlice (w := 0) s31_B s16_B s16_L rfl,mkSlice (w := 4) s31_B s30_B s30_L rfl,mkSlice (w := 17) s31_B s21_B s21_L rfl,mkSlice (w := 2) s31_B s9_B s9_L rfl,mkSlice (w := 0) s31_B s19_B s19_L rfl,by simp⟩
def s31_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RL (0,[])) (RL (5,[(0,1,3)]))) (RN (RL (6,[(2,0,2)])) (RL (6,[])))) (RN (RN (RL (4,[(1,0,1)])) (RL (0,[(1,0,1),(0,4,3)]))) (RL (5,[(0,0,2)])))) (RN (RN (RN (RL (2,[])) (RL (0,[(0,0,3),(1,0,1)]))) (RN (RL (7,[])) (RL (0,[(0,0,3),(1,4,1)])))) (RN (RN (RL (4,[])) (RL (0,[(2,0,2)]))) (RL (8,[]))))) (RN (RN (RN (RN (RL (1,[])) (RL (9,[]))) (RN (RL (4,[(1,0,2)])) (RL (0,[(0,0,3)])))) (RN (RN (RL (5,[(2,0,1)])) (RL (5,[(0,2,3)]))) (RL (5,[])))) (RN (RN (RN (RL (3,[(2,0,1)])) (RL (5,[(3,2,3)]))) (RN (RL (0,[(1,0,1)])) (RL (0,[(3,1,3)])))) (RN (RN (RL (1,[(1,1,2)])) (RL (5,[(3,1,3)]))) (RL (0,[(2,0,2),(1,0,1)]))))))
def s31_t : Tabs := (28,32,s31_C.map (mkCut true s31_Z),(RN (RN (RN (RN (RN (RL (16,17)) (RL (10,27))) (RN (RL (25,29)) (RL (12,4)))) (RN (RN (RL (16,18)) (RL (9,27))) (RN (RL (10,2)) (RL (23,3))))) (RN (RN (RN (RL (10,26)) (RL (8,26))) (RN (RL (19,3)) (RL (12,30)))) (RN (RN (RL (19,27)) (RL (10,28))) (RN (RL (23,22)) (RL (25,17)))))) (RN (RN (RN (RN (RL (8,0)) (RL (23,21))) (RN (RL (16,20)) (RL (12,26)))) (RN (RN (RL (19,18)) (RL (10,4))) (RN (RL (19,21)) (RL (24,28))))) (RN (RN (RN (RL (12,28)) (RL (8,28))) (RN (RL (24,26)) (RL (19,17)))) (RN (RN (RL (16,0)) (RL (12,1))) (RN (RL (8,1)) (RL (25,27))))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s31_W : TabsP true s31_R s31_T s31_t := ⟨cutsGoodT s31_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s31_D4 : BTree StP := BL []
theorem s31_I4 : LevelNT true s31_T 4 s31_D4 := levelEmpty
noncomputable def s31_G5x0 : List StP := [([w4,w45,0xf0faf0faf0faf0fa,w76,w83],[3,5,11,28,2,1,24,4,36,37,34]),([w4,w45,w72,w76,w83],[11,1,6,13,2,8,16,3,5,42,35,41]),([w31,w45,w72,w76,w83],[1,6,2,7,4,14,10,9,3,8,17,5,42,40,45,44]),([w5,w32,w72,w76,w83],[1,6,3,11,32,2,8,5,13,22,42,48,50,49]),([w32,w42,w72,w76,w83],[1,6,2,7,23,8,5,3,42,51,50,52]),([w32,w45,0xfcfc0000fcfc0000,w76,w83],[1,6,2,7,8,42,53,47]),([w32,w42,0xfcfcf0f0fcfcf0f0,w76,w83],[1,6,2,7,4,8,5,26,42,59,54,50])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s31_G5x0_ok : K true s31_T s31_t 4 s31_D4 s31_G5x0 = true := rfl
noncomputable def s31_D5 : BTree StP := (BL s31_G5x0)
theorem s31_I5 : LevelNT true s31_T 5 s31_D5 := (LL s31_B s31_W s31_I4 s31_G5x0_ok)
noncomputable def s31_G6x0 : List StP := [([w4,w45,w62,w76,w83],[12,30,3,18,11,15,4,1,16,13,39,38,35,33,0]),([w31,w45,w62,w76,w83],[2,5,10,4,7,3,1,6,9,17,14,43,45,39,0]),([w32,w45,w72,w76,w83],[1,2,8,3,7,9,5,47,44,42,0]),([w5,w32,w45,w62,w76,w83],[9,1,15,3,11,12,2,4,13,39,50,55,56,57,0]),([w32,w42,w62,w76,w83],[9,12,2,4,15,7,1,14,19,39,58,54,47,0]),([w32,w42,w45,w62,w76,w83],[25,10,7,1,6,4,39,47,58,54,57,50,0]),([0x3333000033330000,w32,w62,w76,w83],[31,9,2,5,18,27,10,21,4,47,39]),([0x0f0f00000f0f0000,w32,w45,w76,w83],[9,12,2,20,29,1,39,60,57,47])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s31_G6x0_ok : K true s31_T s31_t 5 s31_D5 s31_G6x0 = true := rfl
noncomputable def s31_D6 : BTree StP := (BL s31_G6x0)
theorem s31_I6 : LevelNT true s31_T 6 s31_D6 := (LL s31_B s31_W s31_I5 s31_G6x0_ok)
noncomputable def s31_G7x0 : List StP := [([w32,w45,w62,w76,w83],[1,5,10,2,3,8,7,9,12,6,14,4,33,46,39,47,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s31_G7x0_ok : K true s31_T s31_t 6 s31_D6 s31_G7x0 = true := rfl
noncomputable def s31_D7 : BTree StP := (BL s31_G7x0)
theorem s31_I7 : LevelNT true s31_T 7 s31_D7 := (LL s31_B s31_W s31_I6 s31_G7x0_ok)
theorem s31_L : LowN true s31_R s31_T 8 := lowSearchT s31_B s31_I7 0 rfl
def s32_T : Nat := 0x0088f8000088f800
def s32_R : List Nat := [0,1,2,3,4]
def s32_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,8,12),(3,3,11),(4,3,19)]
theorem s32_B : baseOK s32_T s32_R s32_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s32_slice : SliceN true s32_R s32_T (0x00000000aaaaaaaa,6,[1,2,3,4]) := mkSlice (w := 1) s32_B s11_B s11_L rfl
theorem s32_L : LowN true s32_R s32_T 7 := lowProjected (k := 6) s32_B s32_slice (by decide)
def s33_T : Nat := 0x0189890001898900
def s33_R : List Nat := [0,1,2,3,4]
def s33_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,8,12),(3,0,8),(4,0,16)]
theorem s33_B : baseOK s33_T s33_R s33_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s33_slice : SliceN true s33_R s33_T (0x000000000f0f0f0f,7,[0,1,3,4]) := mkSlice (w := 0) s33_B s4_B s4_L rfl
theorem s33_L : LowN true s33_R s33_T 8 := lowProjected (k := 7) s33_B s33_slice (by decide)
def s34_T : Nat := 0x000f888a000f888a
def s34_R : List Nat := [0,1,2,3,4]
def s34_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,1,9),(4,0,16)]
theorem s34_B : baseOK s34_T s34_R s34_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s34_slice : SliceN true s34_R s34_T (0x0000000000ff00ff,4,[0,1,4,2]) := mkSlice (w := 0) s34_B s17_B s17_L rfl
theorem s34_L : LowN true s34_R s34_T 5 := lowProjected (k := 4) s34_B s34_slice (by decide)
def s35_T : Nat := 0xa888a88aa888a88a
def s35_R : List Nat := [0,1,2,3,4]
def s35_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,1,9),(4,1,17)]
theorem s35_B : baseOK s35_T s35_R s35_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s35_slice : SliceN true s35_R s35_T (0x000000000000ffff,5,[0,1,2,3]) := mkSlice (w := 0) s35_B s15_B s15_L rfl
theorem s35_L : LowN true s35_R s35_T 6 := lowProjected (k := 5) s35_B s35_slice (by decide)
def s36_T : Nat := 0x8082808280828082
def s36_R : List Nat := [0,1,2,3]
def s36_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,1,9)]
theorem s36_B : baseOK s36_T s36_R s36_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s36_slice : SliceN true s36_R s36_T (0x00000000000000ff,4,[0,1,2]) := mkSlice (w := 0) s36_B s2_B s2_L rfl
theorem s36_L : LowN true s36_R s36_T 5 := lowProjected (k := 4) s36_B s36_slice (by decide)
def s37_T : Nat := 0x003e003e003e003e
def s37_R : List Nat := [0,1,2,3]
def s37_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
theorem s37_B : baseOK s37_T s37_R s37_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s37_slice : SliceN true s37_R s37_T (0x00000000000000ff,4,[0,1,2]) := mkSlice (w := 0) s37_B s29_B s29_L rfl
theorem s37_L : LowN true s37_R s37_T 5 := lowProjected (k := 4) s37_B s37_slice (by decide)
def s38_T : Nat := 0xaffcaffcaffcaffc
def s38_R : List Nat := [0,1,2,3]
def s38_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,0,8)]
theorem s38_B : baseOK s38_T s38_R s38_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s38_slice : SliceN true s38_R s38_T (0x0000000000003333,4,[0,2,3]) := mkSlice (w := 0) s38_B s3_B s3_L rfl
theorem s38_L : LowN true s38_R s38_T 5 := lowProjected (k := 4) s38_B s38_slice (by decide)
def stop_T : Nat := 0x1cf00cc011f01110
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,0,8),(4,5,21),(5,4,36)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
def stop_Z : List SliceD := [(0x5555555555555555,9,[5,4,2,1,3]),(0x3333333333333333,7,[2,4,5,3,0]),(0x4444444444444444,6,[5,4,2,3]),(0xaaaaaaaa00000000,6,[1,4,2,3]),(0x0000444400000000,3,[2,3]),(0xffffffff00000000,8,[4,1,0,2,3]),(0xff00ff00ff00ff00,7,[2,0,4,1,5]),(0xf0f0f0f0f0f0f0f0,7,[3,0,1,5,4]),(0xffff0000ffff0000,8,[5,1,0,2,3]),(0x5050505050505050,6,[3,1,5,4]),(0x1111111111111111,4,[2,4,3,5]),(0xaaaaaaaaaaaaaaaa,7,[1,5,4,2,3]),(0x0000ffff0000ffff,8,[1,5,0,2,3]),(0xff00000000000000,4,[1,0,2]),(0x00000000ffff0000,4,[2,0,1,3]),(0x00000000ffffffff,5,[2,4,0,1,3]),(0x00ff00ff00ff00ff,6,[2,4,1,5,0]),(0x0000000033333333,4,[2,4,3,0]),(0x000000ff000000ff,5,[2,1,5,0]),(0x00000f0f00000f0f,5,[3,1,5,0]),(0x00000f0000000f00,4,[0,1,5]),(0x00f000f000f000f0,5,[0,1,5,4]),(0x0000f0f00000f0f0,5,[3,0,1,5]),(0x0000000033330000,3,[2,3,0]),(0xff00ff0000000000,5,[4,1,0,2]),(0x8888888888888888,6,[5,4,2,3]),(0xf0f0f0f000000000,4,[4,1,0,3]),(0x4444000000000000,3,[2,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_Y : ∀ q ∈ stop_Z, SliceN true stop_R stop_T q := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) stop_B s18_B s18_L rfl,mkSlice (w := 0) stop_B s20_B s20_L rfl,mkSlice (w := 2) stop_B s11_B s11_L rfl,mkSlice (w := 33) stop_B s11_B s11_L rfl,mkSlice (w := 34) stop_B s0_B s0_L rfl,mkSlice (w := 32) stop_B s25_B s25_L rfl,phaseSlice (w := 8) (flip := true) s26_B s26_L rfl,phaseSlice (w := 4) (flip := true) s27_B s27_L rfl,mkSlice (w := 16) stop_B s31_B s31_L rfl,phaseSlice (w := 4) (flip := true) s7_B s7_L rfl,mkSlice (w := 0) stop_B s12_B s12_L rfl,mkSlice (w := 1) stop_B s32_B s32_L rfl,mkSlice (w := 0) stop_B s33_B s33_L rfl,mkSlice (w := 56) stop_B s21_B s21_L rfl,mkSlice (w := 16) stop_B s28_B s28_L rfl,mkSlice (w := 0) stop_B s34_B s34_L rfl,mkSlice (w := 0) stop_B s35_B s35_L rfl,mkSlice (w := 0) stop_B s17_B s17_L rfl,mkSlice (w := 0) stop_B s36_B s36_L rfl,mkSlice (w := 0) stop_B s36_B s36_L rfl,phaseSlice (w := 8) (flip := true) s29_B s29_L rfl,phaseSlice (w := 4) (flip := true) s37_B s37_L rfl,phaseSlice (w := 4) (flip := true) s38_B s38_L rfl,mkSlice (w := 16) stop_B s6_B s6_L rfl,mkSlice (w := 40) stop_B s23_B s23_L rfl,mkSlice (w := 3) stop_B s11_B s11_L rfl,mkSlice (w := 36) stop_B s24_B s24_L rfl,mkSlice (w := 50) stop_B s0_B s0_L rfl,by simp⟩
def stop_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RN (RN (RL (0,[])) (RL (8,[(0,0,4)]))) (RN (RL (7,[(1,1,2),(2,5,0)])) (RL (12,[(3,0,1),(3,5,4)])))) (RN (RN (RL (5,[(2,3,4),(1,1,2)])) (RL (0,[(1,3,4),(0,5,2),(3,6,0)]))) (RL (1,[(0,0,2)])))) (RN (RN (RN (RL (0,[(2,0,3),(0,1,2)])) (RL (12,[(2,0,3)]))) (RN (RL (12,[(1,0,2),(1,3,4),(0,6,1)])) (RL (8,[(0,0,3),(1,3,4)])))) (RN (RN (RL (8,[(1,1,2),(2,5,3)])) (RL (0,[(0,0,3)]))) (RL (6,[]))))) (RN (RN (RN (RN (RL (3,[(1,2,3)])) (RL (25,[]))) (RN (RL (6,[(3,0,4),(1,1,3)])) (RL (12,[(0,3,4),(3,5,1)])))) (RN (RN (RL (20,[(1,0,1)])) (RL (5,[(2,1,4),(3,5,3)]))) (RL (8,[(2,0,3),(1,1,2)])))) (RN (RN (RN (RL (14,[(1,1,2)])) (RL (8,[(0,1,4),(3,5,0)]))) (RN (RL (0,[(0,1,2),(0,0,2)])) (RL (0,[(0,0,2),(1,5,3)])))) (RN (RN (RL (0,[(0,3,4),(1,2,4)])) (RL (8,[(1,3,4)]))) (RL (7,[(3,2,3)])))))) (RN (RN (RN (RN (RN (RL (3,[(0,2,3)])) (RL (5,[(1,1,3),(0,5,4)]))) (RN (RL (0,[(3,1,2),(0,2,4),(3,6,3)])) (RL (8,[(0,3,4),(3,5,0)])))) (RN (RN (RL (8,[(1,1,2)])) (RL (5,[(1,1,4),(0,5,3)]))) (RL (0,[(3,3,4),(2,0,2),(3,6,3)])))) (RN (RN (RN (RL (0,[(0,2,4),(0,5,3)])) (RL (8,[(3,1,3),(0,1,4)]))) (RN (RL (0,[(3,1,2),(2,2,4)])) (RL (12,[(3,3,4)])))) (RN (RN (RL (3,[(3,2,3),(2,2,3)])) (RL (5,[(0,3,4),(3,5,1)]))) (RL (15,[]))))) (RN (RN (RN (RN (RL (11,[(0,0,1)])) (RL (0,[(3,2,3),(3,5,4),(3,6,0)]))) (RN (RL (12,[(1,0,2),(1,3,4),(0,5,6)])) (RL (18,[(1,2,3)])))) (RN (RN (RL (8,[(1,1,2),(0,5,4)])) (RL (5,[(0,3,4),(2,1,4)]))) (RL (0,[(2,0,4),(3,5,2)])))) (RN (RN (RN (RL (0,[(1,2,4),(0,5,3)])) (RL (22,[]))) (RL (0,[(2,0,4),(0,1,2)]))) (RN (RN (RL (22,[(1,1,2)])) (RL (5,[(2,3,4)]))) (RL (12,[(3,0,4),(0,0,3)]))))))) (RN (RN (RN (RN (RN (RN (RL (1,[(0,0,3)])) (RL (8,[(1,1,3),(0,5,4)]))) (RN (RL (0,[(0,2,4),(1,5,3)])) (RL (6,[(3,3,4)])))) (RN (RN (RL (0,[(3,2,3)])) (RL (8,[(1,1,4)]))) (RL (1,[(3,0,2)])))) (RN (RN (RN (RL (0,[(3,1,2),(2,0,3)])) (RL (5,[(3,1,3)]))) (RN (RL (8,[(1,1,2),(2,3,4),(3,6,0)])) (RL (12,[(2,3,4),(2,1,3)])))) (RN (RN (RL (0,[(2,2,4),(3,5,3)])) (RL (8,[(0,0,1),(1,5,2)]))) (RL (5,[]))))) (RN (RN (RN (RN (RL (10,[])) (RL (12,[(2,0,3),(1,5,2)]))) (RN (RL (0,[(3,1,2),(3,2,4)])) (RL (6,[(2,0,2),(3,0,4)])))) (RN (RN (RL (0,[(1,2,4)])) (RL (8,[(2,1,4)]))) (RL (1,[(2,2,3)])))) (RN (RN (RN (RL (2,[(0,1,2)])) (RL (5,[(0,1,4),(0,0,3)]))) (RN (RL (12,[(2,1,4),(1,0,2),(3,5,6)])) (RL (12,[(2,1,3),(3,5,4)])))) (RN (RN (RL (0,[(0,3,4),(0,1,2)])) (RL (8,[(1,3,4),(0,5,0)]))) (RL (14,[])))))) (RN (RN (RN (RN (RN (RL (1,[(0,0,1)])) (RL (12,[(1,0,3),(0,5,1)]))) (RN (RL (0,[(0,2,4),(3,5,0),(3,6,3)])) (RL (0,[(0,2,4),(3,5,0)])))) (RN (RN (RL (18,[(1,1,3)])) (RL (8,[(2,0,3),(1,1,4)]))) (RL (1,[(3,0,2),(3,5,3)])))) (RN (RN (RN (RL (12,[(3,0,1),(1,0,2)])) (RL (8,[(0,1,4),(1,5,2)]))) (RN (RL (0,[(3,2,4),(3,5,0)])) (RL (8,[(2,0,4),(1,5,2)])))) (RN (RN (RL (6,[(1,1,3),(1,5,2)])) (RL (7,[(0,2,3)]))) (RL (5,[(0,1,3),(0,0,3)]))))) (RN (RN (RN (RN (RL (12,[(0,0,1),(1,0,2)])) (RL (0,[(3,2,3),(3,5,0)]))) (RN (RL (6,[(1,1,3),(0,0,4)])) (RL (12,[(1,3,4),(0,5,0)])))) (RN (RN (RL (6,[(2,0,2),(1,1,3)])) (RL (12,[(3,0,4)]))) (RL (12,[(0,0,3),(1,5,2)])))) (RN (RN (RN (RL (0,[(0,0,3),(1,2,4)])) (RL (19,[(0,0,1)]))) (RL (8,[(2,0,4),(1,1,2)]))) (RN (RN (RL (0,[(3,1,2),(2,3,4)])) (RL (5,[(3,3,4)]))) (RL (8,[(0,1,3)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (2,[])) (RL (8,[(0,1,3),(0,0,4)]))) (RN (RL (8,[(1,1,2),(2,5,4)])) (RL (5,[(0,3,4),(1,5,1)])))) (RN (RN (RL (5,[(3,3,4),(1,1,2)])) (RL (6,[(3,0,4)]))) (RL (0,[(0,0,2),(3,5,4)])))) (RN (RN (RN (RL (0,[(3,1,2),(0,0,3)])) (RL (0,[(2,0,4),(3,2,3),(1,5,6)]))) (RN (RL (8,[(2,3,4),(1,1,2),(3,5,6)])) (RL (8,[(2,3,4),(3,5,0)])))) (RN (RN (RL (0,[(1,2,3)])) (RL (7,[(0,2,3),(1,5,1)]))) (RL (8,[]))))) (RN (RN (RN (RN (RL (0,[(2,0,3),(1,2,4),(0,6,3)])) (RL (12,[(2,1,4)]))) (RN (RL (0,[(2,2,4),(0,1,2)])) (RL (0,[(3,1,2),(0,2,4),(3,6,0)])))) (RN (RN (RL (0,[(3,3,4)])) (RL (0,[(0,1,2),(2,3,4),(3,6,0)]))) (RL (1,[(0,2,3)])))) (RN (RN (RN (RL (6,[(3,0,4),(3,3,4),(1,1,3)])) (RL (0,[(0,1,2),(0,3,4),(3,6,0)]))) (RN (RL (12,[(1,0,2),(0,1,4)])) (RL (8,[(2,0,3),(1,5,2)])))) (RN (RN (RL (5,[(1,1,2),(0,5,4)])) (RL (5,[(1,3,4)]))) (RL (6,[(2,0,2)])))))) (RN (RN (RN (RN (RN (RL (7,[(0,2,3),(1,1,2)])) (RL (5,[(1,1,3)]))) (RN (RL (0,[(0,0,4),(0,5,2)])) (RL (5,[(1,3,4),(0,5,1)])))) (RN (RN (RL (17,[])) (RL (12,[(2,1,3)]))) (RL (12,[(2,1,3),(1,0,2),(3,5,6)])))) (RN (RN (RN (RL (5,[(1,1,2),(0,3,4),(1,6,1)])) (RL (8,[(3,1,3),(0,0,4)]))) (RN (RL (0,[(2,2,4),(2,0,2)])) (RL (25,[(0,1,2)])))) (RN (RN (RL (2,[(1,1,3)])) (RL (5,[(0,3,4)]))) (RL (8,[(0,1,3),(3,5,0)]))))) (RN (RN (RN (RN (RL (3,[(2,2,3)])) (RL (6,[(3,0,3)]))) (RN (RL (11,[(1,3,4)])) (RL (12,[(1,3,4),(2,5,2)])))) (RN (RN (RL (6,[(1,1,3),(0,0,2)])) (RL (8,[(2,1,4),(2,0,3)]))) (RL (11,[])))) (RN (RN (RN (RL (5,[(1,1,2),(1,3,4),(0,6,1)])) (RL (0,[(0,3,4),(0,0,2)]))) (RL (0,[(3,1,2),(0,0,2)]))) (RN (RN (RL (3,[(3,1,2),(1,4,3)])) (RL (12,[(2,3,4)]))) (RL (18,[]))))))) (RN (RN (RN (RN (RN (RN (RL (5,[(1,1,2),(0,3,4),(3,6,1)])) (RL (25,[(2,0,3)]))) (RN (RL (11,[(0,3,4),(3,5,0)])) (RL (8,[(2,0,1)])))) (RN (RN (RL (16,[(1,2,4)])) (RL (5,[(1,1,4)]))) (RL (2,[(2,0,2)])))) (RN (RN (RN (RL (5,[(1,1,2)])) (RL (8,[(0,1,4)]))) (RN (RL (8,[(2,3,4),(1,1,2)])) (RL (8,[(3,3,4),(3,5,0)])))) (RN (RN (RL (1,[(0,3,4),(3,5,0)])) (RL (0,[(0,0,3),(3,5,2)]))) (RL (0,[(0,2,3),(3,5,0)]))))) (RN (RN (RN (RN (RL (1,[(1,0,3),(0,5,2)])) (RL (12,[(2,0,3),(3,5,4)]))) (RN (RL (12,[(1,0,2),(1,3,4)])) (RL (16,[(1,3,4)])))) (RN (RN (RL (21,[(1,0,1)])) (RL (0,[(2,3,4),(2,0,2),(1,5,6)]))) (RL (2,[(2,0,3)])))) (RN (RN (RN (RL (2,[(3,1,2)])) (RL (5,[(3,0,3),(0,1,4)]))) (RN (RL (0,[(3,1,2),(2,0,4),(3,6,3)])) (RL (6,[(2,0,4)])))) (RN (RN (RL (0,[(0,3,4),(0,1,2),(1,5,6)])) (RL (0,[(2,2,4),(0,0,3)]))) (RL (8,[(3,1,4)])))))) (RN (RN (RN (RN (RN (RL (1,[(2,0,1)])) (RL (12,[(1,0,3)]))) (RN (RL (0,[(0,1,2)])) (RL (6,[(3,0,4),(1,5,1)])))) (RN (RN (RL (7,[(1,1,2),(0,5,0)])) (RL (8,[(2,1,4),(1,5,2)]))) (RL (0,[(2,0,2)])))) (RN (RN (RN (RL (5,[(1,1,2),(0,3,4)])) (RL (0,[(1,0,2),(0,3,4),(3,6,0)]))) (RN (RL (8,[(3,3,4),(1,1,2)])) (RL (5,[(3,0,3),(3,2,4)])))) (RN (RN (RL (2,[(2,1,3)])) (RL (7,[(0,2,3),(1,5,4)]))) (RL (6,[(0,0,2)]))))) (RN (RN (RN (RN (RL (1,[(3,0,3)])) (RL (12,[(2,0,3),(3,5,1)]))) (RN (RL (11,[(1,3,4),(0,5,1),(0,0,6)])) (RL (12,[(1,3,4),(2,5,0)])))) (RN (RN (RL (1,[(3,0,4),(3,5,3)])) (RL (5,[(3,1,4)]))) (RL (8,[(0,1,3),(1,5,2)])))) (RN (RN (RN (RL (2,[(1,2,3),(0,4,0)])) (RL (6,[(0,0,4)]))) (RL (5,[(3,0,3),(1,1,2),(0,6,4)]))) (RN (RN (RL (0,[(2,3,4),(3,5,2)])) (RL (0,[(3,1,2),(0,0,3),(1,5,6)]))) (RL (0,[(0,2,3),(0,0,4)]))))))))) (RN (RN (RN (RN (RN (RN (RN (RN (RL (1,[])) (RL (12,[(0,1,4)]))) (RN (RL (12,[(1,0,2),(2,5,4)])) (RL (0,[(0,1,2),(2,0,3),(1,6,2)])))) (RN (RN (RL (2,[(3,2,3)])) (RL (25,[(2,0,2)]))) (RL (2,[(0,0,2)])))) (RN (RN (RN (RL (3,[(0,1,2)])) (RL (8,[(2,1,3)]))) (RN (RL (8,[(1,1,2),(1,3,4),(0,6,0)])) (RL (0,[(1,2,4),(0,5,0),(0,3,6)])))) (RN (RN (RL (0,[(2,3,4)])) (RL (6,[(0,3,4),(1,5,1)]))) (RL (16,[]))))) (RN (RN (RN (RN (RL (9,[(2,1,2)])) (RL (6,[(1,0,3)]))) (RN (RL (0,[(0,2,4),(0,1,2)])) (RL (5,[(0,3,4),(0,0,3)])))) (RN (RN (RL (0,[(1,3,4)])) (RL (0,[(2,3,4),(3,5,0)]))) (RL (0,[(0,0,4)])))) (RN (RN (RN (RL (15,[(1,2,3)])) (RL (12,[(0,0,4),(3,5,1)]))) (RN (RL (0,[(0,1,2),(0,0,4)])) (RL (12,[(2,1,3),(1,5,2)])))) (RN (RN (RL (8,[(1,3,4),(1,1,2),(0,6,4)])) (RL (12,[(1,3,4)]))) (RL (16,[(2,0,1)])))))) (RN (RN (RN (RN (RN (RL (6,[(0,3,4),(1,1,3)])) (RL (7,[(3,0,3)]))) (RN (RL (8,[(1,1,2),(0,3,4)])) (RL (6,[(3,0,4),(3,3,4)])))) (RN (RN (RL (12,[(1,0,2)])) (RL (8,[(2,0,3),(1,1,4),(3,5,6)]))) (RL (8,[(2,0,3),(1,1,2),(3,5,6)])))) (RN (RN (RN (RL (0,[(0,2,4),(3,5,3)])) (RL (8,[(3,1,3)]))) (RN (RL (0,[(2,2,4),(0,0,2)])) (RL (12,[(2,1,4),(1,5,2)])))) (RN (RN (RL (0,[(0,3,4),(1,5,1)])) (RL (8,[(0,3,4)]))) (RL (5,[(2,1,4),(0,5,3)]))))) (RN (RN (RN (RN (RL (1,[(2,0,3)])) (RL (5,[(2,1,3),(3,5,4)]))) (RN (RL (0,[(1,0,3),(1,2,4),(0,6,3)])) (RL (19,[(1,2,3)])))) (RN (RN (RL (0,[(0,2,3),(0,1,2)])) (RL (8,[(2,1,4),(2,0,3),(3,6,4)]))) (RL (0,[(2,0,4)])))) (RN (RN (RN (RL (1,[(1,0,3),(2,5,2)])) (RL (6,[(2,0,2),(1,5,3)]))) (RL (0,[(3,1,2),(2,0,4)]))) (RN (RN (RL (0,[(3,1,2),(0,3,4),(1,5,6)])) (RL (8,[(2,3,4)]))) (RL (8,[(3,1,4),(0,1,3)]))))))) (RN (RN (RN (RN (RN (RN (RL (4,[])) (RL (0,[(1,2,3),(0,5,4),(3,6,0)]))) (RN (RL (11,[(0,3,4),(1,5,0)])) (RL (12,[(3,0,1)])))) (RN (RN (RL (7,[(1,1,2)])) (RL (13,[]))) (RL (1,[(3,0,2),(3,5,4)])))) (RN (RN (RN (RL (3,[(3,1,2)])) (RL (27,[]))) (RN (RL (0,[(2,2,4)])) (RL (8,[(2,3,4),(2,0,3)])))) (RN (RN (RL (11,[(2,3,4)])) (RL (11,[(3,3,4)]))) (RL (20,[]))))) (RN (RN (RN (RN (RL (0,[(3,0,3),(1,2,4),(0,6,0)])) (RL (8,[(2,1,3),(1,5,2)]))) (RN (RL (8,[(1,1,2),(1,3,4)])) (RL (5,[(3,0,3),(0,3,4)])))) (RN (RN (RL (0,[(0,2,3),(3,5,4)])) (RL (5,[(2,1,4)]))) (RL (1,[(2,2,3),(3,5,4)])))) (RN (RN (RN (RL (5,[(1,1,2),(0,0,3)])) (RL (7,[(0,0,2),(3,5,3)]))) (RN (RL (5,[(0,0,3),(1,1,2),(0,6,4)])) (RL (8,[(2,0,3),(3,5,4)])))) (RN (RN (RL (0,[(2,3,4),(0,1,2)])) (RL (12,[(1,3,4),(0,5,1)]))) (RL (7,[])))))) (RN (RN (RN (RN (RN (RL (7,[(1,1,2),(0,2,3),(1,6,4)])) (RL (8,[(1,1,3),(0,5,0)]))) (RN (RL (5,[(0,3,4),(1,1,2),(0,5,6)])) (RL (5,[(0,3,4),(2,5,2)])))) (RN (RN (RL (19,[(1,1,3)])) (RL (12,[(2,0,4),(1,5,2)]))) (RL (8,[(1,1,2),(2,0,3),(3,6,4)])))) (RN (RN (RN (RL (8,[(2,0,1),(1,1,2)])) (RL (0,[(0,3,4),(3,5,0)]))) (RN (RL (0,[(3,2,4)])) (RL (25,[(3,1,2)])))) (RN (RN (RL (12,[(1,0,2),(0,5,4)])) (RL (8,[(0,0,1)]))) (RL (16,[(0,0,1)]))))) (RN (RN (RN (RN (RL (13,[(1,0,1)])) (RL (5,[(2,1,3)]))) (RN (RL (0,[(1,2,4),(0,5,0)])) (RL (8,[(1,3,4),(0,5,1)])))) (RN (RN (RL (0,[(3,2,3),(3,5,4)])) (RL (19,[(2,0,1)]))) (RL (11,[(0,2,3)])))) (RN (RN (RN (RL (5,[(1,1,2),(1,3,4)])) (RL (8,[(0,0,3)]))) (RL (8,[(2,0,4),(1,1,2),(3,5,6)]))) (RN (RN (RL (0,[(3,1,2),(0,3,4)])) (RL (8,[(3,3,4)]))) (RL (5,[(3,0,3)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (3,[])) (RL (12,[(1,0,3),(0,5,4)]))) (RN (RL (0,[(0,2,4)])) (RL (0,[(0,2,4),(2,0,3),(1,6,4)])))) (RN (RN (RL (0,[(0,2,3)])) (RL (12,[(1,0,4)]))) (RL (0,[(0,0,2),(0,0,4)])))) (RN (RN (RN (RL (0,[(0,0,3),(0,1,2)])) (RL (0,[(2,2,3),(3,5,0)]))) (RN (RL (0,[(2,2,4),(3,5,0)])) (RL (5,[(2,3,4),(0,0,3)])))) (RN (RN (RL (0,[(2,2,3)])) (RL (12,[(0,0,1),(1,5,2)]))) (RL (12,[]))))) (RN (RN (RN (RN (RL (5,[(1,1,2),(1,3,4),(0,5,6)])) (RL (8,[(2,0,4)]))) (RN (RL (0,[(3,1,2),(0,2,4)])) (RL (6,[(3,0,4),(0,0,2)])))) (RN (RN (RL (0,[(3,2,4),(3,5,3)])) (RL (12,[(2,0,4)]))) (RL (2,[(0,0,3)])))) (RN (RN (RN (RL (0,[(2,0,3),(0,2,4),(1,6,0)])) (RL (0,[(3,1,2),(0,3,4),(3,6,0)]))) (RN (RL (0,[(3,1,2),(0,0,4)])) (RL (5,[(3,2,3)])))) (RN (RN (RL (8,[(3,3,4),(1,1,2),(0,6,4)])) (RL (0,[(0,0,3),(1,2,4),(0,6,0)]))) (RL (5,[(3,0,3),(0,1,3)])))))) (RN (RN (RN (RN (RN (RL (8,[(0,0,1),(1,1,2)])) (RL (26,[]))) (RN (RL (0,[(0,0,4),(3,5,2)])) (RL (7,[(2,0,3)])))) (RN (RN (RL (0,[(0,2,4),(0,5,3),(3,6,0)])) (RL (8,[(2,0,3)]))) (RL (0,[(2,0,2),(3,5,4)])))) (RN (RN (RN (RL (6,[(3,3,4),(1,1,3)])) (RL (12,[(0,0,4),(1,5,2)]))) (RN (RL (8,[(2,3,4),(2,0,3),(1,1,2)])) (RL (5,[(3,2,4),(0,0,3)])))) (RN (RN (RL (3,[(1,1,3)])) (RL (6,[(0,3,4)]))) (RL (0,[(0,1,2),(0,2,3),(3,6,0)]))))) (RN (RN (RN (RN (RL (0,[(0,0,3),(0,2,4)])) (RL (1,[(1,2,3)]))) (RN (RL (0,[(0,0,2),(1,2,4)])) (RL (8,[(1,3,4),(2,5,2)])))) (RN (RN (RL (0,[(3,1,2),(0,2,3)])) (RL (6,[(0,0,3),(0,0,2)]))) (RL (19,[])))) (RN (RN (RN (RL (2,[(1,2,3)])) (RL (0,[(0,3,4),(0,0,2),(1,5,6)]))) (RL (8,[(1,1,2),(0,0,4)]))) (RN (RN (RL (0,[(3,1,2)])) (RL (0,[(3,2,4),(0,0,3)]))) (RL (5,[(0,0,3)]))))))) (RN (RN (RN (RN (RN (RN (RL (0,[(2,0,3),(0,2,4)])) (RL (5,[(2,1,3),(0,5,4)]))) (RN (RL (0,[(0,1,2),(0,2,4),(3,6,3)])) (RL (25,[(0,2,3),(3,4,0)])))) (RN (RN (RL (0,[(0,3,4),(3,5,2)])) (RL (7,[(1,0,2)]))) (RL (5,[(1,1,2),(0,5,3)])))) (RN (RN (RN (RL (2,[(0,2,3)])) (RL (12,[(3,0,3),(0,0,4)]))) (RN (RL (1,[(2,0,3),(0,0,1)])) (RL (12,[(3,3,4),(3,5,1)])))) (RN (RN (RL (0,[(3,2,4),(0,3,4),(3,6,2)])) (RL (0,[(0,0,3),(3,5,4)]))) (RL (5,[(0,1,3)]))))) (RN (RN (RN (RN (RL (7,[(3,2,3),(1,1,2)])) (RL (8,[(2,1,3),(3,5,4)]))) (RN (RL (8,[(1,1,2),(1,3,4),(0,5,6)])) (RL (25,[(0,2,3)])))) (RN (RN (RL (0,[(0,3,4)])) (RL (7,[(3,0,2)]))) (RL (0,[(2,2,3),(2,0,4),(3,6,3)])))) (RN (RN (RN (RL (5,[(3,0,3),(1,1,2)])) (RL (12,[(0,0,4)]))) (RN (RL (12,[(1,0,2),(2,1,4)])) (RL (5,[(3,2,4)])))) (RN (RN (RL (3,[(0,1,2),(1,4,3)])) (RL (12,[(0,0,1)]))) (RL (21,[])))))) (RN (RN (RN (RN (RN (RL (1,[(1,0,3)])) (RL (8,[(1,1,3)]))) (RN (RL (23,[])) (RL (0,[(0,1,2),(0,2,4),(3,6,0)])))) (RN (RN (RL (6,[(1,1,3)])) (RL (0,[(2,3,4),(3,5,2),(3,6,0)]))) (RL (12,[(2,1,3),(1,0,2)])))) (RN (RN (RN (RL (2,[(0,2,3),(3,4,0)])) (RL (5,[(0,1,4)]))) (RN (RL (12,[(3,3,4),(1,0,2)])) (RL (0,[(0,0,2),(3,5,3)])))) (RN (RN (RL (3,[(2,1,3)])) (RL (12,[(0,3,4)]))) (RL (0,[(3,1,2),(0,2,3),(3,6,0)]))))) (RN (RN (RN (RN (RL (3,[(3,2,3)])) (RL (8,[(2,1,3),(3,5,0)]))) (RN (RL (24,[(1,1,2)])) (RL (8,[(1,3,4),(2,5,1)])))) (RN (RN (RL (12,[(1,0,2),(2,5,3)])) (RL (8,[(3,1,4),(0,0,3)]))) (RL (11,[(3,2,3)])))) (RN (RN (RN (RL (2,[(2,2,3)])) (RL (8,[(0,1,4),(0,0,3)]))) (RL (0,[(0,0,2)]))) (RN (RN (RL (11,[(0,3,4)])) (RL (5,[(3,0,3),(1,5,1)]))) (RL (24,[]))))))))))
def stop_t : Tabs := (440,142,stop_C.map (mkCut true stop_Z),(RN (RN (RN (RN (RN (RN (RN (RN (RL (8,0)) (RL (38,32))) (RL (60,40))) (RN (RL (38,36)) (RL (23,30)))) (RN (RN (RL (8,10)) (RL (22,17))) (RN (RL (28,30)) (RL (20,5))))) (RN (RN (RN (RN (RL (60,61)) (RL (43,34))) (RL (21,1))) (RN (RL (24,25)) (RL (52,56)))) (RN (RN (RL (22,18)) (RL (58,50))) (RN (RL (22,2)) (RL (22,19)))))) (RN (RN (RN (RN (RN (RL (21,5)) (RL (42,26))) (RL (12,46))) (RN (RL (12,13)) (RL (42,11)))) (RN (RN (RL (38,46)) (RL (38,33))) (RN (RL (43,35)) (RL (22,1))))) (RN (RN (RN (RN (RL (42,46)) (RL (54,50))) (RL (60,48))) (RN (RL (60,29)) (RL (8,1)))) (RN (RN (RL (39,37)) (RL (12,9))) (RN (RL (8,2)) (RL (24,9))))))) (RN (RN (RN (RN (RN (RN (RL (4,5)) (RL (39,46))) (RL (23,31))) (RN (RL (21,25)) (RL (38,14)))) (RN (RN (RL (52,36)) (RL (23,19))) (RN (RL (21,6)) (RL (21,18))))) (RN (RN (RN (RN (RL (21,29)) (RL (52,61))) (RL (42,47))) (RN (RL (43,41)) (RL (60,46)))) (RN (RN (RL (38,34)) (RL (4,44))) (RN (RL (58,25)) (RL (23,17)))))) (RN (RN (RN (RN (RN (RL (4,36)) (RL (43,3))) (RL (8,16))) (RN (RL (38,5)) (RL (43,46)))) (RN (RN (RL (22,30)) (RL (42,45))) (RN (RL (42,40)) (RL (22,14))))) (RN (RN (RN (RL (20,0)) (RL (4,13))) (RN (RL (20,6)) (RL (8,32)))) (RN (RN (RL (24,26)) (RL (12,40))) (RN (RL (60,30)) (RL (28,14)))))))) (RN (RN (RN (RN (RN (RN (RN (RL (4,0)) (RL (38,45))) (RL (60,62))) (RN (RL (42,10)) (RL (28,0)))) (RN (RN (RL (42,41)) (RL (22,29))) (RN (RL (43,11)) (RL (21,16))))) (RN (RN (RN (RN (RL (22,6)) (RL (43,62))) (RL (38,2))) (RN (RL (38,7)) (RL (58,62)))) (RN (RN (RL (60,56)) (RL (4,32))) (RN (RL (42,9)) (RL (22,26)))))) (RN (RN (RN (RN (RN (RL (8,9)) (RL (42,50))) (RL (39,35))) (RN (RL (12,14)) (RL (42,32)))) (RN (RN (RL (12,44)) (RL (39,5))) (RN (RL (28,29)) (RL (22,5))))) (RN (RN (RN (RN (RL (8,40)) (RL (58,56))) (RL (4,2))) (RN (RL (12,0)) (RL (8,25)))) (RN (RN (RL (58,57)) (RL (12,36))) (RN (RL (52,32)) (RL (28,13))))))) (RN (RN (RN (RN (RN (RN (RL (60,44)) (RL (42,25))) (RL (12,29))) (RN (RL (53,61)) (RL (38,47)))) (RN (RN (RL (24,56)) (RL (38,1))) (RN (RL (20,16)) (RL (21,30))))) (RN (RN (RN (RN (RL (38,37)) (RL (54,34))) (RL (60,36))) (RN (RL (52,48)) (RL (4,1)))) (RN (RN (RL (21,17)) (RL (8,44))) (RN (RL (4,14)) (RL (23,18)))))) (RN (RN (RN (RN (RN (RL (4,6)) (RL (43,33))) (RL (20,36))) (RN (RL (42,62)) (RL (52,44)))) (RN (RN (RL (42,34)) (RL (43,47))) (RN (RL (58,26)) (RL (22,16))))) (RN (RN (RN (RL (38,6)) (RL (8,14))) (RN (RL (24,16)) (RL (12,5)))) (RN (RN (RL (39,7)) (RL (22,31))) (RN (RL (21,9)) (RL (38,13))))))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_W : TabsP true stop_R stop_T stop_t := ⟨cutsGoodT stop_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def stop_D3 : BTree StP := BL []
theorem stop_I3 : LevelNT true stop_T 3 stop_D3 := levelEmpty
noncomputable def stop_G4x0 : List StP := [([w26,w46,w60,w62,w76],[3,7,1,11,14,5,6,45,72,68,15])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G4x0_ok : K true stop_T stop_t 3 stop_D3 stop_G4x0 = true := rfl
noncomputable def stop_D4 : BTree StP := (BL stop_G4x0)
theorem stop_I4 : LevelNT true stop_T 4 stop_D4 := (LL stop_B stop_W stop_I3 stop_G4x0_ok)
noncomputable def stop_G5x0 : List StP := [([w26,w46,w62,w76,w83],[3,2,7,1,20,6,11,5,28,26,4,45,191,163,0]),([w26,w46,w57,w62,w76,w83],[3,7,5,4,22,2,37,45,14,6,26,11,35,1,15]),([w46,w62,w70,w76,w83,w85],[2,6,7,1,82,5,37,22,110,16,115,81,15,14,51,118,72])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x0_ok : K true stop_T stop_t 4 stop_D4 stop_G5x0 = true := rfl
noncomputable def stop_G5x1 : List StP := [([w55,w57,w62,w71,w76,w85],[3,7,5,4,37,2,22,6,45,13,11,15,1,14,156]),([w8,w55,w62,w71,w76,w85],[6,18,5,14,3,7,2,11,68,45,1,13,46]),([w55,w60,w62,w66,w76,w85],[3,39,1,36,18,2,5,19,22,6,37,15,85,84]),([w2,w55,w62,w66,w76,w85],[6,12,1,22,58,3,18,2,5,76,37,39,64,15]),([w20,w26,w55,w60,w62,w76],[22,3,39,1,11,12,19,5,2,84,128,92,6,15,0]),([w45,w46,w60,w62,w76,w85],[3,1,7,33,11,5,2,27,51,82,68,6,16,15,72,111,285,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x1_ok : K true stop_T stop_t 4 stop_D4 stop_G5x1 = true := rfl
noncomputable def stop_D5 : BTree StP := (BN (BL stop_G5x0) (BL stop_G5x1))
theorem stop_I5 : LevelNT true stop_T 5 stop_D5 := (LN (LL stop_B stop_W stop_I4 stop_G5x0_ok) (LL stop_B stop_W stop_I4 stop_G5x1_ok))
noncomputable def stop_G6x0 : List StP := [([w44,w55,w62,w76,w81,w83],[2,1,7,5,13,21,18,6,4,9,20,12,30,52,3,11,33,39,165,167,153,164,166]),([w20,w55,w62,w70,w76,w83,w85],[3,2,12,1,5,27,24,19,22,7,8,45,35,15,51,71,192,276,0]),([0x111f111f00000000,w45,w53,w62,w76,w83,w85],[12,2,1,5,19,44,3,16,18,6,9,8,51,35,71,99,163,296,222,297]),([w40,w55,w62,w76,w81,w83],[2,1,5,13,21,6,7,4,18,9,20,12,30,52,3,11,33,39,165,301,153,160,166]),([w25,w55,w62,w76,w81,w83],[19,2,1,26,36,3,39,59,9,12,30,5,4,7,6,205,166,165]),([w45,w54,w62,w76,w81,w83],[3,8,2,1,7,5,13,21,4,31,9,12,20,42,25,23,10,6,300,497]),([w45,0xeeeaeeeaaaaaaaaa,w62,w76,w81,w83],[3,8,2,1,7,5,13,21,4,31,9,12,20,42,25,23,10,6,300,497])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x0_ok : K true stop_T stop_t 5 stop_D5 stop_G6x0 = true := rfl
noncomputable def stop_G6x1 : List StP := [([w55,w62,w66,w76,w83,w85],[2,6,12,1,36,19,22,9,26,59,5,30,28,3,39,4,149,183,0]),([w55,w57,w62,w66,w76,w83,w85],[3,39,5,4,22,37,2,18,12,6,26,36,35,1,15,84,185]),([w20,w26,w55,w62,w76,w83],[27,24,22,3,30,39,6,5,59,11,12,2,1,4,191,193,190,0]),([w20,w26,w55,w57,w62,w76,w83],[22,3,5,12,39,4,2,37,58,132,18,6,11,35,1,15,194,193,0]),([w26,w53,w62,w76,w83,w85],[3,2,1,36,5,9,4,44,12,39,30,59,13,6,163,166]),([w55,w57,w62,w65,w76,w83,w85],[3,5,9,4,2,12,39,18,58,6,26,11,35,1,15,7,149,192])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x1_ok : K true stop_T stop_t 5 stop_D5 stop_G6x1 = true := rfl
noncomputable def stop_G6x2 : List StP := [([w26,w55,w62,w76,w81,w83],[19,2,1,26,36,3,39,59,9,12,30,5,4,7,6,205,166,165]),([0x1fff1fff00000000,w45,w55,w62,w76,w83],[20,26,16,30,41,27,1,5,11,3,12,19,8,219,217,218,220]),([w45,w46,w62,w76,w83,w85],[24,5,33,23,25,142,4,26,3,2,7,6,286,284,283,0]),([w45,w46,w57,w62,w76,w83,w85],[3,33,5,7,4,2,24,37,22,81,1,51,6,16,26,11,35,15,14,274,217,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x2_ok : K true stop_T stop_t 5 stop_D5 stop_G6x2 = true := rfl
noncomputable def stop_G6x3 : List StP := [([w55,w57,w62,w69,w76,w83,w85],[3,7,5,4,37,2,22,27,1,24,45,87,130,35,15,149]),([w44,w53,w62,w76,w83,w85],[13,21,5,52,7,20,3,12,4,1,30,9,11,33,39,6,163,153,161]),([w41,w55,w62,w76,w83,w85],[19,44,39,59,9,18,3,36,13,5,21,11,30,4,7,202,166,200,201]),([w17,w21,w45,w55,w83,w85],[48,5,7,12,30,16,2,24,25,41,35,8,10,220,247,221,246]),([w55,w57,w62,w68,w76,w83,w85],[3,5,9,4,2,12,7,1,14,6,87,11,85,35,15,24,22,185,192]),([w45,w48,w62,w76,0xffe0ffe0ffeeffee,w83,w85],[12,2,5,7,26,6,11,16,19,21,17,81,51,93,109,3,1,340,343]),([w45,w51,w62,0xfef0fef0fefefefe,w76,w83,w85],[18,1,5,7,11,14,3,28,13,8,116,51,58,108,6,68,16,2,72,356,358,323,332]),([w45,0xeee0eee0aaa0aaa0,w62,w76,w83,w85],[3,8,2,1,5,7,13,21,4,31,9,12,20,42,25,23,10,6,143,497])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x3_ok : K true stop_T stop_t 5 stop_D5 stop_G6x3 = true := rfl
noncomputable def stop_G6x4 : List StP := [([w45,w55,w62,0xfef0ee00fef0ee00,w76,w85],[2,1,13,18,12,7,34,4,119,3,10,126,8,262,229,261]),([w45,0xee00fef0ee00fef0,w55,w62,w76,w85],[15,1,14,16,13,21,4,10,12,18,8,3,37,265,263,264])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x4_ok : K true stop_T stop_t 5 stop_D5 stop_G6x4 = true := rfl
noncomputable def stop_G6x5 : List StP := [([w55,w62,w71,w76,w85],[2,1,6,19,7,11,107,18,13,14,3,5,148,156,0]),([w2,w26,w55,w57,w62,w76,w85],[6,5,4,9,12,39,18,58,3,2,7,40,11,64,1,15,191,198,0]),([w32,w45,w57,w62,w71,w76,w85],[3,8,7,5,4,2,37,38,22,6,45,17,47,63,13,11,15,1,14,509,0]),([w8,w32,w45,w62,w71,w76,w85],[6,17,4,14,3,8,5,7,13,2,11,45,47,63,1,46,520,0]),([w2,w32,w45,w62,w66,w76,w85],[6,17,1,22,5,15,36,19,38,37,16,62,8,2,76,42,0]),([w20,w26,w32,w45,w60,w62,w76],[3,16,1,22,8,19,2,5,11,17,42,86,74,99,45,33,92,91,6,47,15,155,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x5_ok : K true stop_T stop_t 5 stop_D5 stop_G6x5 = true := rfl
noncomputable def stop_G6x6 : List StP := [([w2,w44,w55,w57,w62,w76,w85],[5,6,7,12,4,18,3,22,37,15,2,33,39,45,40,11,64,1,14,148,157]),([w2,w16,w45,w55,w62,w76,w85],[1,7,19,15,24,16,5,12,73,51,2,76,3,38,117,64,14,279]),([w2,w45,w54,w57,w62,w76,w85],[17,6,42,12,14,3,5,4,38,37,22,2,40,11,64,1,15]),([w32,w45,w60,w62,w66,w76,w85],[3,8,22,1,36,2,5,19,38,16,37,6,42,47,17,15,13,74,528,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x6_ok : K true stop_T stop_t 5 stop_D5 stop_G6x6 = true := rfl
noncomputable def stop_G6x7 : List StP := [([w26,w55,w57,w60,w62,w76,w85],[3,9,12,39,19,2,4,18,58,5,7,6,13,11,15,1,195,196,166,0]),([w8,w26,w55,w60,w62,w76,w85],[6,18,58,4,5,12,3,39,9,2,11,7,40,1,13,46]),([w20,w45,w55,w60,w62,w76,w85],[1,12,3,5,2,27,24,19,22,11,7,8,51,45,15,195,155,0]),([w2,w45,w51,w62,w76,w85],[18,6,1,14,33,5,15,40,4,3,7,23,34,10,9,2,333,332,266,323])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x7_ok : K true stop_T stop_t 5 stop_D5 stop_G6x7 = true := rfl
noncomputable def stop_G6x8 : List StP := [([w44,w55,w57,w60,w62,w76,w85],[5,3,7,12,4,2,24,1,37,22,33,85,39,6,45,13,11,15,14,148,155,153,0]),([w8,w44,w55,w60,w62,w76,w85],[6,4,14,18,12,3,5,7,2,11,33,39,45,40,1,13,46,0]),([w16,w45,w55,w60,w62,w76,w85],[1,7,12,19,2,27,24,5,16,3,38,51,15,104,278,271]),([w45,w51,w60,w62,w76,w85],[3,33,1,7,23,34,5,2,13,4,18,9,10,6,15,323,324,285,325]),([w45,w54,w57,w60,w62,w76,w85],[3,12,42,5,38,4,22,2,37,47,17,6,13,11,15,1,14,497]),([w8,w45,w54,w60,w62,w76,w85],[17,6,14,12,4,42,3,5,2,11,47,40,1,13,46]),([w20,w35,w45,w60,w62,w76,w85],[8,1,5,2,27,24,33,19,3,11,42,68,45,22,47,15,542])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x8_ok : K true stop_T stop_t 5 stop_D5 stop_G6x8 = true := rfl
noncomputable def stop_D6 : BTree StP := (BN (BN (BN (BN (BN (BL stop_G6x0) (BL stop_G6x1)) (BN (BL stop_G6x2) (BL stop_G6x3))) (BL [])) (BL stop_G6x4)) (BN (BN (BN (BL stop_G6x5) (BL stop_G6x6)) (BL [])) (BN (BN (BL stop_G6x7) (BL stop_G6x8)) (BL []))))
theorem stop_I6 : LevelNT true stop_T 6 stop_D6 := (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I5 stop_G6x0_ok) (LL stop_B stop_W stop_I5 stop_G6x1_ok)) (LN (LL stop_B stop_W stop_I5 stop_G6x2_ok) (LL stop_B stop_W stop_I5 stop_G6x3_ok))) levelEmpty) (LL stop_B stop_W stop_I5 stop_G6x4_ok)) (LN (LN (LN (LL stop_B stop_W stop_I5 stop_G6x5_ok) (LL stop_B stop_W stop_I5 stop_G6x6_ok)) levelEmpty) (LN (LN (LL stop_B stop_W stop_I5 stop_G6x7_ok) (LL stop_B stop_W stop_I5 stop_G6x8_ok)) levelEmpty)))
noncomputable def stop_G7x0 : List StP := [([w20,w45,w55,w62,w76,w83,w85],[27,24,5,9,12,3,30,11,19,6,7,8,22,4,286,151,287,144,145,0]),([w45,w55,w62,w76,w81,w83],[2,7,5,12,3,9,19,25,1,30,20,8,23,16,21,222,212,205,217,302,300,303,304,0]),([w45,w55,w62,w76,w78,w83,w85],[18,4,2,7,1,10,16,25,23,30,9,8,6,14,229,169,307,306,144,145,216]),([w45,w55,w61,w62,w75,w76,w83],[9,4,18,2,25,14,10,7,1,23,16,3,8,34,30,74,94,95,21,20,229,217,338,300,330]),([0x03ff03ff00000000,w32,w45,w62,w76,w83,w85],[2,19,1,22,3,8,27,5,11,29,56,28,9,21,31,405,368,408,404,407,370,369]),([0x0cff0cff00000000,w32,w45,w62,w76,w83,w85],[33,27,24,19,9,11,28,31,3,14,10,4,7,12,26,375,423,408,424,355,361,369,370]),([w11,w32,w45,w62,w64,w83,w85],[3,8,2,5,1,14,24,27,19,29,11,135,41,49,28,53,9,10,4,20,21,89,7,425,408,355,424,426]),([0x0f3f0f3f00000000,w32,w45,w62,w76,w83,w85],[11,24,44,19,3,8,43,5,9,2,464,362,465,463]),([0x0fcf0fcf00000000,w32,w45,w62,w76,w83,w85],[11,9,8,24,43,5,7,2,10,27,4,28,362,375,478,465,339,361,369]),([w32,w40,w45,w62,w76,w81,w83],[10,13,21,28,3,7,11,9,8,20,4,31,33,16,63,165,560,507,506,515,516,375,0]),([w25,w32,w45,w62,w76,w81,w83],[36,5,28,32,1,3,56,8,4,9,26,2,31,33,7,69,205,383,531,375,515,516,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x0_ok : K true stop_T stop_t 6 stop_D6 stop_G7x0 = true := rfl
noncomputable def stop_G7x1 : List StP := [([w26,w55,w57,w62,w76,w83,w85],[19,39,44,3,59,9,4,12,1,2,30,48,7,6,35,182,189,186,166,187,188,0]),([w26,w55,w62,w76,w82,w83,w85],[19,26,39,3,59,9,36,13,12,30,7,35,2,1,21,202,186,204,166,187,188,0]),([0x0cff0cff0c0c0c0c,w32,w45,w62,w76,w83,w85],[27,24,19,9,8,11,14,6,29,28,50,49,3,5,4,26,20,217,408,433,424,361,369,370]),([0x0fcf0fcf00cc00cc,w32,w45,w62,w76,w83,w85],[24,27,10,9,17,11,7,6,43,28,5,32,31,4,217,465,486,485,361,479,369,370]),([w32,w44,w45,w62,w76,w81,w83],[10,13,21,28,3,7,11,9,8,20,4,31,33,16,63,165,507,514,506,515,516,375,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x1_ok : K true stop_T stop_t 6 stop_D6 stop_G7x1 = true := rfl
noncomputable def stop_G7x2 : List StP := [([w20,w45,w55,w57,w62,w76,w83,w85],[5,12,3,2,1,27,24,4,22,19,37,7,8,51,45,11,35,15,182,217,189,147,287,0]),([w8,w19,w45,w55,w76,w83,w85],[5,12,3,7,26,13,4,1,16,24,30,2,9,25,10,27,14,8,48,287,212,207,313,314]),([w45,w55,w62,w63,w76,w83,w85],[1,5,2,18,12,4,14,23,6,25,9,10,30,34,8,3,20,174,212,144,145,216,215,213,315,299]),([w28,w32,0xc000c000ff00ff00,w45,w62,w76,w83,w85],[3,8,2,5,16,9,55,44,24,19,6,17,7,18,47,105,134,375,374,362,376,377]),([w27,w32,0xc000c000f0f0f0f0,w45,w62,w76,w83,w85],[3,8,1,5,9,27,33,36,19,34,11,17,14,12,6,47,62,375,406,445]),([w20,w26,w32,w45,w62,w76,w83],[19,44,1,9,16,22,56,8,11,17,3,86,2,33,91,6,4,534,387,368,536,362,0]),([w20,w32,w45,w62,w70,w76,w83,w85],[3,2,1,5,38,27,24,19,22,37,10,7,6,45,8,63,35,15,71,415,147,275,375,505,0]),([w35,w45,w57,w62,w76,w83,w85],[22,4,2,1,10,9,38,101,33,27,28,24,75,11,35,551,550,552,540])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x2_ok : K true stop_T stop_t 6 stop_D6 stop_G7x2 = true := rfl
noncomputable def stop_G7x3 : List StP := [([w8,w26,w55,w62,w76,w83,w85],[3,4,58,39,5,12,18,6,1,2,11,13,7,46,172,206,150,166,0]),([w17,w26,w55,w62,w76,w83,w85],[19,39,59,3,44,36,9,18,2,21,4,12,6,13,1,30,7,46,208,166,209,188,187,150,186]),([w32,w45,w62,w66,w76,w83,w85],[5,22,36,26,3,4,56,8,2,1,9,66,6,32,17,182,503,370,369,376,406,0]),([w32,w45,w57,w62,w66,w76,w83,w85],[3,8,22,5,4,2,16,37,38,44,1,6,42,17,47,26,36,35,529,530,388,0]),([w20,w26,w32,w45,w57,w62,w76,w83],[3,5,22,8,16,2,1,4,44,37,38,42,86,34,133,45,33,6,17,47,11,35,368,194,536,0]),([w32,w45,w57,w62,w65,w76,w83,w85],[3,8,5,9,66,2,4,16,44,1,6,17,26,11,35,7,503,375,530,538,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x3_ok : K true stop_T stop_t 6 stop_D6 stop_G7x3 = true := rfl
noncomputable def stop_G7x4 : List StP := [([w45,w48,w62,w76,w83,w85],[1,14,55,5,23,6,25,4,16,2,10,26,212,342,344,229,163,341,345,0]),([w45,w51,w62,w76,w83,w85],[2,5,3,33,30,23,25,1,7,4,34,41,13,20,257,223,357,163,332,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x4_ok : K true stop_T stop_t 6 stop_D6 stop_G7x4 = true := rfl
noncomputable def stop_G7x5 : List StP := [([w45,0xe000e000e000e000,w55,w62,w76,w83,w85],[26,5,14,30,16,1,12,25,41,8,24,10,13,11,71,219,151,184,220,183,215,216,0]),([0x1f001f001f001f00,w45,w55,w62,w76,w83,w85],[26,20,30,4,16,10,6,1,8,25,11,23,219,174,229,224,226,228]),([w45,w47,w50,w62,w76,w83,w85],[34,18,10,6,2,26,3,1,41,48,30,112,93,20,229,163,146,199,231]),([w45,w55,w62,0xf100f100f100f100,w76,w83,w85],[5,18,26,14,16,4,10,37,2,24,30,8,25,54,89,20,151,213,212,224,184,236,237,215,216]),([w21,w45,w55,w62,w76,w83,w85],[48,5,12,7,3,13,30,16,24,41,2,11,14,8,10,106,4,220,169,245,241,213,221,216,215,214,0]),([w45,w50,w55,w62,w82,w83,w85],[18,34,105,1,20,19,13,11,10,21,30,48,8,79,24,3,2,229,159,145,255,256]),([w17,w45,w50,w55,w62,w83,w85],[7,19,1,2,11,34,21,12,5,3,48,25,30,20,13,8,79,208,221,174,213,258,0]),([w45,w55,0xf010f010f010f010,w62,w76,w83,w85],[7,19,48,28,5,37,17,11,27,220,182,222,151,184]),([w7,w17,w45,w55,w62,w83,w85],[19,7,2,1,11,20,21,28,5,18,16,79,48,139,24,3,60,30,27,208,271,222,174]),([w55,w57,w62,w70,w76,w83,w85],[20,19,2,1,22,37,4,28,5,87,82,35,219,182,220,185,184,0]),([w15,w55,w57,w62,w76,w83,w85],[22,25,9,5,30,4,2,16,1,6,24,14,12,27,8,26,11,35,219,147,220,183,275,277,184,149,217,0]),([w16,w45,w55,w62,w76,w83,w85],[19,12,2,1,7,30,10,16,26,37,4,20,24,25,48,54,151,184,220,271,215,213,0]),([w16,w45,w55,w57,w62,w76,w83,w85],[19,7,12,2,1,5,4,22,16,3,28,38,26,35,14,182,184,213,271]),([w45,w55,w56,w62,w76,w83,w85],[5,2,1,25,23,7,16,30,9,12,4,8,10,13,21,22,219,151,220,144,145,281]),([w45,w53,w62,w76,w83,w85],[1,14,5,16,2,19,12,3,13,10,21,52,212,222,294,162,295,199,163,202,0]),([w45,w53,w55,w62,w76,w83,w85],[2,1,5,12,30,7,4,16,23,13,10,52,20,159,212,199,222,295,294]),([w45,w55,w61,w76,w82,w83,w85],[5,26,12,13,2,3,35,30,9,25,21,14,10,34,19,8,27,7,1,20,159,299,298,212,209]),([w45,w55,w62,w76,w81,w83,w85],[2,1,5,18,4,6,25,23,9,12,10,30,8,159,212,222,144,145,303,304,192,300,165,205,0]),([w45,0xee0eee0eee0eee0e,w55,w62,w76,w83,w85],[18,34,2,4,20,1,10,13,30,52,8,3,229,169,222,216,215,243,305]),([w8,w45,w55,w61,w76,w83,w85],[48,20,24,2,13,4,10,34,12,3,9,18,25,26,35,8,77,7,220,207,299,312]),([w45,0xe0eee0eee0eee0ee,w55,w62,w76,w83,w85],[1,5,18,2,12,7,4,23,16,25,10,30,6,20,17,41,26,174,212,226,216,215,213]),([w18,w45,w55,w62,w76,w83,w85],[20,30,19,2,16,25,36,6,12,21,13,1,8,10,77,219,174,229,144,145,215,216,337]),([w45,w55,w59,w62,w76,w83,w85],[5,12,2,30,22,6,25,24,9,4,10,16,8,13,89,151,213,212,144,145,348,346,347,216]),([w9,w45,w55,w62,w76,w83,w85],[11,4,12,7,10,3,18,26,16,6,13,23,2,14,8,220,169,144,145,213,227,282]),([w45,w55,w58,w62,w76,w83,w85],[23,5,9,22,12,1,44,30,34,27,19,8,10,220,151,222,144,145,359]),([w32,w45,w62,0xfcf0fcf0cc00cc00,w76,w83,w85],[6,66,4,14,8,2,9,10,1,13,21,28,20,12,11,390,458,335,459,369]),([w5,w32,w45,w59,w62,w83,w85],[10,27,16,3,1,36,28,9,17,24,136,4,53,5,32,22,8,23,347,486,488,470,487,465]),([w32,w45,w62,0xf3f0f3f033003300,w76,w83,w85],[5,36,4,6,26,8,29,23,2,50,3,9,20,66,24,336,390,492,369]),([w32,w41,w45,w62,w76,w83,w85],[5,32,44,36,4,9,8,56,6,13,31,21,3,7,202,537,383,370,369,376,200,0]),([0xaeeeaeeeaeeeaeee,w45,w57,w62,w76,w83,w85],[49,19,2,1,22,25,37,4,20,16,75,11,35,219,151,147,220]),([w20,w35,w45,w62,w76,w83,w85],[27,24,19,9,8,33,3,11,52,31,4,1,42,6,217,540,387,539,541,0]),([w20,w35,w45,w57,w62,w76,w83,w85],[8,5,3,2,1,4,33,38,19,27,42,47,11,35,15,540,539,541,549])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x5_ok : K true stop_T stop_t 6 stop_D6 stop_G7x5 = true := rfl
noncomputable def stop_G7x6 : List StP := [([w44,w55,w57,w62,w76,w83,w85],[5,12,2,1,30,4,3,7,9,22,52,48,20,33,39,6,35,151,147,152,153,148,154,0]),([w44,w55,w62,w76,w82,w83,w85],[5,26,12,13,3,11,30,7,41,20,33,21,39,45,35,2,1,159,152,158,153,148,154,0]),([w8,w44,w55,w62,w76,w83,w85],[3,4,12,14,13,5,7,26,1,6,18,2,11,33,39,46,172,168,169,170,153,0]),([w17,w44,w55,w62,w76,w83,w85],[5,12,30,2,6,11,21,14,9,3,52,4,13,1,7,33,39,46,20,174,153,173,154,171,170,152]),([w32,w45,w62,0xfc00fc00fcfcfcfc,w76,w83,w85],[5,83,1,14,3,44,19,8,41,13,11,12,49,20,357,416,407,408,370,369]),([w32,w45,0xf0c0f0c0ffccffcc,w62,w76,w83,w85],[5,67,24,28,7,3,4,17,9,43,2,44,22,61,341,470,472,465,370,471]),([w45,w54,w57,w62,w76,w83,w85],[3,8,5,7,2,1,9,4,31,27,24,12,22,38,42,20,25,6,48,35,147,496,497,270,189,498,499,0]),([w45,w54,w62,w76,w82,w83,w85],[6,12,31,14,11,5,4,42,26,21,13,9,3,23,20,35,2,1,497,158,204,297,496,498,499,145,0]),([w8,w45,w54,w62,w76,w83,w85],[8,3,4,14,42,13,5,26,1,17,6,24,2,11,46,172,168,244,170,497,0]),([w17,w45,w54,w62,w76,w83,w85],[6,17,14,5,11,12,4,42,2,21,9,3,25,10,23,31,27,20,13,1,46,497,173,500,499,498,209,170,496]),([w32,w45,w57,w62,w69,w76,w83,w85],[3,8,7,5,4,2,37,38,22,27,1,24,6,45,47,63,13,21,35,15,503,0]),([w26,w32,w45,w62,w76,w81,w83],[36,5,28,32,1,3,56,8,4,9,26,2,31,33,7,69,205,383,531,375,516,515,0]),([w32,w45,w57,w62,w68,w76,w83,w85],[3,8,5,9,66,2,4,7,27,1,24,6,13,11,35,15,22,529,375,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x6_ok : K true stop_T stop_t 6 stop_D6 stop_G7x6 = true := rfl
noncomputable def stop_G7x7 : List StP := [([w45,w50,w55,w62,w76,0xffffee00ffffee00,w85],[34,2,7,13,4,18,1,12,8,125,3,229,249,250,252,251]),([0x11ff000011ff0000,w45,w50,w55,w62,w76,w85],[34,2,4,20,48,13,18,52,8,6,229,253,254,252,248])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x7_ok : K true stop_T stop_t 6 stop_D6 stop_G7x7 = true := rfl
noncomputable def stop_G7x8 : List StP := [([w45,w55,w60,w61,w62,w76,w85],[23,12,9,5,1,14,2,34,10,18,21,8,15,4,220,176,229,212,319,155,195,233]),([w45,w55,w60,w62,w75,w76,w85],[2,1,13,5,18,7,16,4,10,8,23,9,15,14,219,176,229,320,155,195]),([w2,w11,w45,w55,w62,w76,w85],[12,19,15,14,18,1,34,10,62,57,23,6,3,2,22,7,8,180,235,331,327,157,197,212,220,328,0]),([w2,w28,w32,w45,w62,w76,w85],[21,9,55,62,5,8,4,1,6,3,24,57,65,10,2,7,18,387,382,386,378,384,385,157]),([w2,w27,w32,w45,w62,w76,w85],[6,17,29,1,5,15,4,36,34,9,62,3,40,2,157,447,450,453,452,362,384,449]),([w32,w45,w62,w71,w76,w85],[3,2,1,8,10,7,6,11,107,9,13,14,4,17,148,509,155,0]),([w2,w20,w32,w45,w62,w76,w85],[24,17,62,29,5,9,19,11,4,6,3,2,22,7,286,408,545,547,366,548])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x8_ok : K true stop_T stop_t 6 stop_D6 stop_G7x8 = true := rfl
noncomputable def stop_G7x9 : List StP := [([w2,w45,w47,w55,w62,w76,w85],[21,16,12,1,14,19,15,18,6,2,4,17,3,65,220,197,180,229,235]),([w2,w45,w50,w55,w62,w76,w85],[34,4,7,15,1,40,18,2,8,6,229,197,231,180,0]),([w2,w7,w45,w55,w62,w76,w85],[14,16,19,15,12,5,1,6,18,37,73,2,3,17,197,235,180,273,271,260,220]),([w2,w45,w55,w57,w62,w76,w85],[22,37,12,16,1,24,5,4,15,18,3,9,10,2,8,40,220,212,197,290,157,198,286,0]),([w2,w8,w45,w55,w62,w76,w85],[14,4,10,65,40,16,13,1,15,11,8,98,172,229,311]),([w2,w45,w55,w61,w62,w76,w85],[21,12,1,3,5,14,15,34,18,9,10,2,4,8,57,7,220,180,229,329,157,197,235,212]),([w2,w45,w55,w62,w75,w76,w85],[18,4,15,7,1,10,16,40,2,8,23,9,14,229,180,330,322,157,197]),([w32,w45,w60,w62,w76,w79,w85],[3,8,43,10,1,9,36,2,4,16,13,15,372,155,481])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x9_ok : K true stop_T stop_t 6 stop_D6 stop_G7x9 = true := rfl
noncomputable def stop_G7x10 : List StP := [([w32,w38,w45,w60,w76,w85],[67,8,32,5,3,65,14,2,29,9,17,13,21,195,362,490,380]),([w32,w37,w45,w60,w76,w85],[11,54,49,2,10,65,3,8,18,14,32,13,195,362,379])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x10_ok : K true stop_T stop_t 6 stop_D6 stop_G7x10 = true := rfl
noncomputable def stop_G7x11 : List StP := [([w2,w44,w55,w62,w76,w85],[1,21,6,14,18,12,3,7,15,40,5,2,4,33,39,45,180,157,154,153,178,172,0]),([w2,w45,w54,w62,w76,w85],[1,21,17,6,5,15,8,3,40,42,14,2,4,198,499,157,366,497,178,172,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x11_ok : K true stop_T stop_t 6 stop_D6 stop_G7x11 = true := rfl
noncomputable def stop_G7x12 : List StP := [([w26,w55,w60,w62,w76,w85],[1,36,3,12,2,19,18,6,39,13,58,5,7,15,4,195,196,187,166,179,0]),([w2,w45,w49,w62,w76,w85],[17,1,12,21,6,14,16,3,5,2,4,15,138,180,157,365,212]),([w2,w45,w52,w62,w76,w85],[8,1,18,131,10,15,6,14,32,3,2,180,157,235,443,384,259]),([w2,w33,w45,w62,w76,w85],[17,1,100,12,6,14,16,3,2,180,157,385,477,260]),([w32,w45,0xccccfcfc0000f0f0,w62,w76,w85],[6,1,17,14,29,3,27,10,7,4,13,455,526,157,525]),([w26,w32,w45,w57,w60,w62,w76,w85],[3,5,9,8,16,4,2,1,38,34,33,7,6,47,17,69,13,11,15,380,383,195,362,381,394,0]),([w2,w26,w32,w45,w57,w62,w76,w85],[3,5,8,4,9,15,1,16,17,62,38,2,33,7,6,69,40,11,64,34,384,387,385,396,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x12_ok : K true stop_T stop_t 6 stop_D6 stop_G7x12 = true := rfl
noncomputable def stop_G7x13 : List StP := [([w11,w45,w55,w60,w62,w76,w85],[12,19,2,14,27,1,10,34,23,18,3,7,8,6,15,22,176,233,326,155,195,212,220,327,328,0]),([w28,w32,w45,w60,w62,w76,w85],[3,8,43,9,1,5,2,16,4,24,47,15,372,155,378,383]),([w27,w32,w45,w60,w62,w76,w85],[3,8,1,36,5,2,70,9,34,4,29,49,13,6,17,15,155,449,448,451,452,362,380,450]),([w8,w26,w32,w45,w60,w62,w76,w85],[6,4,17,5,34,3,8,16,9,13,1,2,11,33,7,47,69,40,46,390,381,362,0]),([w20,w32,w45,w60,w62,w76,w85],[3,8,1,5,2,11,19,29,70,49,22,54,24,7,10,15,4,544,542,543,408,155,195,380,364,546,0]),([w34,w45,w60,w62,w76,w85],[1,14,2,3,8,10,11,49,33,6,42,17,15,569,570,381,568,328])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x13_ok : K true stop_T stop_t 6 stop_D6 stop_G7x13 = true := rfl
noncomputable def stop_G7x14 : List StP := [([w2,w32,w44,w45,w57,w62,w76,w85],[6,5,8,7,1,15,4,140,24,37,38,22,3,17,2,45,33,16,63,40,11,64,157,148,455,504,290,0]),([w2,w34,w45,w62,w76,w85],[1,14,100,42,3,17,33,6,2,572,573,385,571,327])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x14_ok : K true stop_T stop_t 6 stop_D6 stop_G7x14 = true := rfl
noncomputable def stop_G7x15 : List StP := [([w44,w55,w60,w62,w76,w85],[1,11,3,12,7,2,18,9,5,13,14,33,39,6,15,4,176,155,171,153,177,0]),([w45,w54,w60,w62,w76,w85],[1,8,3,5,2,23,17,10,7,6,13,14,15,4,196,364,155,498,497,177,0]),([w32,w44,w45,w57,w60,w62,w76,w85],[3,5,8,7,1,2,4,27,24,37,38,22,6,45,33,16,47,63,13,11,15,155,148,288,510,507,0]),([w8,w32,w44,w45,w60,w62,w76,w85],[6,4,17,14,1,13,5,3,8,7,24,2,11,45,33,16,47,63,40,46,310,390,381,289,521,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x15_ok : K true stop_T stop_t 6 stop_D6 stop_G7x15 = true := rfl
noncomputable def stop_G7x16 : List StP := [([w2,w26,w55,w62,w76,w85],[1,21,6,18,12,3,58,39,15,40,5,2,4,7,197,198,188,166,175,172,0]),([w45,w47,w55,w60,w62,w76,w85],[23,12,16,1,19,14,10,2,18,17,6,15,4,220,176,212,229,232,233]),([w45,w50,w55,w60,w62,w76,w85],[2,1,7,19,13,34,18,8,5,6,15,104,219,195,176,229,252,0]),([w7,w45,w55,w60,w62,w76,w85],[7,19,2,12,5,27,1,18,3,16,17,6,54,15,14,195,233,176,272,271,220,267]),([w45,w55,w57,w60,w62,w76,w85],[22,54,2,27,5,18,4,16,1,24,10,9,8,13,15,219,212,195,288,155,196,0]),([w8,w45,w55,w60,w62,w76,w85],[14,4,16,10,1,24,18,6,9,2,11,8,13,40,46,229,220,289,0]),([w45,w49,w60,w62,w76,w85],[17,1,23,3,7,10,2,9,12,15,4,103,14,176,155,212,363]),([w45,w52,w60,w62,w76,w85],[8,1,97,3,10,2,7,18,6,42,15,14,176,155,233,442,380,268]),([w33,w45,w60,w62,w76,w85],[17,1,96,3,7,49,9,2,5,6,15,14,176,155,381,476,267])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x16_ok : K true stop_T stop_t 6 stop_D6 stop_G7x16 = true := rfl
noncomputable def stop_G7x17 : List StP := [([w32,w45,w62,0xfcf0cc00fcf0cc00,w76,w85],[6,14,127,4,13,29,5,9,2,1,36,390,393,155,261]),([w32,0xcc00fcf0cc00fcf0,w45,w62,w76,w85],[6,1,14,32,29,13,10,21,3,15,4,38,9,455,157,264,384,456])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x17_ok : K true stop_T stop_t 6 stop_D6 stop_G7x17 = true := rfl
noncomputable def stop_D7 : BTree StP := (BN (BN (BN (BN (BN (BN (BL stop_G7x0) (BL stop_G7x1)) (BN (BL stop_G7x2) (BL stop_G7x3))) (BN (BL stop_G7x4) (BN (BL stop_G7x5) (BL stop_G7x6)))) (BL [])) (BL stop_G7x7)) (BN (BN (BN (BL stop_G7x8) (BN (BL stop_G7x9) (BL stop_G7x10))) (BL [])) (BN (BN (BN (BN (BL stop_G7x11) (BL stop_G7x12)) (BL stop_G7x13)) (BN (BL stop_G7x14) (BN (BL stop_G7x15) (BL stop_G7x16)))) (BL stop_G7x17))))
theorem stop_I7 : LevelNT true stop_T 7 stop_D7 := (LN (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I6 stop_G7x0_ok) (LL stop_B stop_W stop_I6 stop_G7x1_ok)) (LN (LL stop_B stop_W stop_I6 stop_G7x2_ok) (LL stop_B stop_W stop_I6 stop_G7x3_ok))) (LN (LL stop_B stop_W stop_I6 stop_G7x4_ok) (LN (LL stop_B stop_W stop_I6 stop_G7x5_ok) (LL stop_B stop_W stop_I6 stop_G7x6_ok)))) levelEmpty) (LL stop_B stop_W stop_I6 stop_G7x7_ok)) (LN (LN (LN (LL stop_B stop_W stop_I6 stop_G7x8_ok) (LN (LL stop_B stop_W stop_I6 stop_G7x9_ok) (LL stop_B stop_W stop_I6 stop_G7x10_ok))) levelEmpty) (LN (LN (LN (LN (LL stop_B stop_W stop_I6 stop_G7x11_ok) (LL stop_B stop_W stop_I6 stop_G7x12_ok)) (LL stop_B stop_W stop_I6 stop_G7x13_ok)) (LN (LL stop_B stop_W stop_I6 stop_G7x14_ok) (LN (LL stop_B stop_W stop_I6 stop_G7x15_ok) (LL stop_B stop_W stop_I6 stop_G7x16_ok)))) (LL stop_B stop_W stop_I6 stop_G7x17_ok))))
noncomputable def stop_G8x0 : List StP := [([w19,w45,w55,w62,w76,w83,w85],[1,18,5,2,7,24,4,16,10,12,3,25,14,8,6,22,146,212,351,350,339,341,222,215,216,349,0]),([w11,w45,w55,w62,w76,w83,w85],[2,19,12,14,30,1,27,34,10,3,23,7,8,6,52,22,146,222,331,326,355,357,212,360,0]),([w28,w32,w45,w62,w76,w83,w85],[3,1,5,8,25,24,11,4,9,2,16,31,26,18,6,374,372,373,144,377,368,375,0]),([w32,w45,0xcfcfcfcf00000000,w62,w76,w83,w85],[28,11,3,8,10,43,7,1,4,9,13,148,372,434,361,435,368,369,370,436]),([w27,w32,w45,w62,w76,w83,w85],[3,2,5,17,23,4,9,27,1,28,34,13,12,6,47,446,444,144,390,447,448,362,375,0]),([w5,w19,w32,w45,w62,w76,w83,w85],[10,16,1,6,36,25,55,9,4,2,5,43,8,23,14,28,32,60,339,486,484,465,489,146,349,415,240,482,473,483,0]),([w32,w45,0xccffccff00000000,w62,w76,w83,w85],[28,11,3,8,10,29,19,9,1,14,17,13,6,4,148,390,360,361,362,436]),([w20,w32,w45,w62,w76,w83,w85],[3,8,5,11,28,31,27,29,24,19,22,10,505,539,362,217,535,465,368,144,145,361,408,0]),([w32,w45,w62,w76,w81,w83],[29,28,32,5,31,20,13,3,1,10,23,21,300,367,388,398,515,516,0]),([w32,w45,w62,w76,w78,w83,w85],[55,6,4,2,11,10,31,9,25,7,24,12,32,390,519,306,362,561,144,145,0]),([w32,w45,w61,w62,w75,w76,w83],[9,4,29,55,2,10,1,7,32,28,14,50,11,74,94,95,21,372,390,338,300,0]),([0xafafafafaaaaaaaa,w45,w62,w76,w83,w85],[2,1,7,4,3,10,8,12,6,28,17,75,101,415,578,388,577,576]),([w34,w45,w62,w76,w83,w85],[2,1,14,4,3,8,28,11,41,31,20,33,42,415,582,367,568,571,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x0_ok : K true stop_T stop_t 7 stop_D7 stop_G8x0 = true := rfl
noncomputable def stop_G8x1 : List StP := [([w32,w45,w62,w76,w79,w83,w85],[3,8,2,1,10,36,4,43,6,16,468,144,480,372,388,0]),([w8,w26,w32,w45,w62,w76,w83,w85],[3,4,34,8,16,5,26,6,9,1,17,2,11,13,7,46,468,206,390,150,362,383,0]),([w17,w26,w32,w45,w62,w76,w83,w85],[5,32,56,36,6,17,4,44,9,2,21,3,8,13,1,7,31,46,208,383,523,372,533,532,150,368,524,531,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x1_ok : K true stop_T stop_t 7 stop_D7 stop_G8x1 = true := rfl
noncomputable def stop_G8x2 : List StP := [([w11,w32,w45,w62,w72,w76,w83,w85],[5,27,3,14,33,83,19,1,41,7,12,11,78,17,49,2,20,357,416,409,408,417,418,415,414,413,0]),([w11,w14,w32,w45,w62,w76,w83,w85],[44,19,34,3,33,2,5,1,41,11,29,49,7,17,25,28,50,80,20,355,425,428,408,415,211,146,360,418,417,432,431,0]),([w19,w32,w45,w62,w76,w80,w83,w85],[5,67,24,28,3,7,55,9,4,2,14,18,61,8,1,341,470,469,465,475,466,415,467,473,0]),([w20,w32,w45,w57,w62,w76,w83,w85],[9,38,28,27,5,29,22,1,4,6,53,19,10,11,35,393,539,362,505,147,182,217,465,0]),([w8,w19,w32,w45,w76,w83,w85],[3,8,5,7,88,26,24,10,2,27,25,1,14,12,32,465,313,388,519,564,563,0]),([w32,w45,w62,w63,w76,w83,w85],[29,5,31,1,50,4,21,27,9,3,28,20,10,315,388,217,368,461,565,566,144,145,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x2_ok : K true stop_T stop_t 7 stop_D7 stop_G8x2 = true := rfl
noncomputable def stop_G8x3 : List StP := [([w26,w55,w62,w76,w83,w85],[44,19,1,36,3,2,39,59,12,30,9,13,4,7,6,145,181,187,188,0]),([w32,w45,w62,0xf3f3f3f300000000,w76,w83,w85],[3,1,10,17,25,21,4,9,2,34,6,26,12,428,427,390,144,430,429,388,367,375,410]),([w26,w32,w45,w57,w62,w76,w83,w85],[5,32,4,3,44,1,9,8,56,2,38,6,31,48,7,35,182,505,531,383,368,362,532,533,367,504,0]),([w26,w32,w45,w62,w76,w82,w83,w85],[5,26,3,32,36,56,8,88,9,19,7,31,35,2,1,21,202,531,513,383,532,533,511,512,415,144,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x3_ok : K true stop_T stop_t 7 stop_D7 stop_G8x3 = true := rfl
noncomputable def stop_G8x4 : List StP := [([w45,w47,w55,w62,w76,w83,w85],[1,7,19,23,2,5,26,12,30,16,4,17,3,41,20,145,146,223,212,222,216,215,0]),([0x0e0e0e0e0e0e0e0e,w45,w55,w62,w76,w83,w85],[1,20,19,2,18,7,11,26,24,3,54,4,12,6,34,8,145,212,146,239,238,222,215,216,0]),([w45,w50,w55,w62,w76,w83,w85],[2,7,19,1,13,18,34,4,12,8,25,5,6,145,146,229,231,252,222,212,216,215,0]),([w7,w45,w55,w62,w76,w83,w85],[2,19,7,28,12,5,1,6,18,3,16,17,37,14,145,222,146,273,272,212,0]),([w45,w55,w57,w62,w76,w83,w85],[5,7,12,3,2,1,9,4,30,22,25,8,16,35,14,182,220,280,151,212,222,147,274,213,216,144,145,0]),([w45,w55,w62,w76,w82,w83,w85],[14,5,16,18,6,11,19,26,9,30,21,13,8,3,35,2,1,212,222,202,292,293,159,227,158,145,144,216,215,181,0]),([w8,w45,w55,w62,w76,w83,w85],[5,7,12,3,26,13,4,9,48,30,20,2,8,16,46,222,220,206,169,212,309,168,308,274,216,0]),([w17,w45,w55,w62,w76,w83,w85],[14,18,6,5,11,16,4,2,21,3,12,1,8,25,51,46,212,208,317,209,222,318,173,316,213,274,215,216,174,0]),([w45,w55,w61,w62,w76,w83,w85],[1,5,18,2,12,21,4,9,25,3,10,20,23,30,8,34,7,146,223,336,335,222,216,215,212,334,0]),([w45,w55,w62,w75,w76,w83,w85],[2,5,18,1,12,13,4,23,6,9,10,7,8,25,16,14,146,229,330,354,353,321,212,222,352,0]),([w45,w49,w62,w76,w83,w85],[17,2,1,5,23,3,9,121,12,31,7,103,4,20,146,144,362,212,365,0]),([0x3f003f003f003f00,w32,w45,w62,w76,w83,w85],[3,8,5,7,2,4,26,29,9,47,372,144,228,368]),([w24,w32,w36,w62,w76,w83,w85],[6,14,4,26,2,29,5,23,9,17,8,102,20,43,38,47,390,145,144,392,391]),([w32,w36,w45,w62,w75,w76,w83,w85],[6,10,32,2,9,23,26,43,4,1,25,14,390,353,397,374,401,146,398,400,362]),([w32,w45,w62,0xfc00fc00fc00fc00,w76,w83,w85],[4,22,28,13,37,38,5,9,29,1,145,368,388,403,402,407,0]),([0xaeaeaeaeaeaeaeae,w45,w62,w76,w83,w85],[8,2,1,10,23,3,9,124,7,49,4,20,75,146,144,388,419,420]),([w32,w45,w62,w64,w76,w83,w85],[6,38,26,14,4,10,9,29,2,24,25,368,388,236,144,422,421,371,0]),([w32,w45,0xcf00cf00cf00cf00,w62,w76,w83,w85],[28,5,7,3,13,8,4,29,9,372,145,368,369,370]),([w23,w32,w39,w62,w76,w83,w85],[34,6,120,13,4,9,43,8,11,10,31,29,20,38,2,1,36,390,145,439,438]),([w23,w32,w45,w62,w75,w76,w83,w85],[4,6,25,13,7,9,43,11,31,2,1,10,14,354,390,435,441,398,400,362]),([w45,w52,w62,w76,w83,w85],[8,2,1,10,97,30,3,7,25,41,20,42,146,144,222,368,442,443,0]),([0x30f030f030f030f0,w32,w45,w62,w76,w83,w85],[41,31,20,11,29,9,5,13,24,106,4,362,390,144,214,370,369]),([w32,w39,w45,w61,w62,w76,w83,w85],[9,50,4,8,25,29,6,36,2,1,10,17,23,61,27,217,390,457,362,462,146,388,460,454,0]),([w32,w45,0xf0c0f0c0f0c0f0c0,w62,w76,w83,w85],[67,5,32,38,43,4,37,2,44,1,9,21,362,145,367,371,0]),([w33,w45,w62,w76,w83,w85],[17,2,1,19,96,7,25,3,20,41,31,12,16,146,144,367,476,477,0]),([w32,w45,0xf030f030f030f030,w62,w76,w83,w85],[11,9,7,38,10,4,43,3,25,24,27,362,269,367,144,371,0]),([w32,w38,w45,w62,w76,w83,w85],[67,31,29,4,5,6,9,21,26,362,145,390,0]),([w24,w32,w45,w61,w62,w76,w83,w85],[4,6,14,5,23,8,9,2,29,21,17,1,28,60,24,336,390,494,493,362,491,410,388,0]),([0x30303030f0f0f0f0,w32,w45,w62,w76,w83,w85],[11,9,8,7,5,43,3,27,14,10,13,141,4,362,435,501,144,368,367,370,369]),([0x33003300ff00ff00,w32,w45,w62,w76,w83,w85],[26,41,31,20,4,12,393,390,493,502,144]),([w32,w37,w45,w62,w76,w83,w85],[11,5,32,8,3,4,43,44,6,14,26,362,145,374,368,367,0]),([w32,0xcc00cc00ff00ff00,w45,w62,w76,w83,w85],[28,34,6,17,13,4,5,12,36,41,31,56,390,145,446,369,370,527]),([w32,w45,w57,w62,w70,w76,w83,w85],[5,37,7,48,2,4,22,3,38,28,42,13,23,35,182,362,529,368,184,0]),([w15,w32,w45,w57,w62,w76,w83,w85],[9,22,48,53,32,5,49,2,4,3,25,10,26,11,35,362,147,184,368,503,275,217,0]),([w32,w45,w56,w62,w76,w83,w85],[9,66,11,7,4,32,2,10,25,12,23,13,21,22,362,368,281,505,144,145,0]),([0x5550555055505550,w45,w62,w76,w83,w85],[7,4,114,13,11,3,5,29,31,9,137,20,415,367,388,553,554]),([w32,0xccc0ccc0ccc0ccc0,w62,w76,w83,w85],[29,28,5,32,31,20,13,3,1,9,4,11,21,199,367,144,388,555,556]),([0x3330333033303330,w32,w62,w76,w83,w85],[11,5,26,7,102,3,20,8,9,29,123,129,4,31,145,388,367,557,558]),([w32,w45,w61,w76,w82,w83,w85],[3,8,10,19,29,28,88,122,26,9,25,31,21,20,35,2,50,27,7,461,298,513,362,410,559,388,523,0]),([w32,w45,w62,w76,w81,w83,w85],[3,8,2,10,1,21,5,25,12,6,398,388,300,515,516,144,145,0]),([w8,w32,w45,w61,w76,w83,w85],[29,9,5,28,50,13,14,1,53,26,10,25,35,77,7,362,461,312,519,0]),([w32,w45,w61,w62,0xfcfcfcfccccccccc,w76,w83,w85],[11,14,9,3,33,12,2,28,10,27,16,90,4,410,217,336,362,574]),([0x0c0c0c0ccccccccc,w32,w45,w61,w62,w76,w83,w85],[23,10,9,14,34,3,25,29,2,66,44,7,90,4,410,362,217,574,146,575,461,390]),([w18,w32,w45,w62,w76,w83,w85],[41,31,20,21,28,36,13,1,5,12,10,32,25,77,393,390,523,337,144,145,369,370,0]),([w32,w45,w59,w62,w76,w83,w85],[6,17,4,22,2,10,24,25,12,113,32,13,368,388,505,346,580,579,144,145,0]),([w9,w32,w45,w62,w76,w83,w85],[11,3,8,5,31,4,7,13,26,23,12,32,10,362,519,282,581,368,144,145,0]),([w32,w45,w58,w62,w76,w83,w85],[11,9,8,22,10,19,27,50,44,12,23,362,505,359,367,144,145,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x4_ok : K true stop_T stop_t 7 stop_D7 stop_G8x4 = true := rfl
noncomputable def stop_G8x5 : List StP := [([w44,w55,w62,w76,w83,w85],[2,1,5,18,6,11,9,12,7,52,20,30,13,4,33,39,3,146,144,171,154,0]),([w32,w45,w62,0xfcfcfcfc00000000,w76,w83,w85],[28,11,5,3,21,4,8,9,13,12,14,17,145,409,388,412,411,390,367,375,410]),([w32,w45,w62,w76,0xffccffcc00000000,w83,w85],[28,11,3,8,10,4,43,1,7,148,468,372,388]),([w45,w54,w62,w76,w83,w85],[2,1,5,8,3,23,41,31,25,7,20,13,4,181,361,144,498,499,0]),([w32,w44,w45,w57,w62,w76,w83,w85],[10,3,7,53,27,9,4,8,28,22,48,20,38,31,6,16,35,147,170,505,506,507,362,148,504,508,368,0]),([w32,w44,w45,w62,w76,w82,w83,w85],[21,6,10,14,11,13,8,9,4,26,16,31,35,2,1,20,158,507,203,513,506,148,511,512,508,415,0]),([w8,w32,w44,w45,w62,w76,w83,w85],[3,10,14,13,53,8,7,4,6,17,2,11,16,46,468,168,517,390,362,170,507,0]),([w17,w32,w44,w45,w62,w76,w83,w85],[6,14,21,10,11,17,27,9,4,28,3,8,13,1,7,16,31,46,20,173,507,522,523,372,508,518,524,170,368,506,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x5_ok : K true stop_T stop_t 7 stop_D7 stop_G8x5 = true := rfl
noncomputable def stop_G8x6 : List StP := [([w32,w45,w60,w62,w76,w80,w85],[3,7,10,2,5,32,23,17,18,61,8,15,4,24,1,148,372]),([w2,w26,w32,w45,w62,w76,w85],[36,6,5,73,1,17,4,9,8,34,16,62,40,3,2,7,197,396,533,383,468,175,362,390,0]),([w32,w45,w60,w61,w62,w76,w85],[29,9,1,49,11,10,21,2,50,5,14,15,7,372,394,319,155,195,388,0]),([w32,w45,w60,w62,w75,w76,w85],[55,6,4,2,13,10,8,9,1,12,7,32,23,15,14,390,394,320,400,195,155,0]),([w2,w11,w32,w45,w62,w76,w85],[33,3,22,1,5,15,19,62,50,23,10,2,4,7,12,57,372,396,328,197,157,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x6_ok : K true stop_T stop_t 7 stop_D7 stop_G8x6 = true := rfl
noncomputable def stop_G8x7 : List StP := [([w2,w32,w44,w45,w62,w76,w85],[21,1,6,10,3,40,15,17,8,14,7,2,4,16,157,177,396,508,507,468,178,362,390,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x7_ok : K true stop_T stop_t 7 stop_D7 stop_G8x7 = true := rfl
noncomputable def stop_G8x8 : List StP := [([w2,w32,w36,w45,w62,w76,w85],[32,3,21,10,1,43,17,2,4,9,57,372,157,234,388,396,0]),([w2,w23,w32,w45,w62,w76,w85],[6,14,11,10,4,3,32,17,1,7,27,15,18,57,40,436,388,390,385]),([w2,w32,w39,w45,w62,w76,w85],[34,6,40,10,4,15,29,9,3,8,2,1,17,23,61,36,390,157,268,437,396,0]),([w2,w32,w45,w62,w76,w80,w85],[7,3,5,15,4,17,2,18,61,8,1,372,197,468]),([w2,w5,w32,w45,w62,w76,w85],[3,57,16,10,14,6,1,43,38,2,76,8,23,11,60,468,157,267,260,388,362,0]),([w2,w24,w32,w45,w62,w76,w85],[6,14,4,65,32,8,15,5,10,2,17,1,12,60,436,390]),([w2,w32,w45,w57,w62,w76,w85],[37,38,22,29,32,10,4,53,1,15,2,57,11,64,362,290,548,385,384,157,197,291,0]),([w2,w8,w32,w45,w62,w76,w85],[14,4,6,17,29,5,10,13,1,15,11,40,32,65,98,468,390,311,0]),([w2,w32,w45,w61,w62,w76,w85],[29,3,1,21,10,17,15,5,2,14,9,50,57,7,372,396,329,157,197,0]),([w2,w32,w45,w62,w75,w76,w85],[55,6,4,15,40,10,17,1,3,2,7,12,9,32,23,14,390,396,322,399,197,157,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x8_ok : K true stop_T stop_t 7 stop_D7 stop_G8x8 = true := rfl
noncomputable def stop_G8x9 : List StP := [([w2,w45,w55,w62,w76,w85],[1,21,14,16,15,40,12,3,18,6,5,4,9,2,8,215,180,197,157,212,266,285,0]),([w26,w32,w45,w60,w62,w76,w85],[36,3,1,5,2,8,9,6,16,17,4,13,34,7,15,195,394,532,383,388,362,381,393,179,0]),([w11,w32,w45,w60,w62,w76,w85],[33,3,5,2,1,27,49,23,19,7,12,14,50,10,15,372,394,327,195,155,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x9_ok : K true stop_T stop_t 7 stop_D7 stop_G8x9 = true := rfl
noncomputable def stop_G8x10 : List StP := [([w32,w44,w45,w60,w62,w76,w85],[21,70,11,54,49,1,7,14,10,13,3,8,6,16,17,15,4,155,178,394,518,507,362,381,393,177,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x10_ok : K true stop_T stop_t 7 stop_D7 stop_G8x10 = true := rfl
noncomputable def stop_G8x11 : List StP := [([w45,w55,w60,w62,w76,w85],[1,7,23,2,13,54,12,19,14,18,10,9,3,6,8,16,15,4,216,195,176,155,212,285,266,0]),([w32,w36,w45,w60,w62,w76,w85],[32,23,10,3,1,43,9,4,17,27,15,21,372,155,232,388,394,0]),([w23,w32,w45,w60,w62,w76,w85],[11,6,14,10,17,9,7,4,1,43,3,2,27,57,13,148,388,390,381]),([w32,w39,w45,w60,w62,w76,w85],[34,6,13,10,2,9,4,29,8,1,17,23,61,15,36,390,155,259,454,394,0]),([w5,w32,w45,w60,w62,w76,w85],[16,10,27,3,4,9,43,1,36,8,2,23,17,60,15,372,155,260,394,0]),([w24,w32,w45,w60,w62,w76,w85],[6,14,4,2,8,5,29,13,17,1,42,47,60,15,148,390,388,0]),([w32,w45,w57,w60,w62,w76,w85],[54,49,22,10,4,70,29,2,1,32,53,13,15,393,288,388,544,155,195,0]),([w8,w32,w45,w60,w62,w76,w85],[54,49,14,4,29,32,10,1,53,2,11,13,9,40,46,390,362,289,562,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x11_ok : K true stop_T stop_t 7 stop_D7 stop_G8x11 = true := rfl
noncomputable def stop_D8 : BTree StP := (BN (BN (BN (BN (BN (BN (BL stop_G8x0) (BL stop_G8x1)) (BN (BL stop_G8x2) (BL stop_G8x3))) (BN (BL []) (BN (BL stop_G8x4) (BL stop_G8x5)))) (BL [])) (BL [])) (BN (BN (BN (BL stop_G8x6) (BN (BN (BL stop_G8x7) (BL stop_G8x8)) (BL []))) (BL [])) (BN (BN (BL stop_G8x9) (BN (BL []) (BN (BL stop_G8x10) (BL stop_G8x11)))) (BL []))))
theorem stop_I8 : LevelNT true stop_T 8 stop_D8 := (LN (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I7 stop_G8x0_ok) (LL stop_B stop_W stop_I7 stop_G8x1_ok)) (LN (LL stop_B stop_W stop_I7 stop_G8x2_ok) (LL stop_B stop_W stop_I7 stop_G8x3_ok))) (LN levelEmpty (LN (LL stop_B stop_W stop_I7 stop_G8x4_ok) (LL stop_B stop_W stop_I7 stop_G8x5_ok)))) levelEmpty) levelEmpty) (LN (LN (LN (LL stop_B stop_W stop_I7 stop_G8x6_ok) (LN (LN (LL stop_B stop_W stop_I7 stop_G8x7_ok) (LL stop_B stop_W stop_I7 stop_G8x8_ok)) levelEmpty)) levelEmpty) (LN (LN (LL stop_B stop_W stop_I7 stop_G8x9_ok) (LN levelEmpty (LN (LL stop_B stop_W stop_I7 stop_G8x10_ok) (LL stop_B stop_W stop_I7 stop_G8x11_ok)))) levelEmpty)))
noncomputable def stop_G9x0 : List StP := [([w26,w32,w45,w62,w76,w83,w85],[36,44,5,3,1,2,8,9,4,16,31,56,6,13,7,145,371,532,533,388,367,0]),([w19,w32,w45,w62,w76,w83,w85],[55,24,6,11,5,2,31,29,7,25,10,4,3,14,32,22,388,371,349,474,473,390,145,144,367,369,370,0]),([w11,w32,w45,w62,w76,w83,w85],[33,27,19,3,28,31,1,14,41,23,10,7,12,50,22,367,371,360,372,418,145,144,388,370,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G9x0_ok : K true stop_T stop_t 8 stop_D8 stop_G9x0 = true := rfl
noncomputable def stop_G9x1 : List StP := [([w45,w55,w62,w76,w83,w85],[2,1,5,7,23,13,18,6,9,20,4,12,3,8,25,51,16,145,215,146,216,144,143,0]),([w32,w36,w45,w62,w76,w83,w85],[10,32,23,28,1,3,26,4,9,43,2,21,31,20,25,78,144,210,372,388,395,374,242,367,370,0]),([w32,w45,w62,w72,w76,w83,w85],[1,5,14,6,4,8,25,32,13,3,12,78,17,38,2,145,388,414,409,413,367,370,369,390,0]),([w14,w32,w45,w62,w76,w83,w85],[24,34,10,6,11,4,29,2,9,26,49,7,3,17,25,80,144,388,211,432,431,428,367,369,370,390,0]),([w23,w32,w45,w62,w76,w83,w85],[11,5,7,83,13,3,4,21,31,41,1,43,9,20,2,80,145,372,388,440,435,144,367,370,0]),([w32,w39,w45,w62,w76,w83,w85],[13,34,10,28,11,32,29,4,3,1,41,8,23,61,144,230,390,437,446,367,454,388,225,369,370,0]),([w32,w45,w62,w76,w80,w83,w85],[28,5,7,3,13,20,17,23,9,24,18,38,61,8,31,1,145,367,469,372,467,388,466,0]),([w5,w32,w45,w62,w76,w83,w85],[25,10,16,3,13,20,43,41,1,36,9,38,4,8,23,60,144,367,240,372,483,484,388,370,0]),([w24,w32,w45,w62,w76,w83,w85],[26,5,14,3,2,4,67,24,8,41,29,9,1,60,145,390,389,367,491,493,388,230,0]),([w32,w45,w57,w62,w76,w83,w85],[3,8,10,7,4,28,53,27,48,9,38,22,29,32,35,274,362,388,504,367,505,368,144,145,370,0]),([w32,w45,w62,w76,w82,w83,w85],[6,17,14,10,29,4,11,13,32,21,9,26,35,2,1,388,367,227,511,512,513,144,145,370,369,371,0]),([w8,w32,w45,w62,w76,w83,w85],[3,8,5,7,13,26,29,48,20,32,10,6,2,53,46,367,308,362,519,520,388,144,145,274,370,0]),([w17,w32,w45,w62,w76,w83,w85],[6,17,14,5,23,29,2,32,4,21,11,10,25,1,46,388,316,524,523,367,368,567,144,145,274,369,370,0]),([w32,w45,w61,w62,w76,w83,w85],[3,8,1,10,2,21,4,25,29,9,6,14,50,371,372,334,460,388,144,145,367,370,0]),([w32,w45,w62,w75,w76,w83,w85],[3,8,2,10,11,55,4,13,9,28,1,23,12,6,7,32,371,352,390,399,400,367,144,145,398,388,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G9x1_ok : K true stop_T stop_t 8 stop_D8 stop_G9x1 = true := rfl
noncomputable def stop_G9x2 : List StP := [([w32,w44,w45,w62,w76,w83,w85],[27,21,10,3,28,11,8,41,1,7,31,20,13,4,16,144,371,495,518,508,388,367,369,370,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G9x2_ok : K true stop_T stop_t 8 stop_D8 stop_G9x2 = true := rfl
noncomputable def stop_G9x3 : List StP := [([w32,w45,w60,w62,w76,w85],[3,8,1,7,23,5,70,2,14,29,9,17,4,10,32,13,6,15,285,370,394,388,266,0]),([w2,w32,w45,w62,w76,w85],[6,17,29,1,14,32,21,5,73,40,3,10,2,4,266,369,396,388,285,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G9x3_ok : K true stop_T stop_t 8 stop_D8 stop_G9x3 = true := rfl
noncomputable def stop_D9 : BTree StP := (BN (BN (BN (BN (BL stop_G9x0) (BN (BL []) (BN (BL stop_G9x1) (BL stop_G9x2)))) (BL [])) (BL [])) (BL stop_G9x3))
theorem stop_I9 : LevelNT true stop_T 9 stop_D9 := (LN (LN (LN (LN (LL stop_B stop_W stop_I8 stop_G9x0_ok) (LN levelEmpty (LN (LL stop_B stop_W stop_I8 stop_G9x1_ok) (LL stop_B stop_W stop_I8 stop_G9x2_ok)))) levelEmpty) levelEmpty) (LL stop_B stop_W stop_I8 stop_G9x3_ok))
noncomputable def stop_G10x0 : List StP := [([w32,w45,w62,w76,w83,w85],[3,8,2,1,10,7,23,20,31,41,13,4,32,28,12,143,371,370,369,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G10x0_ok : K true stop_T stop_t 9 stop_D9 stop_G10x0 = true := rfl
noncomputable def stop_D10 : BTree StP := (BL stop_G10x0)
theorem stop_I10 : LevelNT true stop_T 10 stop_D10 := (LL stop_B stop_W stop_I9 stop_G10x0_ok)
theorem stop_L : LowN true stop_R stop_T 11 := lowSearchT stop_B stop_I10 24 rfl

def target (x : Fin 6 → Bool) : Bool :=
  (16361563427162812143 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)

def inputWords : List Sig := rootsW [0,1,2,3,4,5]
def raw : Sig := W 0xe30ff33fee0feeef
def sample (r : Row) (i : Fin 6) : Bool := bit r (inputWords.getD i.val zero)

theorem sampled (r : Row) : List.ofFn (sample r) = inputWords.map (bit r) := by
  have h : List.ofFn (fun i : Fin 6 => inputWords.getD i.val zero) = inputWords := rfl
  rw [← h, List.map_ofFn]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem sampleOK : ∀ r : Row, bit r raw = target (sample r) := by
  unfold target
  decide +kernel

theorem executeGoal (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (correct : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = target x) :
    (execute C.gates inputWords).getD C.output zero = raw := by
  apply bit_ext
  intro r
  have h : bit r ((execute C.gates inputWords).getD C.output zero) =
      (C.wires (List.ofFn (sample r))).getD C.output false := by
    rw [← b_read, execute_bits _ _ _ (fun g hg => (legal g hg).1), sampled]
    rfl
  exact h.trans ((correct (sample r)).trans (sampleOK r).symm)

theorem gatePartition (gs : List Gate) :
    gs.countP isNot + gs.countP (fun g => !isNot g) = gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons, List.length_cons]
    cases isNot g <;> simp <;> omega

set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 target t) : 13 ≤ t := by
  obtain ⟨C, legal, length, correct⟩ := h
  change C.gates.length ≤ t at length
  have goal := executeGoal C legal correct
  have nots : 2 ≤ C.gates.countP isNot := by
    let r0 : Row := ⟨0, by decide⟩
    let r1 : Row := ⟨4, by decide⟩
    let r2 : Row := ⟨5, by decide⟩
    let r3 : Row := ⟨21, by decide⟩
    have h0 : wiresLe r0 r1 inputWords := wiresLe_of_all (by decide +kernel)
    have h1 : wiresLe r1 r2 inputWords := wiresLe_of_all (by decide +kernel)
    have h2 : wiresLe r2 r3 inputWords := wiresLe_of_all (by decide +kernel)
    have b0 : bit r0 raw = true := by decide +kernel
    have b1 : bit r1 raw = false := by decide +kernel
    have b2 : bit r2 raw = true := by decide +kernel
    have b3 : bit r3 raw = false := by decide +kernel
    exact two_drops_implies_two_nots (fun g hg => (legal g hg).1) h0 h1 h2 b0 b1 b2 b3 goal
  have bp := baseOK_ok stop_B
  have normalized : nrm true raw = W stop_T := by decide +kernel
  have represented := get_rep (u := true) (execute C.gates inputWords) C.output
  rw [goal] at represented
  unfold Repr at represented
  rw [normalized] at represented
  obtain ⟨b, S, hb, live, subset⟩ := extract (u := true) C.gates inputWords legal (by simp) bp.prop
    (represented.resolve_right (fun hc => hc bp.prop))
  have plain : inputWords.all plainWord = true := bp.plainR
  rw [nrm_map plain] at subset
  have eq : S = inputWords.toFinset := by
    ext a
    constructor
    · exact fun ha => List.mem_toFinset.mpr (subset a ha)
    · intro ha
      obtain ⟨r, s, diff, only⟩ := bp.ess a (List.mem_toFinset.mp ha)
      exact raw_required live inputWords a subset r s diff only
  have steps := list_run (eq ▸ live) inputWords bp.nodup rfl
  obtain ⟨p, bank, run, hit, cost⟩ := contraction (observe_proper bp.prop) steps
    (inputWords.map observe) Reach.start (fun _ hw => Or.inl hw)
  have bound := stop_L p bank run hit
  have part := gatePartition C.gates
  omega

def witness : Circuit := ⟨[⟨.or, [0,1]⟩,⟨.or, [6,5]⟩,⟨.and, [6,3]⟩,⟨.and, [8,2]⟩,⟨.or, [2,3]⟩,⟨.not, [10]⟩,⟨.or, [9,11]⟩,⟨.and, [1,5]⟩,⟨.and, [2,4]⟩,⟨.or, [13,14]⟩,⟨.not, [15]⟩,⟨.and, [16,7]⟩,⟨.or, [17,12]⟩], 18⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 13 := by
  refine ⟨witness, by simp [PEqualNP.MetaComplexity.FanInTwo, witness], by decide, ?_⟩
  decide +kernel

end LB
end PEqualNP.Outside.V_meta_129695__k13

theorem PEqualNP.Outside.V_meta_129695__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16361563427162812143 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16361563427162812143 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129695__k13.LB.upper, PEqualNP.Outside.V_meta_129695__k13.LB.lower⟩

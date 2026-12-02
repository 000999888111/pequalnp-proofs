import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_130061__k12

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

def w0 : Nat := 0x00000000aaaaaaaa
def w1 : Nat := 0x00000000ff00ff00
def w2 : Nat := 0x00000f0000000f00
def w3 : Nat := 0x0000aaaa0000aaaa
def w4 : Nat := 0x0000aaaaff00ffaa
def w5 : Nat := 0x0000cccc0000cccc
def w6 : Nat := 0x0000f0f00000f0f0
def w7 : Nat := 0x0000fafa0000fafa
def w8 : Nat := 0x0000fcfc0000fcfc
def w9 : Nat := 0x0000ff000000ff00
def w10 : Nat := 0x0000ffff0000aaaa
def w11 : Nat := 0x0000ffff0000f0f0
def w12 : Nat := 0x00aa00aa00aa00aa
def w13 : Nat := 0x00cc00cc00cc00cc
def w14 : Nat := 0x00f000f000f000f0
def w15 : Nat := 0x00fafafa00fafafa
def w16 : Nat := 0x00ff000000ff0000
def w17 : Nat := 0x00ff00f000ff00f0
def w18 : Nat := 0x00ffffff00aaaaaa
def w19 : Nat := 0x0202020202020202
def w20 : Nat := 0x0202fafa0202fafa
def w21 : Nat := 0x0500050005000500
def w22 : Nat := 0x0a0a0a0a0a0a0a0a
def w23 : Nat := 0x0f000f000f000f00
def w24 : Nat := 0x0f0f00000f0f0000
def w25 : Nat := 0x3030303030303030
def w26 : Nat := 0x3333000033330000
def w27 : Nat := 0x3333222233332222
def w28 : Nat := 0x3333333322222222
def w29 : Nat := 0x5454545454545454
def w30 : Nat := 0x5500550055005500
def w31 : Nat := 0x5555000055550000
def w32 : Nat := 0x5555505055555050
def w33 : Nat := 0x5555555500000000
def w34 : Nat := 0x5555555550505050
def w35 : Nat := 0xa8a8a8a8a8a8a8a8
def w36 : Nat := 0xaa00aa00aa00aa00
def w37 : Nat := 0xaa00ff00aa00ff00
def w38 : Nat := 0xaaaa0000aaaa0000
def w39 : Nat := 0xaaaaaaaaaaaaaaaa
def w40 : Nat := 0xaaaaaaaaffaaffaa
def w41 : Nat := 0xcc00cc00cc00cc00
def w42 : Nat := 0xcccc0000cccc0000
def w43 : Nat := 0xcccccccccccccccc
def w44 : Nat := 0xeeeecccceeeecccc
def w45 : Nat := 0xf000ff00f000ff00
def w46 : Nat := 0xf0f0f0f0f0f0f0f0
def w47 : Nat := 0xf0f0fafaf0f0fafa
def w48 : Nat := 0xf5f5f0f0f5f5f0f0
def w49 : Nat := 0xfa00fa00fa00fa00
def w50 : Nat := 0xfaf0faf0faf0faf0
def w51 : Nat := 0xfafa0000fafa0000
def w52 : Nat := 0xfafaf0f0fafaf0f0
def w53 : Nat := 0xfafafafafafafafa
def w54 : Nat := 0xfc00fc00fc00fc00
def w55 : Nat := 0xfcfc0000fcfc0000
def w56 : Nat := 0xfcfcfcfcfcfcfcfc
def w57 : Nat := 0xfefe0202fefe0202
def w58 : Nat := 0xfefefcfcfefefcfc
def w59 : Nat := 0xfefefefefefefefe
def w60 : Nat := 0xff000000ff000000
def w61 : Nat := 0xff000000ff005500
def w62 : Nat := 0xff005500ff005500
def w63 : Nat := 0xff00aa00ff00aa00
def w64 : Nat := 0xff00f000ff00f000
def w65 : Nat := 0xff00fa00ff00fa00
def w66 : Nat := 0xff00ff00aa00aa00
def w67 : Nat := 0xff00ff00f000f000
def w68 : Nat := 0xff00ff00ff00ff00
def w69 : Nat := 0xffaaaaaaffaaaaaa
def w70 : Nat := 0xffaafaaaffaafaaa
def w71 : Nat := 0xfff0f0f0fff0f0f0
def w72 : Nat := 0xffff0000aaaa0000
def w73 : Nat := 0xffff0000ffff0000
def w74 : Nat := 0xffff0a0affff0a0a
def w75 : Nat := 0xffffaaaaffffaaaa
def w76 : Nat := 0xffffccccffffcccc
def w77 : Nat := 0xfffff0f0fffff0f0
def w78 : Nat := 0xfffffafafffffafa
def w79 : Nat := 0xffffff00ffffff00
def w80 : Nat := 0xffffffff00000000
def w81 : Nat := 0xffffffff0a0a0a0a
def w82 : Nat := 0xffffffffaaaaaaaa
def w83 : Nat := 0xfffffffff0f0f0f0
def w84 : Nat := 0xffffffffffff0000
def s0_T : Nat := 0x2e2e2e2e2e2e2e2e
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem s0_B : baseOK s0_T s0_R s0_E = true := rfl
def s0_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s0_Y : ∀ q ∈ s0_Z, SliceN true s0_R s0_T q := by
  intro q h; cases h
def s0_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s0_t : Tabs := (0,6,s0_C.map (mkCut true s0_Z),(RN (RN (RN (RL (1,0)) (RL (2,6))) (RL (1,7))) (RN (RN (RL (1,4)) (RL (5,6))) (RL (2,0)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s0_W : TabsP true s0_R s0_T s0_t := ⟨cutsGoodT s0_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s0_D1 : BTree StP := BL []
theorem s0_I1 : LevelNT true s0_T 1 s0_D1 := levelEmpty
noncomputable def s0_G2x0 : List StP := [([w39,w43,w46],[1,4,5,6,2,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s0_G2x0_ok : K true s0_T s0_t 1 s0_D1 s0_G2x0 = true := rfl
noncomputable def s0_D2 : BTree StP := (BL s0_G2x0)
theorem s0_I2 : LevelNT true s0_T 2 s0_D2 := (LL s0_B s0_W s0_I1 s0_G2x0_ok)
theorem s0_L : LowN true s0_R s0_T 3 := lowSearchT s0_B s0_I2 0 rfl
def s1_T : Nat := 0x0ac80ac80ac80ac8
def s1_R : List Nat := [0,1,2,3]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := rfl
def s1_Z : List SliceD := [(0x000000000000aaaa,3,[1,3,2]),(0x000000000000cccc,3,[0,2,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s1_Y : ∀ q ∈ s1_Z, SliceN true s1_R s1_T q := by
  unfold s1_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 1) s1_B s0_B s0_L rfl,mkSlice (w := 2) s1_B s0_B s0_L rfl,by simp⟩
def s1_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RL (0,[])) (RL (1,[])))
def s1_t : Tabs := (2,12,s1_C.map (mkCut true s1_Z),(RN (RN (RN (RN (RL (3,1)) (RL (9,0))) (RL (6,2))) (RN (RN (RL (9,1)) (RL (9,8))) (RL (9,12)))) (RN (RN (RN (RL (6,4)) (RL (9,5))) (RL (6,14))) (RN (RN (RL (3,2)) (RL (9,13))) (RL (6,12))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s1_W : TabsP true s1_R s1_T s1_t := ⟨cutsGoodT s1_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s1_D2 : BTree StP := BL []
theorem s1_I2 : LevelNT true s1_T 2 s1_D2 := levelEmpty
noncomputable def s1_G3x0 : List StP := [([w22,w43,w46,w68],[2,6,3,1,7]),([w13,w39,w46,w68],[4,5,2,1,3,8,7,9,10])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s1_G3x0_ok : K true s1_T s1_t 2 s1_D2 s1_G3x0 = true := rfl
noncomputable def s1_D3 : BTree StP := (BL s1_G3x0)
theorem s1_I3 : LevelNT true s1_T 3 s1_D3 := (LL s1_B s1_W s1_I2 s1_G3x0_ok)
noncomputable def s1_G4x0 : List StP := [([w39,w43,w46,w68],[2,11,5,12,6,3,1,4,13,14,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s1_G4x0_ok : K true s1_T s1_t 3 s1_D3 s1_G4x0 = true := rfl
noncomputable def s1_D4 : BTree StP := (BL s1_G4x0)
theorem s1_I4 : LevelNT true s1_T 4 s1_D4 := (LL s1_B s1_W s1_I3 s1_G4x0_ok)
theorem s1_L : LowN true s1_R s1_T 5 := lowSearchT s1_B s1_I4 0 rfl
def s2_T : Nat := 0xacacacacacacacac
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := rfl
def s2_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s2_Y : ∀ q ∈ s2_Z, SliceN true s2_R s2_T q := by
  intro q h; cases h
def s2_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s2_t : Tabs := (0,5,s2_C.map (mkCut true s2_Z),(RN (RN (RN (RL (2,0)) (RL (5,1))) (RL (2,6))) (RN (RL (2,1)) (RL (3,0)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s2_W : TabsP true s2_R s2_T s2_t := ⟨cutsGoodT s2_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s2_D1 : BTree StP := BL []
theorem s2_I1 : LevelNT true s2_T 1 s2_D1 := levelEmpty
noncomputable def s2_G2x0 : List StP := [([w39,w43,w46],[1,3,5,2,4])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s2_G2x0_ok : K true s2_T s2_t 1 s2_D1 s2_G2x0 = true := rfl
noncomputable def s2_D2 : BTree StP := (BL s2_G2x0)
theorem s2_I2 : LevelNT true s2_T 2 s2_D2 := (LL s2_B s2_W s2_I1 s2_G2x0_ok)
theorem s2_L : LowN true s2_R s2_T 3 := lowSearchT s2_B s2_I2 0 rfl
def s3_T : Nat := 0x88b088b088b088b0
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,3,11)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := rfl
def s3_Z : List SliceD := [(0x000000000000aaaa,3,[1,2,3]),(0x000000000000f0f0,3,[3,1,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s3_Y : ∀ q ∈ s3_Z, SliceN true s3_R s3_T q := by
  unfold s3_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 1) s3_B s2_B s2_L rfl,phaseSlice (w := 4) (flip := true) s0_B s0_L rfl,by simp⟩
def s3_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RL (0,[])) (RL (1,[])))
def s3_t : Tabs := (2,14,s3_C.map (mkCut true s3_Z),(RN (RN (RN (RN (RL (4,0)) (RL (5,0))) (RN (RL (7,3)) (RL (11,9)))) (RN (RN (RL (4,6)) (RL (11,1))) (RL (11,8)))) (RN (RN (RN (RL (11,3)) (RL (7,1))) (RN (RL (7,6)) (RL (11,10)))) (RN (RN (RL (4,12)) (RL (11,2))) (RL (4,8))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s3_W : TabsP true s3_R s3_T s3_t := ⟨cutsGoodT s3_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s3_D2 : BTree StP := BL []
theorem s3_I2 : LevelNT true s3_T 2 s3_D2 := levelEmpty
noncomputable def s3_G3x0 : List StP := [([0x8888888888888888,w43,w46,w68],[1,4,2,5,7]),([w14,w39,w43,w68],[3,6,1,2,9,10,8,7,12,11])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s3_G3x0_ok : K true s3_T s3_t 2 s3_D2 s3_G3x0 = true := rfl
noncomputable def s3_D3 : BTree StP := (BL s3_G3x0)
theorem s3_I3 : LevelNT true s3_T 3 s3_D3 := (LL s3_B s3_W s3_I2 s3_G3x0_ok)
noncomputable def s3_G4x0 : List StP := [([w39,w43,w46,w68],[3,13,6,1,4,2,14,5,15,16,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s3_G4x0_ok : K true s3_T s3_t 3 s3_D3 s3_G4x0 = true := rfl
noncomputable def s3_D4 : BTree StP := (BL s3_G4x0)
theorem s3_I4 : LevelNT true s3_T 4 s3_D4 := (LL s3_B s3_W s3_I3 s3_G4x0_ok)
theorem s3_L : LowN true s3_R s3_T 5 := lowSearchT s3_B s3_I4 0 rfl
def s4_T : Nat := 0x2aea2aea2aea2aea
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,6,14)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s4_slice : SliceN true s4_R s4_T (0x000000000000cccc,3,[0,2,3]) := mkSlice (w := 2) s4_B s0_B s0_L rfl
theorem s4_L : LowN true s4_R s4_T 4 := lowProjected (k := 3) s4_B s4_slice (by decide)
def s5_T : Nat := 0x0efe0efe0efe0efe
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s5_slice : SliceN true s5_R s5_T (0x0000000000003333,3,[0,2,3]) := mkSlice (w := 0) s5_B s0_B s0_L rfl
theorem s5_L : LowN true s5_R s5_T 4 := lowProjected (k := 3) s5_B s5_slice (by decide)
def s6_T : Nat := 0x02ce02ce02ce02ce
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s6_slice : SliceN true s6_R s6_T (0x0000000000000f0f,3,[0,1,3]) := mkSlice (w := 0) s6_B s0_B s0_L rfl
theorem s6_L : LowN true s6_R s6_T 4 := lowProjected (k := 3) s6_B s6_slice (by decide)
def s7_T : Nat := 0x0aca0aca0aca0aca
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,6,14)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s7_slice : SliceN true s7_R s7_T (0x00000000000000ff,3,[1,0,2]) := mkSlice (w := 0) s7_B s2_B s2_L rfl
theorem s7_L : LowN true s7_R s7_T 4 := lowProjected (k := 3) s7_B s7_slice (by decide)
def s8_T : Nat := 0x02ee02ee02ee02ee
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s8_slice : SliceN true s8_R s8_T (0x0000000000000f0f,3,[0,1,3]) := mkSlice (w := 0) s8_B s0_B s0_L rfl
theorem s8_L : LowN true s8_R s8_T 4 := lowProjected (k := 3) s8_B s8_slice (by decide)
def s9_T : Nat := 0xaaecaaecaaecaaec
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s9_slice : SliceN true s9_R s9_T (0x0000000000000f0f,3,[0,1,3]) := mkSlice (w := 0) s9_B s2_B s2_L rfl
theorem s9_L : LowN true s9_R s9_T 4 := lowProjected (k := 3) s9_B s9_slice (by decide)
def s10_T : Nat := 0xeee2eee2eee2eee2
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,2,10)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s10_slice : SliceN true s10_R s10_T (0x00000000000000ff,3,[2,0,1]) := mkSlice (w := 0) s10_B s2_B s2_L rfl
theorem s10_L : LowN true s10_R s10_T 4 := lowProjected (k := 3) s10_B s10_slice (by decide)
def s11_T : Nat := 0x02cefaca02cefaca
def s11_R : List Nat := [0,1,2,3,4]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,4,12),(4,2,18)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := rfl
def s11_Z : List SliceD := [(0x0000000055555555,5,[1,2,3,4]),(0x00000000aaaaaaaa,5,[4,3,2,1]),(0x000000000f0f0f0f,4,[0,1,4,3]),(0x00000000cccccccc,4,[0,2,4,3]),(0x000000000c0c0c0c,3,[0,4,3]),(0x000000000f0f0000,3,[0,1,3]),(0x0000000050505050,3,[1,3,4]),(0x00000000ffff0000,4,[0,1,2,3]),(0x0000000033333333,4,[0,3,2,4]),(0x00000000ff00ff00,4,[0,2,1,4]),(0x0000000000ff00ff,4,[1,0,4,2]),(0x000000000000ffff,4,[0,2,1,3]),(0x0000000000003333,3,[3,0,2]),(0x00000000000000ff,3,[1,0,2])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s11_Y : ∀ q ∈ s11_Z, SliceN true s11_R s11_T q := by
  unfold s11_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s11_B s1_B s1_L rfl,phaseSlice (w := 1) (flip := true) s3_B s3_L rfl,mkSlice (w := 0) s11_B s4_B s4_L rfl,mkSlice (w := 2) s11_B s5_B s5_L rfl,mkSlice (w := 2) s11_B s0_B s0_L rfl,mkSlice (w := 16) s11_B s0_B s0_L rfl,mkSlice (w := 4) s11_B s0_B s0_L rfl,mkSlice (w := 16) s11_B s6_B s6_L rfl,mkSlice (w := 0) s11_B s7_B s7_L rfl,mkSlice (w := 8) s11_B s8_B s8_L rfl,mkSlice (w := 0) s11_B s9_B s9_L rfl,mkSlice (w := 0) s11_B s10_B s10_L rfl,mkSlice (w := 0) s11_B s2_B s2_L rfl,mkSlice (w := 0) s11_B s2_B s2_L rfl,by simp⟩
def s11_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RL (0,[])) (RL (11,[]))) (RL (6,[]))) (RN (RN (RL (1,[(2,2,3)])) (RL (0,[(1,0,2)]))) (RL (8,[])))) (RN (RN (RN (RL (2,[])) (RL (13,[]))) (RL (7,[(2,0,2)]))) (RN (RN (RL (4,[])) (RL (1,[(0,0,1)]))) (RL (10,[]))))) (RN (RN (RN (RN (RL (1,[])) (RL (12,[]))) (RL (0,[(1,1,3)]))) (RN (RN (RL (3,[(1,0,1)])) (RL (0,[(2,0,2)]))) (RL (9,[])))) (RN (RN (RN (RL (1,[(1,2,3)])) (RL (3,[]))) (RL (0,[(2,1,3)]))) (RN (RN (RL (5,[])) (RL (11,[(1,2,3)]))) (RL (7,[]))))))
def s11_t : Tabs := (24,69,s11_C.map (mkCut true s11_Z),(RN (RN (RN (RN (RN (RN (RN (RL (18,26)) (RL (17,20))) (RL (9,0))) (RN (RL (1,4)) (RL (12,10)))) (RN (RN (RL (25,27)) (RL (6,30))) (RN (RL (25,24)) (RL (7,31))))) (RN (RN (RN (RN (RL (12,28)) (RL (23,21))) (RL (17,27))) (RN (RL (25,29)) (RL (22,20)))) (RN (RN (RL (3,2)) (RL (1,20))) (RN (RL (12,24)) (RL (12,30)))))) (RN (RN (RN (RN (RN (RL (1,0)) (RL (19,20))) (RL (14,4))) (RN (RL (7,5)) (RL (17,5)))) (RN (RN (RL (12,8)) (RL (17,28))) (RN (RL (12,0)) (RL (11,4))))) (RN (RN (RN (RL (11,27)) (RL (3,4))) (RN (RL (3,27)) (RL (3,0)))) (RN (RN (RL (17,16)) (RL (6,10))) (RN (RL (18,24)) (RL (14,2))))))) (RN (RN (RN (RN (RN (RN (RL (6,4)) (RL (17,29))) (RL (13,29))) (RN (RL (1,5)) (RL (14,26)))) (RN (RN (RL (9,8)) (RL (11,10))) (RN (RL (1,8)) (RL (9,29))))) (RN (RN (RN (RL (6,2)) (RL (1,21))) (RN (RL (22,30)) (RL (1,2)))) (RN (RN (RL (17,21)) (RL (3,5))) (RN (RL (14,30)) (RL (13,28)))))) (RN (RN (RN (RN (RN (RL (12,4)) (RL (22,28))) (RL (14,10))) (RN (RL (19,27)) (RL (18,0)))) (RN (RN (RL (13,5)) (RL (1,16))) (RN (RL (12,20)) (RL (11,26))))) (RN (RN (RN (RL (18,2)) (RL (6,0))) (RN (RL (9,27)) (RL (6,26)))) (RN (RN (RL (18,16)) (RL (6,20))) (RN (RL (25,28)) (RL (14,8)))))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s11_W : TabsP true s11_R s11_T s11_t := ⟨cutsGoodT s11_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s11_D3 : BTree StP := BL []
theorem s11_I3 : LevelNT true s11_T 3 s11_D3 := levelEmpty
noncomputable def s11_G4x0 : List StP := [([w13,w53,w56,w68,w73],[3,7,8,13,17,59,16,1,33,37,45]),([0x3232fafa3232fafa,w43,w46,w68,w73],[3,17,16,4,2,5,8,6,33,31,43]),([w43,0xcece0a0acece0a0a,w46,w68,w73],[3,11,2,1,4,5,60,54,6,17]),([w22,w43,w60,w68,w77],[3,2,25,9,11,6,56,7])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s11_G4x0_ok : K true s11_T s11_t 3 s11_D3 s11_G4x0 = true := rfl
noncomputable def s11_D4 : BTree StP := (BL s11_G4x0)
theorem s11_I4 : LevelNT true s11_T 4 s11_D4 := (LL s11_B s11_W s11_I3 s11_G4x0_ok)
noncomputable def s11_G5x0 : List StP := [([w43,w53,w56,w68,w73],[3,4,5,1,17,8,32,39,10,15,16,67,75,73,0]),([w25,w43,w53,w68,w73],[1,4,7,3,5,16,9,8,17,32,13,10,15,39,11,77,73,74]),([w41,w43,w46,w53,w68,w73],[5,8,17,3,42,7,16,4,9,1,39,31,6,43,78,72]),([w13,w43,w46,w53,w68,w73],[7,17,3,8,13,9,4,5,2,1,35,6,43,33,78,72,0]),([w22,w41,w43,w46,w68,w73],[5,7,3,42,6,36,11,4,17,9,1,31,2,8]),([w13,w22,w43,w46,w68,w73],[7,3,11,6,8,13,5,4,2,1,17,26,9,35]),([w13,w39,w46,w56,w68,w73],[3,7,6,4,13,8,49,16,1,26,5,18,37,24,88,0]),([w39,w43,w46,w54,w73],[4,5,3,6,14,7,2,12,15,19,16,1,76,84]),([0x00fc00fc00fc00fc,w39,w43,w46,w73],[4,5,3,27,37,2,13,1,7,66,12,8,15,6,76]),([w39,w46,0xfcccfcccfcccfccc,w68,w73],[9,10,49,14,5,2,1,7,13,20,68,8,88,72,89]),([0x0ccc0ccc0ccc0ccc,w39,w46,w68,w73],[3,2,9,18,4,5,1,7,6,12,13,10,15,11,14,8,72]),([w39,w43,w46,w68,0xffff00f0ffff00f0],[5,3,41,2,11,51,9,57,7,8,10,15,76,85]),([w39,w43,w46,w68,0xff0f0000ff0f0000],[3,2,9,6,21,4,5,7,1,12,13,10,15,8,72])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s11_G5x0_ok : K true s11_T s11_t 4 s11_D4 s11_G5x0 = true := rfl
noncomputable def s11_G5x1 : List StP := [([w39,w43,w46,0xff00ffccff00ffcc,w73],[4,3,69,13,6,14,41,1,16,12,9,5,23,77,83])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s11_G5x1_ok : K true s11_T s11_t 4 s11_D4 s11_G5x1 = true := rfl
noncomputable def s11_G5x2 : List StP := [([w16,w43,w46,w53,w68,w73],[2,16,17,3,65,15,4,1,8,9,6,32,33,7,23]),([w16,w22,w43,w46,w68,w73],[2,9,3,6,15,4,16,7,1,8,17,26,27,29,23,78,72]),([w39,w43,w46,w55,w68],[5,4,3,6,18,7,12,2,19,1,76,88]),([w39,w43,w46,0xff33ff00ff33ff00,w73],[4,28,3,6,15,14,2,37,1,12,7,8,76])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s11_G5x2_ok : K true s11_T s11_t 4 s11_D4 s11_G5x2 = true := rfl
noncomputable def s11_G5x3 : List StP := [([w43,w46,w53,w60,w68,w73],[16,17,3,32,25,9,2,6,1,7,28,8,4]),([w22,w43,w46,w60,w68,w73],[2,9,3,25,11,6,8,17,1,7,28,4,78,72,0]),([w8,w39,w43,w46,w68],[5,4,3,38,6,13,24,2,1,12,7,8,10,58,76]),([w39,w43,w46,w68,0xffcc0000ffcc0000],[4,5,3,6,25,21,2,9,1,12,7,8,76]),([0x0000ffcc0000ffcc,w39,w43,w46,w68],[5,3,22,52,10,18,6,8,9,7,20,11,76,85]),([0x3333303033333030,w39,w46,w68,w73],[4,5,15,40,10,14,2,1,9,24,12,52,64,76]),([w17,w39,w43,w46,w73],[4,2,3,9,27,14,15,23,12,1,13,5,63,77,83])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s11_G5x3_ok : K true s11_T s11_t 4 s11_D4 s11_G5x3 = true := rfl
noncomputable def s11_G5x4 : List StP := [([0x3030f0f03030f0f0,w39,w43,w68,w73],[3,6,16,1,12,7,5,14,19,11,13,10,15,9,8,72])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s11_G5x4_ok : K true s11_T s11_t 4 s11_D4 s11_G5x4 = true := rfl
noncomputable def s11_G5x5 : List StP := [([w22,w43,w68,w73,w77],[3,2,4,9,20,6,11,29,13,10,50,7,80,79,0]),([w6,w22,w43,w68,w73],[16,1,4,3,2,8,9,7,11,6,20,13,10,15,17,29,76,81,79]),([w39,w43,0xfcfcf0f0fcfcf0f0,w68,w73],[12,15,1,11,13,6,5,50,14,78,88]),([w39,w43,w46,w60,w68,w77],[3,2,9,51,21,8,4,62,5,26,44,18,41,7,87,83,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s11_G5x5_ok : K true s11_T s11_t 4 s11_D4 s11_G5x5 = true := rfl
noncomputable def s11_G5x6 : List StP := [([w42,w43,w46,w53,w68,w73],[4,1,17,3,5,2,7,55,6,45,77,78,0]),([w39,w43,w46,0xff003300ff003300,w73],[2,4,3,6,9,14,12,5,13,10,1,8,34,11,77]),([w39,0xcc00ff00cc00ff00,w43,w46,w73],[4,3,30,2,6,14,12,7,1,10,15,8,16,19,11,76,84]),([w39,0xccccffccccccffcc,w46,w68,w73],[3,61,22,2,9,6,20,24,14,8,10,15,11,76,93]),([w39,0xcccc00cccccc00cc,w46,w68,w73],[2,4,3,6,9,14,12,5,13,10,1,8,34,11,77])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s11_G5x6_ok : K true s11_T s11_t 4 s11_D4 s11_G5x6 = true := rfl
noncomputable def s11_G5x7 : List StP := [([w22,w42,w43,w46,w68,w73],[4,1,3,6,5,2,17,26,44,16,11,76,78,0]),([w39,0xccccc0c0ccccc0c0,w46,w68,w73],[2,4,3,11,9,14,12,10,77,87]),([w39,w43,w46,w64,w73],[2,4,3,6,9,21,12,5,13,25,1,8,34,77])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s11_G5x7_ok : K true s11_T s11_t 4 s11_D4 s11_G5x7 = true := rfl
noncomputable def s11_D5 : BTree StP := (BN (BN (BN (BN (BN (BN (BL s11_G5x0) (BL s11_G5x1)) (BL [])) (BN (BL s11_G5x2) (BL s11_G5x3))) (BL [])) (BL s11_G5x4)) (BN (BN (BL s11_G5x5) (BL s11_G5x6)) (BL s11_G5x7)))
theorem s11_I5 : LevelNT true s11_T 5 s11_D5 := (LN (LN (LN (LN (LN (LN (LL s11_B s11_W s11_I4 s11_G5x0_ok) (LL s11_B s11_W s11_I4 s11_G5x1_ok)) levelEmpty) (LN (LL s11_B s11_W s11_I4 s11_G5x2_ok) (LL s11_B s11_W s11_I4 s11_G5x3_ok))) levelEmpty) (LL s11_B s11_W s11_I4 s11_G5x4_ok)) (LN (LN (LL s11_B s11_W s11_I4 s11_G5x5_ok) (LL s11_B s11_W s11_I4 s11_G5x6_ok)) (LL s11_B s11_W s11_I4 s11_G5x7_ok)))
noncomputable def s11_G6x0 : List StP := [([w43,w46,w53,w68,w73],[16,4,1,5,8,2,17,32,3,9,6,10,71,76,77,78,70,0]),([w22,w43,w46,w68,w73],[2,9,4,20,5,7,11,6,3,8,17,10,70,76,77,78,71,0]),([w39,0xc0c0c0c0c0c0c0c0,w43,w46,w68,w73],[22,13,5,14,11,16,7,12,9,10,30,1,2,6,46,8,87,72,70,71,83,84]),([w39,w43,w46,w56,w68,w73],[3,4,5,1,2,6,10,15,8,46,16,53,18,76,78,84,83,86,85,0]),([0x0c0c0c0c0c0c0c0c,w39,w43,w46,w68,w73],[4,5,3,11,2,14,1,7,12,10,15,8,16,6,40,76,82]),([w25,w39,w43,w46,w68,w73],[4,3,7,5,16,9,6,12,1,13,10,2,18,40,36,8,77,70,71,89,83,84,74,0]),([w39,w41,w43,w46,w68,w73],[42,36,5,7,18,2,4,3,19,16,12,9,31,8,88,76,78,71,82,0]),([w39,w43,w46,w68,0xffccffccffccffcc,w73],[3,5,6,22,14,9,20,7,8,10,15,31,2,11,76,87,90,88,71,85,0]),([w13,w39,w43,w46,w68,w73],[13,6,7,8,4,9,14,5,2,1,12,35,87,83,78,76,71,91,0]),([0x3300330033003300,w39,w43,w46,w68,w73],[5,11,10,18,7,2,1,9,4,19,20,16,35,8,76,88,70,71]),([w39,w43,0xf000f000f000f000,w46,w68,w73],[5,9,2,1,6,18,20,7,11,4,47,8,76,88,70,71,0]),([w39,w43,w46,w68,0xfff0fff0fff0fff0,w73],[7,16,3,12,22,11,19,8,10,21,5,9,13,15,36,47,18,1,78,82,89,84,72,86,85]),([w14,w39,w43,w46,w68,w73],[5,3,16,19,1,11,7,21,15,18,4,20,27,8,76,83,77,70,71,0]),([w23,w39,w43,w46,w68,w73],[9,7,3,2,12,6,22,10,14,5,8,11,1,13,15,27,78,84,89,82,85,86])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s11_G6x0_ok : K true s11_T s11_t 5 s11_D5 s11_G6x0 = true := rfl
noncomputable def s11_G6x1 : List StP := [([w39,w43,w46,w60,w68,w73],[25,21,2,9,6,4,8,3,12,7,28,87,77,92,78,84,0]),([w39,w43,w46,w68,w73,w79],[9,10,11,2,14,13,1,6,20,5,28,4,8,88,77,83]),([w9,w39,w43,w46,w68,w73],[10,11,9,2,14,13,1,4,7,20,8,6,23,88,77,87,70,71,89,0]),([w16,w39,w43,w46,w68,w73],[15,16,14,4,19,6,5,7,13,12,1,8,23,88,83,78,71,89,82,72,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s11_G6x1_ok : K true s11_T s11_t 5 s11_D5 s11_G6x1 = true := rfl
noncomputable def s11_G6x2 : List StP := [([w39,w42,w43,w46,w68,w73],[4,15,14,1,6,2,5,19,13,12,34,7,48,88,77,70,71,76,78,0]),([w39,w43,w46,w68,w73,w76],[4,3,6,30,18,16,12,7,1,10,15,9,8,48,2,11,14,5,76,70,71,86,84,83,82]),([w5,w39,w43,w46,w68,w73],[13,6,1,12,14,16,10,9,2,7,5,24,11,87,77,70,71,83,84,0]),([w26,w39,w43,w46,w68,w73],[14,15,4,6,12,30,16,5,2,19,7,1,24,76,88,70,71,0]),([w39,w43,0xf0f00000f0f00000,w46,w68,w73],[22,2,15,6,9,8,18,12,1,10,7,53,11,14,5,29,87,72,70,71,83,84]),([w39,w43,w46,w68,w73,w77],[3,2,4,9,14,5,10,1,13,30,29,18,7,77,78,82,89,84,83,0]),([w6,w39,w43,w46,w68,w73],[4,3,16,19,8,7,14,12,1,10,15,18,5,9,21,38,76,70,71,85,83,84,81,0]),([w24,w39,w43,w46,w68,w73],[2,4,3,9,6,5,18,12,1,13,10,14,7,11,38,77,86])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s11_G6x2_ok : K true s11_T s11_t 5 s11_D5 s11_G6x2 = true := rfl
noncomputable def s11_D6 : BTree StP := (BN (BN (BN (BN (BN (BN (BL s11_G6x0) (BL [])) (BL [])) (BL s11_G6x1)) (BL [])) (BL [])) (BL s11_G6x2))
theorem s11_I6 : LevelNT true s11_T 6 s11_D6 := (LN (LN (LN (LN (LN (LN (LL s11_B s11_W s11_I5 s11_G6x0_ok) levelEmpty) levelEmpty) (LL s11_B s11_W s11_I5 s11_G6x1_ok)) levelEmpty) levelEmpty) (LL s11_B s11_W s11_I5 s11_G6x2_ok))
noncomputable def s11_G7x0 : List StP := [([w39,w43,w46,w68,w73],[3,2,9,6,4,5,7,1,14,10,13,15,11,8,71,70,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s11_G7x0_ok : K true s11_T s11_t 6 s11_D6 s11_G7x0 = true := rfl
noncomputable def s11_D7 : BTree StP := (BL s11_G7x0)
theorem s11_I7 : LevelNT true s11_T 7 s11_D7 := (LL s11_B s11_W s11_I6 s11_G7x0_ok)
theorem s11_L : LowN true s11_R s11_T 8 := lowSearchT s11_B s11_I7 0 rfl
def s12_T : Nat := 0x02ca02ca02ca02ca
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,3,11)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := rfl
def s12_Z : List SliceD := [(0x000000000000aaaa,3,[3,2,1]),(0x00000000000000ff,3,[1,0,2])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s12_Y : ∀ q ∈ s12_Z, SliceN true s12_R s12_T q := by
  unfold s12_Z
  simp only [List.forall_mem_cons]
  exact ⟨phaseSlice (w := 1) (flip := true) s2_B s2_L rfl,mkSlice (w := 0) s12_B s2_B s2_L rfl,by simp⟩
def s12_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RL (0,[])) (RL (1,[])))
def s12_t : Tabs := (2,11,s12_C.map (mkCut true s12_Z),(RN (RN (RN (RN (RL (6,4)) (RL (1,5))) (RL (6,2))) (RN (RN (RL (3,2)) (RL (9,13))) (RL (9,11)))) (RN (RN (RN (RL (1,0)) (RL (9,8))) (RL (6,14))) (RN (RL (3,11)) (RL (1,4))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s12_W : TabsP true s12_R s12_T s12_t := ⟨cutsGoodT s12_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s12_D2 : BTree StP := BL []
theorem s12_I2 : LevelNT true s12_T 2 s12_D2 := levelEmpty
noncomputable def s12_G3x0 : List StP := [([w22,w43,w46,w68],[6,7,1,4,8]),([w13,w39,w43,w46],[2,9,5,3,1])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s12_G3x0_ok : K true s12_T s12_t 2 s12_D2 s12_G3x0 = true := rfl
noncomputable def s12_D3 : BTree StP := (BL s12_G3x0)
theorem s12_I3 : LevelNT true s12_T 3 s12_D3 := (LL s12_B s12_W s12_I2 s12_G3x0_ok)
noncomputable def s12_G4x0 : List StP := [([w39,w43,w46,w68],[2,1,7,5,11,6,4,3,10,12,13,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s12_G4x0_ok : K true s12_T s12_t 3 s12_D3 s12_G4x0 = true := rfl
noncomputable def s12_D4 : BTree StP := (BL s12_G4x0)
theorem s12_I4 : LevelNT true s12_T 4 s12_D4 := (LL s12_B s12_W s12_I3 s12_G4x0_ok)
theorem s12_L : LowN true s12_R s12_T 5 := lowSearchT s12_B s12_I4 0 rfl
def s13_T : Nat := 0x08a808a808a808a8
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s13_slice : SliceN true s13_R s13_T (0x000000000000aaaa,3,[1,2,3]) := mkSlice (w := 1) s13_B s0_B s0_L rfl
theorem s13_L : LowN true s13_R s13_T 4 := lowProjected (k := 3) s13_B s13_slice (by decide)
def s14_T : Nat := 0x02cafaca02cafaca
def s14_R : List Nat := [0,1,2,3,4]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,4,12),(4,11,27)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := rfl
def s14_Z : List SliceD := [(0x00000000aaaaaaaa,5,[4,3,2,1]),(0x00000000ffff0000,5,[0,1,2,3]),(0x0000000033333333,4,[0,3,2,4]),(0x0000000050505050,3,[1,3,4]),(0x0000000055555555,4,[2,1,3,4]),(0x00000000ff00ff00,4,[0,2,1,4]),(0x00000000000000ff,3,[1,0,2])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_Y : ∀ q ∈ s14_Z, SliceN true s14_R s14_T q := by
  unfold s14_Z
  simp only [List.forall_mem_cons]
  exact ⟨phaseSlice (w := 1) (flip := true) s3_B s3_L rfl,mkSlice (w := 16) s14_B s12_B s12_L rfl,mkSlice (w := 0) s14_B s7_B s7_L rfl,mkSlice (w := 4) s14_B s0_B s0_L rfl,mkSlice (w := 0) s14_B s13_B s13_L rfl,mkSlice (w := 8) s14_B s8_B s8_L rfl,mkSlice (w := 0) s14_B s2_B s2_L rfl,by simp⟩
def s14_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (0,[])) (RL (1,[]))) (RL (4,[]))) (RN (RL (2,[])) (RL (5,[])))) (RN (RN (RN (RL (1,[(2,0,2)])) (RL (0,[(0,0,1)]))) (RL (0,[(2,2,3)]))) (RN (RL (3,[])) (RL (6,[])))))
def s14_t : Tabs := (10,23,s14_C.map (mkCut true s14_Z),(RN (RN (RN (RN (RN (RL (6,4)) (RL (9,0))) (RL (12,8))) (RN (RN (RL (1,0)) (RL (22,18))) (RL (1,5)))) (RN (RN (RN (RL (12,28)) (RL (13,5))) (RL (1,4))) (RN (RN (RL (12,4)) (RL (25,29))) (RL (3,0))))) (RN (RN (RN (RN (RL (11,27)) (RL (9,8))) (RL (19,27))) (RN (RN (RL (6,2)) (RL (25,24))) (RL (1,8)))) (RN (RN (RN (RL (25,27)) (RL (17,16))) (RL (3,27))) (RN (RL (3,2)) (RL (6,0)))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_W : TabsP true s14_R s14_T s14_t := ⟨cutsGoodT s14_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s14_D3 : BTree StP := BL []
theorem s14_I3 : LevelNT true s14_T 3 s14_D3 := levelEmpty
noncomputable def s14_G4x0 : List StP := [([w22,w43,w46,w60,w68],[1,4,5,9,3,6,2,11,14,17,12])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_G4x0_ok : K true s14_T s14_t 3 s14_D3 s14_G4x0 = true := rfl
noncomputable def s14_D4 : BTree StP := (BL s14_G4x0)
theorem s14_I4 : LevelNT true s14_T 4 s14_D4 := (LL s14_B s14_W s14_I3 s14_G4x0_ok)
noncomputable def s14_G5x0 : List StP := [([w22,w43,w46,w68,w73],[1,4,7,10,3,2,5,9,21,8,18,20,11,24,25,0]),([w25,w39,w43,w46,w68,w73],[5,10,7,2,3,6,4,1,13,15,16,29,28]),([w39,w43,w46,w60,w68],[22,4,23,1,6,3,2,7,8,19,12,31,30,33,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_G5x0_ok : K true s14_T s14_t 4 s14_D4 s14_G5x0 = true := rfl
noncomputable def s14_D5 : BTree StP := (BL s14_G5x0)
theorem s14_I5 : LevelNT true s14_T 5 s14_D5 := (LL s14_B s14_W s14_I4 s14_G5x0_ok)
noncomputable def s14_G6x0 : List StP := [([w39,w43,w46,w68,w73],[5,1,6,7,4,10,9,3,2,8,32,24,30,31,26,27,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_G6x0_ok : K true s14_T s14_t 5 s14_D5 s14_G6x0 = true := rfl
noncomputable def s14_D6 : BTree StP := (BL s14_G6x0)
theorem s14_I6 : LevelNT true s14_T 6 s14_D6 := (LL s14_B s14_W s14_I5 s14_G6x0_ok)
theorem s14_L : LowN true s14_R s14_T 7 := lowSearchT s14_B s14_I6 0 rfl
def s15_T : Nat := 0x0aea0aea0aea0aea
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
theorem s15_B : baseOK s15_T s15_R s15_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s15_slice : SliceN true s15_R s15_T (0x000000000000cccc,3,[0,2,3]) := mkSlice (w := 2) s15_B s0_B s0_L rfl
theorem s15_L : LowN true s15_R s15_T 4 := lowProjected (k := 3) s15_B s15_slice (by decide)
def s16_T : Nat := 0x02aaeeaa02aaeeaa
def s16_R : List Nat := [0,1,2,3,4]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,25,29),(3,2,10),(4,10,26)]
theorem s16_B : baseOK s16_T s16_R s16_E = true := rfl
def s16_Z : List SliceD := [(0x000000000f0f0f0f,4,[0,1,3,4]),(0x00000000f0f0f0f0,4,[0,1,3,4]),(0x00000000ff00ff00,4,[0,1,2,4])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s16_Y : ∀ q ∈ s16_Z, SliceN true s16_R s16_T q := by
  unfold s16_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s16_B s4_B s4_L rfl,mkSlice (w := 4) s16_B s15_B s15_L rfl,mkSlice (w := 8) s16_B s8_B s8_L rfl,by simp⟩
def s16_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RL (1,[])))
def s16_t : Tabs := (3,10,s16_C.map (mkCut true s16_Z),(RN (RN (RN (RN (RL (1,0)) (RL (25,27))) (RL (10,26))) (RN (RL (10,2)) (RL (17,16)))) (RN (RN (RN (RL (3,2)) (RL (25,29))) (RL (13,29))) (RN (RL (10,8)) (RL (21,29))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s16_W : TabsP true s16_R s16_T s16_t := ⟨cutsGoodT s16_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s16_D4 : BTree StP := BL []
theorem s16_I4 : LevelNT true s16_T 4 s16_D4 := levelEmpty
noncomputable def s16_G5x0 : List StP := [([w39,w43,w46,w68,w73],[1,4,10,3,8,5,6,9,2,7,12,13,11])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s16_G5x0_ok : K true s16_T s16_t 4 s16_D4 s16_G5x0 = true := rfl
noncomputable def s16_D5 : BTree StP := (BL s16_G5x0)
theorem s16_I5 : LevelNT true s16_T 5 s16_D5 := (LL s16_B s16_W s16_I4 s16_G5x0_ok)
theorem s16_L : LowN true s16_R s16_T 6 := lowSearchT s16_B s16_I5 0 rfl
def s17_T : Nat := 0xaaacaaacaaacaaac
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem s17_B : baseOK s17_T s17_R s17_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s17_slice : SliceN true s17_R s17_T (0x00000000000000ff,3,[0,1,2]) := mkSlice (w := 0) s17_B s2_B s2_L rfl
theorem s17_L : LowN true s17_R s17_T 4 := lowProjected (k := 3) s17_B s17_slice (by decide)
def s18_T : Nat := 0xeefaeefaeefaeefa
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
theorem s18_B : baseOK s18_T s18_R s18_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s18_slice : SliceN true s18_R s18_T (0x0000000000005555,3,[1,2,3]) := mkSlice (w := 0) s18_B s2_B s2_L rfl
theorem s18_L : LowN true s18_R s18_T 4 := lowProjected (k := 3) s18_B s18_slice (by decide)
def s19_T : Nat := 0x0002fcee0002fcee
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,1,9),(4,2,18)]
theorem s19_B : baseOK s19_T s19_R s19_E = true := rfl
def s19_Z : List SliceD := [(0x0000000033333333,5,[0,2,3,4]),(0x000000000f0f0f0f,4,[0,1,3,4]),(0x00000000aaaaaaaa,4,[4,3,1,2]),(0x000000000a0a0a0a,3,[4,3,1]),(0x0000000000ff00ff,4,[0,1,2,4]),(0x00000000000f000f,3,[0,1,4]),(0x000000000000ffff,4,[1,2,0,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s19_Y : ∀ q ∈ s19_Z, SliceN true s19_R s19_T q := by
  unfold s19_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s19_B s12_B s12_L rfl,mkSlice (w := 0) s19_B s6_B s6_L rfl,phaseSlice (w := 1) (flip := true) s17_B s17_L rfl,phaseSlice (w := 1) (flip := true) s2_B s2_L rfl,mkSlice (w := 0) s19_B s8_B s8_L rfl,mkSlice (w := 0) s19_B s0_B s0_L rfl,mkSlice (w := 0) s19_B s18_B s18_L rfl,by simp⟩
def s19_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (0,[])) (RL (1,[(2,0,2)]))) (RL (4,[]))) (RN (RL (2,[])) (RL (5,[])))) (RN (RN (RN (RL (1,[])) (RL (6,[]))) (RL (0,[(1,0,2)]))) (RN (RL (3,[])) (RL (0,[(2,0,2)])))))
def s19_t : Tabs := (10,38,s19_C.map (mkCut true s19_Z),(RN (RN (RN (RN (RN (RN (RL (1,0)) (RL (6,18))) (RL (10,9))) (RN (RL (2,4)) (RL (17,24)))) (RN (RN (RN (RL (12,4)) (RL (13,9))) (RL (11,9))) (RN (RL (10,26)) (RL (2,19))))) (RN (RN (RN (RN (RL (2,18)) (RL (13,4))) (RL (1,8))) (RN (RL (5,21)) (RL (1,4)))) (RN (RN (RL (17,21)) (RL (12,20))) (RN (RL (2,8)) (RL (5,0)))))) (RN (RN (RN (RN (RN (RL (2,0)) (RL (6,22))) (RL (10,18))) (RN (RL (5,4)) (RL (17,25)))) (RN (RN (RN (RL (17,16)) (RL (17,18))) (RL (12,0))) (RN (RL (17,19)) (RL (3,8))))) (RN (RN (RN (RN (RL (12,8)) (RL (13,8))) (RL (3,19))) (RN (RL (6,4)) (RL (1,21)))) (RN (RN (RL (1,9)) (RL (12,28))) (RN (RL (10,8)) (RL (6,0))))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s19_W : TabsP true s19_R s19_T s19_t := ⟨cutsGoodT s19_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s19_D3 : BTree StP := BL []
theorem s19_I3 : LevelNT true s19_T 3 s19_D3 := levelEmpty
noncomputable def s19_G4x0 : List StP := [([w12,w43,w46,w73,w79],[1,2,6,23,18,5,38,27,31,9,32,15,22,3,47]),([0x0f0f0f000f0f0f00,w39,w43,w68,w73],[1,4,16,22,13,28,2,36,8,17,25])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s19_G4x0_ok : K true s19_T s19_t 3 s19_D3 s19_G4x0 = true := rfl
noncomputable def s19_D4 : BTree StP := (BL s19_G4x0)
theorem s19_I4 : LevelNT true s19_T 4 s19_D4 := (LL s19_B s19_W s19_I3 s19_G4x0_ok)
noncomputable def s19_G5x0 : List StP := [([w43,w46,w68,0xffaaffaaffaaffaa,w73],[12,11,10,19,3,14,4,7,25,6,30,5,45,44,41]),([w12,w43,w46,w68,w73],[2,4,3,7,11,5,1,14,12,16,13,10,6,19,46,43,41,47,0]),([w12,w39,w43,w46,w68,w73],[2,4,7,3,14,20,5,1,8,35,9,15,18,41]),([w3,w39,w43,w46,w68,w73],[2,4,5,21,8,37,3,24,1,20,6,29,9]),([w39,w43,w46,w68,w73,w77],[1,2,5,8,10,34,12,11,17,15,33,7,4,23,3]),([w39,w43,w46,w68,w73,w79],[1,2,7,4,6,16,13,26,17,9,24,18,8,3,40,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s19_G5x0_ok : K true s19_T s19_t 4 s19_D4 s19_G5x0 = true := rfl
noncomputable def s19_D5 : BTree StP := (BL s19_G5x0)
theorem s19_I5 : LevelNT true s19_T 5 s19_D5 := (LL s19_B s19_W s19_I4 s19_G5x0_ok)
noncomputable def s19_G6x0 : List StP := [([w39,w43,w46,w68,w73],[1,2,4,5,3,7,26,11,21,10,6,12,13,14,39,42,45,48,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s19_G6x0_ok : K true s19_T s19_t 5 s19_D5 s19_G6x0 = true := rfl
noncomputable def s19_D6 : BTree StP := (BL s19_G6x0)
theorem s19_I6 : LevelNT true s19_T 6 s19_D6 := (LL s19_B s19_W s19_I5 s19_G6x0_ok)
theorem s19_L : LowN true s19_R s19_T 7 := lowSearchT s19_B s19_I6 0 rfl
def s20_T : Nat := 0xeac8eac8eac8eac8
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s20_B : baseOK s20_T s20_R s20_E = true := rfl
def s20_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s20_Y : ∀ q ∈ s20_Z, SliceN true s20_R s20_T q := by
  intro q h; cases h
def s20_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s20_t : Tabs := (0,9,s20_C.map (mkCut true s20_Z),(RN (RN (RN (RN (RL (3,1)) (RL (9,12))) (RL (6,10))) (RN (RL (6,2)) (RL (9,0)))) (RN (RN (RL (3,2)) (RL (6,12))) (RN (RL (6,4)) (RL (9,1))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s20_W : TabsP true s20_R s20_T s20_t := ⟨cutsGoodT s20_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s20_D2 : BTree StP := BL []
theorem s20_I2 : LevelNT true s20_T 2 s20_D2 := levelEmpty
noncomputable def s20_G3x0 : List StP := [([w39,w43,w46,w68],[4,2,3,8,1,9,7,6,5])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s20_G3x0_ok : K true s20_T s20_t 2 s20_D2 s20_G3x0 = true := rfl
noncomputable def s20_D3 : BTree StP := (BL s20_G3x0)
theorem s20_I3 : LevelNT true s20_T 3 s20_D3 := (LL s20_B s20_W s20_I2 s20_G3x0_ok)
theorem s20_L : LowN true s20_R s20_T 4 := lowSearchT s20_B s20_I3 0 rfl
def s21_T : Nat := 0x00aaeca800aaeca8
def s21_R : List Nat := [0,1,2,3,4]
def s21_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,2,10),(4,1,17)]
theorem s21_B : baseOK s21_T s21_R s21_E = true := rfl
def s21_Z : List SliceD := [(0x0000000033333333,4,[0,2,4,3]),(0x00000000aaaaaaaa,4,[1,2,4,3]),(0x000000000c0c0c0c,3,[0,3,4]),(0x000000000f0f0f0f,5,[0,1,3,4]),(0x000000000a0a0a0a,3,[1,4,3]),(0x00000000f0f0f0f0,4,[0,1,3,4]),(0x00000000c0c0c0c0,3,[0,3,4]),(0x0000000022222222,3,[2,4,3]),(0x000000000000ffff,4,[0,1,3,2])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s21_Y : ∀ q ∈ s21_Z, SliceN true s21_R s21_T q := by
  unfold s21_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s21_B s13_B s13_L rfl,mkSlice (w := 1) s21_B s5_B s5_L rfl,mkSlice (w := 2) s21_B s0_B s0_L rfl,mkSlice (w := 0) s21_B s1_B s1_L rfl,mkSlice (w := 1) s21_B s0_B s0_L rfl,mkSlice (w := 4) s21_B s15_B s15_L rfl,mkSlice (w := 6) s21_B s0_B s0_L rfl,mkSlice (w := 1) s21_B s0_B s0_L rfl,mkSlice (w := 0) s21_B s20_B s20_L rfl,by simp⟩
def s21_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (0,[])) (RL (3,[(2,0,2)]))) (RL (4,[]))) (RN (RN (RL (2,[])) (RL (3,[(1,1,3)]))) (RL (6,[])))) (RN (RN (RN (RL (1,[])) (RL (8,[]))) (RL (5,[]))) (RN (RL (3,[])) (RL (7,[])))))
def s21_t : Tabs := (11,40,s21_C.map (mkCut true s21_Z),(RN (RN (RN (RN (RN (RN (RL (3,1)) (RL (10,28))) (RL (13,25))) (RN (RL (13,12)) (RL (3,25)))) (RN (RN (RN (RL (3,2)) (RL (11,27))) (RL (5,0))) (RN (RL (5,4)) (RL (10,0))))) (RN (RN (RN (RN (RL (10,2)) (RL (11,9))) (RL (14,26))) (RN (RL (17,1)) (RL (5,29)))) (RN (RN (RN (RL (10,8)) (RL (14,2))) (RL (21,16))) (RN (RL (5,12)) (RL (10,18)))))) (RN (RN (RN (RN (RN (RL (5,1)) (RL (11,2))) (RL (14,12))) (RN (RL (13,9)) (RL (5,9)))) (RN (RN (RN (RL (10,12)) (RL (13,8))) (RL (14,6))) (RN (RL (13,29)) (RL (10,6))))) (RN (RN (RN (RN (RL (17,25)) (RL (11,25))) (RL (3,27))) (RN (RL (17,16)) (RL (7,25)))) (RN (RN (RN (RL (10,26)) (RL (17,0))) (RL (3,8))) (RN (RL (10,24)) (RL (10,27))))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s21_W : TabsP true s21_R s21_T s21_t := ⟨cutsGoodT s21_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s21_D3 : BTree StP := BL []
theorem s21_I3 : LevelNT true s21_T 3 s21_D3 := levelEmpty
noncomputable def s21_G4x0 : List StP := [([w39,w43,w46,0xff00ffaaff00ffaa,w73],[15,1,12,2,4,27,20,3,24,6,39]),([w39,w43,w46,w62,w73],[13,1,3,8,2,11,5,15,6,29,30,19]),([w8,w39,w43,w68,w73],[12,6,3,4,5,2,1,8,11,43]),([w9,w39,w46,w68,w76],[5,9,2,1,7,16,33,3,28,25,6]),([0xaaaaa0a0aaaaa0a0,w39,w43,w68,w73],[1,3,4,17,8,7,21,2,43]),([w9,w39,w43,w68,w77],[5,9,1,2,7,10,3,6])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s21_G4x0_ok : K true s21_T s21_t 3 s21_D3 s21_G4x0 = true := rfl
noncomputable def s21_D4 : BTree StP := (BL s21_G4x0)
theorem s21_I4 : LevelNT true s21_T 4 s21_D4 := (LL s21_B s21_W s21_I3 s21_G4x0_ok)
noncomputable def s21_G5x0 : List StP := [([w22,w39,w43,w68,w73],[7,3,8,4,11,21,5,1,38,23,45,47,48]),([w36,w39,w43,w46,w68,w73],[1,2,8,14,35,10,13,5,3,9,4,15,6,11]),([w12,w39,w43,w46,w68,w73],[7,10,8,11,1,2,9,5,4,3,34,6,17,49]),([w3,w39,w43,w46,w68,w73],[7,2,3,1,8,12,4,5,37,23,32,6,26,19,44,46,48,0]),([w39,w43,w56,w68,w73],[12,4,11,3,9,8,6,2,1,10,43,48,0]),([w39,w43,w46,w68,w73,w79],[13,1,2,7,9,8,10,14,5,6,31,4,3,11]),([w9,w39,w43,w46,w68,w73],[5,1,2,9,7,10,11,3,8,40,6,4,20,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s21_G5x0_ok : K true s21_T s21_t 4 s21_D4 s21_G5x0 = true := rfl
noncomputable def s21_G5x1 : List StP := [([w39,w46,w68,w73,w76],[5,3,16,4,7,2,1,36,9,12,10,6,14,47,50,51,0]),([w5,w39,w46,w68,w73],[3,13,2,14,11,7,12,22,1,18,4,10,16,9,48,50]),([w39,w43,w68,w73,w77],[13,7,3,4,19,2,5,17,1,18,9,12,10,43,50,46,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s21_G5x1_ok : K true s21_T s21_t 4 s21_D4 s21_G5x1 = true := rfl
noncomputable def s21_D5 : BTree StP := (BN (BL s21_G5x0) (BL s21_G5x1))
theorem s21_I5 : LevelNT true s21_T 5 s21_D5 := (LN (LL s21_B s21_W s21_I4 s21_G5x0_ok) (LL s21_B s21_W s21_I4 s21_G5x1_ok))
noncomputable def s21_G6x0 : List StP := [([w39,w43,w46,w68,w73],[13,18,14,22,4,8,1,2,9,12,11,10,44,43,41,42,50,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s21_G6x0_ok : K true s21_T s21_t 5 s21_D5 s21_G6x0 = true := rfl
noncomputable def s21_D6 : BTree StP := (BL s21_G6x0)
theorem s21_I6 : LevelNT true s21_T 6 s21_D6 := (LL s21_B s21_W s21_I5 s21_G6x0_ok)
theorem s21_L : LowN true s21_R s21_T 7 := lowSearchT s21_B s21_I6 0 rfl
def s22_T : Nat := 0xeeeefaf0eeeefaf0
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,8,9),(1,16,18),(2,0,4),(3,1,9),(4,1,17)]
theorem s22_B : baseOK s22_T s22_R s22_E = true := rfl
def s22_Z : List SliceD := [(0x0000000000550055,3,[1,2,4]),(0x0000000033333333,4,[0,2,3,4]),(0x000000000f0f0f0f,4,[0,4,1,3]),(0x00000000ff00ff00,4,[0,1,2,4])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s22_Y : ∀ q ∈ s22_Z, SliceN true s22_R s22_T q := by
  unfold s22_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s22_B s2_B s2_L rfl,mkSlice (w := 0) s22_B s9_B s9_L rfl,mkSlice (w := 0) s22_B s20_B s20_L rfl,mkSlice (w := 8) s22_B s18_B s18_L rfl,by simp⟩
def s22_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RN (RL (1,[])) (RL (3,[]))))
def s22_t : Tabs := (4,30,s22_C.map (mkCut true s22_Z),(RN (RN (RN (RN (RN (RL (9,1)) (RL (9,10))) (RN (RL (4,1)) (RL (18,16)))) (RN (RN (RL (17,1)) (RL (12,28))) (RN (RL (6,0)) (RL (26,16))))) (RN (RN (RN (RL (4,0)) (RL (11,8))) (RN (RL (4,20)) (RL (22,16)))) (RN (RN (RL (4,16)) (RL (18,2))) (RL (6,16))))) (RN (RN (RN (RN (RL (9,8)) (RL (11,1))) (RN (RL (4,2)) (RL (21,20)))) (RN (RN (RL (17,16)) (RL (18,0))) (RN (RL (6,2)) (RL (26,24))))) (RN (RN (RN (RL (4,8)) (RL (11,10))) (RN (RL (5,1)) (RL (22,20)))) (RN (RN (RL (12,16)) (RL (18,8))) (RL (9,3)))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s22_W : TabsP true s22_R s22_T s22_t := ⟨cutsGoodT s22_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s22_D2 : BTree StP := BL []
theorem s22_I2 : LevelNT true s22_T 2 s22_D2 := levelEmpty
noncomputable def s22_G3x0 : List StP := [([w26,w39,w68,w77],[2,6,1,7,8,5,3,4])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s22_G3x0_ok : K true s22_T s22_t 2 s22_D2 s22_G3x0 = true := rfl
noncomputable def s22_D3 : BTree StP := (BL s22_G3x0)
theorem s22_I3 : LevelNT true s22_T 3 s22_D3 := (LL s22_B s22_W s22_I2 s22_G3x0_ok)
noncomputable def s22_G4x0 : List StP := [([w26,w39,w46,w68,w73],[2,3,6,1,25,22,27,29,11,9,4,24,0]),([w39,w43,w68,w73,w77],[2,1,6,7,3,17,19,16,18,15,10,13,8,4,5,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s22_G4x0_ok : K true s22_T s22_t 3 s22_D3 s22_G4x0 = true := rfl
noncomputable def s22_D4 : BTree StP := (BL s22_G4x0)
theorem s22_I4 : LevelNT true s22_T 4 s22_D4 := (LL s22_B s22_W s22_I3 s22_G4x0_ok)
noncomputable def s22_G5x0 : List StP := [([w39,w43,w46,w68,w73],[12,5,1,30,2,21,26,14,23,20,28,31,34,32,33,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s22_G5x0_ok : K true s22_T s22_t 4 s22_D4 s22_G5x0 = true := rfl
noncomputable def s22_D5 : BTree StP := (BL s22_G5x0)
theorem s22_I5 : LevelNT true s22_T 5 s22_D5 := (LL s22_B s22_W s22_I4 s22_G5x0_ok)
theorem s22_L : LowN true s22_R s22_T 6 := lowSearchT s22_B s22_I5 0 rfl
def s23_T : Nat := 0x888888b0888888b0
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,3,11),(4,3,19)]
theorem s23_B : baseOK s23_T s23_R s23_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s23_slice : SliceN true s23_R s23_T (0x000000000000ffff,5,[0,1,2,3]) := mkSlice (w := 0) s23_B s3_B s3_L rfl
theorem s23_L : LowN true s23_R s23_T 6 := lowProjected (k := 5) s23_B s23_slice (by decide)
def s24_T : Nat := 0xeeeeeee2eeeeeee2
def s24_R : List Nat := [0,1,2,3,4]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,2,10),(4,2,18)]
theorem s24_B : baseOK s24_T s24_R s24_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s24_slice : SliceN true s24_R s24_T (0x000000000000ffff,4,[0,1,2,3]) := mkSlice (w := 0) s24_B s10_B s10_L rfl
theorem s24_L : LowN true s24_R s24_T 5 := lowProjected (k := 4) s24_B s24_slice (by decide)
def s25_T : Nat := 0x0002eeee0002eeee
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,17,21),(3,17,25),(4,2,18)]
theorem s25_B : baseOK s25_T s25_R s25_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_slice : SliceN true s25_R s25_T (0x0000000000ff00ff,4,[0,1,2,4]) := mkSlice (w := 0) s25_B s8_B s8_L rfl
theorem s25_L : LowN true s25_R s25_T 5 := lowProjected (k := 4) s25_B s25_slice (by decide)
def s26_T : Nat := 0x00eefeee00eefeee
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12),(4,9,25)]
theorem s26_B : baseOK s26_T s26_R s26_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s26_slice : SliceN true s26_R s26_T (0x0000000033333333,4,[0,2,3,4]) := mkSlice (w := 0) s26_B s15_B s15_L rfl
theorem s26_L : LowN true s26_R s26_T 5 := lowProjected (k := 4) s26_B s26_slice (by decide)
def stop_T : Nat := 0x01fffdfd00aaf8a8
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,4,12),(4,1,17),(5,0,32)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
def stop_Z : List SliceD := [(0x3333333333333333,8,[5,2,0,4,3]),(0x0f0f0f0f0f0f0f0f,7,[5,1,0,4,3]),(0x5555555555555555,6,[5,2,1,3,4]),(0xff00ff00ff00ff00,7,[5,2,1,0,4]),(0x00000000aaaaaaaa,4,[1,2,4,3]),(0x3030303030303030,4,[0,5,3,4]),(0x0f0f0f0f00000000,5,[3,4,0,1]),(0xc0c0c0c0c0c0c0c0,4,[0,5,3,4]),(0x1010101010101010,3,[5,3,4]),(0x00000000ffffffff,7,[0,2,1,3,4]),(0x0000ffff0000ffff,6,[2,1,5,3,0]),(0x0000000030303030,3,[0,3,4]),(0xffffffff00000000,6,[3,4,0,1,2]),(0x0303030303030303,4,[5,4,0,3]),(0x00ff00ff00ff00ff,5,[5,0,1,2,4]),(0xffff0000ffff0000,5,[5,0,1,2,3]),(0x0303000003030000,3,[5,0,3]),(0x000000ff000000ff,4,[5,0,1,2]),(0x0000ff000000ff00,4,[2,1,5,0]),(0x0f000f000f000f00,5,[5,1,0,4]),(0x000000000a0a0a0a,3,[1,4,3]),(0x000f000f000f000f,4,[5,0,1,4]),(0x0f0f00000f0f0000,4,[5,0,1,3]),(0xcccccccccccccccc,5,[0,5,2,3,4]),(0x0000000f0000000f,3,[1,5,0]),(0x000000000000ffff,4,[0,2,3,1]),(0x5500550055005500,4,[5,2,1,4]),(0xaaaaaaaa00000000,4,[1,2,4,3]),(0x00000000cccccccc,4,[0,2,3,4]),(0x0000333300003333,4,[2,5,3,0]),(0x0003000300030003,3,[4,5,0]),(0x4444444444444444,4,[5,2,3,4]),(0x3333000033330000,4,[5,0,2,3]),(0x3333333300000000,5,[3,4,0,2]),(0xff00ff0000000000,4,[4,0,1,2]),(0x000000000f0f0f0f,4,[0,1,4,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_Y : ∀ q ∈ stop_Z, SliceN true stop_R stop_T q := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) stop_B s11_B s11_L rfl,mkSlice (w := 0) stop_B s14_B s14_L rfl,mkSlice (w := 0) stop_B s16_B s16_L rfl,mkSlice (w := 8) stop_B s19_B s19_L rfl,mkSlice (w := 1) stop_B s5_B s5_L rfl,mkSlice (w := 4) stop_B s5_B s5_L rfl,phaseSlice (w := 32) (flip := true) s3_B s3_L rfl,mkSlice (w := 6) stop_B s5_B s5_L rfl,mkSlice (w := 4) stop_B s0_B s0_L rfl,mkSlice (w := 0) stop_B s21_B s21_L rfl,mkSlice (w := 0) stop_B s22_B s22_L rfl,mkSlice (w := 4) stop_B s0_B s0_L rfl,phaseSlice (w := 32) (flip := true) s23_B s23_L rfl,mkSlice (w := 0) stop_B s7_B s7_L rfl,mkSlice (w := 0) stop_B s24_B s24_L rfl,mkSlice (w := 16) stop_B s25_B s25_L rfl,mkSlice (w := 16) stop_B s0_B s0_L rfl,mkSlice (w := 0) stop_B s10_B s10_L rfl,mkSlice (w := 8) stop_B s18_B s18_L rfl,mkSlice (w := 8) stop_B s12_B s12_L rfl,mkSlice (w := 1) stop_B s0_B s0_L rfl,mkSlice (w := 0) stop_B s10_B s10_L rfl,mkSlice (w := 16) stop_B s8_B s8_L rfl,mkSlice (w := 2) stop_B s26_B s26_L rfl,mkSlice (w := 0) stop_B s2_B s2_L rfl,mkSlice (w := 0) stop_B s20_B s20_L rfl,mkSlice (w := 8) stop_B s8_B s8_L rfl,mkSlice (w := 33) stop_B s5_B s5_L rfl,mkSlice (w := 2) stop_B s15_B s15_L rfl,mkSlice (w := 0) stop_B s9_B s9_L rfl,mkSlice (w := 0) stop_B s2_B s2_L rfl,mkSlice (w := 2) stop_B s15_B s15_L rfl,mkSlice (w := 16) stop_B s8_B s8_L rfl,phaseSlice (w := 32) (flip := true) s3_B s3_L rfl,phaseSlice (w := 40) (flip := true) s17_B s17_L rfl,mkSlice (w := 0) stop_B s13_B s13_L rfl,by simp⟩
def stop_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RN (RN (RL (0,[])) (RL (0,[(3,3,4),(1,1,3)]))) (RL (1,[(0,2,3),(1,5,1)]))) (RN (RL (15,[])) (RL (9,[(3,1,3)])))) (RN (RN (RN (RL (10,[(2,2,4)])) (RL (0,[(3,0,3),(1,5,1)]))) (RL (1,[(2,2,3),(3,5,4)]))) (RN (RL (2,[(0,3,4)])) (RL (0,[(2,0,2),(2,1,4),(1,6,3)]))))) (RN (RN (RN (RN (RL (3,[(1,1,3),(3,5,0)])) (RL (0,[(3,0,4),(0,3,4)]))) (RL (0,[(1,2,3),(1,0,2)]))) (RN (RL (18,[])) (RL (0,[(2,2,3),(1,0,2)])))) (RN (RN (RL (0,[(1,1,3),(2,5,2)])) (RL (0,[(2,0,2),(3,2,3)]))) (RN (RL (9,[(1,1,2)])) (RL (9,[(2,1,4),(1,1,2)])))))) (RN (RN (RN (RN (RN (RL (1,[(1,0,2)])) (RL (3,[(1,0,1)]))) (RL (1,[(0,2,3)]))) (RN (RL (0,[(1,1,3),(1,5,2),(0,4,6)])) (RL (0,[(2,0,2),(0,3,4)])))) (RN (RN (RL (1,[(0,2,4)])) (RL (9,[(2,0,4)]))) (RN (RL (22,[])) (RL (0,[(3,1,4),(1,5,3)]))))) (RN (RN (RN (RN (RL (1,[(2,0,2)])) (RL (3,[(1,0,4)]))) (RL (10,[(3,1,4)]))) (RN (RL (3,[(3,1,3),(1,5,0)])) (RL (0,[(3,0,2),(3,5,4)])))) (RN (RN (RL (14,[(1,3,4)])) (RL (9,[(1,1,2),(1,1,4)]))) (RN (RL (0,[(2,2,3),(3,5,4)])) (RL (1,[(1,1,3)]))))))) (RN (RN (RN (RN (RN (RN (RL (3,[(1,1,3)])) (RL (0,[(3,1,3),(3,5,4)]))) (RL (29,[]))) (RN (RL (7,[])) (RL (9,[(1,1,4),(0,5,3)])))) (RN (RN (RL (3,[(1,1,3),(1,1,2)])) (RL (1,[(2,2,3),(0,3,4)]))) (RN (RL (9,[(2,3,4)])) (RL (1,[(1,1,2),(2,5,3)]))))) (RN (RN (RN (RN (RL (8,[])) (RL (9,[(1,3,4)]))) (RL (0,[(1,2,3),(2,0,2)]))) (RN (RL (0,[(3,1,2),(1,5,3)])) (RL (9,[(2,0,4),(3,5,3)])))) (RN (RN (RL (0,[(2,1,3)])) (RL (3,[(1,1,2),(1,0,3)]))) (RN (RL (0,[(3,2,4)])) (RL (1,[(3,1,4),(1,5,3)])))))) (RN (RN (RN (RN (RN (RL (0,[(2,1,3),(1,1,2),(1,0,2)])) (RL (0,[(1,0,1),(0,5,4)]))) (RL (3,[(0,3,4)]))) (RN (RL (0,[(0,2,3)])) (RL (0,[(1,0,2),(0,5,4)])))) (RN (RN (RL (12,[(1,3,4)])) (RL (0,[(3,2,3),(1,5,1)]))) (RN (RL (3,[(1,0,3)])) (RL (10,[(1,0,1),(0,0,3)]))))) (RN (RN (RN (RN (RL (0,[(2,0,2),(0,1,4),(1,6,2)])) (RL (0,[(3,0,3),(1,5,2)]))) (RL (0,[(3,1,3),(1,5,2)]))) (RN (RL (1,[(0,3,4),(1,0,2)])) (RL (19,[(2,0,2)])))) (RN (RN (RL (0,[(1,1,2),(0,5,4)])) (RL (9,[(2,0,2)]))) (RN (RL (27,[])) (RL (9,[(1,1,2),(2,5,4)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (0,[(1,1,2)])) (RL (10,[(0,0,3)]))) (RL (28,[]))) (RN (RL (1,[(3,2,4)])) (RL (0,[(1,0,2),(2,1,4),(1,6,3)])))) (RN (RN (RN (RL (1,[(3,1,2)])) (RL (3,[(3,0,4)]))) (RL (0,[(2,2,3),(1,5,0)]))) (RN (RL (1,[(0,3,4)])) (RL (1,[(1,1,2)]))))) (RN (RN (RN (RN (RL (7,[(1,0,1)])) (RL (0,[(3,0,4),(1,5,2)]))) (RL (3,[(2,0,3),(1,3,4)]))) (RN (RL (3,[(3,1,3)])) (RL (0,[(1,0,2),(2,5,3)])))) (RN (RN (RL (16,[])) (RL (6,[(1,2,3)]))) (RN (RL (25,[])) (RL (9,[(1,1,2),(0,1,3)])))))) (RN (RN (RN (RN (RN (RL (3,[(1,1,3),(1,1,2),(1,0,3)])) (RL (9,[(3,0,1)]))) (RL (0,[(0,2,3),(1,5,0)]))) (RN (RL (3,[])) (RL (0,[(3,3,4),(1,0,2)])))) (RN (RN (RL (0,[(2,1,4)])) (RL (0,[(2,2,3),(3,5,0)]))) (RN (RL (3,[(1,3,4)])) (RL (1,[(2,3,4)]))))) (RN (RN (RN (RN (RL (9,[(1,0,1),(1,1,2)])) (RL (0,[(1,0,3),(0,5,4)]))) (RL (3,[(1,3,4),(2,5,2)]))) (RN (RL (3,[(3,1,3),(1,0,3)])) (RL (0,[(3,0,2),(1,5,3)])))) (RN (RN (RL (0,[(3,3,4),(0,2,3),(1,6,1)])) (RL (9,[(1,1,2),(1,1,4),(0,6,3)]))) (RN (RL (0,[(1,2,3),(3,5,4)])) (RL (9,[(1,1,4),(1,5,2)]))))))) (RN (RN (RN (RN (RN (RN (RL (0,[(1,1,2),(1,0,2)])) (RL (3,[(0,1,4)]))) (RL (0,[(0,2,3),(1,5,1)]))) (RN (RL (1,[(1,2,3)])) (RL (0,[(3,1,3),(2,0,2)])))) (RN (RN (RL (5,[])) (RL (0,[(2,2,3),(3,3,4)]))) (RN (RL (0,[(0,2,4)])) (RL (27,[(1,0,1)]))))) (RN (RN (RN (RN (RL (10,[(1,2,4)])) (RL (3,[(2,0,4)]))) (RL (30,[]))) (RN (RL (1,[(1,2,3),(2,5,1)])) (RL (0,[(3,3,4)])))) (RN (RN (RL (17,[])) (RL (0,[(3,1,4),(1,0,2)]))) (RN (RL (26,[])) (RL (1,[(0,1,3)])))))) (RN (RN (RN (RN (RN (RL (6,[])) (RL (0,[(1,0,1),(2,5,3)]))) (RL (0,[(3,3,4),(0,2,3)]))) (RN (RL (1,[(2,2,3)])) (RL (34,[])))) (RN (RN (RL (0,[(1,1,2),(2,5,3)])) (RL (0,[(3,2,3),(1,0,2)]))) (RN (RL (23,[])) (RL (9,[(3,0,1),(1,1,2)]))))) (RN (RN (RN (RN (RL (3,[(1,0,1),(1,5,3)])) (RL (9,[(1,2,4)]))) (RL (0,[(2,2,4)]))) (RN (RL (19,[])) (RL (0,[(2,0,2),(0,1,4)])))) (RN (RN (RL (0,[(1,1,2),(3,5,4)])) (RL (2,[(2,0,2)]))) (RN (RL (12,[(0,0,1)])) (RL (3,[(1,1,4)]))))))))) (RN (RN (RN (RN (RN (RN (RN (RN (RL (1,[])) (RL (9,[(2,3,4),(1,1,4)]))) (RL (17,[(1,2,3)]))) (RN (RL (10,[])) (RL (0,[(1,1,3),(1,0,2)])))) (RN (RN (RN (RL (0,[(2,1,2)])) (RL (3,[(3,0,4),(1,5,1)]))) (RL (3,[(2,3,4)]))) (RN (RL (9,[(0,3,4)])) (RL (9,[(3,1,4)]))))) (RN (RN (RN (RN (RL (3,[(1,1,3),(1,0,3)])) (RL (10,[(1,3,4)]))) (RL (9,[(1,0,4)]))) (RN (RL (0,[(3,1,2)])) (RL (9,[(0,0,4)])))) (RN (RN (RL (0,[(0,1,3)])) (RL (0,[(1,0,2)]))) (RN (RL (24,[])) (RL (35,[])))))) (RN (RN (RN (RN (RN (RL (3,[(1,1,3),(1,1,2),(3,5,0)])) (RL (0,[(1,0,1),(2,5,2)]))) (RL (0,[(1,1,3)]))) (RN (RL (1,[(1,2,3),(0,5,4)])) (RL (9,[(0,3,4),(3,5,0)])))) (RN (RN (RL (14,[(1,2,3)])) (RL (0,[(2,2,3),(1,5,4)]))) (RN (RL (0,[(0,2,4),(1,5,3)])) (RL (3,[(1,1,2),(1,1,4)]))))) (RN (RN (RN (RN (RL (3,[(2,0,3),(1,1,3)])) (RL (0,[(1,0,3),(2,5,2)]))) (RL (32,[]))) (RN (RL (0,[(3,1,2),(1,0,2)])) (RL (3,[(3,0,3)])))) (RN (RN (RL (0,[(0,3,4),(0,2,3),(1,6,1)])) (RL (0,[(2,0,2),(1,1,3),(0,6,4)]))) (RN (RL (0,[(3,3,4),(1,5,2)])) (RL (0,[(3,1,3)]))))))) (RN (RN (RN (RN (RN (RN (RL (4,[])) (RL (3,[(3,1,4)]))) (RL (3,[(0,3,4),(1,5,2)]))) (RN (RL (0,[(1,1,3),(1,5,2)])) (RL (0,[(3,1,3),(1,0,2)])))) (RN (RN (RL (12,[(1,2,4),(1,3,4)])) (RL (0,[(2,2,3),(0,3,4)]))) (RN (RL (9,[(2,0,1)])) (RL (9,[(1,1,2),(3,5,0)]))))) (RN (RN (RN (RN (RL (9,[(2,0,3)])) (RL (0,[(3,0,4),(1,5,3)]))) (RL (0,[(2,0,2),(0,3,4),(1,6,2)]))) (RN (RL (2,[(3,2,4)])) (RL (0,[(0,3,4)])))) (RN (RN (RL (3,[(1,1,3),(1,1,4)])) (RL (19,[(1,0,2)]))) (RN (RL (0,[(0,1,2)])) (RL (1,[(3,1,4),(3,5,3)])))))) (RN (RN (RN (RN (RN (RL (5,[(1,0,1)])) (RL (1,[(0,0,4)]))) (RL (3,[(3,3,4)]))) (RN (RL (0,[(2,2,3),(1,5,1)])) (RL (0,[(0,2,4),(1,0,2)])))) (RN (RN (RL (0,[(3,1,4),(1,5,2)])) (RL (1,[(3,2,3)]))) (RN (RL (3,[(1,1,2)])) (RL (3,[(1,1,2),(1,0,1)]))))) (RN (RN (RN (RN (RL (11,[])) (RL (3,[(3,0,4),(1,5,2)]))) (RL (0,[(0,3,4),(1,5,2)]))) (RN (RL (0,[(3,1,4),(3,1,2)])) (RL (0,[(2,1,3),(2,0,2)])))) (RN (RN (RL (12,[])) (RL (33,[]))) (RN (RL (10,[(2,3,4)])) (RL (1,[(3,3,4)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (2,[])) (RL (0,[(1,1,3),(2,5,4)]))) (RL (2,[(3,1,2)]))) (RN (RL (2,[(3,1,3)])) (RL (0,[(1,0,2),(1,1,3),(0,6,4)])))) (RN (RN (RN (RL (0,[(2,1,2),(1,1,2)])) (RL (0,[(3,0,3),(3,5,4)]))) (RL (3,[(2,3,4),(1,5,0)]))) (RN (RL (2,[(2,3,4)])) (RL (1,[(1,1,2),(0,5,3)]))))) (RN (RN (RN (RN (RL (0,[(1,0,2),(2,1,3),(1,6,2)])) (RL (0,[(3,0,4)]))) (RL (0,[(2,0,2)]))) (RN (RL (0,[(3,1,2),(3,5,4)])) (RL (0,[(1,0,2),(2,5,3),(3,6,4)])))) (RN (RN (RL (0,[(0,1,4)])) (RL (6,[(2,2,3)]))) (RN (RL (9,[(0,0,3)])) (RL (0,[(1,1,4)])))))) (RN (RN (RN (RN (RN (RL (4,[(1,0,1)])) (RL (9,[(0,1,3)]))) (RL (1,[(0,2,3),(3,5,1)]))) (RN (RL (0,[(2,2,3)])) (RL (0,[(3,3,4),(2,0,2)])))) (RN (RN (RL (15,[(1,2,3)])) (RL (0,[(3,2,3)]))) (RN (RL (0,[(0,2,4),(1,5,0)])) (RL (0,[(0,3,4),(1,1,3)]))))) (RN (RN (RN (RN (RL (3,[(1,1,2),(1,0,1),(1,6,3)])) (RL (3,[(3,0,4),(1,5,3)]))) (RL (0,[(3,1,4)]))) (RN (RL (0,[(3,1,4),(3,1,2),(1,0,2)])) (RL (3,[(2,0,3),(1,1,2)])))) (RN (RN (RL (14,[])) (RL (6,[(0,0,1)]))) (RN (RL (3,[(2,0,3)])) (RL (1,[(1,1,3),(0,5,4)]))))))) (RN (RN (RN (RN (RN (RN (RL (2,[(1,1,2)])) (RL (0,[(3,3,4),(3,1,3)]))) (RL (3,[(0,3,4),(1,5,1)]))) (RN (RL (0,[(1,2,3),(2,5,1)])) (RL (0,[(0,3,4),(1,0,2)])))) (RN (RN (RL (13,[])) (RL (0,[(1,2,4),(2,5,3)]))) (RN (RL (21,[])) (RL (0,[(1,1,3),(0,5,4)]))))) (RN (RN (RN (RN (RL (9,[(1,0,1)])) (RL (0,[(1,0,3)]))) (RL (31,[]))) (RN (RL (0,[(3,1,2),(1,5,0)])) (RL (0,[(3,0,2)])))) (RN (RN (RL (9,[(1,1,4)])) (RL (9,[(3,1,3),(1,1,2)]))) (RN (RL (0,[(3,2,4),(1,5,3)])) (RL (3,[(1,1,2),(0,5,4)])))))) (RN (RN (RN (RN (RN (RL (2,[(0,1,3)])) (RL (10,[(3,2,3)]))) (RL (0,[(1,2,3)]))) (RN (RL (0,[(1,1,2),(0,5,3)])) (RL (0,[(1,0,2),(0,5,3)])))) (RN (RN (RL (0,[(2,1,3),(1,1,2)])) (RL (9,[(3,0,4)]))) (RN (RL (10,[(1,0,1)])) (RL (0,[(1,0,1)]))))) (RN (RN (RN (RN (RL (9,[])) (RL (0,[(3,0,3)]))) (RL (0,[(1,2,3),(0,5,4)]))) (RN (RL (20,[])) (RL (1,[(2,0,2),(0,3,4)])))) (RN (RN (RL (0,[(3,2,4),(1,5,1)])) (RL (3,[(1,0,3),(2,5,2)]))) (RN (RL (0,[(3,2,4),(0,3,4)])) (RL (9,[(0,3,4),(1,1,4)]))))))))))
def stop_t : Tabs := (292,182,stop_C.map (mkCut true stop_Z),(RN (RN (RN (RN (RN (RN (RN (RN (RL (3,1)) (RL (21,27))) (RL (19,18))) (RN (RN (RL (34,4)) (RL (21,24))) (RL (17,24)))) (RN (RN (RN (RL (12,8)) (RL (11,4))) (RL (19,29))) (RN (RN (RL (12,24)) (RL (48,60))) (RL (12,27))))) (RN (RN (RN (RN (RL (3,2)) (RL (50,60))) (RL (3,6))) (RN (RN (RL (13,9)) (RL (38,58))) (RL (14,30)))) (RN (RN (RN (RL (56,57)) (RL (13,8))) (RL (19,58))) (RN (RL (3,10)) (RL (45,41)))))) (RN (RN (RN (RN (RN (RL (5,1)) (RL (44,28))) (RL (12,29))) (RN (RN (RL (32,8)) (RL (36,27))) (RL (50,16)))) (RN (RN (RN (RL (11,9)) (RL (11,59))) (RL (5,25))) (RN (RN (RL (17,0)) (RL (52,60))) (RL (35,1))))) (RN (RN (RN (RN (RL (11,27)) (RL (3,29))) (RL (12,9))) (RN (RN (RL (21,20)) (RL (44,26))) (RL (37,1)))) (RN (RN (RN (RL (56,24)) (RL (17,28))) (RL (5,0))) (RN (RL (44,58)) (RL (14,4))))))) (RN (RN (RN (RN (RN (RN (RL (56,58)) (RL (35,2))) (RL (5,33))) (RN (RN (RL (3,27)) (RL (36,2))) (RL (34,58)))) (RN (RN (RN (RL (42,58)) (RL (11,29))) (RL (3,9))) (RN (RN (RL (19,27)) (RL (49,41))) (RL (17,57))))) (RN (RN (RN (RN (RL (12,28)) (RL (56,16))) (RL (5,29))) (RN (RN (RL (40,9)) (RL (40,57))) (RL (19,16)))) (RN (RN (RN (RL (56,25)) (RL (14,8))) (RL (42,10))) (RN (RL (40,58)) (RL (11,26)))))) (RN (RN (RN (RN (RN (RL (17,25)) (RL (49,25))) (RL (32,2))) (RN (RN (RL (12,26)) (RL (36,58))) (RL (11,2)))) (RN (RN (RN (RL (32,33)) (RL (12,6))) (RL (17,18))) (RN (RL (35,33)) (RL (36,60))))) (RN (RN (RN (RN (RL (48,16)) (RL (7,2))) (RL (13,25))) (RN (RN (RL (21,29)) (RL (48,25))) (RL (50,0)))) (RN (RN (RN (RL (14,10)) (RL (19,0))) (RL (13,1))) (RN (RL (7,4)) (RL (19,2)))))))) (RN (RN (RN (RN (RN (RN (RN (RL (12,4)) (RL (34,8))) (RL (3,18))) (RN (RN (RL (34,0)) (RL (34,20))) (RL (19,1)))) (RN (RN (RN (RL (5,4)) (RL (11,28))) (RL (21,4))) (RN (RN (RL (17,33)) (RL (49,24))) (RL (13,28))))) (RN (RN (RN (RN (RL (56,60)) (RL (56,8))) (RL (50,18))) (RN (RN (RL (37,33)) (RL (40,24))) (RL (19,4)))) (RN (RN (RN (RL (50,58)) (RL (13,26))) (RL (40,0))) (RN (RL (32,16)) (RL (11,8)))))) (RN (RN (RN (RN (RN (RL (32,0)) (RL (48,58))) (RL (13,27))) (RN (RN (RL (3,0)) (RL (36,57))) (RL (7,6)))) (RN (RN (RN (RL (11,10)) (RL (12,1))) (RL (11,1))) (RN (RN (RL (19,20)) (RL (56,0))) (RL (36,28))))) (RN (RN (RN (RN (RL (17,16)) (RL (5,8))) (RL (12,60))) (RN (RN (RL (44,60)) (RL (48,20))) (RL (42,8)))) (RN (RN (RN (RL (3,4)) (RL (17,29))) (RL (5,27))) (RN (RL (56,27)) (RL (17,9))))))) (RN (RN (RN (RN (RN (RN (RL (17,1)) (RL (36,0))) (RL (40,25))) (RN (RN (RL (49,33)) (RL (36,26))) (RL (49,1)))) (RN (RN (RN (RL (36,4)) (RL (11,58))) (RL (3,33))) (RN (RN (RL (48,0)) (RL (52,58))) (RL (32,9))))) (RN (RN (RN (RN (RL (40,8)) (RL (3,25))) (RL (12,0))) (RN (RN (RL (12,20)) (RL (42,60))) (RL (21,16)))) (RN (RN (RN (RL (34,2)) (RL (17,4))) (RL (56,29))) (RN (RL (43,59)) (RL (12,25)))))) (RN (RN (RN (RN (RN (RL (12,10)) (RL (50,20))) (RL (32,4))) (RN (RN (RL (12,2)) (RL (38,6))) (RL (12,30)))) (RN (RN (RN (RL (49,57)) (RL (12,58))) (RL (17,20))) (RN (RL (40,41)) (RL (40,1))))) (RN (RN (RN (RN (RL (32,1)) (RL (7,31))) (RL (14,28))) (RN (RN (RL (11,25)) (RL (48,57))) (RL (52,20)))) (RN (RN (RN (RL (13,29)) (RL (21,18))) (RL (17,8))) (RN (RL (14,6)) (RL (19,24))))))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_W : TabsP true stop_R stop_T stop_t := ⟨cutsGoodT stop_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def stop_D3 : BTree StP := BL []
theorem stop_I3 : LevelNT true stop_T 3 stop_D3 := levelEmpty
noncomputable def stop_G4x0 : List StP := [([w20,w56,w68,w73,w82],[16,1,2,4,8,7,30,68,48,77,127]),([w46,w57,w68,w73,w82],[1,17,7,2,4,38,87,5,49,30,48]),([w33,w56,w64,w70,w73],[1,6,29,4,39,14,9,71,128,150,40])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G4x0_ok : K true stop_T stop_t 3 stop_D3 stop_G4x0 = true := rfl
noncomputable def stop_D4 : BTree StP := (BL stop_G4x0)
theorem stop_I4 : LevelNT true stop_T 4 stop_D4 := (LL stop_B stop_W stop_I3 stop_G4x0_ok)
noncomputable def stop_G5x0 : List StP := [([w8,w53,w56,w68,w73,w82],[16,7,2,8,54,30,4,3,1,13,68,98,88]),([w53,w56,w60,w68,w73,w82],[16,1,30,29,3,27,7,13,44,4,2]),([w9,w53,w56,w68,w73,w82],[16,1,30,8,12,21,4,2,13,27,3,7,35,106]),([w8,w46,w59,w68,w73,w82],[87,7,2,8,9,16,4,1,92,116,68,6,196,0]),([w19,w46,w55,w68,w73,w82],[7,2,4,17,62,38,65,5,1,48,14,49,30,51,13,272,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x0_ok : K true stop_T stop_t 4 stop_D4 stop_G5x0 = true := rfl
noncomputable def stop_G5x1 : List StP := [([w51,w53,w56,w68,w73,w82],[1,2,30,7,54,16,8,19,27,13,148,59,77,190,195]),([w7,w53,w56,w68,w73,w82],[3,7,54,1,2,6,30,27,8,13,89,19,68]),([w53,w55,w56,w68,w73,w82],[8,2,30,51,16,54,1,4,68,3,13,86,48,77,189,0]),([w7,w39,w56,w68,w73,w82],[3,7,2,1,6,27,8,19,13,33,68,30,34,52,202]),([w7,w33,w39,w56,w68,w73],[3,1,7,2,6,30,14,8,33,13,27,37,58,52]),([w20,w39,w56,w68,w73,w80],[8,30,3,1,51,19,4,6,9,40,33,145,37,0]),([w15,w39,w56,w68,w73,w80],[8,30,25,3,1,19,4,6,2,7,33,37]),([w39,w46,w57,w68,w73,w80],[38,1,6,17,7,4,2,87,30,5,49,72,48,117,37,50,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x1_ok : K true stop_T stop_t 4 stop_D4 stop_G5x1 = true := rfl
noncomputable def stop_G5x2 : List StP := [([w49,w53,w56,w68,w73,w82],[1,4,30,13,21,16,26,6,8,2,3,89,19,90,113,191,192]),([w53,w54,w56,w68,w73,w82],[16,13,8,30,4,91,1,68,21,2,83,7,88,113]),([w39,w49,w56,w68,w73,w82],[1,13,8,26,16,6,3,11,4,89,9,21,40,34,90,191]),([w33,w39,w49,w56,w68,w73],[1,13,8,26,6,9,4,21,16,71,90,58,77,57,113,40,210,211]),([w39,w56,w65,w73,w80],[3,40,24,39,6,1,14,4,29,9,25,28,194]),([w7,w39,w56,w60,w68,w80],[30,25,1,6,8,4,19,2,13,33,59,86,84,7,138,37]),([w19,w46,w54,w68,w73,w82],[4,11,7,8,38,22,5,21,14,62,196])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x2_ok : K true stop_T stop_t 4 stop_D4 stop_G5x2 = true := rfl
noncomputable def stop_G5x3 : List StP := [([w18,w28,w39,w46,w68,w73],[34,1,16,5,2,11,4,17,29,38,7,120])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x3_ok : K true stop_T stop_t 4 stop_D4 stop_G5x3 = true := rfl
noncomputable def stop_G5x4 : List StP := [([w39,w47,w56,w60,w68,w80],[8,30,1,6,11,4,2,19,77,146,96,27,33,59,86,84,141,37]),([w39,w56,w64,w73,w82],[3,40,7,39,4,1,6,16,27,29,28,9,370,196,368]),([w33,w39,w56,w60,w68,w77],[1,3,6,9,2,8,39,4,16,173,37,58,154,57,94,13]),([w9,w33,w39,w56,w68,w77],[1,8,4,6,22,9,21,39,152,2,16,71,164,94,58,156]),([w33,w39,w56,w64,w68,w73],[1,4,39,6,29,14,8,16,71,38,57,103,17,83,86,40,194]),([w33,w43,w46,w64,w70,w73],[1,6,5,11,29,97,18,9,4,71,72,128,80,161,2,53,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x4_ok : K true stop_T stop_t 4 stop_D4 stop_G5x4 = true := rfl
noncomputable def stop_G5x5 : List StP := [([w43,w53,w60,w68,w77,w82],[16,1,18,3,27,6,2,11,63,85,13,79,5,95,37]),([w9,w43,w53,w68,w77,w82],[1,16,5,18,12,21,41,43,3,2,63,17]),([w4,w39,w43,w46,w60,w80],[2,57,1,35,5,25,6,11,99,125,4,37,142,8,84,67]),([w39,w56,w60,w68,w77,w82],[1,3,6,16,2,4,8,70,39,120,9,34,94,13,37]),([w9,w39,w56,w68,w77,w82],[1,8,4,39,94,70,21,16,6,2,62,165,9,34,12]),([w39,w56,w64,w68,w73,w82],[1,4,39,16,6,27,29,62,9,8,17,83,86,34,40]),([w33,w39,w56,w64,w73],[7,4,6,29,1,3,61,40,26,14,16,9,203,369,0]),([w39,w56,w64,w70,w73,w80],[1,39,6,3,29,4,25,40,333,221,416,347,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x5_ok : K true stop_T stop_t 4 stop_D4 stop_G5x5 = true := rfl
noncomputable def stop_D5 : BTree StP := (BN (BN (BN (BN (BN (BL stop_G5x0) (BL stop_G5x1)) (BL stop_G5x2)) (BL [])) (BL stop_G5x3)) (BN (BL stop_G5x4) (BL stop_G5x5)))
theorem stop_I5 : LevelNT true stop_T 5 stop_D5 := (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I4 stop_G5x0_ok) (LL stop_B stop_W stop_I4 stop_G5x1_ok)) (LL stop_B stop_W stop_I4 stop_G5x2_ok)) levelEmpty) (LL stop_B stop_W stop_I4 stop_G5x3_ok)) (LN (LL stop_B stop_W stop_I4 stop_G5x4_ok) (LL stop_B stop_W stop_I4 stop_G5x5_ok)))
noncomputable def stop_G6x0 : List StP := [([w43,w46,w51,w53,w68,w73,w82],[1,18,2,5,7,3,45,16,19,6,17,27,116,201,195,0]),([w7,w43,w46,w53,w68,w73,w82],[3,7,45,1,5,2,6,18,19,27,16,63,92,89,196,195,0]),([w43,w46,w53,w60,w68,w73,w82],[1,18,29,3,5,16,27,4,2,63,17,95,7,13,44,196,191,0]),([w7,w39,w43,w46,w68,w73,w82],[3,10,7,2,1,5,6,27,20,19,16,13,68,18,34,52,202,0]),([w39,w51,w53,w56,w68,w73,w80],[1,7,6,3,26,112,30,54,2,9,13,39,19,8,229,190,230,0]),([w39,w56,w68,w73,w78,w80],[3,2,6,39,24,1,8,14,4,15,30,25,9,28,12,19,194,231,226,224,0]),([w7,w39,w56,w68,w73,w80],[30,2,20,3,1,25,24,8,19,12,233,194,224,227,0]),([w9,w39,w53,w56,w68,w73,w80],[1,6,3,30,8,12,4,7,21,26,2,13,9,106,33,35,50,226,194,190,0]),([w15,w39,w43,w46,w68,w73,w80],[25,3,18,1,10,5,26,2,19,4,6,20,0]),([w39,w43,w46,w60,w68,w73,w81],[18,1,17,27,6,3,29,10,109,8,34,7,13,44,4,2]),([w22,w43,w46,w60,w68,w73,w82],[1,17,3,18,29,16,27,92,2,5,9,8,63,7,13,44,4,275]),([w33,w39,w43,w46,w63,w68,w73],[1,5,32,6,18,29,4,21,41,9,16,71,72,22,57,2,53,8,48,7,332]),([w3,w39,w46,w56,w60,w68,w80],[6,8,1,3,2,53,25,4,19,11,9,13,100,106,5,33,7,37,292,347,0]),([w37,w39,w43,w46,w68,w73,w82],[1,5,4,17,16,6,13,43,21,12,2,3,68,9,8,34,79,52]),([w39,w46,w56,w60,w68,w73,w82],[8,1,16,6,3,27,29,4,2,9,5,33,34,7,13,44,275,203,0]),([w9,w33,w39,w46,w56,w68,w73],[6,9,8,1,3,12,22,4,21,7,2,13,16,33,58,30,14,5,81,35,207,212,0]),([w33,w43,w46,w68,w69,w73],[2,6,114,9,3,1,5,29,31,14,97,10,123,64,4,28,22,278]),([w32,w39,w56,w68,w73,w80],[3,2,39,6,24,1,8,23,4,22,15,30,20,12,194,226,300,224]),([w34,w39,w56,w68,w73,w80],[1,3,7,13,33,2,19,8,14,22,4,227,421,224,226,300]),([w39,w40,w43,w46,w60,w73,w80],[3,5,1,10,6,57,2,26,4,7,96,8,35,309,247])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x0_ok : K true stop_T stop_t 5 stop_D5 stop_G6x0 = true := rfl
noncomputable def stop_G6x1 : List StP := [([w39,w53,w55,w56,w68,w73,w80],[7,6,26,30,8,74,54,1,4,33,3,13,48,2,233,185,0]),([w8,w39,w53,w56,w68,w73,w80],[7,6,54,8,2,30,28,3,4,26,1,13,33,98,50,222,226,0]),([0x3333323233333232,w39,w46,w68,w73,w80],[3,10,59,64,24,38,155,1,6,11,25,5,20,4,18,12,15,188,252,254]),([w39,w46,0xfcfca8a8fcfca8a8,w68,w73,w80],[45,2,32,20,3,56,17,1,74,24,278,333,183,226]),([0x0303020203030202,w39,w46,w68,w73,w80],[14,7,4,15,59,25,12,3,1,2,17,38,24,5,221,269,334]),([w39,w46,0xf3f3f2f2f3f3f2f2,w68,w73,w80],[3,2,11,6,38,1,51,10,5,25,15,13,4,12,17,278,293]),([w33,w39,w46,w55,w56,w68,w73],[2,8,6,9,74,7,65,14,4,51,16,33,37,5,3,212,404]),([w8,w33,w39,w46,w56,w68,w73],[7,2,6,14,9,8,28,4,1,16,33,37,58,10,212,404]),([w8,w39,w46,w59,w68,w73,w80],[6,7,87,8,4,2,28,9,1,14,10,134,59,37,50,221,296,0]),([0x0000fefe0000fefe,w39,w46,w56,w68,w80],[53,4,7,6,19,171,8,59,1,2,12,9,28,24,5,221,411,334]),([0x2323222223232222,w39,w46,w68,w73,w80],[3,59,17,2,24,6,32,42,38,1,25,15,4,63,20,12,188,335,252,254])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x1_ok : K true stop_T stop_t 5 stop_D5 stop_G6x1 = true := rfl
noncomputable def stop_G6x2 : List StP := [([w9,w43,w46,w53,w68,w73,w82],[1,18,5,16,12,3,41,43,4,21,2,13,63,17,27,7,35,82,0]),([w7,w39,w53,w56,w68,w73,w80],[3,1,7,6,54,2,30,20,26,19,8,13,14,172,52,226,0]),([w39,w53,w56,w60,w68,w73,w80],[1,3,6,30,8,29,4,2,9,106,33,7,13,44,194,190,219,224,0]),([w9,w39,w43,w46,w68,w73,w81],[18,1,109,6,43,17,3,12,4,21,2,13,82,8,34,10,7,35,52]),([w9,w22,w43,w46,w68,w73,w82],[1,92,18,16,17,3,43,12,4,21,7,2,13,5,27,9,8,63,47,35,82]),([w30,w39,w43,w46,w60,w73,w82],[1,5,2,7,4,6,3,10,29,16,120,44,17,175,9,8,34,35,279]),([w39,w43,w46,w63,w68,w73,w82],[1,5,32,16,6,27,4,29,17,21,41,62,9,8,48,34,7]),([w1,w3,w39,w43,w46,w60,w80],[1,5,2,3,6,53,11,17,24,4,96,83,37,9,13,100,25,8,67,0]),([w39,w48,w56,w68,w73,w80],[3,2,39,6,24,9,8,1,4,15,23,160,22,20,12,278,252,224]),([w9,w39,w46,w56,w68,w73,w82],[16,6,8,1,4,7,43,21,12,3,2,13,27,9,5,81,33,34,35,52,191,203,0]),([w9,w39,w43,w46,w66,w73,w82],[21,5,2,4,43,7,6,17,3,16,10,1,13,37,27,9,8,34,35,12,52,205]),([w10,w39,w43,w46,w61,w73,w82],[3,17,27,1,5,16,15,11,2,7,4,6,14,8,101,10,78,291]),([w33,w39,w46,w56,w60,w68,w73],[8,1,3,6,9,29,4,2,16,33,30,14,57,5,7,13,44,278,190,212,406,0]),([w39,w54,w56,w68,w73,w80,w83],[9,4,33,8,13,22,23,7,1,55,24,14,21,2,83,162,39,6,227,295,234])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x2_ok : K true stop_T stop_t 5 stop_D5 stop_G6x2 = true := rfl
noncomputable def stop_G6x3 : List StP := [([w7,w33,w39,w43,w46,w68,w73],[3,10,1,5,7,2,6,14,18,20,13,27,37,58,52,0]),([w30,w33,w39,w43,w46,w60,w73],[1,5,3,10,2,6,29,18,7,4,57,44,16,53,8,35,186]),([w33,w37,w39,w43,w46,w68,w73],[1,5,13,6,9,17,4,12,22,21,16,71,72,58,2,18,69,8,79]),([w39,w46,w55,w56,w68,w73,w82],[7,2,8,16,6,74,4,51,1,9,5,3,203,278,0]),([w8,w39,w46,w56,w68,w73,w82],[7,2,16,6,8,28,4,1,62,9,10,52,203,278,0]),([w39,w46,w56,0xfefe0000fefe0000,w68,w80],[7,4,6,8,9,11,2,23,18,1,20,74,12,22,5,21,334,313,294,410,312]),([w19,w39,w46,w55,w68,w73,w80],[6,7,4,38,17,2,3,1,65,14,5,48,117,30,49,72,51,13,101,37,50,264,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x3_ok : K true stop_T stop_t 5 stop_D5 stop_G6x3 = true := rfl
noncomputable def stop_G6x4 : List StP := [([w53,w56,w68,w73,w82],[16,3,26,19,6,1,4,8,2,54,27,7,197,196,193,0]),([w43,w46,w49,w53,w68,w73,w82],[1,18,11,19,5,26,21,16,41,6,3,63,43,2,4,89,90,198,191,199,0]),([w39,w53,w56,w68,w73,w82],[3,2,11,8,1,7,6,4,20,16,30,26,19,12,15,194,190,0]),([w39,w43,w46,w49,w68,w73,w82],[1,5,13,16,6,26,11,21,41,4,3,43,89,9,34,132,2,90,191,198,204,0]),([w33,w39,w43,w46,w49,w68,w73],[1,5,13,6,18,26,4,21,41,9,11,16,71,72,90,58,22,57,2,213,214,211,0]),([w7,w39,w43,w46,w60,w68,w80],[53,1,5,3,10,20,25,4,2,18,13,44,50,7,170,138,37,0]),([w22,w23,w43,w68,w73,w82],[3,11,1,13,76,17,93,5,27,12,47,92,143,4,108,9,274,250,197]),([w39,w46,w56,w62,w73,w80],[7,4,6,9,25,19,8,3,1,12,2,24,15,30,5,203,343]),([w46,w56,w59,w68,w73,w82],[6,7,4,2,11,16,27,1,5,62,21,22,65,196,361,272,0]),([w19,w46,w56,w68,w73,w82],[7,4,6,2,11,16,27,62,1,14,17,22,65,196,362,189,0]),([w23,w39,w56,w68,w73,w82],[13,12,1,3,81,40,15,8,16,27,4,9,203,197,364]),([w39,w46,w54,w56,w68,w73,w82],[13,8,16,6,4,91,7,1,11,9,5,21,203,278,0]),([w23,w33,w39,w56,w68,w73],[19,1,3,22,137,14,4,8,6,7,16,40,15,81,212,403,365]),([w33,w39,w46,w54,w56,w68,w73],[13,8,6,9,91,4,22,14,7,16,33,58,5,21,212,405]),([w8,w39,w56,w68,w73,w80,w83],[14,7,2,136,8,9,33,3,23,4,1,13,98,174,24,36,6,235])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x4_ok : K true stop_T stop_t 5 stop_D5 stop_G6x4 = true := rfl
noncomputable def stop_G6x5 : List StP := [([w39,w46,w58,w68,w73,w80],[24,3,2,19,1,8,20,48,30,23,11,5,296,313,190]),([0x0e0e0c0c0e0e0c0c,w39,w46,w68,w73,w80],[3,18,2,24,20,11,1,48,23,9,28,17,19,8,5,10,296,314,293]),([0x5454fcfc5454fcfc,w39,w46,w68,w73,w80],[7,4,6,14,3,19,8,1,23,12,2,24,15,5,30,22,203,322]),([w28,w39,w46,w60,w68,w73,w82],[5,1,16,3,10,34,27,17,4,2,6,38,7,13,44,130,111,244,0]),([w9,w28,w39,w46,w68,w73,w82],[5,17,1,16,34,4,21,43,110,3,2,13,6,27,38,10,7,35,111]),([w39,w56,w64,w73,w77,w80],[3,25,29,9,2,24,1,39,40,4,61,296,203]),([w39,w56,w60,w68,w73,w80,w83],[14,1,3,25,33,8,4,2,36,9,7,13,44,6,227,424,420,224]),([w9,w39,w56,w68,w73,w80,w83],[9,1,3,33,8,22,4,7,21,23,24,36,2,13,14,35,6,227,295,224])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x5_ok : K true stop_T stop_t 5 stop_D5 stop_G6x5 = true := rfl
noncomputable def stop_G6x6 : List StP := [([w33,w39,w53,w56,w68,w73],[3,26,19,1,8,4,6,30,20,2,7,12,15,9,194,190,189,0]),([w35,w53,w56,w68,w73,w80],[2,11,6,14,3,30,77,26,8,19,20,4,88,54,23,7,12,15,9,1,51,190,197,217,218,219]),([w29,w53,w56,w68,w73,w80],[8,2,11,28,26,19,30,14,4,12,15,77,54,23,222,221,219,220]),([w39,w49,w56,w68,w73,w80],[11,21,12,3,9,8,14,26,4,23,15,28,19,40,224,219,227,225,226,0]),([w39,w49,w53,w56,w68,w73,w80],[1,6,4,3,19,30,26,21,13,9,2,33,163,219,197,209,224,0]),([w21,w39,w56,w68,w73,w80],[3,19,6,40,24,1,14,4,8,12,9,22,26,16,28,15,194,224,228,226]),([w39,w53,w54,w56,w68,w73,w80],[6,13,30,8,4,91,1,7,19,9,88,33,21,2,83,234,194,190,219,224,0]),([w39,w43,w46,w65,w73,w80],[3,10,2,11,6,24,60,18,1,5,25,4,29,20,188,255,256,0]),([w39,w50,w56,w68,w73,w80],[11,21,18,20,3,2,8,14,15,26,4,23,129,19,286,190,185,219,226,227]),([w23,w39,w56,w68,w73,w75,w80],[1,12,8,40,81,15,25,13,14,21,4,7,107,66,9,84,11,226,333,221]),([w3,w40,w43,w46,w68,w73,w80],[3,5,1,6,97,14,19,22,11,17,9,123,108,2,12,8,67,96,178,242,244]),([w39,w46,w56,0xfe00fe00fe00fe00,w73,w80],[7,4,18,8,23,15,2,24,1,11,5,33,55,19,296,334,221]),([w19,w39,w46,w54,w68,w73,w80],[4,6,11,7,38,8,22,3,14,5,21,1,117,110,37,50,221,0]),([w23,w39,w54,w56,w73,w80],[13,12,9,8,81,24,15,23,137,19,40,14,21,203,222]),([w39,w56,w67,w68,w73,w80],[3,56,11,1,6,14,8,7,4,9,51,28,15,224,227,420,194,425,225,226]),([w39,w46,w56,w68,0xffff0300ffff0300,w80],[14,126,6,4,19,2,23,12,8,59,1,22,179,5,221,427,334]),([w39,w46,w56,0xfcff0000fcff0000,w68,w80],[14,6,4,51,19,26,1,23,8,2,22,21,15,12,5,55,221,428,334,294]),([w39,w46,w56,0xff00fc00ff00fc00,w73,w80],[14,7,6,4,19,2,23,8,3,1,91,22,24,15,5,221,434,334])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x6_ok : K true stop_T stop_t 5 stop_D5 stop_G6x6 = true := rfl
noncomputable def stop_G6x7 : List StP := [([w28,w39,w46,w60,w68,w73,w80],[38,1,5,3,10,25,34,4,2,17,7,13,44,130,50,244,371]),([w9,w28,w39,w46,w68,w73,w80],[1,38,5,34,17,3,122,110,4,21,10,2,13,159,16,7,35,50]),([w39,w55,w56,w68,w73,w80,w83],[9,2,33,8,51,1,65,136,23,4,55,24,3,13,48,36,6,422,423]),([w11,w39,w56,w68,w73,w80],[55,2,9,24,15,3,33,13,23,4,8,14,39,22,29,278,232,224,227])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x7_ok : K true stop_T stop_t 5 stop_D5 stop_G6x7 = true := rfl
noncomputable def stop_G6x8 : List StP := [([w10,w39,w43,w46,w60,w68,w82],[1,5,27,3,17,16,52,29,4,10,13,2,6,53,8,111,7,291]),([0x0000ff000000aa00,w39,w43,w46,w68,w73,w82],[1,5,16,4,11,17,43,21,6,41,13,12,62,9,8,80,34,7,2,309]),([0x0000ff005500ff00,w39,w43,w46,w68,w73,w82],[1,5,4,11,17,16,6,43,21,12,2,62,9,8,80,34]),([w10,w39,w43,w46,0xff00ffffff00ffaa,w73,w82],[3,17,27,2,7,1,5,16,15,10,35,37,14,8,125,101,11,78,309]),([w39,w43,w46,w61,w73,w82],[2,11,16,3,1,17,27,5,6,7,4,9,8,28,10,29,370,394,395]),([w10,w39,w43,w46,w60,w68,w80],[53,1,5,3,10,29,25,4,52,9,13,2,100,8,7,257]),([w39,w43,w46,w61,w73,w80],[18,1,2,11,3,17,25,6,5,7,4,10,29,8,370,394,395])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x8_ok : K true stop_T stop_t 5 stop_D5 stop_G6x8 = true := rfl
noncomputable def stop_G6x9 : List StP := [([w39,0xccccddccccccddcc,w46,w68,w73,w80],[3,104,10,12,151,18,1,17,7,15,32,9,14,16,188,286]),([w27,w39,w46,w63,w68,w73,w80],[38,1,5,32,25,6,29,4,17,21,41,48,67,7]),([w18,w39,w43,w46,w68,w73,w82],[3,17,2,11,4,5,1,27,16,29,7,6,8,139,309,384,0]),([w18,w39,w43,w46,w68,w73,w80],[25,3,17,1,2,11,29,4,5,23,7,6,8,67,139,78,395,346,384])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x9_ok : K true stop_T stop_t 5 stop_D5 stop_G6x9 = true := rfl
noncomputable def stop_G6x10 : List StP := [([w27,w39,w46,w68,w73,w82],[2,104,3,17,5,1,7,6,4,27,15,38,10,12,278,268]),([w27,w33,w39,w46,w68,w73],[3,2,59,17,1,10,7,6,38,4,15,14,5,12,27,122,278]),([w39,w43,w46,w68,w73,0xffff00ffaaaa00aa,w82],[1,5,7,2,4,11,17,16,21,43,62,22,8,80,12,110,6]),([w9,w39,w43,w46,w68,w72,w82],[21,5,43,17,7,3,12,27,6,4,16,1,2,13,9,8,34,10,35,52]),([w9,w10,w39,w43,w46,w68,w82],[21,5,17,11,7,43,4,52,3,16,1,2,78,27,35,6,53,8,111,182,291]),([w39,w43,w46,w61,w68,w73,w82],[1,5,4,11,17,3,6,16,27,29,9,8,34,2]),([0x3322222233222222,w39,w46,w68,w73,w80],[3,10,134,59,38,1,17,2,25,32,6,29,5,7,4,63,20,188,221])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x10_ok : K true stop_T stop_t 5 stop_D5 stop_G6x10 = true := rfl
noncomputable def stop_G6x11 : List StP := [([w39,w43,w46,w64,w73,w82],[2,11,16,3,1,10,27,6,5,7,32,29,9,28,20,370,378,368,0]),([w33,w39,w56,w68,w73,w77],[1,3,26,61,9,8,6,2,14,7,15,22,70,16,12,13,212,376,194,404,0]),([w33,w39,w43,w46,w64,w68,w73],[1,5,11,3,10,4,6,29,18,16,57,103,2,188,186,0]),([w39,w56,w64,w73,w80],[14,3,1,40,24,39,6,4,25,29,9,61,203,333,226,419,370,369,0]),([w39,w56,w68,w71,w73,w80],[4,6,14,3,1,129,61,8,23,12,2,180,15,22,30,203,414,235,227])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x11_ok : K true stop_T stop_t 5 stop_D5 stop_G6x11 = true := rfl
noncomputable def stop_G6x12 : List StP := [([w39,w52,w58,w68,w73,w80],[26,3,19,20,1,7,79,23,2,5,212,296,190]),([w9,w39,w43,w52,w68,w80],[22,21,5,12,31,3,23,11,99,85,19,28,42,79,2,296,282]),([w39,w52,w56,w68,w73,w80],[3,54,8,2,15,23,1,7,11,26,20,19,5,296,190,221]),([w39,w47,w56,w68,w73,w80],[14,7,6,19,1,25,3,2,147,12,24,221,287,190,0]),([w39,w43,w45,w46,w68,w73,w82],[1,5,32,17,16,6,4,43,21,12,11,62,9,8,80,34,2]),([w33,w39,w43,w46,w60,w68,w77],[1,3,10,6,18,2,20,11,9,16,133,37,114,57,49,5,75,13,4,406,306,0]),([w9,w33,w39,w43,w46,w68,w77],[21,11,75,6,22,18,10,3,20,4,78,1,49,2,16,118,85,5,35,407,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x12_ok : K true stop_T stop_t 5 stop_D5 stop_G6x12 = true := rfl
noncomputable def stop_G6x13 : List StP := [([0x3333020233330202,w39,w46,w68,w73,w80],[14,7,4,15,59,3,25,17,12,1,2,10,38,24,251,268,269]),([w4,w39,w43,w46,w68,w73,w80],[14,3,10,1,5,24,19,13,6,22,2,12,25,8,115,352,353,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x13_ok : K true stop_T stop_t 5 stop_D5 stop_G6x13 = true := rfl
noncomputable def stop_G6x14 : List StP := [([w43,w53,w68,w73,w77,w82],[26,6,3,16,2,1,11,27,5,41,102,12,88,196,197,0]),([w39,w56,w68,w73,w77,w82],[7,6,3,70,1,2,8,16,39,27,9,12,15,203,197,0]),([w39,w43,w46,w64,w68,w73,w82],[1,5,4,11,3,6,10,16,27,29,9,34,132,2,0]),([w33,w39,w43,w45,w46,w68,w73],[1,5,11,6,18,22,4,12,21,17,16,71,72,58,8,80,2]),([w39,w56,w64,w68,w73,w80],[3,25,39,29,1,9,28,8,4,61,40,224,416,194,225,227,0]),([w39,w43,w46,w64,w70,w73,w80],[1,5,11,6,3,10,29,4,25,97,7,9,2,251,437,414,347,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x14_ok : K true stop_T stop_t 5 stop_D5 stop_G6x14 = true := rfl
noncomputable def stop_G6x15 : List StP := [([w9,w39,w43,w53,w68,w77,w80],[21,5,6,3,85,11,18,10,41,20,124,1,49,2,78,9,166,73,169,118,241,0]),([w23,w39,w43,w68,w73,w74,w80],[93,21,6,17,76,13,5,4,1,10,14,153,7,157,27,95,12,50,109,251]),([w39,w43,w46,w60,w68,w77,w82],[1,16,6,2,10,3,27,20,32,11,4,9,34,49,5,75,13,37,275,291,0]),([w9,w24,w39,w43,w46,w68,w82],[21,5,17,16,6,4,1,12,27,3,13,11,32,2,10,7,35,52,9,8,34]),([w9,w24,w33,w39,w43,w46,w68],[21,6,22,5,3,7,17,9,4,13,11,78,1,2,58,53,10,35,16,72,118,8]),([w2,w39,w56,w68,w73,w80],[12,7,4,9,1,15,61,3,8,22,40,23,24,21,13,14,203,414,415,227]),([w39,w55,w56,w68,w77,w80],[7,6,9,70,8,36,23,51,74,12,49,61,55,24,22,3,13,203,294,286])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x15_ok : K true stop_T stop_t 5 stop_D5 stop_G6x15 = true := rfl
noncomputable def stop_G6x16 : List StP := [([w39,w43,w53,w60,w68,w77,w80],[1,3,6,18,10,2,5,79,20,9,124,73,49,85,13,133,95,37,236,239,240,0]),([w39,w43,w46,w47,w60,w68,w80],[18,1,6,3,5,4,11,2,19,53,20,114,96,27,17,95,126,75,37,0]),([w9,w39,w43,w46,w68,w77,w82],[21,11,75,10,4,16,6,3,32,27,20,1,49,2,9,34,85,5,35,12,377,0]),([w33,w39,w43,w46,w64,w73],[28,26,4,1,3,5,2,10,29,46,18,16,97,14,203,379,0]),([w8,w39,w56,w68,w77,w80],[7,6,14,4,70,8,22,12,61,23,24,1,2,36,203,222,286]),([w39,w56,w60,w68,w77,w80],[3,1,14,6,2,8,36,25,29,39,9,28,70,94,13,61,286,416,222,417,0]),([w9,w39,w56,w68,w77,w80],[22,21,12,23,167,7,4,8,3,28,39,1,70,2,61,36,226,222,418,0]),([w17,w39,w56,w73,w77,w80],[14,3,7,15,2,1,23,39,24,35,61,296,203,414])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x16_ok : K true stop_T stop_t 5 stop_D5 stop_G6x16 = true := rfl
noncomputable def stop_G6x17 : List StP := [([w9,w39,w44,w46,w68,w80],[22,21,5,12,31,3,23,11,99,48,140,28,42,2,19,119,296,282])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x17_ok : K true stop_T stop_t 5 stop_D5 stop_G6x17 = true := rfl
noncomputable def stop_D6 : BTree StP := (BN (BN (BN (BN (BN (BN (BL stop_G6x0) (BL stop_G6x1)) (BN (BL stop_G6x2) (BL stop_G6x3))) (BN (BN (BL stop_G6x4) (BL stop_G6x5)) (BN (BL stop_G6x6) (BL stop_G6x7)))) (BL [])) (BN (BN (BL stop_G6x8) (BL stop_G6x9)) (BL stop_G6x10))) (BN (BN (BN (BL stop_G6x11) (BL stop_G6x12)) (BL stop_G6x13)) (BN (BN (BL stop_G6x14) (BN (BL stop_G6x15) (BL stop_G6x16))) (BL stop_G6x17))))
theorem stop_I6 : LevelNT true stop_T 6 stop_D6 := (LN (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I5 stop_G6x0_ok) (LL stop_B stop_W stop_I5 stop_G6x1_ok)) (LN (LL stop_B stop_W stop_I5 stop_G6x2_ok) (LL stop_B stop_W stop_I5 stop_G6x3_ok))) (LN (LN (LL stop_B stop_W stop_I5 stop_G6x4_ok) (LL stop_B stop_W stop_I5 stop_G6x5_ok)) (LN (LL stop_B stop_W stop_I5 stop_G6x6_ok) (LL stop_B stop_W stop_I5 stop_G6x7_ok)))) levelEmpty) (LN (LN (LL stop_B stop_W stop_I5 stop_G6x8_ok) (LL stop_B stop_W stop_I5 stop_G6x9_ok)) (LL stop_B stop_W stop_I5 stop_G6x10_ok))) (LN (LN (LN (LL stop_B stop_W stop_I5 stop_G6x11_ok) (LL stop_B stop_W stop_I5 stop_G6x12_ok)) (LL stop_B stop_W stop_I5 stop_G6x13_ok)) (LN (LN (LL stop_B stop_W stop_I5 stop_G6x14_ok) (LN (LL stop_B stop_W stop_I5 stop_G6x15_ok) (LL stop_B stop_W stop_I5 stop_G6x16_ok))) (LL stop_B stop_W stop_I5 stop_G6x17_ok))))
noncomputable def stop_G7x0 : List StP := [([w39,w43,w46,w68,w73,w78,w80],[3,10,2,11,6,24,60,18,1,5,25,20,4,9,17,12,19,15,188,252,253,257,247,242,0]),([w7,w39,w43,w46,w53,w68,w73,w80],[3,7,6,1,5,45,2,20,18,19,26,73,14,10,52,221,230,262,0]),([w39,w43,w46,w68,w73,0xffff5500ffff5500,w80],[1,20,18,5,25,10,3,26,8,19,44,2,287,301,302,188,303,244]),([w30,w39,w43,w46,w60,w73,w80],[3,29,5,1,18,10,4,2,7,28,14,23,36,44,176,8,24,286,310,257,279,303,308,309,0]),([w9,w38,w39,w43,w46,w68,w80],[22,5,21,12,31,4,3,23,99,7,11,19,36,28,42,13,2,53,296,282,325,0]),([w39,w43,w46,w63,w68,w73,w80],[32,3,25,29,17,1,9,2,28,10,60,5,31,7,286,289,279,342,244,214,0]),([w3,w39,w43,w46,w60,w68,w80],[1,5,6,3,10,53,29,4,2,11,25,19,31,36,20,9,13,82,7,279,348,344,248,347,0]),([w39,w43,w46,w48,w68,w73,w80],[3,2,11,6,18,1,10,22,24,15,4,45,16,20,12,278,355,237,257,320,0]),([w39,w43,w46,w60,w68,w73,w82],[3,17,27,29,2,5,4,1,28,16,10,20,9,8,7,205,382,291,188,279,280,275,203,309,0]),([w0,w39,w43,w46,w60,w68,w73,w80],[55,17,2,36,23,6,3,5,25,10,29,1,4,9,131,8,7,13,44,242,188,186,257,382]),([w9,w33,w39,w43,w46,w68,w73],[1,5,6,9,3,10,7,4,26,31,12,22,14,21,15,18,2,16,20,47,283,306,386,282,188,207,212,215,385,0]),([w9,w39,w46,w56,w68,w73,w80],[22,21,8,12,3,4,26,23,7,20,36,2,13,30,14,5,47,35,296,278,287,190,184,293,222,227,397,0]),([w39,0xafafaaaaafafaaaa,w43,w46,w68,w73,w80],[3,17,2,11,6,24,60,14,1,15,25,42,4,8,12,188,253,339,248,242,257,0]),([w1,w39,w43,w46,w60,w73,w80],[10,22,25,21,3,31,4,5,2,24,44,37,26,13,370,454,455,280,0]),([w39,0xaaaaffaaaaaaffaa,w43,w46,w68,w73,w80],[3,26,17,6,1,56,32,10,5,12,4,15,9,22,69,11,8,278,304,456,242,247,341,350])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x0_ok : K true stop_T stop_t 6 stop_D6 stop_G7x0 = true := rfl
noncomputable def stop_G7x1 : List StP := [([w28,w39,w46,w68,w73,w80],[2,32,63,1,17,7,3,34,11,5,107,4,10,101,197,372,374,373,188,371,0]),([w39,w46,w55,w56,w68,w73,w80],[18,2,20,24,4,8,65,1,74,23,51,36,5,3,48,55,222,430,334,294,278,429,183,312,286,227,0]),([w8,w39,w46,w56,w68,w73,w80],[18,20,7,2,8,4,3,14,23,15,24,36,1,10,98,333,334,278,235,294,227,226,435,0]),([0x0303000003030000,w39,w46,w56,w68,w73,w80],[7,14,15,8,2,3,4,30,11,13,16,5,33,98,37,296,334,313,320])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x1_ok : K true stop_T stop_t 6 stop_D6 stop_G7x1 = true := rfl
noncomputable def stop_G7x2 : List StP := [([w39,w43,w46,w51,w53,w68,w73,w80],[1,7,6,18,5,3,112,2,45,26,19,73,9,17,251,230,229,0]),([w7,w39,w43,w46,w68,w73,w80],[18,1,5,2,20,3,10,25,24,19,28,12,247,229,188,261,259,242,257,244,0]),([w39,w43,w46,w53,w60,w68,w73,w80],[1,6,3,5,18,2,4,29,20,73,9,82,17,7,187,188,248,186,221,184,242,0]),([w9,w39,w43,w46,w53,w68,w73,w80],[1,6,18,5,3,7,4,26,41,20,21,12,2,13,73,9,82,17,35,50,188,263,247,186,0]),([w22,w39,w43,w46,w60,w68,w73,w80],[3,6,1,17,18,2,4,10,29,9,5,93,8,7,279,265,278,242,280,281,0]),([w9,w22,w39,w43,w46,w68,w73,w80],[1,6,18,10,3,47,4,17,12,7,21,2,13,9,5,93,8,35,50,282,278,283,0]),([0x0000550000005500,w39,w43,w46,w68,w73,w80],[3,17,12,32,25,9,60,26,10,22,1,5,2,11,8,15,286,188,305,302,289,0]),([0x0f0f0a0a0f0f0a0a,w39,w43,w46,w68,w73,w80],[14,15,64,60,3,24,18,1,25,4,12,5,17,8,278,221,264,0]),([w39,w43,w46,w63,w68,w73,w75,w80],[1,5,6,14,13,29,17,25,4,21,41,107,66,9,8,32,84,67,7,2,289,342,242,279,0]),([w3,w9,w39,w43,w46,w68,w80],[21,12,17,82,47,99,4,42,3,11,25,28,1,36,19,127,31,9,69,2,287,344,282,349]),([w37,w39,w43,w46,w68,w73,w80],[32,5,18,3,1,20,23,31,60,9,28,2,14,10,263,286,282,0]),([w9,w39,w43,w46,w68,w73,w82],[1,5,31,16,6,4,26,3,43,12,47,27,10,15,21,20,2,9,28,385,291,188,203,191,205,282,283,0]),([w33,w39,w43,w46,w60,w68,w73],[1,5,3,10,6,18,29,2,4,22,16,20,14,8,7,215,383,280,306,186,406,382,188,279,212,0]),([w39,w56,w68,w73,w80,w83],[14,1,7,13,3,2,22,8,4,6,227,203,295,420,413,0]),([w39,w46,w56,w60,w68,w73,w80],[18,25,20,2,8,3,1,29,4,36,5,7,333,292,281,294,278,190,227,0]),([w32,w39,w43,w46,w68,w73,w80],[3,10,2,11,6,24,60,1,23,5,20,22,4,18,12,15,188,231,356,247,242,257,259,0]),([w34,w39,w43,w46,w68,w73,w80],[1,5,7,13,20,3,10,64,11,14,22,4,112,244,207,448,242,257,248,247,449,0]),([w39,w43,w46,w68,w69,w73,w80],[2,6,3,17,1,25,32,29,5,7,8,10,11,278,340,248,289,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x2_ok : K true stop_T stop_t 6 stop_D6 stop_G7x2 = true := rfl
noncomputable def stop_G7x3 : List StP := [([w28,w39,w46,w68,w73,w82],[17,2,11,7,4,3,16,1,27,5,34,6,38,10,101,372,197,374,373,188,371,0]),([w0,w9,w39,w43,w46,w68,w73,w80],[55,17,24,36,5,21,23,6,7,4,56,12,3,10,9,2,13,25,131,8,35,186,188,385]),([w39,w46,w56,w68,w73,0xfffffcfcfffffcfc,w80],[23,6,7,13,14,2,3,19,8,12,24,15,22,10,48,1,221,334,333,431,296,292,432,433,295,227,0]),([w39,w43,0xf0f0f0f0fffff0f0,w68,w73,w80],[18,2,49,1,3,7,31,36,6,5,22,10,12,197,471,248,237,472,238])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x3_ok : K true stop_T stop_t 6 stop_D6 stop_G7x3 = true := rfl
noncomputable def stop_G7x4 : List StP := [([w43,w46,w53,w68,w73,w82],[2,11,26,102,19,12,1,16,3,27,5,4,17,45,197,189,200,188,186,0]),([w39,w43,w46,w53,w68,w73,w82],[13,28,26,3,2,5,1,19,4,15,18,17,12,203,188,191,186,200,205,0]),([w33,w39,w43,w46,w53,w68,w73],[26,19,1,3,5,4,6,18,20,7,2,15,9,45,212,186,208,189,207,215,0]),([w39,w43,w46,w68,w73,w81],[2,11,102,7,13,31,3,1,28,4,109,45,10,15,191,270,244,186,271,0]),([w22,w43,w46,w68,w73,w82],[2,11,7,1,31,3,102,4,16,27,92,5,9,12,45,197,272,186,273,0]),([w30,w39,w43,w46,w68,w73,w82],[11,5,6,1,3,7,31,13,28,43,2,16,116,9,51,10,4,15,278,301,0]),([0x5500ff005500ff00,w39,w43,w46,w68,w73,w80],[11,5,18,3,1,20,23,31,19,9,4,28,2,10,263,286,186]),([w39,w43,w46,w68,w73,w75,w82],[2,17,3,6,1,5,32,27,15,7,4,16,14,8,28,10,12,278,327,186,291,0]),([w33,w39,w43,w46,w68,w73,w75],[2,3,5,26,6,31,1,32,15,14,10,4,27,12,9,278,331,186,329,0]),([w39,w43,w46,w62,w73,w80],[9,31,64,28,24,4,105,10,25,3,5,15,1,20,12,19,18,303,186,286,247,308,203,301,0]),([w31,w39,w43,w46,w68,w73,w82],[2,3,5,26,6,10,1,15,16,13,4,31,28,27,11,43,68,9,12,278,357,205,291,0]),([w39,w46,w56,w68,w73,w82],[2,11,7,4,16,3,1,8,6,27,20,9,5,15,197,334,363,278,330,360,0]),([w23,w39,w43,w46,w68,w73,w82],[1,4,28,16,3,5,15,17,2,47,27,9,203,364,197,0]),([w39,w43,w46,w66,w68,w73,w82],[16,1,17,11,13,2,3,6,5,27,9,8,28,10,12,4,15,389,197,387,188,388,298,205,0]),([w9,w39,w43,w46,w68,w73,w80,w82],[1,5,23,4,7,17,3,56,10,21,2,13,25,8,35,135,115,50,100,6,283,244,263,242,397,247,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x4_ok : K true stop_T stop_t 6 stop_D6 stop_G7x4 = true := rfl
noncomputable def stop_G7x5 : List StP := [([w39,w43,w46,w68,w73,0xffffaa00ffffaa00,w80],[18,2,20,1,3,17,25,13,24,10,12,8,60,287,288,186,289,214,244]),([w39,w43,w46,w62,w68,w73,w80],[11,3,25,12,17,1,9,5,19,10,4,31,28,15,2,286,344,186,303,244,214]),([w39,w43,w46,w64,w73,w77,w80],[18,3,7,32,1,10,25,29,2,49,5,24,4,46,296,203,442,0]),([w39,w43,w46,w60,w68,w73,w80,w83],[18,1,3,25,42,20,10,4,2,36,9,67,5,7,6,447,244,424,242,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x5_ok : K true stop_T stop_t 6 stop_D6 stop_G7x5 = true := rfl
noncomputable def stop_G7x6 : List StP := [([w39,w53,w56,w68,w73,w80],[3,1,2,11,6,30,8,26,19,20,4,7,54,15,194,197,219,190,221,216,0]),([w39,w43,w46,w49,w68,w73,w80],[3,41,14,12,11,21,4,23,20,18,42,19,2,237,187,243,223,244,214,198,0]),([w39,w43,w46,w49,w53,w68,w73,w80],[1,11,6,18,5,3,4,19,20,21,73,9,2,187,198,197,206,242,0]),([w21,w39,w43,w46,w68,w73,w80],[3,19,12,2,18,7,23,11,20,22,17,26,188,237,245,249,0]),([w39,w43,w46,0xf500f500f500f500,w68,w73,w80],[3,17,11,12,18,1,13,7,23,10,31,15,28,20,19,14,242,265,186,266,249,248,247,214,244]),([w22,w23,w39,w43,w68,w73,w80],[1,6,4,5,3,93,19,17,76,42,10,28,177,15,7,108,277,250,276,197,0]),([w39,w43,w46,w50,w68,w73,w80],[9,28,26,19,4,3,47,41,21,23,14,15,2,121,221,187,186,223,248,247,214,244,0]),([w39,w43,w46,w68,w73,0xffffffffaa00aa00],[18,2,11,1,31,3,4,10,135,14,6,15,197,291,290,186]),([w36,w39,w46,w56,w68,w73,w80],[13,21,18,26,3,2,8,23,19,22,7,57,5,203,296,197,295,0]),([w39,w43,w46,0xf5f0f5f0f5f0f5f0,w68,w73,w80],[1,4,6,18,17,2,24,3,23,10,19,31,28,15,14,5,301,249,246,188,248,247,244]),([w30,w33,w39,w43,w46,w68,w73],[5,6,1,3,4,10,19,7,31,22,2,16,28,15,18,103,51,278,301,0]),([w30,w39,w46,w56,w68,w73,w80],[3,11,12,8,18,47,23,20,4,22,2,7,103,5,50,278,296,184,293,222,299,0]),([w38,w39,w46,w56,w68,w73,w80],[7,18,19,23,3,8,1,11,24,14,2,13,66,5,203,296,197,295,0]),([w39,w46,w56,w68,w73,w75,w80],[2,6,3,8,24,14,1,32,4,15,45,25,20,66,9,5,12,11,278,190,294,326,226,184,222,293,286,292,0]),([w23,w39,w43,w46,w68,w73,w75,w80],[1,6,14,32,5,2,25,13,21,12,47,15,17,7,107,108,66,9,84,76,67,11,251,277,338,0]),([w3,w39,w46,w56,w68,w73,w80],[7,6,14,19,3,1,8,25,12,24,9,2,13,54,11,69,5,203,287,197,292,295,286,0]),([w1,w3,w39,w43,w46,w68,w73,w80],[1,5,3,14,19,17,6,24,11,21,25,2,12,9,13,69,8,67,115,186,244,257,242,214,0]),([w31,w33,w39,w43,w46,w68,w73],[3,26,5,10,1,6,2,15,13,18,4,22,31,14,11,16,28,12,69,278,215,359,306,0]),([w31,w39,w46,w56,w68,w73,w80],[3,26,8,6,1,9,32,4,15,2,23,7,20,14,11,30,22,69,5,12,278,294,356,293,222,292,286,354,312,0]),([w39,w43,w46,w66,w68,w73,w80],[18,11,1,3,2,13,41,6,56,31,9,14,10,28,15,197,242,291,387,298,247,248]),([w39,w43,w46,0xff00ff0055005500,w68,w73,w80],[18,11,1,3,47,4,17,56,6,14,10,8,12,15,197,242,399,186,248,247,400]),([w33,w39,w46,w56,w68,w73],[2,13,7,6,9,3,1,14,8,4,15,16,33,37,30,5,39,295,207,334,402,278,360,330,0]),([w23,w33,w39,w43,w46,w68,w73],[1,20,9,19,4,3,5,2,47,14,17,7,16,15,76,212,403,365,0]),([w35,w39,w46,w56,w68,w73,w80],[13,51,8,14,56,12,9,1,87,3,17,24,19,203,333,233,197,295,183,0]),([w39,w46,w56,w59,w68,w73,w80],[7,6,4,8,9,2,11,1,12,15,87,14,22,65,5,3,21,334,221,361,409,292,264,286,294,287,295,0]),([w19,w39,w46,w56,w68,w73,w80],[7,4,6,9,19,2,3,8,12,24,15,14,1,38,22,65,17,221,190,217,197,295,185,292,286,287,294,362,412,0]),([w29,w39,w46,w56,w68,w73,w80],[11,20,7,14,56,8,15,2,24,19,9,3,1,38,5,333,334,216,233,413,0]),([w23,w39,w56,w68,w73,w80],[9,1,6,4,3,19,23,8,81,14,15,40,277,203,197,366,333,338,312,0]),([w39,w46,w54,w56,w68,w73,w80],[22,11,91,4,8,23,1,7,15,55,30,5,33,2,19,296,292,278,222,190,234,227,0]),([0x0300030003000300,w39,w46,w56,w68,w73,w80],[4,56,12,8,18,19,2,26,21,7,1,11,5,33,86,55,296,334,426,227,295,221,0]),([w9,w39,w43,w46,w68,w73,w80,w83],[9,1,42,20,3,4,7,22,121,18,24,36,21,2,13,53,23,10,67,5,35,6,244,424,0]),([w39,w43,w46,w67,w68,w73,w80],[3,10,56,11,6,1,5,13,18,15,14,19,20,2,242,447,451,186,188,244,450,452,247,248,0]),([w39,w40,w43,w46,w68,w73,w80],[3,26,10,19,1,22,4,5,7,31,6,188,197,306,457,248,247,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x6_ok : K true stop_T stop_t 6 stop_D6 stop_G7x6 = true := rfl
noncomputable def stop_G7x7 : List StP := [([w39,w43,w46,w60,w68,w73,w80,w82],[1,5,3,10,23,25,4,2,17,8,7,13,44,6,309,280,248,396,0]),([w11,w39,w43,w46,w68,w73,w80],[2,15,9,55,10,3,42,168,13,4,23,24,14,64,11,22,29,278,453,242,257,244,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x7_ok : K true stop_T stop_t 6 stop_D6 stop_G7x7 = true := rfl
noncomputable def stop_G7x8 : List StP := [([w27,w39,w46,w68,w73,w80],[38,3,17,2,24,13,6,1,104,25,5,4,12,15,10,336,307,251,335,269,188,268,0]),([w27,w39,w46,w68,w73,w75,w80],[2,20,17,3,1,10,65,25,24,13,4,5,15,66,38,12,104,287,188,326,337,0]),([w39,w43,w46,w68,w72,w73,w82],[2,3,27,10,7,1,11,31,5,16,28,9,12,15,197,205,390,188,391,392,291,0]),([w10,w39,w43,w46,w68,w73,w82],[2,27,3,1,16,17,11,5,7,74,14,8,10,29,197,393,205,188,291,391,351,0]),([w10,w39,w43,w46,w68,w73,w80],[2,45,1,3,11,56,17,15,5,7,8,10,197,247,393,351,257,259,242,188,0]),([0x5555555555550000,w39,w43,w46,w68,w73,w80],[2,32,1,3,18,5,26,19,10,15,22,7,31,4,197,358,464,242,257,247,259]),([w39,0xaaaaaaaaffffaaaa,w43,w46,w68,w73,w80],[2,32,1,3,45,7,17,19,6,5,8,10,4,197,467,248,466,328,242])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x8_ok : K true stop_T stop_t 6 stop_D6 stop_G7x8 = true := rfl
noncomputable def stop_G7x9 : List StP := [([w24,w39,w43,w46,w68,w73,w82],[2,27,3,7,15,1,17,5,11,16,10,32,9,8,28,12,197,205,380,188,186,291,381,0]),([w33,w39,w43,w46,w68,w73,w77],[26,9,1,6,3,46,10,20,2,7,32,22,14,16,12,15,5,212,207,306,376,186,188,0]),([w24,w33,w39,w43,w46,w68,w73],[1,2,3,26,9,6,5,11,14,31,15,7,22,10,16,72,12,32,215,207,408,381,188,186,306,380,0]),([w2,w39,w43,w46,w68,w73,w80],[9,12,1,7,4,3,15,10,46,5,22,21,2,23,24,17,13,14,203,414,188,415,244,0]),([w39,w43,w46,w64,w73,w80],[18,20,64,25,105,3,1,29,5,24,10,32,281,414,370,379,203,441,242,247,0]),([w39,w43,w45,w46,w68,w73,w80],[18,3,17,11,6,26,22,4,21,42,7,12,23,46,1,8,248,443,436,188,186,244,0]),([w39,w43,w46,w68,w71,w73,w80],[28,4,18,3,1,47,10,46,23,12,181,15,2,22,14,5,203,281,188,244,0]),([w39,0xccccccccffffcccc,w46,w68,w73,w80],[9,7,80,31,2,1,5,36,3,22,6,12,372,197,248,237,468,469])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x9_ok : K true stop_T stop_t 6 stop_D6 stop_G7x9 = true := rfl
noncomputable def stop_G7x10 : List StP := [([w39,w44,w46,w68,w73,w80],[18,3,17,2,24,11,6,1,23,10,31,19,5,66,248,186,251,316,237,311,315,0]),([w39,w43,w46,w68,w73,0xffffffffaaaa0000],[18,2,11,1,3,7,31,50,27,6,10,5,12,197,321,186,248]),([w39,w43,w46,w68,w73,0xffffffff0000aaaa],[45,2,11,1,31,3,7,28,43,5,100,12,197,345,186,247,205]),([w39,w43,w46,w68,w73,0xffff0000ffffff00,w80],[18,47,1,5,3,6,26,22,11,31,13,10,44,2,197,247,459,460,461,186,188]),([w39,w43,w46,0xff00ff00ff000000,w68,w73,w80],[18,46,3,29,1,121,56,4,31,2,14,6,10,197,242,465,463,186,188,280]),([w39,w43,w46,0xff00ff000000ff00,w68,w73,w80],[18,46,3,12,1,17,22,4,7,14,10,5,8,15,197,242,474,473,186,188,283])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x10_ok : K true stop_T stop_t 6 stop_D6 stop_G7x10 = true := rfl
noncomputable def stop_G7x11 : List StP := [([w39,w43,w46,w68,w73,w77,w82],[28,3,7,1,16,2,27,11,10,9,5,12,15,203,197,291,0]),([w39,w43,w46,w64,w68,w73,w80],[3,10,25,11,29,18,1,5,28,4,20,46,2,242,437,414,188,186,281,244,0]),([w39,w43,w46,0xf0f0fff0f0f0fff0,w68,w73,w80],[7,28,4,3,18,1,23,46,17,12,2,21,24,15,22,14,8,5,203,436,188,244])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x11_ok : K true stop_T stop_t 6 stop_D6 stop_G7x11 = true := rfl
noncomputable def stop_G7x12 : List StP := [([w39,w43,w53,w68,w73,w77,w80],[28,3,1,7,79,5,10,18,26,2,15,41,12,88,73,49,203,197,237,236,186,238,0]),([w39,w43,w52,w68,w73,w80],[31,64,28,9,105,26,19,3,5,10,1,22,23,20,12,66,317,186,248,212,237,318,0]),([w39,w43,w46,w52,w68,w73,w80],[19,26,22,28,32,2,23,3,1,296,221,186,317,0]),([w39,w43,w46,w47,w68,w73,w80],[18,2,20,1,3,11,5,25,19,24,12,41,42,287,260,186,242,257,214,244,0]),([w39,w56,w68,w73,w77,w80],[14,3,1,2,6,22,39,8,24,70,28,12,15,16,233,296,197,221,416,367,183,0]),([w23,w39,w43,w68,w73,w77,w80],[3,22,12,1,32,5,23,46,7,18,2,158,42,203,237,277])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x12_ok : K true stop_T stop_t 6 stop_D6 stop_G7x12 = true := rfl
noncomputable def stop_G7x13 : List StP := [([w39,w43,w46,w68,w73,w74,w80],[18,17,2,6,1,3,25,24,13,10,12,8,4,60,247,267,253,186,242,257,214,244,0]),([w39,w43,w46,w60,w68,w77,w80],[3,25,29,1,10,9,4,2,28,11,36,18,32,49,5,20,75,13,46,286,437,418,279,281,248,438,417,0]),([w9,w39,w43,w46,w68,w77,w80],[22,21,12,10,119,18,144,11,4,3,20,23,1,28,32,105,2,46,5,36,247,436,437,439,282,440,0]),([w17,w39,w43,w46,w73,w77,w80],[18,7,3,32,1,64,10,24,23,46,49,76,35,296,203,414,0]),([w9,w24,w39,w43,w46,w68,w80],[9,1,6,5,75,3,31,11,4,22,12,14,7,119,21,23,32,46,36,42,13,10,248,436,446,445,282,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x13_ok : K true stop_T stop_t 6 stop_D6 stop_G7x13 = true := rfl
noncomputable def stop_G7x14 : List StP := [([w36,w39,w43,w46,w68,w73,w80,w84],[1,5,19,15,18,2,26,23,60,55,42,21,41,46,22,7,38,57,8,50,13,6,244,297]),([w39,w43,w46,w68,w73,0xffff0000ffffaaaa,w80],[45,2,1,32,7,3,17,56,6,5,15,55,10,4,8,12,197,401,186,242,257])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x14_ok : K true stop_T stop_t 6 stop_D6 stop_G7x14 = true := rfl
noncomputable def stop_D7 : BTree StP := (BN (BN (BN (BN (BN (BN (BL stop_G7x0) (BL stop_G7x1)) (BN (BL stop_G7x2) (BL stop_G7x3))) (BN (BN (BL stop_G7x4) (BL stop_G7x5)) (BN (BL stop_G7x6) (BL stop_G7x7)))) (BL [])) (BL stop_G7x8)) (BN (BN (BL stop_G7x9) (BL stop_G7x10)) (BN (BN (BN (BL stop_G7x11) (BL stop_G7x12)) (BL stop_G7x13)) (BL stop_G7x14))))
theorem stop_I7 : LevelNT true stop_T 7 stop_D7 := (LN (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I6 stop_G7x0_ok) (LL stop_B stop_W stop_I6 stop_G7x1_ok)) (LN (LL stop_B stop_W stop_I6 stop_G7x2_ok) (LL stop_B stop_W stop_I6 stop_G7x3_ok))) (LN (LN (LL stop_B stop_W stop_I6 stop_G7x4_ok) (LL stop_B stop_W stop_I6 stop_G7x5_ok)) (LN (LL stop_B stop_W stop_I6 stop_G7x6_ok) (LL stop_B stop_W stop_I6 stop_G7x7_ok)))) levelEmpty) (LL stop_B stop_W stop_I6 stop_G7x8_ok)) (LN (LN (LL stop_B stop_W stop_I6 stop_G7x9_ok) (LL stop_B stop_W stop_I6 stop_G7x10_ok)) (LN (LN (LN (LL stop_B stop_W stop_I6 stop_G7x11_ok) (LL stop_B stop_W stop_I6 stop_G7x12_ok)) (LL stop_B stop_W stop_I6 stop_G7x13_ok)) (LL stop_B stop_W stop_I6 stop_G7x14_ok))))
noncomputable def stop_G8x0 : List StP := [([w39,w43,w46,w68,w73,w80,w82],[2,11,31,1,7,3,4,5,23,25,10,197,360,214,186,291,188,248,0]),([w39,w43,w46,w68,w73,w80,w83],[1,9,7,13,64,10,42,20,3,11,14,4,5,112,244,422,184,447,203,307,214,186,248,0]),([w39,w43,w46,w60,w68,w73,w80],[3,25,10,29,18,5,1,2,4,20,8,7,36,248,257,396,281,280,186,244,0]),([w9,w39,w43,w46,w68,w73,w80],[9,31,28,10,4,1,5,3,26,23,47,36,22,12,18,20,21,2,14,397,257,263,247,436,283,186,248,244,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x0_ok : K true stop_T stop_t 7 stop_D7 stop_G8x0 = true := rfl
noncomputable def stop_G8x1 : List StP := [([w39,w43,w46,w68,w73,w82],[3,17,2,11,7,13,5,28,16,1,27,10,20,4,15,8,360,197,291,186,214,0]),([w0,w39,w43,w46,w68,w73,w80],[1,2,11,5,7,13,10,3,23,25,6,4,8,197,186,398,214,400,248,360,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x1_ok : K true stop_T stop_t 7 stop_D7 stop_G8x1 = true := rfl
noncomputable def stop_G8x2 : List StP := [([w39,w43,w46,w53,w68,w73,w80],[3,2,11,6,1,18,26,19,20,45,42,4,15,7,184,185,188,187,197,186,248,214,0]),([w22,w39,w43,w46,w68,w73,w80],[1,7,13,20,31,3,18,2,10,12,15,4,5,45,186,184,264,197,265,284,248,214,0]),([w36,w39,w43,w46,w68,w73,w80],[21,41,13,6,64,10,18,26,3,23,15,11,20,19,7,14,8,186,257,285,296,298,184,248,244,214,203,0]),([w30,w39,w43,w46,w68,w73,w80],[1,5,13,6,3,10,11,7,12,18,23,15,14,20,8,47,4,296,299,257,307,186,184,248,214,244,188,0]),([w38,w39,w43,w46,w68,w73,w80],[7,3,10,15,5,1,18,11,23,12,19,24,14,13,66,8,248,186,259,203,319,323,214,237,184,244,0]),([w39,w43,w46,w68,w73,w75,w80],[3,17,2,6,24,65,13,15,10,1,25,5,45,32,20,4,66,8,326,307,287,186,248,289,253,188,214,244,0]),([w3,w39,w43,w46,w68,w73,w80],[1,5,7,6,11,10,3,14,2,19,24,25,20,13,45,69,8,186,258,344,248,247,261,203,214,257,326,244,351,0]),([w31,w39,w43,w46,w68,w73,w80],[3,10,26,15,18,5,22,60,2,23,1,20,14,69,8,32,4,248,354,188,324,186,356,237,326,244,214,307,0]),([w33,w39,w43,w46,w68,w73],[1,5,2,13,3,10,26,19,18,22,6,7,14,11,4,16,20,15,8,330,214,306,207,186,360,0]),([w39,w46,w56,w68,w73,w80],[9,2,24,11,6,4,8,3,1,23,20,15,14,30,5,184,292,197,295,183,0]),([w23,w39,w43,w46,w68,w73,w80],[18,20,1,11,3,2,5,4,15,47,14,17,16,76,42,277,338,197,375,237,186,248,203,0]),([w1,w39,w43,w46,w68,w73,w80],[11,22,21,5,14,31,4,6,3,26,10,2,24,15,197,257,458,237,186,248,307,214,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x2_ok : K true stop_T stop_t 7 stop_D7 stop_G8x2 = true := rfl
noncomputable def stop_G8x3 : List StP := [([w39,w43,w46,w68,w73,w77,w80],[18,3,2,6,1,11,24,15,23,10,32,46,5,20,184,320,296,437,247,238,197,186,248,257,0]),([w24,w39,w43,w46,w68,w73,w80],[14,3,7,15,31,1,42,11,2,12,22,10,32,16,248,184,432,197,408,444,237,186,0]),([w39,w43,w46,w68,w73,w80,w84],[18,2,1,46,31,3,7,15,36,10,5,14,197,462,463,248,214,247,307,186,0]),([0x00000000ffff0000,w39,w43,w46,w68,w73,w80],[14,2,7,31,1,3,5,6,46,22,36,13,15,10,149,197,248,470,473,237,186,184,214,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x3_ok : K true stop_T stop_t 7 stop_D7 stop_G8x3 = true := rfl
noncomputable def stop_D8 : BTree StP := (BN (BN (BN (BN (BL stop_G8x0) (BN (BL stop_G8x1) (BN (BL stop_G8x2) (BL [])))) (BL [])) (BL [])) (BL stop_G8x3))
theorem stop_I8 : LevelNT true stop_T 8 stop_D8 := (LN (LN (LN (LN (LL stop_B stop_W stop_I7 stop_G8x0_ok) (LN (LL stop_B stop_W stop_I7 stop_G8x1_ok) (LN (LL stop_B stop_W stop_I7 stop_G8x2_ok) levelEmpty))) levelEmpty) levelEmpty) (LL stop_B stop_W stop_I7 stop_G8x3_ok))
noncomputable def stop_G9x0 : List StP := [([w39,w43,w46,w68,w73,w80],[18,3,17,2,11,6,1,24,4,23,10,5,15,14,20,19,8,183,257,184,214,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G9x0_ok : K true stop_T stop_t 8 stop_D8 stop_G9x0 = true := rfl
noncomputable def stop_D9 : BTree StP := (BL stop_G9x0)
theorem stop_I9 : LevelNT true stop_T 9 stop_D9 := (LL stop_B stop_W stop_I8 stop_G9x0_ok)
theorem stop_L : LowN true stop_R stop_T 10 := lowSearchT stop_B stop_I9 24 rfl

def target (x : Fin 6 → Bool) : Bool :=
  (144112976178903208 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)

def inputWords : List Sig := rootsW [0,1,2,3,4,5]
def raw : Sig := W 0x01fffdfd00aaf8a8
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
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 target t) : 12 ≤ t := by
  obtain ⟨C, legal, length, correct⟩ := h
  change C.gates.length ≤ t at length
  have goal := executeGoal C legal correct
  have nots : 2 ≤ C.gates.countP isNot := by
    let r0 : Row := ⟨32, by decide⟩
    let r1 : Row := ⟨33, by decide⟩
    let r2 : Row := ⟨35, by decide⟩
    let r3 : Row := ⟨59, by decide⟩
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

def witness : Circuit := ⟨[⟨.or, [0,5]⟩,⟨.or, [1,2]⟩,⟨.not, [4]⟩,⟨.and, [7,8]⟩,⟨.or, [0,7]⟩,⟨.and, [2,3]⟩,⟨.or, [11,6]⟩,⟨.or, [3,8]⟩,⟨.and, [13,10]⟩,⟨.not, [14]⟩,⟨.or, [9,15]⟩,⟨.and, [16,12]⟩], 17⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 12 := by
  refine ⟨witness, by simp [PEqualNP.MetaComplexity.FanInTwo, witness], by decide, ?_⟩
  decide +kernel

end LB
end PEqualNP.Outside.V_meta_130061__k12

theorem PEqualNP.Outside.V_meta_130061__k12 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (144112976178903208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (144112976178903208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_130061__k12.LB.upper, PEqualNP.Outside.V_meta_130061__k12.LB.lower⟩

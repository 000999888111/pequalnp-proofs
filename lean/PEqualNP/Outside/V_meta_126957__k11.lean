import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_126957__k11_aux

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

def mask256 : Nat := 2 ^ 256 - 1

def negD (d w : Nat) : Nat := (w ^^^ mask256) &&& d
def andD (d a b : Nat) : Nat := (a &&& b) &&& d
def orD (d a b : Nat) : Nat := (a ||| b) &&& d
def binD (d : Nat) (isOr : Bool) (a b : Nat) : Nat := if isOr then orD d a b else andD d a b

def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs

def RunD (d y : Nat) (t : ℕ) (ws : List Nat) : Prop :=
  ∀ P : ℕ → List Nat → Prop, P 0 [y] →
    (∀ {s xs zs}, List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a r} (save : Bool),
      negD d a ≠ 0 → negD d a ≠ d → negD d a ∉ (a :: r) →
      P s (negD d a :: kept save a r) → P (s + 1) (a :: r)) →
    (∀ {s a b r} (c ka kb : Bool),
      (if c then andD d a b else orD d a b) ≠ 0 →
      (if c then andD d a b else orD d a b) ≠ d →
      (if c then andD d a b else orD d a b) ∉ (a :: b :: r) →
      P s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r)) →
      P (s + 1) (a :: b :: r)) → P t ws

section
variable {d y : Nat}

theorem Run.done : RunD d y 0 [y] := fun _ dn _ _ _ => dn
theorem Run.perm {s xs zs} (p : List.Perm xs zs) (h : RunD d y s xs) :
    RunD d y s zs := fun P dn q u b => q p (h P dn q u b)
theorem Run.one {s a r} (save : Bool)
    (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
    (h : RunD d y s (negD d a :: kept save a r)) :
    RunD d y (s + 1) (a :: r) := fun P dn q u b => u save h0 hd hm (h P dn q u b)
theorem Run.two {s a b r} (c ka kb : Bool)
    (h0 : (if c then andD d a b else orD d a b) ≠ 0)
    (hd : (if c then andD d a b else orD d a b) ≠ d)
    (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
    (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))) :
    RunD d y (s + 1) (a :: b :: r) := fun P dn q u v => v c ka kb h0 hd hm (h P dn q u v)

theorem Run.fold {P : ∀ t ws, RunD d y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : RunD d y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (one : ∀ {s a r} (save : Bool)
      (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
      (h : RunD d y s (negD d a :: kept save a r)),
      P _ _ h → P _ _ (Run.one save h0 hd hm h))
    (two : ∀ {s a b r} (c ka kb : Bool)
      (h0 : (if c then andD d a b else orD d a b) ≠ 0)
      (hd : (if c then andD d a b else orD d a b) ≠ d)
      (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
      (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two c ka kb h0 hd hm h))
    {t ws} (h : RunD d y t ws) : P t ws h := by
  have hex := h (fun s xs => ∃ h' : RunD d y s xs, P s xs h')
    ⟨Run.done, done⟩
    (fun hp ⟨h', ih⟩ => ⟨Run.perm hp h', perm hp h' ih⟩)
    (fun k h0 hd hm ⟨h', ih⟩ => ⟨Run.one k h0 hd hm h', one k h0 hd hm h' ih⟩)
    (fun c a b h0 hd hm ⟨h', ih⟩ => ⟨Run.two c a b h0 hd hm h', two c a b h0 hd hm h' ih⟩)
  exact hex.elim fun _ hp => hp
end

theorem kept_map {α β : Type} (e : α → β) (b : Bool) (x : α) (xs : List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e) := by cases b <;> simp [kept]

theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by cases b <;> simp [kept]

theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

theorem keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p

theorem run_len {d y s xs} (h : RunD d y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one save _ _ _ _ ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb _ _ _ _ ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

theorem zero_done {d y t ws} (h : RunD d y t ws) :
    t = 0 → ws = [y] := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp

def IsConst (d w : Nat) : Prop := (w &&& d) = 0 ∨ (w &&& d) = d
def isConstB (d w : Nat) : Bool := (w &&& d == 0) || (w &&& d == d)

theorem isConstB_iff (d w : Nat) : isConstB d w = true ↔ IsConst d w := by
  simp [isConstB, IsConst]

def Avail (d : Nat) (bank : List Nat) (w : Nat) : Prop :=
  IsConst d w ∨ ∃ v ∈ bank, (v &&& d) = (w &&& d)

def availB (d : Nat) (bank : List Nat) (w : Nat) : Bool :=
  let m := w &&& d
  m == 0 || m == d || bank.any (fun v => (v &&& d) == m)

theorem availB_iff (d : Nat) (bank : List Nat) (w : Nat) :
    availB d bank w = true ↔ Avail d bank w := by
  simp [availB, Avail, IsConst, or_assoc]

def NatReach (d : Nat) (roots : List Nat) : Nat → List Nat → Prop
  | 0, bank => bank = roots
  | p + 1, bank =>
    (∃ b a, bank = negD d a :: b ∧ NatReach d roots p b ∧ Avail d b a) ∨
    (∃ b a c op, bank = binD d op a c :: b ∧ NatReach d roots p b ∧ Avail d b a ∧ Avail d b c)

def Lower (d : Nat) (roots : List Nat) (T : Nat) (L : Nat) : Prop :=
  ∀ p bank, NatReach d roots p bank → Avail d bank T → L ≤ p

theorem mask256_bit (i : Nat) : mask256.testBit i = decide (i < 256) := by
  rw [mask256, Nat.testBit_two_pow_sub_one]

theorem negD_and_sub {d d1 : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d) (a : Nat) :
    negD d1 a &&& d = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  have h1 := congrArg (fun v => v.testBit i) hd
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [negD, Nat.testBit_and, Nat.testBit_xor] at *
  cases hi : d.testBit i <;> simp_all

theorem andD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    andD d1 a b &&& d = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [andD, Nat.testBit_and] at *
  cases hi : d.testBit i <;> simp_all

theorem orD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    orD d1 a b &&& d = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [orD, Nat.testBit_and, Nat.testBit_or] at *
  cases hi : d.testBit i <;> simp_all

theorem negD_const {d : Nat} (hd : d &&& mask256 = d) {a : Nat} (hc : IsConst d a) :
    IsConst d (negD d a) := by
  rcases hc with h0 | h1
  · right; apply Nat.eq_of_testBit_eq; intro i
    have h0i := congrArg (fun v => v.testBit i) h0
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · left; apply Nat.eq_of_testBit_eq; intro i
    have h1i := congrArg (fun v => v.testBit i) h1
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_const_left {d : Nat} {a b : Nat} (op : Bool) (hc : IsConst d a) :
    (binD d op a b &&& d = 0) ∨ (binD d op a b &&& d = d) ∨ (binD d op a b &&& d = b &&& d) := by
  rcases hc with h0 | h1
  · cases op
    · left; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, andD, Nat.testBit_and, Nat.zero_testBit, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · cases op
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, andD, Nat.testBit_and, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; left; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_comm (d : Nat) (op : Bool) (a b : Nat) : binD d op a b = binD d op b a := by
  cases op <;> simp [binD, andD, orD, Nat.and_comm, Nat.or_comm]

theorem avail_cons {d : Nat} {bank : List Nat} (z w : Nat) (h : Avail d bank w) :
    Avail d (z :: bank) w := by
  rcases h with hc | ⟨v, hv, he⟩
  · exact Or.inl hc
  · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv, he⟩

theorem avail_of_eq {d : Nat} {bank : List Nat} {v w : Nat}
    (he : v &&& d = w &&& d) (h : Avail d bank v) : Avail d bank w := by
  rcases h with (h0 | h1) | ⟨u, hu, hue⟩
  · exact Or.inl (Or.inl (he.symm.trans h0))
  · exact Or.inl (Or.inr (he.symm.trans h1))
  · exact Or.inr ⟨u, hu, hue.trans he⟩

theorem countP_kept_ge {α : Type} (p : α → Bool) (b : Bool) (a : α) (xs : List α) :
    xs.countP p ≤ (kept b a xs).countP p := by
  cases b <;> simp [kept, List.countP_cons] <;> split <;> omega

theorem contraction {d d1 T : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d)
    (hnc : ¬ IsConst d T) {s ws} (h : RunD d1 T s ws) {roots p bank}
    (hp : NatReach d roots p bank) (hs : ∀ w ∈ ws, Avail d bank w) :
    ∃ q next, NatReach d roots q next ∧ Avail d next T ∧
      q + ws.countP (isConstB d) ≤ p + s := by
  induction h using Run.fold generalizing p bank with
  | done =>
    have hfalse : isConstB d T = false := by
      cases hc : isConstB d T with
      | false => rfl
      | true => exact absurd ((isConstB_iff d T).1 hc) hnc
    exact ⟨p, bank, hp, hs T (by simp), by simp [hfalse]⟩
  | perm eq _ ih =>
    obtain ⟨q, next, hq, ht, hle⟩ := ih hp (fun w hw => hs w (eq.mem_iff.1 hw))
    rw [eq.countP_eq] at hle
    exact ⟨q, next, hq, ht, hle⟩
  | @one s a r save _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    by_cases hca : IsConst d a
    · have hc_neg : IsConst d (negD d1 a) := by
        have e := negD_and_sub hd hsub a
        rcases negD_const hd hca with h0 | h1
        · exact Or.inl (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h0))
        · exact Or.inr (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h1))
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact Or.inl hc_neg
        · exact hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw])
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have h1 : isConstB d (negD d1 a) = true := (isConstB_iff _ _).2 hc_neg
      have h2 : isConstB d a = true := (isConstB_iff _ _).2 hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h1, h2, ite_true] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hreach' : NatReach d roots (p + 1) (negD d a :: bank) := Or.inl ⟨bank, a, rfl, hp, ha⟩
      have hneg_av : Avail d (negD d a :: bank) (negD d1 a) :=
        Or.inr ⟨negD d a, List.mem_cons_self, by rw [negD_and_sub hd hsub a]; simp [negD, Nat.and_assoc, Nat.and_self]⟩
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d (negD d a :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hneg_av
        · exact avail_cons _ _ (hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw]))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have h2 : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd ((isConstB_iff _ _).1 h) hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h2, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
  | @two s a b r conj ka kb _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    have hb := hs b (List.mem_cons_of_mem _ List.mem_cons_self)
    set z1 := if conj then andD d1 a b else orD d1 a b
    set z0 := binD d (!conj) a b
    have hz_eq : z1 &&& d = z0 &&& d := by
      cases conj
      · simp only [z1, z0, Bool.false_eq_true, ite_false, Bool.not_false, binD, ite_true]
        rw [orD_and_sub hsub]; simp [orD, Nat.and_assoc, Nat.and_self]
      · simp only [z1, z0, ite_true, Bool.not_true, Bool.false_eq_true, binD, ite_false]
        rw [andD_and_sub hsub]; simp [andD, Nat.and_assoc, Nat.and_self]
    by_cases hcab : IsConst d a ∨ IsConst d b
    · have hz_av : Avail d bank z1 := by
        apply avail_of_eq hz_eq.symm
        rcases hcab with hca | hcb
        · rcases binD_const_left (!conj) hca with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm hb
        · dsimp only [z0]; rw [binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm ha
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact ha
          · exact hb
          · exact hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      have hcost : (if isConstB d a = true then 1 else 0) + (if isConstB d b = true then 1 else 0)
          ≤ 1 + (if isConstB d z1 = true then 1 else 0) := by
        rcases hcab with hca | hcb
        · have ha1 : isConstB d a = true := (isConstB_iff _ _).2 hca
          rcases binD_const_left (!conj) hca with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq.trans h0))
            simp [ha1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq.trans h1))
            simp [ha1, hz1]; split <;> omega
          · have hzb : isConstB d z1 = isConstB d b := by
              simp only [isConstB, hz_eq.trans he]
            simp [ha1, hzb]
        · have hb1 : isConstB d b = true := (isConstB_iff _ _).2 hcb
          have hz_eq' : z1 &&& d = binD d (!conj) b a &&& d := by rw [hz_eq, binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq'.trans h0))
            simp [hb1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq'.trans h1))
            simp [hb1, hz1]; split <;> omega
          · have hza : isConstB d z1 = isConstB d a := by
              simp only [isConstB, hz_eq'.trans he]
            simp [hb1, hza]
      simp only [List.countP_cons] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hna : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd (Or.inl ((isConstB_iff _ _).1 h)) hcab
      have hnb : isConstB d b = false := by
        cases h : isConstB d b with | false => rfl | true => exact absurd (Or.inr ((isConstB_iff _ _).1 h)) hcab
      have hreach' : NatReach d roots (p + 1) (z0 :: bank) := Or.inr ⟨bank, a, b, !conj, rfl, hp, ha, hb⟩
      have hz_av : Avail d (z0 :: bank) z1 := Or.inr ⟨z0, List.mem_cons_self, hz_eq.symm⟩
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d (z0 :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact avail_cons _ _ ha
          · exact avail_cons _ _ hb
          · exact avail_cons _ _ (hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      simp only [List.countP_cons, hna, hnb, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩

-- Backward extraction: NatReach d roots p bank + Avail d bank T -> RunD d (T &&& d) s ws!
theorem mask_idemp (d w : Nat) : (w &&& d) &&& d = w &&& d := by
  simp [Nat.and_assoc, Nat.and_self]

theorem negD_mask (d a : Nat) : negD d (a &&& d) = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [negD, Nat.testBit_and, Nat.testBit_xor]
  cases d.testBit i <;> simp

theorem andD_mask (d a b : Nat) : andD d (a &&& d) (b &&& d) = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [andD, Nat.testBit_and]
  cases d.testBit i <;> simp

theorem orD_mask (d a b : Nat) : orD d (a &&& d) (b &&& d) = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [orD, Nat.testBit_and, Nat.testBit_or]
  cases d.testBit i <;> simp

theorem pull_one {d Y k ws} (hd : d &&& mask256 = d) (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a : Nat} (ha : Avail d b a) (hsub : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := negD d a
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hc
        rcases negD_const hd hc with h0 | h1
        · exact hzp.1 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h0)
        · exact hzp.2 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h1)
      obtain ⟨v, hv, hve⟩ := ha.resolve_left ha_nc
      set a' := a &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨v, hv, hve⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : negD d a' = z := negD_mask d a
      have h1 : RunD d Y k (negD d a' :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      have hne0 : negD d a' ≠ 0 := ez.symm ▸ hzp.1
      have hned : negD d a' ≠ d := ez.symm ▸ hzp.2
      by_cases ham : a' ∈ rest
      · have hp2 : rest.Perm (a' :: rest.erase a') := List.perm_cons_erase ham
        have h2 : RunD d Y k (negD d a' :: kept true a' (rest.erase a')) :=
          Run.perm (hp2.cons _) h1
        have hnm : negD d a' ∉ (a' :: rest.erase a') := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase (List.mem_of_mem_erase hm)
        refine ⟨k + 1, rest, le_rfl, hrest_nd, hrest_prop, hrest_sub, ?_⟩
        exact Run.perm hp2.symm (Run.one true hne0 hned hnm h2)
      · have h2 : RunD d Y k (negD d a' :: kept false a' rest) := h1
        have hnm : negD d a' ∉ (a' :: rest) := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase hm
        refine ⟨k + 1, a' :: rest, le_rfl, List.nodup_cons.2 ⟨ham, hrest_nd⟩, ?_, ?_, Run.one false hne0 hned hnm h2⟩
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_prop
          · exact hrest_prop w hw
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_mem
          · exact hrest_sub w hw
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem pull_two {d Y k ws} (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a c : Nat} (op : Bool) (ha : Avail d b a) (hc : Avail d b c)
    (hsub : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := binD d op a c
  have hz_mask : z &&& d = z := by cases op <;> simp [z, binD, andD, orD, Nat.and_assoc, Nat.and_self]
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hca
        rcases binD_const_left op hca with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans h0)
        · exact hzp.2 (hz_mask.symm.trans h1)
        · rcases hc with hcc | ⟨v, hv, hve⟩
          · rcases hcc with h0 | h1
            · exact hzp.1 (hz_mask.symm.trans (he.trans h0))
            · exact hzp.2 (hz_mask.symm.trans (he.trans h1))
          · exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he.symm.trans hz_mask)⟩)
      have hc_nc : ¬ IsConst d c := by
        intro hcc
        have hz' : z = binD d op c a := binD_comm d op a c
        rcases binD_const_left op hcc with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans (by rw [hz']; exact h0))
        · exact hzp.2 (hz_mask.symm.trans (by rw [hz']; exact h1))
        · rcases ha with hca | ⟨v, hv, hve⟩
          · exact absurd hca ha_nc
          · have he' : z &&& d = a &&& d := hz'.symm ▸ he
            exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he'.symm.trans hz_mask)⟩)
      obtain ⟨va, hva, hvae⟩ := ha.resolve_left ha_nc
      obtain ⟨vc, hvc, hvce⟩ := hc.resolve_left hc_nc
      set a' := a &&& d
      set c' := c &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨va, hva, hvae⟩
      have hc'_mem : c' ∈ b.map (· &&& d) := List.mem_map.2 ⟨vc, hvc, hvce⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      have hc'_prop : c' ≠ 0 ∧ c' ≠ d := ⟨fun e => hc_nc (Or.inl e), fun e => hc_nc (Or.inr e)⟩
      have hne_ac : a' ≠ c' := by
        intro heq
        dsimp only [a', c'] at heq
        have hz_eq : z = a' := by
          cases op
          · simp only [z, binD, Bool.false_eq_true, ite_false]; rw [← andD_mask, ← heq]; simp [andD, a', Nat.and_assoc, Nat.and_self]
          · simp only [z, binD, ite_true]; rw [← orD_mask, ← heq]; simp [orD, a', Nat.and_assoc, Nat.and_self]
        exact hzb (hz_eq ▸ ha'_mem)
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : (if !op then andD d a' c' else orD d a' c') = z := by
        cases op
        · simp [z, binD, a', c', andD_mask]
        · simp [z, binD, a', c', orD_mask]
      have h1 : RunD d Y k ((if !op then andD d a' c' else orD d a' c') :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      set ka := decide (a' ∈ rest)
      set kb := decide (c' ∈ rest)
      set tail := (rest.erase a').erase c'
      have htail_nd : tail.Nodup := (hrest_nd.erase a').erase c'
      have hna_tail : a' ∉ tail := by
        intro hm; exact hrest_nd.not_mem_erase (List.mem_of_mem_erase hm)
      have hnc_tail : c' ∉ tail := (hrest_nd.erase a').not_mem_erase
      have hna_mid : a' ∉ kept kb c' tail := by
        rw [mem_kept]; rintro (⟨_, h⟩ | h)
        · exact hne_ac h
        · exact hna_tail h
      have hrest_perm : rest.Perm (kept ka a' (kept kb c' tail)) := by
        refine (List.perm_ext_iff_of_nodup hrest_nd (nodup_kept ka a' _ (nodup_kept kb c' _ htail_nd hnc_tail) hna_mid)).2 ?_
        intro x
        rw [mem_kept, mem_kept, (hrest_nd.erase a').mem_erase_iff, hrest_nd.mem_erase_iff]
        by_cases hxa : x = a' <;> by_cases hxc : x = c' <;> by_cases hxr : x ∈ rest <;>
          simp_all [ka, kb]
      have h2 := Run.perm (hrest_perm.cons _) h1
      have hne0 : (if !op then andD d a' c' else orD d a' c') ≠ 0 := ez.symm ▸ hzp.1
      have hned : (if !op then andD d a' c' else orD d a' c') ≠ d := ez.symm ▸ hzp.2
      have hnm : (if !op then andD d a' c' else orD d a' c') ∉ (a' :: c' :: tail) := by
        rw [ez, List.mem_cons, List.mem_cons]; rintro (e | e | hm)
        · exact hzb (e ▸ ha'_mem)
        · exact hzb (e ▸ hc'_mem)
        · exact hnd.not_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase hm))
      have h3 : RunD d Y (k + 1) (a' :: c' :: tail) := Run.two (!op) ka kb hne0 hned hnm h2
      have hnd3 : (a' :: c' :: tail).Nodup :=
        List.nodup_cons.2 ⟨by simp [hne_ac, hna_tail], List.nodup_cons.2 ⟨hnc_tail, htail_nd⟩⟩
      refine ⟨k + 1, a' :: c' :: tail, le_rfl, hnd3, ?_, ?_, h3⟩
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_prop
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_prop
          · exact hrest_prop w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_mem
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_mem
          · exact hrest_sub w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem reach_to_run_aux {d : Nat} {roots : List Nat} {p bank} (hd : d &&& mask256 = d)
    (hr : NatReach d roots p bank) :
    ∀ {Y k ws}, ws.Nodup → (∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) →
      (∀ w ∈ ws, w ∈ bank.map (· &&& d)) → RunD d Y k ws →
      ∃ k' ws', k' ≤ p + k ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
        (∀ w ∈ ws', w ∈ roots.map (· &&& d)) ∧ RunD d Y k' ws' := by
  induction p generalizing bank with
  | zero =>
    intro Y k ws hnd hprop hsub hrun
    subst hr
    exact ⟨k, ws, by omega, hnd, hprop, hsub, hrun⟩
  | succ p ih =>
    intro Y k ws hnd hprop hsub hrun
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · have hsub' : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw; simp only [List.map_cons, negD, Nat.and_assoc, Nat.and_self] at this; exact this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_one hd hnd hprop hrun ha hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩
    · have hsub' : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw
        have ez : binD d op a c &&& d = binD d op a c := by cases op <;> simp [binD, andD, orD, Nat.and_assoc, Nat.and_self]
        simpa [List.map_cons, ez] using this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_two hnd hprop hrun op ha hc hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩

theorem reach_to_run {d : Nat} {roots : List Nat} {T : Nat} {p bank} (hd : d &&& mask256 = d)
    (hnc : ¬ IsConst d T) (hr : NatReach d roots p bank) (ha : Avail d bank T) :
    ∃ s ws, s ≤ p ∧ ws.Nodup ∧ (∀ w ∈ ws, w ∈ roots.map (· &&& d)) ∧ RunD d (T &&& d) s ws := by
  obtain ⟨v, hv, hve⟩ := ha.resolve_left hnc
  have hprop : ∀ w ∈ [T &&& d], w ≠ 0 ∧ w ≠ d := by
    intro w hw; rw [List.mem_singleton.1 hw]
    exact ⟨fun e => hnc (Or.inl e), fun e => hnc (Or.inr e)⟩
  have hsub : ∀ w ∈ [T &&& d], w ∈ bank.map (· &&& d) := by
    intro w hw; rw [List.mem_singleton.1 hw]; exact List.mem_map.2 ⟨v, hv, hve⟩
  obtain ⟨s, ws, hs, hnd, _, hsub', hrun⟩ := reach_to_run_aux hd hr (List.nodup_singleton _) hprop hsub Run.done
  exact ⟨s, ws, by omega, hnd, hsub', hrun⟩

-- Essential variable lemma + lower_slice + lower_base + lower_iso!
theorem runD_bits {d y s ws} (hd : d &&& mask256 = d) (h : RunD d y s ws) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i = w.testBit j) : y.testBit i = y.testBit j := by
  have hmi : mask256.testBit i = true := by
    have := congrArg (fun v => v.testBit i) hd; simp [Nat.testBit_and, hi] at this; exact this
  have hmj : mask256.testBit j = true := by
    have := congrArg (fun v => v.testBit j) hd; simp [Nat.testBit_and, hj] at this; exact this
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self
    intro w hm; cases save <;> simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm
    · rcases hm with rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact hw _ (by simp [hr])
    · rcases hm with rfl | rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact ha
      · exact hw _ (by simp [hr])
  | two conj ka kb _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; cases conj <;> cases ka <;> cases kb <;>
      simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm <;>
      rcases hm with rfl | hr <;>
      first | simp [andD, orD, ha, hb, hi, hj] | exact hw _ (by simp only [List.mem_cons]; tauto)

theorem runD_bits_le {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i ≤ w.testBit j) : y.testBit i ≤ y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (hp.length_eq.trans hl) (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    apply ih (by simp [kept]; omega)
    have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; simp only [kept, Bool.false_eq_true, ite_false, List.mem_cons] at hm
    rcases hm with rfl | hr
    · cases conj <;> simp only [andD, orD, ite_true, Bool.false_eq_true, ite_false, Nat.testBit_and, Nat.testBit_or, hi, hj, Bool.and_true] <;> grind
    · exact hw _ (by simp [hr])

theorem lower_base {d : Nat} {roots : List Nat} {T : Nat} (h : availB d roots T = false) :
    Lower d roots T 1 := by
  intro p bank hr ha
  cases p with
  | zero =>
    dsimp only [NatReach] at hr; rw [hr] at ha
    have ht := (availB_iff d roots T).2 ha
    rw [h] at ht; contradiction
  | succ p => omega

-- moveBits & lower_iso!
def moveBits (tag d w : Nat) : Nat :=
  ((w &&& tag) <<< d) ||| ((w >>> d) &&& tag) |||
    (w ^^^ ((w &&& tag) ||| (w &&& (tag <<< d))))

theorem moved (tag d i w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    (moveBits tag d w).testBit i =
      (if tag.testBit i then w.testBit (d + i)
       else if (tag <<< d).testBit i then w.testBit (i - d) else w.testBit i) := by
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  simp only [moveBits, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and,
    Nat.testBit_shiftRight, Nat.testBit_xor] at *
  by_cases hi : d ≤ i <;> simp [hi] at * <;> grind

theorem move_hom (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) (a b : Nat) :
    moveBits tag d (a &&& b) = (moveBits tag d a &&& moveBits tag d b) ∧
    moveBits tag d (a ||| b) = (moveBits tag d a ||| moveBits tag d b) ∧
    moveBits tag d (a ^^^ b) = (moveBits tag d a ^^^ moveBits tag d b) := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, moved tag d i _ h] <;>
    split_ifs <;> simp

theorem move_zero (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) : moveBits tag d 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro i; rw [moved tag d i 0 h]; split_ifs <;> simp

def applyMoves (ms : List (Nat × Nat)) (w : Nat) : Nat :=
  ms.foldl (fun acc p => moveBits p.1 p.2 acc) w

def moveOK256 (p : Nat × Nat) : Bool :=
  (p.1 &&& (p.1 <<< p.2) == 0) && (moveBits p.1 p.2 mask256 == mask256)

theorem applyMoves_hom (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    (∀ a b, applyMoves ms (a &&& b) = applyMoves ms a &&& applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ||| b) = applyMoves ms a ||| applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ^^^ b) = applyMoves ms a ^^^ applyMoves ms b) ∧
    applyMoves ms 0 = 0 ∧ applyMoves ms mask256 = mask256 := by
  induction ms with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    obtain ⟨⟨hz, hm⟩, hps⟩ := hok
    obtain ⟨hand, hor, hxor, h0, h256⟩ := ih hps
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).1]; exact hand _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.1]; exact hor _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.2]; exact hxor _ _
    · simp only [applyMoves, List.foldl_cons, move_zero p.1 p.2 hz]; exact h0
    · simp only [applyMoves, List.foldl_cons, hm]; exact h256

theorem move_invol (tag d w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    moveBits tag d (moveBits tag d w) = w := by
  apply Nat.eq_of_testBit_eq; intro i
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  rw [moved tag d i _ h]
  by_cases h1 : tag.testBit i = true
  · simp only [h1, ite_true, moved tag d (d + i) w h]
    have h2 : tag.testBit (d + i) = false := by
      have htd := congrArg (fun v : Nat => v.testBit (d + i)) h
      simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit] at htd
      have hge : d ≤ d + i := Nat.le_add_right d i
      have hsub : d + i - d = i := Nat.add_sub_cancel_left d i
      simp [hge, hsub, h1] at htd; exact htd
    have h3 : (tag <<< d).testBit (d + i) = true := by
      simp [Nat.testBit_shiftLeft, Nat.le_add_right, Nat.add_sub_cancel_left, h1]
    simp [h2, h3, Nat.add_sub_cancel_left]
  · simp only [h1, ite_false]
    by_cases h2 : (tag <<< d).testBit i = true
    · simp only [h2, ite_true, moved tag d (i - d) w h]
      rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      simp [h2.2, Nat.add_sub_of_le h2.1]
    · simp [h1, h2, moved tag d i w h]

theorem applyMoves_inj (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    Function.Injective (applyMoves ms) := by
  induction ms with
  | nil => intro a b h; exact h
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    intro a b h
    simp only [applyMoves, List.foldl_cons] at h
    have h1 := ih hok.2 h
    have := congrArg (moveBits p.1 p.2) h1
    rwa [move_invol p.1 p.2 a hok.1.1, move_invol p.1 p.2 b hok.1.1] at this

theorem applyMoves_runD {d Y s} (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d = d) (hY : applyMoves ms Y = Y) {ws} (h : RunD d Y s ws) :
    RunD d Y s (ws.map (applyMoves ms)) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hinj := applyMoves_inj ms hok
  have hneg : ∀ a, applyMoves ms (negD d a) = negD d (applyMoves ms a) := fun a => by
    simp only [negD, hand, hxor, h256, hd]
  have hand' : ∀ a b, applyMoves ms (andD d a b) = andD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [andD, hand, hd]
  have hor' : ∀ a b, applyMoves ms (orD d a b) = orD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [orD, hand, hor, hd]
  rw [← hY]
  induction h using Run.fold with
  | done => exact Run.done
  | perm hp _ ih => exact Run.perm (hp.map _) ih
  | @one s a r save hne0 hned hnm _ ih =>
    have e1 : (negD d a :: kept save a r).map (applyMoves ms) =
        negD d (applyMoves ms a) :: kept save (applyMoves ms a) (r.map (applyMoves ms)) := by
      simp [kept_map, hneg]
    rw [e1] at ih
    refine Run.one save ?_ ?_ ?_ ih
    · intro e; rw [← hneg] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← hneg] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← hneg, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)
  | @two s a b r conj ka kb hne0 hned hnm _ ih =>
    have eop : applyMoves ms (if conj then andD d a b else orD d a b) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) := by
      cases conj <;> simp [hand', hor']
    have e1 : ((if conj then andD d a b else orD d a b) :: kept ka a (kept kb b r)).map (applyMoves ms) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) ::
          kept ka (applyMoves ms a) (kept kb (applyMoves ms b) (r.map (applyMoves ms))) := by
      simp [kept_map, eop]
    rw [e1] at ih
    refine Run.two conj ka kb ?_ ?_ ?_ ih
    · intro e; rw [← eop] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← eop] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← eop, ← List.map_cons, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)

theorem reach_map_moves (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    {d1 d2 : Nat} (hd : applyMoves ms d2 = d1)
    {roots1 roots2 : List Nat} (hroots : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r)) :
    ∀ {p bank}, NatReach d2 roots2 p bank →
      ∃ bank', NatReach d1 roots1 p bank' ∧ ∀ v ∈ bank, Avail d1 bank' (applyMoves ms v) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hav : ∀ {b b' w}, (∀ v ∈ b, Avail d1 b' (applyMoves ms v)) →
      Avail d2 b w → Avail d1 b' (applyMoves ms w) := by
    intro b b' w hbb hw
    rcases hw with (hz | h1) | ⟨v, hv, he⟩
    · exact Or.inl (Or.inl (by rw [← hd, ← hand, hz, h0]))
    · exact Or.inl (Or.inr (by rw [← hd, ← hand, h1]))
    · have hve : applyMoves ms v &&& d1 = applyMoves ms w &&& d1 := by rw [← hd, ← hand, ← hand, he]
      exact avail_of_eq hve (hbb v hv)
  intro p
  induction p with
  | zero =>
    intro bank hr; subst hr
    exact ⟨roots1, rfl, hroots⟩
  | succ p ih =>
    intro bank hr
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha
      refine ⟨negD d1 (applyMoves ms a) :: b', Or.inl ⟨b', applyMoves ms a, rfl, hrb', ha'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨negD d1 (applyMoves ms a), List.mem_cons_self, by simp only [negD, hand, hxor, h256, hd]⟩
      · exact avail_cons _ _ (hbb v hv)
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha; have hc' := hav hbb hc
      refine ⟨binD d1 op (applyMoves ms a) (applyMoves ms c) :: b',
        Or.inr ⟨b', applyMoves ms a, applyMoves ms c, op, rfl, hrb', ha', hc'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨binD d1 op (applyMoves ms a) (applyMoves ms c), List.mem_cons_self, by
          cases op <;> simp only [binD, andD, orD, hand, hor, hd, ite_true, ite_false, Bool.false_eq_true]⟩
      · exact avail_cons _ _ (hbb v hv)

theorem lower_iso {d1 d2 T1 T2 L : Nat} {roots1 roots2 : List Nat}
    (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d2 = d1) (hT : applyMoves ms T2 = T1)
    (hroots : roots2.all (fun r => availB d1 roots1 (applyMoves ms r)) = true)
    (h1 : Lower d1 roots1 T1 L) : Lower d2 roots2 T2 L := by
  obtain ⟨hand, _, _, h0, _⟩ := applyMoves_hom ms hok
  have hr : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r) := fun r hr =>
    (availB_iff _ _ _).1 (List.all_eq_true.1 hroots r hr)
  intro p bank hreach ha
  obtain ⟨bank', hrb', hbb⟩ := reach_map_moves ms hok hd hr hreach
  apply h1 p bank' hrb'
  rcases ha with (hz | ho) | ⟨v, hv, he⟩
  · exact Or.inl (Or.inl (by rw [← hT, ← hd, ← hand, hz, h0]))
  · exact Or.inl (Or.inr (by rw [← hT, ← hd, ← hand, ho]))
  · have hve : applyMoves ms v &&& d1 = T1 &&& d1 := by rw [← hT, ← hd, ← hand, ← hand, he]
    exact avail_of_eq hve (hbb v hv)

-- lower_slice!
def pairOK (d T : Nat) (p : Nat × Nat) : Bool :=
  d.testBit p.1 && d.testBit p.2 && (T.testBit p.1 != T.testBit p.2)

def essOK (d T : Nat) (roots : List Nat) (a : Nat) (p : Nat × Nat) : Bool :=
  pairOK d T p && roots.all (fun v => (v == a) || (v.testBit p.1 == v.testBit p.2))

theorem countP_ge_sublist (p : Nat → Bool) {xs ys : List Nat}
    (hnd : xs.Nodup) (hsub : ∀ a ∈ xs, a ∈ ys) (hall : ∀ a ∈ xs, p a = true) :
    xs.length ≤ ys.countP p := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    have ⟨hna, hnd'⟩ := List.nodup_cons.1 hnd
    have ham : a ∈ ys := hsub a List.mem_cons_self
    have hperm : ys.Perm (a :: ys.erase a) := List.perm_cons_erase ham
    rw [hperm.countP_eq, List.countP_cons, hall a List.mem_cons_self]
    have ih' := ih hnd' (fun x hx => by
      have hne : x ≠ a := fun e => hna (e ▸ hx)
      exact (List.mem_erase_of_ne hne).2 (hsub x (List.mem_cons_of_mem _ hx)))
      (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    simp only [ite_true, List.length_cons]
    omega

theorem lower_slice {d dSub T TSub L : Nat} {roots rootsSub : List Nat}
    (hd : d &&& mask256 = d) (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub)
    (hnc : isConstB d T = false) (hncSub : isConstB dSub TSub = false)
    (hcov : roots.all (availB dSub rootsSub) = true)
    (singles : List (Nat × Nat × Nat))
    (hs_nd : (singles.map Prod.fst).Nodup)
    (hs_ok : singles.all (fun e => isConstB dSub e.1 && essOK d (T &&& d) (roots.map (· &&& d)) e.1 e.2) = true)
    (hprior : Lower dSub rootsSub TSub L) :
    Lower d roots T (L + singles.length) := by
  have hnc' : ¬ IsConst d T := fun h => by rw [(isConstB_iff _ _).2 h] at hnc; contradiction
  have hncSub' : ¬ IsConst dSub (T &&& d) := by
    intro h
    have e : (T &&& d) &&& dSub = TSub &&& dSub := by
      rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
    rcases h with h0 | h1
    · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
    · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
  intro p bank hr ha
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run hd hnc' hr ha
  have hws_av : ∀ w ∈ ws, Avail dSub rootsSub w := by
    intro w hw
    obtain ⟨r, hr_m, rfl⟩ := List.mem_map.1 (hws_sub w hw)
    have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hcov r hr_m)
    exact avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub]) hav
  obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hncSub' hrun (p := 0) (bank := rootsSub) rfl hws_av
  have hTSub_av : Avail dSub next TSub := avail_of_eq (by
    rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht
  have hL : L ≤ q := hprior q next hq hTSub_av
  have hsin_mem : ∀ a ∈ singles.map Prod.fst, a ∈ ws := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok (a', r1, r2) hm
    simp only [Bool.and_eq_true, essOK, pairOK, bne_iff_ne, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
    obtain ⟨_, ⟨⟨hr1, hr2⟩, hdiff⟩, hiso⟩ := hok
    by_contra hnot
    apply hdiff
    apply runD_bits hd hrun r1 r2 hr1 hr2
    intro w hw
    rcases hiso w (hws_sub w hw) with rfl | heq
    · exact absurd hw hnot
    · exact heq
  have hsin_const : ∀ a ∈ singles.map Prod.fst, isConstB dSub a = true := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok _ hm
    simp only [Bool.and_eq_true] at hok
    exact hok.1
  have hcnt := countP_ge_sublist (isConstB dSub) hs_nd hsin_mem hsin_const
  simp only [List.length_map] at hcnt
  omega

-- poolCut (compact 52-bit hint!) + covers + eval6 + bar!
def runChoices (d : Nat) (pool : List Nat) : Nat → Nat → Option (List Nat)
  | 0, _ => some pool
  | p + 1, bits =>
    let code := bits &&& 1023
    let op := code &&& 3
    let ia := (code >>> 2) &&& 15
    let ib := (code >>> 6) &&& 15
    if ia < pool.length && (op == 2 || ib < pool.length) then
      let a := pool.getD ia 0
      let b := pool.getD ib 0
      let w := if op == 2 then negD d a else binD d (op == 1) a b
      runChoices d (pool ++ [w]) p (bits >>> 10)
    else none

theorem getD_mem {xs : List Nat} {i : Nat} (hi : i < xs.length) : xs.getD i 0 ∈ xs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

theorem runChoices_sound {d : Nat} {roots : List Nat} :
    ∀ (p bits q : Nat) (bank pool result : List Nat),
      NatReach d roots q bank →
      (∀ v ∈ pool, Avail d bank v) →
      runChoices d pool p bits = some result →
      ∃ bank', NatReach d roots (q + p) bank' ∧ ∀ v ∈ result, Avail d bank' v
  | 0, _, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices, Option.some.injEq] at hok; subst hok; exact ⟨bank, hr, hsup⟩
  | p + 1, bits, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices] at hok
    split at hok
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hcond
      obtain ⟨hia, hopb⟩ := hcond
      set code := bits &&& 1023
      set op := code &&& 3
      set ia := (code >>> 2) &&& 15
      set ib := (code >>> 6) &&& 15
      set a := pool.getD ia 0
      set b := pool.getD ib 0
      set w := if op == 2 then negD d a else binD d (op == 1) a b
      have ha : Avail d bank a := hsup a (getD_mem hia)
      have hr1 : NatReach d roots (q + 1) (w :: bank) := by
        by_cases h2 : op = 2
        · simp only [w, h2, beq_self_eq_true, ite_true]
          exact Or.inl ⟨bank, a, rfl, hr, ha⟩
        · have hib : ib < pool.length := hopb.resolve_left h2
          have hb : Avail d bank b := hsup b (getD_mem hib)
          simp only [w, h2, beq_iff_eq, ite_false]
          exact Or.inr ⟨bank, a, b, (op == 1), rfl, hr, ha, hb⟩
      have hsup1 : ∀ v ∈ pool ++ [w], Avail d (w :: bank) v := by
        intro v hv; rcases List.mem_append.1 hv with hv | hv
        · exact avail_cons _ _ (hsup v hv)
        · rw [List.mem_singleton.1 hv]; exact Or.inr ⟨w, List.mem_cons_self, rfl⟩
      obtain ⟨bank', hrb', hsb'⟩ := runChoices_sound p (bits >>> 10) (q + 1) (w :: bank) (pool ++ [w]) result hr1 hsup1 hok
      exact ⟨bank', by simpa [Nat.add_assoc, Nat.add_comm 1] using hrb', hsb'⟩
    · contradiction

def checkCutEntry (dSub : Nat) (rootsSub : List Nat) (LSub s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  let p := (hint >>> 8) &&& 15
  decide (s + p < LSub + ws.countP (isConstB dSub)) &&
  match runChoices dSub rootsSub p (hint >>> 12) with
  | none => false
  | some pool => ws.all (availB dSub pool)

theorem checkCutEntry_sound {d dSub T TSub LSub s : Nat} {rootsSub ws : List Nat}
    (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub) (hncSub : isConstB dSub TSub = false)
    (hprior : Lower dSub rootsSub TSub LSub) (hint : Nat)
    (hchk : checkCutEntry dSub rootsSub LSub s ws hint = true) :
    ¬ RunD d (T &&& d) s ws := by
  intro hrun
  simp only [checkCutEntry, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hineq, hmatch⟩ := hchk
  cases hrc : runChoices dSub rootsSub ((hint >>> 8) &&& 15) (hint >>> 12) with
  | none => rw [hrc] at hmatch; contradiction
  | some pool =>
    rw [hrc] at hmatch
    have hsup0 : ∀ v ∈ rootsSub, Avail dSub rootsSub v := fun v hv => Or.inr ⟨v, hv, rfl⟩
    obtain ⟨bank, hrb, hsb⟩ := runChoices_sound _ _ 0 rootsSub rootsSub pool rfl hsup0 hrc
    simp only [Nat.zero_add] at hrb
    have hws_av : ∀ w ∈ ws, Avail dSub bank w := by
      intro w hw
      have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hmatch w hw)
      rcases hav with hc | ⟨v, hv, he⟩
      · exact Or.inl hc
      · exact avail_of_eq he (hsb v hv)
    have hnc' : ¬ IsConst dSub (T &&& d) := by
      intro h; have e : (T &&& d) &&& dSub = TSub &&& dSub := by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
      rcases h with h0 | h1
      · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
      · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
    obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hnc' hrun hrb hws_av
    have hL := hprior q next hq (avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht)
    omega

-- covers, eval6, hw256, hk, bsr, bar, bar_all!
def coversP (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) : Bool :=
  if ws.length == s + 1 then
    pairs.all (fun p => ws.any (fun w => !w.testBit p.1 && w.testBit p.2))
  else
    pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem coversP_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : coversP pairs s ws = true := by
  unfold coversP
  by_cases hl : ws.length = s + 1
  · simp only [hl, beq_self_eq_true, ite_true, List.all_eq_true, List.any_eq_true]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have hle := runD_bits_le h hl v u hp.1.1.2 hp.1.1.1 (fun w hw => by
      have hbad := hall w hw
      cases hu : w.testBit u <;> cases hv : w.testBit v <;> simp_all)
    rw [hp.1.2, hp.2] at hle; contradiction
  · simp only [hl, beq_iff_eq, ite_false, List.all_eq_true, List.any_eq_true, bne_iff_ne]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
    rw [hp.1.2, hp.2] at heq; contradiction

def unorientedCov (pairs : List (Nat × Nat)) (ws : List Nat) : Bool :=
  pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem unorientedCov_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : unorientedCov pairs ws = true := by
  simp only [unorientedCov, List.all_eq_true, List.any_eq_true, bne_iff_ne]
  intro ⟨u, v⟩ hm
  have hp := List.all_eq_true.1 hpairs (u, v) hm
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
  by_contra! hall
  have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
  rw [hp.1.2, hp.2] at heq; contradiction

-- Fast bitmask-decorated covers (150x faster than per-pair testBit!)
def maskP (m : Nat) : Nat := 2 ^ m - 1

def projBit (rs : List Nat) (w : Nat) : Nat :=
  rs.foldr (fun r acc => (acc <<< 1) ||| (if w.testBit r then 1 else 0)) 0

theorem projBit_testBit (rs : List Nat) (w : Nat) (i : Nat) :
    (projBit rs w).testBit i = if h : i < rs.length then w.testBit rs[i] else false := by
  induction rs generalizing i with
  | nil => simp [projBit]
  | cons r rs ih =>
    cases i with
    | zero =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.not_le.2 Nat.zero_lt_one, decide_false, Bool.false_and, Bool.false_or,
        List.length_cons, Nat.zero_lt_succ, dite_true, List.getElem_cons_zero]
      cases w.testBit r <;> simp
    | succ i =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.succ_le_succ (Nat.zero_le i), decide_true, Bool.true_and, Nat.add_sub_cancel,
        List.length_cons, Nat.succ_lt_succ_iff, List.getElem_cons_succ]
      have h1 : (if w.testBit r = true then 1 else 0).testBit (i + 1) = false := by
        cases w.testBit r <;> simp [Nat.testBit_succ]
      rw [h1, Bool.or_false]; exact ih i

theorem projBit_negD {dm : Nat} (hd : dm &&& mask256 = dm) {rs : List Nat}
    (hrs : ∀ r ∈ rs, dm.testBit r = true) (w : Nat) :
    projBit rs (negD dm w) = projBit rs w ^^^ maskP rs.length := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_xor, projBit_testBit, maskP, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < rs.length
  · have hdr := hrs rs[i] (List.getElem_mem hi)
    have hmr : mask256.testBit rs[i] = true := by
      have := congrArg (fun v => v.testBit rs[i]) hd; simp [Nat.testBit_and, hdr] at this; exact this
    simp [hi, negD, hdr, hmr]
  · simp [hi]

theorem projBit_andD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (andD dm a b) = projBit rs a &&& projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_and, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, andD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem projBit_orD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (orD dm a b) = projBit rs a ||| projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_or, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, orD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem foldl_or_testBit {α : Type} (g : α → Nat) (xs : List α) (acc i : Nat) :
    (xs.foldl (fun a x => a ||| g x) acc).testBit i = (acc.testBit i || xs.any (fun x => (g x).testBit i)) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, List.any_cons, Bool.or_assoc]

def coversD (mp s : Nat) (dws : List (Nat × Nat × Nat)) : Bool :=
  if dws.length == s + 1 then
    dws.foldl (fun acc d => acc ||| ((d.2.1 ^^^ mp) &&& d.2.2)) 0 == mp
  else
    dws.foldl (fun acc d => acc ||| (d.2.1 ^^^ d.2.2)) 0 == mp

theorem coversD_eq (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) :
    coversD (maskP pairs.length) s (ws.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) =
      coversP pairs s ws := by
  set r1s := pairs.map Prod.fst
  set r2s := pairs.map Prod.snd
  set mp := maskP pairs.length
  have hr1 : r1s.length = pairs.length := List.length_map _
  have hr2 : r2s.length = pairs.length := List.length_map _
  unfold coversD coversP
  simp only [List.length_map]
  split
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
        Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
            Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true, r1s, r2s, List.getElem_map]
          exact hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Nat.testBit_two_pow_sub_one, decide_false, Bool.xor_false, Bool.and_false, not_false_eq_true, Bool.false_eq_true]
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s, bne] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true, r1s, r2s, List.getElem_map]
          simpa [bne] using hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Bool.xor_false, Bool.false_eq_true, not_false_eq_true]

theorem erase_map_inj {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (f : α → β) (hinj : Function.Injective f) (xs : List α) (a : α) :
    (xs.map f).erase (f a) = (xs.erase a).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.erase_cons]
    by_cases h : x = a
    · subst h; simp
    · have hf : (f x == f a) = false := beq_false_of_ne (fun e => h (hinj e))
      have hx : (x == a) = false := beq_false_of_ne h
      simp [hf, hx, ih]

def value6 (a b c d e f : Bool) : Nat :=
  let x := b.toNat + c.toNat
  let y := (!e).toNat + (!f).toNat
  if a then (if d then y else max x (max y (x + y - 1))) else (if d then 0 else x)

theorem value6_and : ∀ a b c d e f g h i j l m : Bool,
    value6 (a && g) (b && h) (c && i) (d && j) (e && l) (f && m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem value6_or : ∀ a b c d e f g h i j l m : Bool,
    value6 (a || g) (b || h) (c || i) (d || j) (e || l) (f || m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem score_bound {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1)
    (v : Nat → Nat) (hand : ∀ a b, v (andD d a b) ≤ v a + v b)
    (hor : ∀ a b, v (orD d a b) ≤ v a + v b) : v y ≤ (ws.map v).sum := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => rw [← (p.map v).sum_eq]; exact ih (p.length_eq.trans hl)
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h; cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    have ih' := ih (by simp [kept]; omega)
    cases conj <;> simp [kept] at ih' ⊢ <;>
      first | grw [← Nat.add_assoc, ← hand]; exact ih' | grw [← Nat.add_assoc, ← hor]; exact ih'

def eval6 (a b c d e f v : Nat) := value6 (v.testBit a) (v.testBit b) (v.testBit c)
    (v.testBit d) (v.testBit e) (v.testBit f)

theorem eval6_bound {dm y s ws} (h : RunD dm y s ws) (hl : ws.length = s + 1)
    (a b c d e f : Nat)
    (ha : dm.testBit a = true) (hb : dm.testBit b = true) (hc : dm.testBit c = true)
    (hd : dm.testBit d = true) (he : dm.testBit e = true) (hf : dm.testBit f = true) :
    eval6 a b c d e f y ≤ (ws.map (eval6 a b c d e f)).sum := by
  apply score_bound h hl
  · intro v w
    simpa only [eval6, andD, Nat.testBit_and, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_and
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)
  · intro v w
    simpa only [eval6, orD, Nat.testBit_and, Nat.testBit_or, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_or
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)

def sumBelow (v : Nat → Nat) : List Nat → Nat → Bool
  | [], n => n != 0
  | w :: ws, n => decide (v w < n) && sumBelow v ws (n - v w)

theorem sumBelow_iff (v : Nat → Nat) (ws : List Nat) (n : Nat) :
    sumBelow v ws n = true ↔ (ws.map v).sum < n := by
  induction ws generalizing n with
  | nil => simp [sumBelow]
  | cons w ws ih => rw [sumBelow, Bool.and_eq_true, decide_eq_true_eq, ih, List.map_cons, List.sum_cons]; omega

def scoreCheck (dm y s : Nat) (ws : List Nat) (code : Nat) : Bool :=
  let a := code &&& 255
  let b := (code >>> 8) &&& 255
  let c := (code >>> 16) &&& 255
  let d := (code >>> 24) &&& 255
  let e := (code >>> 32) &&& 255
  let f := (code >>> 40) &&& 255
  dm.testBit a && dm.testBit b && dm.testBit c && dm.testBit d && dm.testBit e && dm.testBit f &&
    ws.length == s + 1 && sumBelow (eval6 a b c d e f) ws (eval6 a b c d e f y)

theorem scoreCheck_no {dm y s ws} (h : RunD dm y s ws) (code : Nat) :
    scoreCheck dm y s ws code = false := by
  unfold scoreCheck
  by_cases hok : dm.testBit (code &&& 255) = true ∧ dm.testBit ((code >>> 8) &&& 255) = true ∧
      dm.testBit ((code >>> 16) &&& 255) = true ∧ dm.testBit ((code >>> 24) &&& 255) = true ∧
      dm.testBit ((code >>> 32) &&& 255) = true ∧ dm.testBit ((code >>> 40) &&& 255) = true ∧
      ws.length = s + 1
  · obtain ⟨ha, hb, hc, hd, he, hf, hl⟩ := hok
    simp only [ha, hb, hc, hd, he, hf, hl, beq_self_eq_true, Bool.true_and]
    by_contra hbad
    have hsum := (sumBelow_iff _ _ _).1 (Bool.eq_true_of_not_eq_false hbad)
    exact (Nat.not_lt_of_ge (eval6_bound h hl _ _ _ _ _ _ ha hb hc hd he hf)) hsum
  · by_contra hbad
    have ht := Bool.eq_true_of_not_eq_false hbad
    simp only [Bool.and_eq_true, beq_iff_eq] at ht
    exact hok ⟨ht.1.1.1.1.1.1.1, ht.1.1.1.1.1.1.2, ht.1.1.1.1.1.2, ht.1.1.1.1.2, ht.1.1.1.2, ht.1.1.2, ht.1.2⟩

def scr (dm y s : Nat) (pool : List Nat) (zs : List Nat) : Bool :=
  zs.length == s + 1 && pool.any (scoreCheck dm y s zs)

theorem scr_no {dm y s : Nat} (pool : List Nat) {zs : List Nat}
    (h : RunD dm y s zs) : scr dm y s pool zs = false := by
  unfold scr; rw [Bool.and_eq_false_iff]; right; rw [List.any_eq_false]
  intro x _; rw [scoreCheck_no h x]; simp

def nextD (dm : Nat) (slack : Nat) (ws : List Nat) (f : List Nat → Bool) : Bool :=
  ws.any fun a =>
    let ra := ws.erase a
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(ws.contains w) &&
         (f (w :: ra) || (slack ≥ 2 && f (w :: a :: ra))))) ||
    ra.any fun b =>
      a ≤ b && (let r := ra.erase b
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(ws.contains w) &&
            (f (w :: r) || (slack ≥ 1 && (f (w :: a :: r) || f (w :: b :: r))) ||
              (slack ≥ 2 && f (w :: a :: b :: r))))

theorem nextD_one {dm y a rest} {save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h0 : negD dm a ≠ 0) (hd : negD dm a ≠ dm) (hnm : negD dm a ∉ (a :: rest))
    (h : RunD dm y s (negD dm a :: kept save a rest))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hsl : 1 ≤ s + 2 - ws.length := by cases save <;> simp [kept] at hh <;> omega
  have hnc : ws.contains (negD dm a) = false := by
    cases h : ws.contains (negD dm a) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : (negD dm a != 0) = true := bne_iff_ne.2 h0
  have hdb : (negD dm a != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; left; rw [Bool.and_eq_true]; refine ⟨decide_eq_true hsl, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm pr save a).cons _) h)
  cases save with
  | false => simp [kept] at ht; simp [ht]
  | true => simp [kept] at ht hh; simp [ht, show 2 ≤ s + 2 - ws.length by omega]

theorem nextD_two_sorted {dm y a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.1 List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hnc : ws.contains (if conj then andD dm a b else orD dm a b) = false := by
    cases h : ws.contains (if conj then andD dm a b else orD dm a b) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : ((if conj then andD dm a b else orD dm a b) != 0) = true := bne_iff_ne.2 h0
  have hdb : ((if conj then andD dm a b else orD dm a b) != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; right; apply List.any_eq_true.2 ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.2 ⟨conj, by cases conj <;> simp, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht, Bool.true_or, Bool.or_true, Bool.and_true] <;>
    first | (simp [show 2 ≤ s + 2 - ws.length by omega]) | (simp [show 1 ≤ s + 2 - ws.length by omega])

theorem nextD_two {dm y a b rest} {conj ka kb : Bool} {s ws} (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  rcases le_total a b with hab | hba
  · exact nextD_two_sorted hab p h0 hd hnm h f hf
  · have he : (if conj then andD dm a b else orD dm a b) = (if conj then andD dm b a else orD dm b a) := by
      cases conj <;> simp [andD, orD, Nat.and_comm, Nat.or_comm]
    have hnm' : (if conj then andD dm b a else orD dm b a) ∉ (b :: a :: rest) := by
      rw [← he]; intro hm; exact hnm ((List.Perm.swap _ _ _).mem_iff.1 hm)
    apply nextD_two_sorted (conj := conj) (ka := kb) (kb := ka) hba ((List.Perm.swap _ _ _).trans p)
      (he ▸ h0) (he ▸ hd) hnm' _ f hf
    rw [he] at h; apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]; exact List.Perm.swap _ _ _

theorem nextD_complete {dm y t ws} (h : RunD dm y t ws) :
    ∀ s, t = s + 1 → ∀ zs, ws.Perm zs → ∀ f : List Nat → Bool,
      (∀ ys, RunD dm y s ys → f ys = true) →
      nextD dm (s + 2 - zs.length) zs f = true := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one save h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_one p h0 hd hnm h f hf
  | two conj ka kb h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_two p h0 hd hnm h f hf

def span (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, i => f i && span f n (i + 1)

theorem span_ok {f n o} (h : span f n o = true) : ∀ i, o ≤ i → i < o + n → f i = true := by
  induction n generalizing o with
  | zero => omega
  | succ n ih =>
    simp only [span, Bool.and_eq_true] at h; intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)

theorem range_split {P : Nat → Prop} {lo mid hi : Nat}
    (h1 : ∀ i, lo ≤ i → i < mid → P i) (h2 : ∀ i, mid ≤ i → i < hi → P i) :
    ∀ i, lo ≤ i → i < hi → P i := fun i hlo hhi =>
  if h : i < mid then h1 i hlo h else h2 i (Nat.le_of_not_lt h) hhi

def fld (T w i : Nat) : Nat :=
  (T >>> (w * i)) &&& (if w == 32 then 4294967295 else if w == 52 then 4503599627370495 else if w == 256 then mask256 else 2 ^ w - 1)

def bsr (read : Nat → Nat) (h : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if lo + 1 < hi then
      (if read ((lo + hi) / 2) ≤ h then bsr read h f ((lo + hi) / 2) hi
       else bsr read h f lo ((lo + hi) / 2))
    else lo

def hw256 (seed w : Nat) : Nat :=
  let x := (((w &&& 4294967295) ^^^ seed) * 2654435761 +
            (((w >>> 32) &&& 4294967295) ^^^ seed) * 2246822519 +
            (((w >>> 64) &&& 4294967295) ^^^ seed) * 3266489917 +
            (((w >>> 96) &&& 4294967295) ^^^ seed) * 668265263 +
            (((w >>> 128) &&& 4294967295) ^^^ seed) * 374761393 +
            (((w >>> 160) &&& 4294967295) ^^^ seed) * 1274126177 +
            (((w >>> 192) &&& 4294967295) ^^^ seed) * 2869860233 +
            (((w >>> 224) &&& 4294967295) ^^^ seed) * 1640531527) &&& 4294967295
  let y := ((x ^^^ (x >>> 16)) * 2246822519) &&& 4294967295
  ((y ^^^ (y >>> 13)) * 3266489917) &&& 4294967295

def hz (seed : Nat) : List Nat → Nat
  | [] => 0
  | w :: t => hw256 seed w + hz seed t

def hk (seed : Nat) (zs : List Nat) : Nat := hz seed zs &&& 4294967295

def found (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (s : Nat) (zs : List Nat) : Bool :=
  decide (idx s zs < N s) && zs.isPerm (S s (idx s zs))

def foundH (S : Nat → Nat → List Nat) (N : Nat → Nat) (htAt : Nat → Nat → Nat)
    (idxH : Nat → Nat → Nat) (s h : Nat) (zs : List Nat) : Bool :=
  let i := idxH s h
  decide (i < N s) && (htAt s i == h) && zs.isPerm (S s i)

def nextD_decor (dm mp : Nat) (slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  dws.any fun da =>
    let a := da.1
    let ra := dws.erase da
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
         let dw := (w, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
         (f (dw :: ra) || (slack ≥ 2 && f (dw :: da :: ra))))) ||
    ra.any fun db =>
      let b := db.1
      a ≤ b && (let r := ra.erase db
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
            let dw := if conj then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                      else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
            (f (dw :: r) || (slack ≥ 1 && (f (dw :: da :: r) || f (dw :: db :: r))) ||
              (slack ≥ 2 && f (dw :: da :: db :: r))))

theorem nextD_decor_gen (dm mp : Nat) (dec : Nat → Nat × Nat × Nat)
    (hfst : ∀ w, (dec w).1 = w)
    (hneg : ∀ a, (negD dm a, (dec a).2.1 ^^^ mp, (dec a).2.2 ^^^ mp) = dec (negD dm a))
    (hbin : ∀ (c : Bool) a b,
      (if c then (if c then andD dm a b else orD dm a b, (dec a).2.1 &&& (dec b).2.1, (dec a).2.2 &&& (dec b).2.2)
       else (if c then andD dm a b else orD dm a b, (dec a).2.1 ||| (dec b).2.1, (dec a).2.2 ||| (dec b).2.2)) =
      dec (if c then andD dm a b else orD dm a b))
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    nextD_decor dm mp slack (ws.map dec) g = nextD dm slack ws (fun zs => g (zs.map dec)) := by
  have hinj : Function.Injective dec := fun x y h => by rw [← hfst x, ← hfst y, h]
  have herase : ∀ (l : List Nat) x, (l.map dec).erase (dec x) = (l.erase x).map dec :=
    fun l x => erase_map_inj dec hinj l x
  have hcont : ∀ (l : List Nat) w, (l.map dec).any (fun x => x.1 == w) = l.contains w := by
    intro l w; apply Bool.eq_iff_iff.2; simp [hfst]
  unfold nextD_decor nextD
  simp only [List.any_map, Function.comp_def, hfst, herase, hcont, hneg, hbin, List.map_cons]

theorem nextD_decor_eq {dm : Nat} (hd : dm &&& mask256 = dm)
    (pairs : List (Nat × Nat))
    (hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true)
    (hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true)
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    let dec := fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w)
    nextD_decor dm (maskP pairs.length) slack (ws.map dec) g =
      nextD dm slack ws (fun zs => g (zs.map dec)) := by
  intro dec
  apply nextD_decor_gen
  · intro w; rfl
  · intro a
    simp only [dec, projBit_negD hd hr1, projBit_negD hd hr2, List.length_map]
  · intro c a b
    cases c <;> simp only [dec, ↓reduceIte, Bool.false_eq_true, projBit_andD hr1, projBit_andD hr2,
      projBit_orD hr1, projBit_orD hr2]

def colB (mp : Nat) (d : Bool) (p : Nat × Nat) : Nat :=
  if d then (p.1 ^^^ mp) &&& p.2 else p.1 ^^^ p.2

def addC (x : Nat) (c : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (c.1 ||| x, c.2.1 ||| (c.1 &&& x), c.2.2 ||| (c.2.1 &&& x))

def cov3 (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) : Nat × Nat × Nat :=
  dws.foldl (fun c dw => addC (colB mp d dw.2) c) (0, 0, 0)

def takeOne (c : Nat × Nat × Nat) (x : Nat) : Nat := (c.1 ^^^ x) ||| c.2.1
def takeTwo (c : Nat × Nat × Nat) (x y : Nat) : Nat :=
  (c.1 ^^^ (x ||| y)) ||| (c.2.1 &&& (x ^^^ y)) ||| c.2.2

theorem cov3_bit (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) (i : Nat) :
    let k := dws.countP (fun dw => (colB mp d dw.2).testBit i)
    (cov3 mp d dws).1.testBit i = decide (1 ≤ k) ∧
    (cov3 mp d dws).2.1.testBit i = decide (2 ≤ k) ∧
    (cov3 mp d dws).2.2.testBit i = decide (3 ≤ k) := by
  have hgen : ∀ (xs : List (Nat × Nat × Nat)) (c : Nat × Nat × Nat) (k0 : Nat),
      (c.1.testBit i = decide (1 ≤ k0) ∧ c.2.1.testBit i = decide (2 ≤ k0) ∧ c.2.2.testBit i = decide (3 ≤ k0)) →
      let k := k0 + xs.countP (fun dw => (colB mp d dw.2).testBit i)
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).1.testBit i = decide (1 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.1.testBit i = decide (2 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.2.testBit i = decide (3 ≤ k) := by
    intro xs
    induction xs with
    | nil => intro c k0 ⟨h1, h2, h3⟩; simp [h1, h2, h3]
    | cons dw xs ih =>
      intro c k0 ⟨h1, h2, h3⟩
      simp only [List.foldl_cons, List.countP_cons]
      have hc : (addC (colB mp d dw.2) c).1.testBit i =
            decide (1 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.1.testBit i =
            decide (2 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.2.testBit i =
            decide (3 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) := by
        simp only [addC, Nat.testBit_or, Nat.testBit_and, h1, h2, h3]
        cases hb : (colB mp d dw.2).testBit i <;>
          rcases k0 with _ | _ | _ | k0 <;>
          simp [hb, Nat.le_add_left]
      have ih' := ih (addC (colB mp d dw.2) c) (k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) hc
      cases hb : (colB mp d dw.2).testBit i <;> simp only [hb, ↓reduceIte, Bool.false_eq_true, Nat.add_zero] at ih' ⊢
      · exact ih'
      · simpa only [Nat.add_assoc, Nat.add_comm 1] using ih'
  simpa only [cov3, Nat.zero_testBit, Nat.zero_add] using hgen dws (0, 0, 0) 0 (by simp)

theorem cov3_perm (mp : Nat) (d : Bool) {xs ys : List (Nat × Nat × Nat)} (p : xs.Perm ys) :
    cov3 mp d xs = cov3 mp d ys := by
  have heq : ∀ i, (cov3 mp d xs).1.testBit i = (cov3 mp d ys).1.testBit i ∧
      (cov3 mp d xs).2.1.testBit i = (cov3 mp d ys).2.1.testBit i ∧
      (cov3 mp d xs).2.2.testBit i = (cov3 mp d ys).2.2.testBit i := by
    intro i
    obtain ⟨a1, a2, a3⟩ := cov3_bit mp d xs i
    obtain ⟨b1, b2, b3⟩ := cov3_bit mp d ys i
    rw [p.countP_eq] at a1 a2 a3
    exact ⟨a1.trans b1.symm, a2.trans b2.symm, a3.trans b3.symm⟩
  apply Prod.ext
  · exact Nat.eq_of_testBit_eq (fun i => (heq i).1)
  · apply Prod.ext
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.1)
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.2)

theorem takeOne_eq (mp : Nat) (d : Bool) (a : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeOne (cov3 mp d (a :: rest)) (colB mp d a.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, _⟩ := cov3_bit mp d (a :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeOne, Nat.testBit_or, Nat.testBit_xor, h1, h2, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> simp only [ha, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, decide_true, Bool.xor_false, Bool.or_true]
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 1 ≤ k + 3 by omega,
      decide_true, Bool.xor_true, Bool.or_true, Bool.or_false]

theorem takeTwo_eq (mp : Nat) (d : Bool) (a b : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeTwo (cov3 mp d (a :: b :: rest)) (colB mp d a.2) (colB mp d b.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, h3⟩ := cov3_bit mp d (a :: b :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeTwo, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, h1, h2, h3, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> cases hb : (colB mp d b.2).testBit i <;>
    simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k <;>
    (first | decide | simp only [
      show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, show 3 ≤ k + 3 by omega,
      show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 3 ≤ k + 3 + 1 by omega,
      show 1 ≤ k + 3 + 1 + 1 by omega, show 2 ≤ k + 3 + 1 + 1 by omega, show 3 ≤ k + 3 + 1 + 1 by omega,
      decide_true, Bool.xor_true, Bool.xor_false, Bool.or_true, Bool.or_false, Bool.and_true, Bool.and_false])

theorem cov3_coversD (mp s : Nat) (dw : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    let d := (dw :: rest).length == s + 1
    ((cov3 mp d rest).1 ||| colB mp d dw.2 == mp) = coversD mp s (dw :: rest) := by
  intro d
  have e : ∀ b : Bool, ((cov3 mp b rest).1 ||| colB mp b dw.2) =
      (dw :: rest).foldl (fun acc x => acc ||| colB mp b x.2) 0 := by
    intro b; apply Nat.eq_of_testBit_eq; intro i
    obtain ⟨h1, _, _⟩ := cov3_bit mp b rest i
    rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, Nat.testBit_or, h1, List.any_cons]
    have hp : decide (1 ≤ rest.countP (fun dw => (colB mp b dw.2).testBit i)) =
        rest.any (fun x => (colB mp b x.2).testBit i) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.succ_le_iff, List.countP_pos_iff, List.any_eq_true]
    rw [hp, Bool.or_comm]
  have hf : ∀ b : Bool, (cov3 mp b rest).1 ||| colB mp b dw.2 =
      (dw :: rest).foldl (fun acc x => acc ||| (if b then (x.2.1 ^^^ mp) &&& x.2.2 else x.2.1 ^^^ x.2.2)) 0 := by
    intro b; simpa only [colB] using e b
  unfold coversD
  dsimp only [d]
  cases (dw :: rest).length == s + 1
  · simpa only [Bool.false_eq_true, ↓reduceIte] using congrArg (· == mp) (hf false)
  · simpa only [↓reduceIte] using congrArg (· == mp) (hf true)

def nextD_cov (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  let len := dws.length
  let covF := cov3 mp false dws
  let covT := cov3 mp true dws
  let du0 := len == s + 1
  let du1 := len + 1 == s + 1
  let db0 := len - 1 == s + 1
  let db1 := len == s + 1
  let db2 := len + 1 == s + 1
  dws.any fun da =>
    let a := da.1
    (slack ≥ 1 &&
      (let pneg := (da.2.1 ^^^ mp, da.2.2 ^^^ mp)
       let uok0 := (takeOne (if du0 then covT else covF) (colB mp du0 da.2) ||| colB mp du0 pneg) == mp
       let uok1 := slack ≥ 2 && (((if du1 then covT.1 else covF.1) ||| colB mp du1 pneg) == mp)
       (uok0 || uok1) &&
       (let w := negD dm a
        w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
          let dw := (w, pneg)
          let ra := dws.erase da
          ((uok0 && f (dw :: ra)) || (uok1 && f (dw :: da :: ra)))))) ||
    (dws.erase da).any fun db =>
      let b := db.1
      a ≤ b &&
        [false, true].any fun conj =>
          let pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                    else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
          let ok0 := (takeTwo (if db0 then covT else covF) (colB mp db0 da.2) (colB mp db0 db.2) ||| colB mp db0 pz) == mp
          let ok1a := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 db.2) ||| colB mp db1 pz) == mp)
          let ok1b := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 da.2) ||| colB mp db1 pz) == mp)
          let ok2 := slack ≥ 2 && (((if db2 then covT.1 else covF.1) ||| colB mp db2 pz) == mp)
          (ok0 || ok1a || ok1b || ok2) &&
          (let w := if conj then andD dm a b else orD dm a b
           w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
             let dw := (w, pz)
             let r := (dws.erase da).erase db
             ((ok0 && f (dw :: r)) || (ok1a && f (dw :: da :: r)) || (ok1b && f (dw :: db :: r)) || (ok2 && f (dw :: da :: db :: r))))

theorem nextD_cov_eq (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (g : List (Nat × Nat × Nat) → Bool) :
    nextD_cov dm mp s slack dws g =
      nextD_decor dm mp slack dws (fun dzs => coversD mp s dzs && g dzs) := by
  unfold nextD_cov nextD_decor
  dsimp only
  apply Bool.eq_iff_iff.2; simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      refine ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra
        rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 :
          (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra)
        rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hu0, hf0⟩ | ⟨⟨hsl2, hu1⟩, hf1⟩
      · left; exact ⟨hcov0 ▸ hu0, hf0⟩
      · right; exact ⟨hsl2, hcov1 ▸ hu1, hf1⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw]
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r
      rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r)
      rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r)
      rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r)
      rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with ((⟨hu0, hf0⟩ | ⟨⟨hsl1, hu1a⟩, hf1a⟩) | ⟨⟨hsl1, hu1b⟩, hf1b⟩) | ⟨⟨hsl2, hu2⟩, hf2⟩
      · left; left; exact ⟨hcov0' ▸ hu0, hf0⟩
      · left; right; exact ⟨hsl1, Or.inl ⟨hcov1a' ▸ hu1a, hf1a⟩⟩
      · left; right; exact ⟨hsl1, Or.inr ⟨hcov1b' ▸ hu1b, hf1b⟩⟩
      · right; exact ⟨hsl2, hcov2' ▸ hu2, hf2⟩
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra; rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra); rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hc0, hg0⟩ | ⟨hsl2, hc1, hg1⟩
      · have hu0 : ((takeOne _ _ ||| _) == mp) = true := hcov0.symm ▸ hc0
        exact ⟨hsl, Or.inl hu0, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl ⟨hu0, hg0⟩⟩
      · have hu1 : ((_ ||| _) == mp) = true := hcov1.symm ▸ hc1
        exact ⟨hsl, Or.inr ⟨hsl2, hu1⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, hu1⟩, hg1⟩⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw] at hfx
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r; rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r); rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r); rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r); rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with (⟨hc0, hg0⟩ | ⟨hsl1, ⟨hc1a, hg1a⟩ | ⟨hc1b, hg1b⟩⟩) | ⟨hsl2, hc2', hg2⟩
      · have u0 : ((takeTwo _ _ _ ||| _) == mp) = true := hcov0'.symm ▸ hc0
        exact ⟨Or.inl (Or.inl (Or.inl u0)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inl ⟨u0, hg0⟩))⟩
      · have u1a : ((takeOne _ _ ||| _) == mp) = true := hcov1a'.symm ▸ hc1a
        exact ⟨Or.inl (Or.inl (Or.inr ⟨hsl1, u1a⟩)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inr ⟨⟨hsl1, u1a⟩, hg1a⟩))⟩
      · have u1b : ((takeOne _ _ ||| _) == mp) = true := hcov1b'.symm ▸ hc1b
        exact ⟨Or.inl (Or.inr ⟨hsl1, u1b⟩), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inr ⟨⟨hsl1, u1b⟩, hg1b⟩)⟩
      · have u2 : ((_ ||| _) == mp) = true := hcov2'.symm ▸ hc2'
        exact ⟨Or.inr ⟨hsl2, u2⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, u2⟩, hg2⟩⟩

def bar (dm Y : Nat) (pairs : List (Nat × Nat)) (r1s r2s : List Nat) (mp : Nat)
    (SD : Nat → Nat → List (Nat × Nat × Nat)) (S : Nat → Nat → List Nat)
    (N : Nat → Nat) (htAt idxH : Nat → Nat → Nat)
    (ori : List Nat → List Nat) (seed : Nat) (pool : List Nat) (cutHitH : Nat → Nat → List Nat → Bool) : Nat → Nat → Bool
  | 0, i => !(S 0 i == [Y])
  | s + 1, i =>
    let dws := SD (s + 1) i
    !(nextD_cov dm mp s (s + 2 - dws.length) dws fun dzs =>
        let zs := dzs.map Prod.fst
        !(scr dm Y s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))

theorem bar_all {dm T : Nat} {pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH cap}
    (hd : dm &&& mask256 = dm)
    (hr1_eq : r1s = pairs.map Prod.fst) (hr2_eq : r2s = pairs.map Prod.snd) (hmp_eq : mp = maskP pairs.length)
    (hSD : ∀ s j, SD s j = (S s j).map (fun w => (w, projBit r1s w, projBit r2s w)))
    (hpairs : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 && !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true)
    (hr : ∀ {u ys}, RunD dm (T &&& dm) u ys → RunD dm (T &&& dm) u (ori ys))
    (hcut : ∀ {u ys}, cutHitH u (hk seed ys) ys = true → ¬ RunD dm (T &&& dm) u ys)
    (hc : ∀ s ≤ cap, ∀ i < N s, bar dm (T &&& dm) pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH s i = true) :
    ∀ s ≤ cap, ∀ i < N s, ¬ RunD dm (T &&& dm) s (S s i) := by
  subst hr1_eq hr2_eq hmp_eq
  have hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.1
  have hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.2
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs i hi hh
    have hb := hc s hs i hi
    cases s with
    | zero => simp [bar, zero_done hh rfl] at hb
    | succ s =>
      by_contra! hn
      let F (zs : List Nat) :=
        coversP pairs s zs && !(scr dm (T &&& dm) s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz))
      have hF (zs) (hz : RunD dm (T &&& dm) s zs) : F zs = true := by
        have hcz := hr hz
        have hcutf : cutHitH s (hk seed (ori zs)) (ori zs) = false := by
          cases h : cutHitH s (hk seed (ori zs)) (ori zs) with
          | false => rfl
          | true => exact absurd hcz (hcut h)
        simp only [F, coversP_ok hd pairs hpairs hz, scr_no pool hz, hcutf, Bool.not_false, Bool.true_and, foundH]
        simp only [Bool.not_eq_true', Bool.and_eq_false_imp, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        rintro ⟨hj, _⟩
        by_contra! hp
        have p := List.isPerm_iff.1 (Bool.eq_true_of_not_eq_false hp)
        exact ih s (by omega) (by omega) _ hj (Run.perm p hcz)
      have hN := nextD_complete hh s rfl _ (List.Perm.refl _) F hF
      dsimp only [bar] at hb
      rw [hSD, List.length_map, nextD_cov_eq, nextD_decor_eq hd pairs hr1 hr2] at hb
      have hFeq : (fun zs => coversD (maskP pairs.length) s (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) &&
          (let zs' := (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst
           !(scr dm (T &&& dm) s pool zs') &&
           (let cz := ori zs'
            let h := hk seed cz
            !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))) = F := by
        funext zs
        have hfst : (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst = zs := by
          simp [List.map_map, Function.comp_def]
        rw [coversD_eq, hfst]
        simp only [F, Bool.and_assoc]
      rw [hFeq, hN] at hb
      contradiction

def pickMin (seed : Nat) (orig : List Nat) : List (List (Nat × Nat)) → List Nat → Nat → List Nat
  | [], best, _ => best
  | ms :: rest, best, bestH =>
    let img := orig.map (applyMoves ms)
    let h := hk seed img
    if h < bestH then pickMin seed orig rest img h else pickMin seed orig rest best bestH

theorem pickMin_runD {dm Y u} (seed : Nat) (orig : List Nat) (h0 : RunD dm Y u orig) :
    ∀ (syms : List (List (Nat × Nat))) (best : List Nat) (bestH : Nat),
      syms.all (fun ms => ms.all moveOK256 && (applyMoves ms dm == dm) && (applyMoves ms Y == Y)) = true →
      RunD dm Y u best →
      RunD dm Y u (pickMin seed orig syms best bestH)
  | [], _, _, _, hb => hb
  | ms :: rest, best, bestH, hok, hb => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hok
    unfold pickMin; dsimp only; split
    · exact pickMin_runD seed orig h0 rest _ _ hok.2 (applyMoves_runD ms hok.1.1.1 hok.1.1.2 hok.1.2 h0)
    · exact pickMin_runD seed orig h0 rest best bestH hok.2 hb

-- Bridge: HasCircuitSize 8 fG s -> Lower mask256 xs256 (enc256 fG) lb -> lb <= s!
def gvN (w : List Nat) (g : Gate) : Nat :=
  match g.op with
  | .and => g.inputs.foldr (fun i acc => andD mask256 (w.getD i 0) acc) mask256
  | .or  => g.inputs.foldr (fun i acc => orD mask256 (w.getD i 0) acc) 0
  | .not => match g.inputs with | [] => mask256 | i :: _ => negD mask256 (w.getD i 0)
  | _ => 0

def execN (gs : List Gate) (w : List Nat) : List Nat :=
  gs.foldl (fun l g => l ++ [gvN l g]) w

theorem gvN_bit (w : List Nat) (g : Gate) (r : Nat) (hr : r < 256)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (gvN w g).testBit r = g.op.eval (g.inputs.map fun i => (w.map (·.testBit r)).getD i false) := by
  have hm : mask256.testBit r = true := by simp [mask256_bit, hr]
  have hgd : ∀ i, (w.map (·.testBit r)).getD i false = (w.getD i 0).testBit r := by
    intro i; simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases w[i]? with | none => simp | some v => rfl
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with h | h | h
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp [hm]
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.all_cons, id_eq, andD, Nat.testBit_and, Nat.testBit_and, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.any_cons, id_eq, orD, Nat.testBit_and, Nat.testBit_or, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    cases g.inputs with
    | nil => simp [hm]
    | cons i l => simp only [List.map_cons, List.headD_cons, negD, Nat.testBit_and, Nat.testBit_xor, hm, Bool.and_true, Bool.xor_true, hgd]

theorem execN_bit (gs : List Gate) (w : List Nat) (r : Nat) (hr : r < 256)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execN gs w).map (·.testBit r) =
      gs.foldl (fun l g => l ++ [g.op.eval (g.inputs.map fun i => l.getD i false)]) (w.map (·.testBit r)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [execN, List.foldl_cons] at ih ⊢
    rw [ih _ (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))]
    simp [gvN_bit w g r hr (hfan g List.mem_cons_self)]

theorem execN_reach (gs : List Gate) (roots : List Nat)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∀ (p : Nat) (w bank : List Nat), NatReach mask256 roots p bank →
      (∀ v ∈ w, Avail mask256 bank v) →
      ∃ p' bank', p' ≤ p + gs.length ∧ NatReach mask256 roots p' bank' ∧
        ∀ v ∈ execN gs w, Avail mask256 bank' v := by
  induction gs with
  | nil => intro p w bank hr hsup; exact ⟨p, bank, by omega, hr, hsup⟩
  | cons g gs ih =>
    intro p w bank hr hsup
    have hav_gd : ∀ i, Avail mask256 bank (w.getD i 0) := by
      intro i; by_cases hi : i < w.length
      · exact hsup _ (getD_mem hi)
      · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
    -- Use gvN_step directly on roots=roots:
    have hstep : ∃ p1 bank1, p1 ≤ p + 1 ∧ NatReach mask256 roots p1 bank1 ∧
        (∀ v ∈ w ++ [gvN w g], Avail mask256 bank1 v) := by
      have hg := hfan g List.mem_cons_self
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      obtain ⟨hop, hlen⟩ := hg
      have hand_m : ∀ a, andD mask256 a mask256 &&& mask256 = a &&& mask256 := fun a => by
        simp [andD, Nat.and_assoc, Nat.and_self]
      have hor_0 : ∀ a, orD mask256 a 0 &&& mask256 = a &&& mask256 := fun a => by
        simp [orD, Nat.and_assoc, Nat.and_self]
      have lift_w : ∀ z, (∀ v ∈ w, Avail mask256 (z :: bank) v) := fun z v hv => avail_cons z v (hsup v hv)
      rcases hop with h | h | h
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hand_m _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 false (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, false, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by simp [binD, andD, Nat.and_assoc, Nat.and_self]⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inl (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hor_0 _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 true (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, true, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by apply Nat.eq_of_testBit_eq; intro r; simp [binD, orD]; cases mask256.testBit r <;> simp⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, l⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · refine ⟨p + 1, negD mask256 (w.getD i 0) :: bank, le_rfl,
            Or.inl ⟨bank, _, rfl, hr, hav_gd i⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi]; exact Or.inr ⟨_, List.mem_cons_self, rfl⟩
    obtain ⟨p1, bank1, hp1, hr1, hsup1⟩ := hstep
    obtain ⟨p2, bank2, hp2, hr2, hsup2⟩ := ih (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')) p1 _ bank1 hr1 hsup1
    exact ⟨p2, bank2, by simp; omega, hr2, hsup2⟩

def xs256 : List Nat :=
  [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
   0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,
   0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,
   0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,
   0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,
   0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,
   0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,
   0xffffffffffffffffffffffffffffffff00000000000000000000000000000000]

def pt8 (r : Nat) : Fin 8 → Bool := fun i => r.testBit i.val

theorem xs256_bits : ∀ r : Fin 256, xs256.map (·.testBit r.val) = List.ofFn (pt8 r.val) := by
  decide +kernel

theorem lower_to_circuit (f : (Fin 8 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 256, T.testBit r.val = f (pt8 r.val))
    (hlow : Lower mask256 xs256 T lb) :
    ∀ t : ℕ, HasCircuitSize 8 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ xs256, Avail mask256 xs256 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates xs256 hfan 0 xs256 xs256 rfl hsup0
  have hout : (execN C.gates xs256).getD C.output 0 &&& mask256 = T &&& mask256 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and, mask256_bit]
    by_cases hlt : r < 256
    · simp only [hlt, decide_true, Bool.and_true]
      have h1 := execN_bit C.gates xs256 r hlt (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [xs256_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates xs256).map (·.testBit r)).getD C.output false =
          ((execN C.gates xs256).getD C.output 0).testBit r := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates xs256)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      have h3 : (C.wires (List.ofFn (pt8 r))).getD C.output false = f (pt8 r) := hev (pt8 r)
      exact h2.trans (h3.trans (hT ⟨r, hlt⟩).symm)
    · simp [hlt]
  have hav_out : Avail mask256 bank ((execN C.gates xs256).getD C.output 0) := by
    by_cases hi : C.output < (execN C.gates xs256).length
    · exact hsup _ (getD_mem hi)
    · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hL := hlow p bank hr (avail_of_eq hout hav_out)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega

def dom_35 : Nat := 0xf0000000f
def goal_35 : Nat := 0x8888888833333333888888883333333388888888333333338888888833333333
def roots_35 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 5 0]

def dom_41 : Nat := 0x30300000303
def goal_41 : Nat := 0xaa00aa0055ff55ffaa00aa0055ff55ffaa00aa0055ff55ffaa00aa0055ff55ff
def roots_41 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_43 : Nat := 0xf0f00000f0f
def goal_43 : Nat := 0xaa88aa8811331133aa88aa8811331133aa88aa8811331133aa88aa8811331133
def roots_43 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_51 : Nat := 0xf000f000f000f
def goal_51 : Nat := 0x888833333333000088883333333300008888333333330000888833333333
def roots_51 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_57 : Nat := 0x303030303030303
def goal_57 : Nat := 0xaa0055ff55ff0000aa0055ff55ff0000aa0055ff55ff0000aa0055ff55ff
def roots_57 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0xa0a0888833333333a0a0888833333333a0a0888833333333a0a0888833333333
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0xaa88113311330000aa88113311330000aa88113311330000aa8811331133
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xa0a0aa0055ff55ffa0a0aa0055ff55ffa0a0aa0055ff55ffa0a0aa0055ff55ff
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xa0a0aa8811331133a0a0aa8811331133a0a0aa8811331133a0a0aa8811331133
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_35
def pairsG : List (Nat × Nat) := [(2, 0), (32, 0), (3, 1), (33, 1), (3, 35), (33, 35), (34, 35)]
def r1sG : List Nat := [2, 32, 3, 33, 3, 33, 34]
def r2sG : List Nat := [0, 0, 1, 1, 35, 35, 35]
def mpG : Nat := 0x7f
def pool6G : List Nat := [3311470116864]
def xsM : List Nat := roots_35.map (· &&& dom_35)
def goalM : Nat := goal_35 &&& dom_35
def NN : Nat → Nat
  | 3 => 4
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf5c548dda04898751f74f14911b060e8
  | 4, 0 => 0xa0489875
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x500000005a0000000a00000000ff00000000c0000000ca00000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x469a30cc66883
  | 4, 0, 0 => 0x8c3
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 36 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x21bc2baaaa8
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1fc1fc3870
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 7 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 7 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 6 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 6 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 6 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 6 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_35 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_35 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_35 == dom_35) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_35 goalM u ys) : RunD dom_35 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_35 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_35 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_35 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_35 roots_35 goal_35 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_35 goal_35 := by
    have h0 : isConstB dom_35 goal_35 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_35

theorem low_35 : Lower dom_35 roots_35 goal_35 5 := S_35.noCircuit

namespace S_41
def pairsG : List (Nat × Nat) := [(32, 0), (9, 1), (33, 1), (9, 8), (40, 8), (9, 41), (33, 41), (40, 41)]
def r1sG : List Nat := [32, 9, 33, 9, 40, 9, 33, 40]
def r2sG : List Nat := [0, 1, 1, 8, 8, 41, 41, 41]
def mpG : Nat := 0xff
def pool6G : List Nat := [9934410350592]
def xsM : List Nat := roots_41.map (· &&& dom_41)
def goalM : Nat := goal_41 &&& dom_41
def NN : Nat → Nat
  | 2 => 3
  | 3 => 5
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xea95d3adcc91bb0f87207487
  | 3, 0 => 0xcc91bb0f9ed4246980d00bcb54598ea84435cab7
  | 4, 0 => 0x80d00bcb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x3000000030080800000808030000000300000000c0e0000000200c0c000000010300000103
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x13228882
  | 3, 0, 0 => 0xa2d599d4ce466c3
  | 4, 0, 0 => 0x753
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 10
  | 3 => 13
  | 4 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 42 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xba6e452a2ad5d5
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf8e6071fe0e01f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 8 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 8 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 7 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 7 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 7 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 7 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_41 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_41 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_41 == dom_41) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_41 goalM u ys) : RunD dom_41 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_41 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 3 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 5 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_41 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_41 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_41 roots_41 goal_41 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_41 goal_41 := by
    have h0 : isConstB dom_41 goal_41 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_41

theorem low_41 : Lower dom_41 roots_41 goal_41 5 := S_41.noCircuit

namespace S_43
def pairsG : List (Nat × Nat) := [(2, 0), (32, 0), (3, 1), (9, 1), (33, 1), (3, 35), (9, 8), (10, 8), (40, 8), (9, 41), (11, 43), (33, 35), (33, 41), (34, 35), (40, 41), (42, 43)]
def r1sG : List Nat := [2, 32, 3, 9, 33, 3, 9, 10, 40, 9, 11, 33, 33, 34, 40, 42]
def r2sG : List Nat := [0, 0, 1, 1, 1, 35, 8, 8, 8, 41, 43, 35, 41, 35, 41, 43]
def mpG : Nat := 0xffff
def pool6G : List Nat := [12142057095168]
def xsM : List Nat := roots_43.map (· &&& dom_43)
def goalM : Nat := goal_43 &&& dom_43
def NN : Nat → Nat
  | 4 => 4
  | 5 => 6
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xd0ea60636b3b80c85557f9f4407bab0c
  | 5, 0 => 0xbc0e117bb1a546b7a82f04c77b039cff4d45e4871ecaff54
  | 6, 0 => 0x3869959f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f00000a0af0000000f00a0a0000000050500000505f0f00000000f0500000f05c0c00000c0ca0a00000a0a
  | 0, 1 => 0xf0f
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x61484761543214432104
  | 5, 0, 0 => 0x61084361045361055361085036144736105
  | 6, 0, 0 => 0x36104
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 44 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff7ec7c81810e183f912e7cba4a51e7c
  | 0, 1 => 0x6ed
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfe3cd7c0fe2001c3fe20d7c3ac20fe3c
  | 0, 1 => 0x1df
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 16 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 16 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 9 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 9 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 9 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 9 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 11
  | 5 => 17
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xeb7e71b9d27c8c12ba27dbcb7cb644c578521d93734002d54b5faed74144b9063869959f3384dd6c0989f09f
  | 5, 0 => 0xf4ada1b7f14aad25de0dcf38c26cf6d0bda03d2abaa424b4b9e75b0cb4f5a5f588bebc24859934fd67d9f5dd54429f0f4f517d914c77250b3869959f36835fef126ce0d7
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xa10080100021000a101000010000002101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x1868ec688
  | 5, 0 => 0x229249124a28a
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_35 roots_35 5 s ws hint
  | 1 => checkCutEntry dom_41 roots_41 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_43 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_35 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_41 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_43 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_43 goalM u ys) : RunD dom_43 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_43 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 6 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_43 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_43 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_43 roots_43 goal_43 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_43 goal_43 := by
    have h0 : isConstB dom_43 goal_43 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_43

theorem low_43 : Lower dom_43 roots_43 goal_43 7 := S_43.noCircuit

namespace S_51
def pairsG : List (Nat × Nat) := [(2, 0), (32, 0), (3, 1), (33, 1), (3, 35), (18, 16), (48, 16), (19, 17), (49, 17), (33, 35), (34, 35), (51, 35)]
def r1sG : List Nat := [2, 32, 3, 33, 3, 18, 48, 19, 49, 33, 34, 51]
def r2sG : List Nat := [0, 0, 1, 1, 35, 16, 16, 17, 17, 35, 35, 35]
def mpG : Nat := 0xfff
def pool6G : List Nat := [56294991986688]
def xsM : List Nat := roots_51.map (· &&& dom_51)
def goalM : Nat := goal_51 &&& dom_51
def NN : Nat → Nat
  | 3 => 7
  | 4 => 18
  | 5 => 9
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb7ce9ce94627ec192c3f313729203bd020248067123584320d4167cc
  | 4, 0 => 0xfa04156cb6778203b18ccb36ab50d3c0a0f48bed983bd00a7316d6a059bdf02d41107ce13cb7aae62ce8441f29f3e54e23965c8722cc126d180bfe9b14005df31236cd4a0f14337d
  | 5, 0 => 0xe49a92e5a20b34f19e9958d19e4f78d69a4086d62e5ade292368236318e3986409277e36
  | 6, 0 => 0x29c5ac2a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0005000f00053000300030003f000f00000000f0004000f0004c000c000c000cf000f000c000cf0000000f00008000800000000
  | 0, 1 => 0xa000a000a000aa000a000f000f50005000f000fa000a00000000b000b00000000f000500000000f0005000f000f80008000c000c
  | 0, 2 => 0x4000400040004e000e000e000e8000800080008a000a00080008f0000000f000f00000000f000f5000500050005f0003000f0003
  | 0, 3 => 0xc000c00000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x1598caa1995233285065398ca41988203
  | 4, 0, 0 => 0x1070f4014e33284774286264286d542847440bcd2408d92498df2429c6f429c7142c06f41046c42846e42846d4285864
  | 4, 0, 1 => 0x28460408dd24
  | 5, 0, 0 => 0x22846f52846f8a80a17990a11e1ea02846c4286c37a80a11c50a11bd8a508de65
  | 6, 0, 0 => 0x2846f4
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 52 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xde334af4ade1cb5fff9e0800
  | 0, 1 => 0xb9cbbd4f7b08b4ad42df78b5
  | 0, 2 => 0x421fbd894b9c9f50b5463bea
  | 0, 3 => 0xc00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1e31efe101e0e10e101e0e10
  | 0, 1 => 0xf9cfff1efe10e100001efe10
  | 0, 2 => 0xf9ce10e101ef1ef0631ef
  | 0, 3 => 0xe10
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 25 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 25 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 25 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 25 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 5 0) :: stateWiresD n (ids >>> 5)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 5 0) :: stateWiresS n (ids >>> 5)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 6 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 3 => 1
  | 4 => 20
  | 5 => 10
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xee448b63
  | 4, 0 => 0xe93708cee4de36d3b6e75c00b28e8a05aedbda019251d7798554751a564b80b0520f28c84b11d450416b76d53bb6269229c5ac2a23ad7a031f36c27516da80370d830ce7092a3aec092785a8001e4523
  | 5, 0 => 0xdc4a32a19c3a668198af60405da721134b5405dd47c8ff9c459eb59a4213af5929c5ac2a26366b08
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x21000610080100401000a10000000
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0x8e3b4042d0818d1
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_35 roots_35 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_51 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_35 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_51 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_51 == dom_51) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_51 goalM u ys) : RunD dom_51 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_51 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 7 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 7 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 18 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 18 → Z 4 i = true := (range_split z4_0 z4_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 9 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_51 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_51 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_51 roots_51 goal_51 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_51 goal_51 := by
    have h0 : isConstB dom_51 goal_51 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_51

theorem low_51 : Lower dom_51 roots_51 goal_51 7 := S_51.noCircuit

namespace S_57
def pairsG : List (Nat × Nat) := [(32, 0), (9, 1), (33, 1), (9, 8), (40, 8), (9, 41), (48, 16), (25, 17), (49, 17), (25, 24), (56, 24), (33, 41), (40, 41), (57, 41)]
def r1sG : List Nat := [32, 9, 33, 9, 40, 9, 48, 25, 49, 25, 56, 33, 40, 57]
def r2sG : List Nat := [0, 1, 1, 8, 8, 41, 16, 17, 17, 24, 24, 41, 41, 41]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [62917932220416]
def xsM : List Nat := roots_57.map (· &&& dom_57)
def goalM : Nat := goal_57 &&& dom_57
def NN : Nat → Nat
  | 3 => 8
  | 4 => 23
  | 5 => 10
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xc59e421cb0cb31e098797dcf924e36878994a2d663338d8b44b6923204d74545
  | 4, 0 => 0xf3b03d23f0d73d1ded84f5dbd68e219dc82f8071c54b3df4b0cb31e0b04f8172afa849efa6d57b19a26c90b49fed5186870d5f35773732b96ee98a776bf4ce3451ef252d4ce3f46f2fb80aaa2cdb466d2ae26784128a9dd005f0f84a
  | 5, 0 => 0xfda35008f0043509bc812ecca81ab3c3861926d85fbb00714c0dfc712a9cc66915c724c60b8640c6
  | 6, 0 => 0x4b3af45d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8000800000000030300000303000040c040c040c040f0300000303030300000000c0c0c0f03030300000000c0c040c0c0c040e00020002000200
  | 0, 1 => 0xc0c0c0c0c000c0303030302020202c000c000c000c0202020200000000c040c040c040c0602020202020202c0c000c0c0c000f03030302000200
  | 0, 2 => 0x302030203020302c000c00080008030301010303010140404040404040403000300030003c000c000000000100010001000100
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x104a62314c490188803418e6628cc801988203
  | 4, 0, 0 => 0x11ac04408c0411aaa4018033235434118134119734336634151b3411a72411a204119b04118074788c04719ac41196a4
  | 4, 0, 1 => 0x125aa4118034111aa4119454328034118054008c53
  | 5, 0, 0 => 0x66a8680008c03008cd9a08cd8a95e23354a2335405119aa1a88cd549402328082359aa5
  | 6, 0, 0 => 0x119aa4
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 58 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x80027c075567ea0aabd55ff562aa
  | 0, 1 => 0xfffffffdaea904dbeebaebf17fff
  | 0, 2 => 0x3fbedaeb7d15144945d041410
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe0807c01f7c7df1f7f8201f7f820
  | 0, 1 => 0xf8e39a6f8e3820f9e79a61f1f820
  | 0, 2 => 0x3fbee0807d919641c7e080618
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 23 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 23 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 23 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 23 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 5 0) :: stateWiresD n (ids >>> 5)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 5 0) :: stateWiresS n (ids >>> 5)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 6 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 3 => 14
  | 4 => 28
  | 5 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xfe641dedf984d7ecf0043509e0dfdb9fc943483ea03dc5aa91df247e63d495d05fca4bf64859b36124aec8280d886b1a0cc2bf1907e37918
  | 4, 0 => 0xed15e3d2df76c8d3dc24c2afd9153eced435f8cdabf3c296a732819696b549ee7fe5877c72845e0071beb1ff6cdf6bfe6c90455f5b0498f65a60894254bb97404cc16e434bfbc2424b3af45d471c7c413d6623f83c169af3230ad442193e68061399760411f69bf70539b89004c79acf
  | 5, 0 => 0xc7c704b3a7f82d97a2533b956d2d5b4b5ffe5a234b3af45d3aad88273511aa232f6cb821
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x2840000041000001840000000000000840000401004110080230402008d10080214042004002880210042000e0108003840200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 30 (i % 32)
def CV : Nat → Nat → Nat
  | 3, 0 => 0x33376035432100
  | 4, 0 => 0xd88889acac888addc8a8ba899888
  | 5, 0 => 0xaaaaaaaaa
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_41 roots_41 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_57 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_41 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_57 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_57 == dom_57) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_57 goalM u ys) : RunD dom_57 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_57 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 8 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 8 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 23 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 23 → Z 4 i = true := (range_split z4_0 z4_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 10 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_57 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_57 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_57 roots_57 goal_57 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_57 goal_57 := by
    have h0 : isConstB dom_57 goal_57 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_57

theorem low_57 : Lower dom_57 roots_57 goal_57 7 := S_57.noCircuit

namespace S_55
def pairsG : List (Nat × Nat) := [(2, 0), (32, 0), (3, 1), (33, 1), (3, 35), (6, 4), (36, 4), (7, 5), (37, 5), (7, 39), (18, 16), (48, 16), (19, 17), (49, 17), (22, 20), (52, 20), (23, 21), (23, 55), (33, 35), (34, 35), (51, 35), (37, 39), (37, 53), (38, 39), (49, 53), (51, 55), (52, 53), (54, 55)]
def r1sG : List Nat := [2, 32, 3, 33, 3, 6, 36, 7, 37, 7, 18, 48, 19, 49, 22, 52, 23, 23, 33, 34, 51, 37, 37, 38, 49, 51, 52, 54]
def r2sG : List Nat := [0, 0, 1, 1, 35, 4, 4, 5, 5, 39, 16, 16, 17, 17, 20, 20, 21, 55, 35, 35, 35, 39, 53, 39, 53, 55, 53, 55]
def mpG : Nat := 0xfffffff
def pool6G : List Nat := [25387937562624]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 4 => 23
  | 5 => 274
  | 6 => 193
  | 7 => 19
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf8759449ef703036dca8836acfbbcf90cd2f8950a48dff33a004e9df9beb0ee095370c8d950028838103f6585e7d9e6d52abf21d3f220d953c601cb338df1cc6312c96e1282d067e1dc029e30f2197cd0ca8aa7e0a56720802051e77
  | 5, 0 => 0x3f0b3aae3e6c27083e32fd0d3d8074df3cc9a0b23c52540c3a9efbed3968c4c038cb61ae36ce09ea360bd9d0345eddf3344df4d830d2d2b9304642882f1c6dbd2e06b6102cf66f122bcad23529a1abf8294d813b282ad8bf282797e7274a1f2e26413505262ccc7f25aac75325920885256e08412568f7642530401a252242eb250e8fe225027967249d50e8245b622a242293fe22f0795f21dc2aed219d163e203f08231e674b741ce39b121b0ce9d91a8253111a684655191372301908bf151897fa3d1468a5b2121055a2120551321129072d10d7a64f101bad780f436fd70d751e1b0d62c6d605403aea052d4db3051f508402478155019e40ac005678fc
  | 5, 1 => 0x7a51aa6e7a096c2379c9260679075c2978608461785acab77825724274e5eb3e7466c36a7335e43e72efed366f96465b6d6cc1456d156df96c060c726b9eaef16b7d880a6b6c3f126ae991666ae7457c6ad0d298698e8923689743fa682b9c8167c4a8ba67ba10b06767fbfc669a4d4265bd9720653c8b0664aece676256d04c610071f160f5bed65df5e72a5dc512305d3b13185b9cbdc159c8594459c6339f595a05b9581ce0765727b52f570ef661564c945e5579276454b51dcc546467d0518777d750020ec14f1985b84d1a4d744cf391774b7a95a34b5cadd04a5965254a3a2afc47aaa8e94595430f4577363441f758e940f4de683ffe2af53fc73385
  | 5, 2 => 0xbc713771bb91b5d8bb3ddfc3b8d647ddb8c9e0eab8bbe3bbb7e0f4d3b71b283db601b6f0b43c02efb144d685b0de8765b0d682faaf4377c3abce984aab49fdafa9be2e05a8793428a78d518da7055b1da680ae8ba644f84ba3b31e4fa398ed3ea38af00fa34d27e8a33974dfa28647279fd277699e2c41029ae88d339a6d15409733a41296190a0393ff14a9930bf53a8eae608f8e860bee8e69d4458d6568828c46f8e98bda43a38a4af6148a2849c88946aa64885206a2878fc9a4870268b686fc4d18859b0d8783bbc38d834a3581822b93ff7fc925a97f98d7e77ed8df057e5258c07dc689e77d3e057f7cbfd4cf7c030c487b97dc4c7a7e43917a7e2912
  | 5, 3 => 0xe9e6352ee9ac7055e9a86d07e903e7d9e7b96e20e7ab70f1e79e3ee7e62dbc88e58f5a5ce5812b16e56c99b1e439be59e3677003e2d9b364e2d58cf4e258e36de20c4b9de1626cf8e085f5a2dfcb022ddf9a2d33dded8d7fdb65f815da3a6357da398ae5d851d1dfd818a8f8d7f1189cd68a38cfd647c573d61777b1d580fe3ad4d0f88ad477795bd3b39ee0d297d6f4d2252eb7d185e964d0fce35bd03ebf67cfa1ef83ceef6877ceb04f3ecdba3592cc9bca8ccc728784c9c06859c9a57aa0c8e457c9c8844a22c7be11c7c6fc0a87c6123ee7c4b8870cc30553fac257229ac22c4a52c16f853cc146db9cc064b142bfd304d0bf907481bd6fbcc3bd370b4d
  | 5, 4 => 0xfda9df5bfcf5f0f8fcd45d86fc534415fc151544fba6b2a3fb68ea7cfa127c2bf99fafe6f831d32af7f40b03f7ee39fdf79fc622f6337a17f4c50839f4795a84f447d1d9eb78b91f
  | 6, 0 => 0x5acf0d6c5a3bd4ed5a37d1f356da9a8256baafed567cb6dc566a035456438df5551d18f754cfd6d554b51dcc5496adee53083dc552f523db4e872d3a4dd5ab314d1a4d744d0c50454973cb5a459eca234595430f4526ef8444a985df43e86308437a0f7d416dcc4a3e9797923c111c863bdaaa4536e6c8b8355327d8336d847a3262073831d366d82f7892332dd1c49a2b4844bd2afc17e62666bb4725cd91e922afdb2821ce839f21b5d50c216887d12008f5051df3a8581cab59be1ca1fe751b3fc826186a9eb31617511114a6b2340fa80a5c0dced2330cb0f0eb0b0410e409fa3b3c08c0a32102faf5b5026fef6e02524f2000d1709f007a1d53005678fc
  | 6, 1 => 0xa46c1a02a393dc61a32e1055a1b33360a13b89999eda41989adf2fac9adb30cf996aad239553c75a9519b0739375d0cc9367956491f62c13910e8eb58f79c49e8f028b4c8b8dabd38a3b60988998297187ac8133869f6fdc863cd90784d010b882112b268202ddc9802b286e7fc925a97fb17ead7e36a1b87df8d9917c89c1b17b10204b7a7e291279d197a0792c266a78d1490b7824b799765cb82775a9ceb274c71c5274afd82073a322927399131571523cd96ebff4bb6e01e2966de3f2776beba39969b4de39691c5f1e68111a2b66643a2465d655ee642975e763f25c0d63cc237f63069edd62457c06602887c15fd736de5df5e72a5d68cb145c490723
  | 6, 2 => 0xfea998f5fe4e40c0fe3581f2fcf3387dfc39995ffb295814faeab9ccfa7716b0f93dd9c5f05af2a0eff69d78eda75e71eb919360e9c993eee9a5e9c5e96d8581e81cb3e7e80e2744e0ba0062dfcb022ddeffb08ede1e2226dd1e0fa6db0f5843d9d115ebd7dd32b9d647c573d49ae56cd3806238d32be2dfcfb70366cf4fe8d5ceef6877ce7d3e72ca21c25cc94cc53dc635aae5c53e9485c4a0223fc3d1ff8fc257229ac1d0a0cdc16b656ac0aa4293be5bc154be4f6e8cbdf21882bde63789bc45387bba7d3909b9c2216cb8d05902b437223bb14e5d99b0102358afbb20acac3a71beac319b0dab07f9e6aa84bb06a912d827a6a2efcea655bdbca52812d9
  | 6, 3 => 0xffcdf494
  | 7, 0 => 0xfc6186b5fab4a6aef7570b67d8f9f269cb373542bf98b147a3f876e66e21827567d0cec255bbd1f444608fe2408207973ed527902932dee327b801ee2352f7d61fde185d11927a61003c1023
  | 8, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff00cc00ccf000f000f000f0aa000000aa000088008800000000ff00ff00000000cc00cc00cc00cca000aa00a000a00000ff00000000
  | 0, 1 => 0xf500f500000000aa000000ff000088008800cc00cc00000000ff00ffaa00aa00000000aa000000ff00ffff00550000000055005500ff00ff
  | 0, 2 => 0xdd00dd00cc00cc66006600660066aa00aa00aa00aa33003300cc00ccbb00bb000000003300330033003399009900990099ff000000ff0000
  | 0, 3 => 0x44004400440044ff005500ff0055aa00aa00880088cc00cc00330033aa00aa00550055aa00880000000055005500aa00aaaa000000000000
  | 0, 4 => 0xf500f500ff00ff0000ff000000fff500f500f500f5ff000000ff005588008800880088ff000000ff00ffff000000000000aa00aa00ff00ff
  | 0, 5 => 0xaa00aa00bb00bbaa00bb00aa00bbff000000cc0000f000f000f000ff77007700770077f000f000ff00ff550055005500550000aa000000aa
  | 0, 6 => 0xbb00bb00bb00bb55005500440044aa008800aa0088f000f000f300f3f000f000fa00faf100f100f100f1f500f500f000f055005500000000
  | 0, 7 => 0xaa00aa00220022ff000000ff00cc0000aa00000000f000f000f500f5ee00ee00cc00ccff00ff00550055ee000000ee0000ff00ff00440044
  | 0, 8 => 0xcc00cc00000000ff005500ff0000bb000000bb0000aa000000aa00aaff00cc00ff00ccaa000000880000dd00dd00dd00ddff004400ff0044
  | 0, 9 => 0xff000000aaff00ff00aa00aaff000000ff003333003300000000aa00aa00aa0088f000f000fc00fca000a000aa00aaff000000ff00aa
  | 0, 10 => 0xff005500ff00ff0000ee000000eeee00ee00ee00ee22002200220022aa00aa00ee00eecc00cc00ff00ff00000000550055ff00ff00880088
  | 0, 11 => 0xf000f300f000f3ff00ff00330033ff000000aa0000ff00ff00ee00eeaa00aa00aa00ffff000000550000f400f400f400f4ff005500550055
  | 0, 12 => 0xaa00aa00aa000055004400550044ff00000033000000000000aa00aaee000000cc0000f000fa00f000faf000f500f000f500000000cc00cc
  | 0, 13 => 0x33003333003300ff00ff55005500770077aa008800aa000055007700550077550055005500ff55005500550000f000ff00f000f0
  | 0, 14 => 0xee00ee00aa00aaff00ff00ff00ccff003300ff0033ff00ff00ff0000ff001100ff0011ff00cc00000000110011001100110000ff000000cc
  | 0, 15 => 0xff00aa00ff0000ff00aa00000000ff00ff00ff00aaff00cc00ff0000000000000000ffff008800ff0088ff00aa00ff00aaff00ee00ff00ee
  | 1, 0 => 0x5500000055ee00ee00000000cc00cc0088008800003300000033cc008800cc0088cc00cc00cc0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x3060e0d41006170840706180441006170b406050d0c4031006164100615144100f02084061305124031006114100f020b4060e0d0c406020b0a4090602084070605044030201004
  | 4, 0, 1 => 0x906020b410061c1540306050d41006021b40602130540710061a4100602194
  | 5, 0, 0 => 0x3102a020b50310061715503100f022950306151228503102702085061512260c5031025151250306151200503240602155061505120c50703060523503220602205210602200c5030602051f51e0602150c5031006021d5
  | 5, 0, 1 => 0x103302150c503103202155031031023050602150a0c5031006022f5031006022e503250215265032d060229503212502295032502150550306020504503102c02155030602052b5031e06020b5031006200d50602200e0c5
  | 5, 0, 2 => 0x10060b120c5030637051250310060236503060b122650710060b045060215280c50703100635503103402155102502150c503060b05125032106021d5032d06021d5220602290c5060215000c503222a02155212a02150c5
  | 5, 0, 3 => 0x31025020b5031006411f50306020b00503400602155031006023f506020b050c5220615120c5033e06021550306020b3d5032d061512503102a0220503103c021550310063b2353a1006023050306390229538100602155
  | 5, 0, 4 => 0x100602131550310310215503460602305032206021552d0602150c5100620120c503064515125060215440c50706020b185074310060b5071006020b503063915125031e06291250306020b2850306021d42506020b260c5
  | 5, 0, 5 => 0x31006150d50602150e0c50310060220503480602155060220260c5063902150c507100602085060220050c5030602180851e0602290c507210647155072d0647155102a02290c50306052312503100602085031e0602305
  | 5, 0, 6 => 0x102a15120c5030602154f5072106020b503100617295072d06020b52206020b0c54e06020b185034d060215510060b124c5031006024b50310063b04503102529125032d06020b5104a02150c5100215490c503102702155
  | 5, 0, 7 => 0x306021d055032106020852a0215050c50310250230503100635125032502292654e10060208503250205295030639020b50310063754503100602535100652020b51006020b515501006020b50310061d125060205230c5
  | 5, 0, 8 => 0x31006552b53810060229503105902155032106022051006021d0c5031e060215503580602155035706020b5031e25021550306021d2652a0215260c5102502290c503060215565032106552350346060215503100602305
  | 5, 0, 9 => 0x30602200e5035d0602295034006022950357060208507100615045100602350c55c1006020b503210629125071006471d503090602155031006025b5030655392354e2106020b507100647295035a0602295220602200c5
  | 5, 0, 10 => 0x3105f021550310063f12503060218045222a02150c5031031022955e1006154c50306390223503220602295210602290c503212a0215503103302155030602150a503210602305030602153d51006200d0c5102a020b0c5
  | 5, 0, 11 => 0x1006022064503100f021553e0602150c5030663020b503220615125210615120c5102a02200c5031006021a503620215285031061021550710060b1251006521560503060b181250706471526507064715055035d0615125
  | 5, 0, 12 => 0x100602200b503060215445031006026a506020b180c503100602695036802150050706020b2651006020b0c5031006671255d0602150c50306023705503100608125031006026650706020b0550365061512510061315125
  | 5, 0, 13 => 0x31e250229503102a0229503065523265031006026d5030602082650321060b12503460602295030655052354e10060b125220602150c503060205085031006026c5031006026b5071006470b50321250215503100620125
  | 5, 0, 14 => 0x30605291254e06020b265100647156f5100602200c5480602150c54e06020b0550306022026503105902295035d06020b5100602670c5100655230c503060220055100602080c5031e060229503580602295071006156e5
  | 5, 0, 15 => 0x100629120c50772100615503102a1512503100617305032206020b52106020b0c5031006237150310063012503060215705030629122651006020b3050357060215503104a02155031002154951006150d0c503090602295
  | 5, 1, 0 => 0x3060229285100602300c51006020b4c5060229260c5032a02152650306022900510060208305060205290c5032a021505503060230265037306021550710060b235100602530c5030602053051006020b6f5031e0615125
  | 5, 1, 1 => 0x4e5d06020b5031027020b5
  | 6, 0, 0 => 0x100602150c606740310060267603431006022967603100602156031006551512603100602200c6000310060235503100602153560375100602156031006020b236031006520215674031006020b65e031006021560310060215516500310060215600031006021d5
  | 6, 0, 1 => 0x3100602156460007100647155070310060229603102a02150c603431006151260378100602156034310060235610065502150c603100677021565c0310060215600032106022950306550215266032106021529603065502150564e032106021560310063b020b6
  | 6, 0, 2 => 0x322060215500210602150c50710060247156031006023715600071006020b5000306020b185070310061512607100602150b6030602150b18643100602150c603100655020b60322100602156031006020b0460003210615125031006021571607031006021d6
  | 6, 0, 3 => 0x7100602150c603100602157b603431006020b6037a100602156037910060229600031006026750703060215266000310065523503100615125460310060215676000310060208503100655152360310060215086070306021505603210602151264e03100602296
  | 6, 0, 4 => 0x3791006151260321060247156037f1006020b60003100629125031006152912600032106020b503210602150b6004e1006020b5037e1006021564e031006151264e100602150b67d0310060215607031006471560003100602205037c1006021560310060220156
  | 6, 0, 5 => 0x3210602150c6000310060230500030602292654e100602150c603100602153060306021529266000306020529503751006151264e030602152660306021505296031006410215607031006020b64e03060215056031e1006021565e031006151260310065502236
  | 6, 0, 6 => 0x306151226500030615051253a03100602156070310061523603100602156f603100602151f6031006028115610065202150c679100602150c60310063b02156031006028015600031e0602155031006022912600100602290c50003102a0215510060215290c6
  | 6, 0, 7 => 0x31025021550003060215005030602150512600060215050c5031006021504603100602152b6031006024729603791006020b60310060215606031006020b2960310060215826032106021523600100615120c54e031006020b64e035d060215603100602154c6
  | 6, 0, 8 => 0x30602150b266000306020b0550310060215856030602150b056100602150c64603100637151260310064715126031006840215603100602290c6000310060b12510060215120c6031006150b12603100602831560306021512266000306021528500060215260c5
  | 6, 0, 9 => 0x220602150c5037f1006021560310064102296032106550215610060247150c6031e1006022960310060223296031006020b126001006020b0c5030602471526603100615120c6100602150b0c603060247150567403100602296000306020b26522100602150c6
  | 6, 0, 10 => 0x30602150523603100602156e63a0310060229600100602200c503100602470b610060220150c603100602291f607034310061560310061523126030655390215600031e0602295031e060215296740310061512603060215260c603060215050c60310060229306
  | 6, 0, 11 => 0x3100602151d6070321060215607032d060215603220602150c6037210060215603100615124c6000310250229503100655022960310250215296031006020b0c610060215230c6031006020b0860306021523266000306020523574100602150c60310060215546
  | 6, 0, 12 => 0x102a02150c5
  | 7, 0, 0 => 0x7031006021560003210602155034310060215603100655021560310060215236740310060215603100602150c6031006024715600031006020b503100602150b6031006021512600100602150c50003060215265000306021505500031006151250379100602156
  | 7, 0, 1 => 0x310060229503100602152964e03100602156
  | 8, 0, 0 => 0x3100602155
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 52
  | 8 => 44
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 56 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffffffce3c3e031330002100000ffca94aa9b56b506703880ec014a
  | 0, 1 => 0xce88942313740021356b500356b5374210831376b5f98a842c8bdef7
  | 0, 2 => 0xe9bdef79ec6529377339c567ffff774a94a564a94a6139ad6f13fc00
  | 0, 3 => 0x8884421f9bfc63377339ca98000037465293102000c8b9ad63102000
  | 0, 4 => 0xcebdff70ec03ffcebcfe3f13fc212131294f13feb5f10a80037777bd
  | 0, 5 => 0x377339c37733def13fc00ce3c3f5deced6bce3d7f5c88cc63064039c
  | 0, 6 => 0x777bbdec88cc633133294ce3c3e0ce3d3f4ce3cbe2cebcbe2c888842
  | 0, 7 => 0x3742108f13feb50640108ce3c7e1bff77bdffced6bb137400ffced6b
  | 0, 8 => 0xa980000f9bfc42713b8003133294f9bfeb53133000e9bdef7f9bfc21
  | 0, 9 => 0xec03defffbbdef13fc00564a94a377339cce3d7f50631394f13fe94
  | 0, 10 => 0xf9bfef70ec03bdbff77bd164210837777bda9b56b50004421fffbbde
  | 0, 11 => 0xce7c3eaffca94af13b800fffffff37733bdf10ec00cebc7e1f98ec63
  | 0, 12 => 0x3773108c88cc21f10a8000031294b137400ce7c3fccebc3e300356b5
  | 0, 13 => 0x567ffffc88cc633133000ceccd6bc88cef7c88cc42cefc3ea
  | 0, 14 => 0xbff339cffffffff77fd4affffd4af13fc42f98a80040088420ec03ff
  | 0, 15 => 0xf77fd08f74a908fffffdef9bfc0000002b5f13fe94f77ff9cfffffbd
  | 1, 0 => 0x880063bfc2108a9b1294064014aa135694a9b5400
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffe0210fe3c3e0f433000abe0210ffe0210abe0210fff03900bc0210
  | 0, 1 => 0xfe20200f43fc00abe0210001fdefffe0210f43fdeff420000001fdef
  | 0, 2 => 0xabe0210541318cfff339c5400000ffe0210541fdefabece73f43fc00
  | 0, 3 => 0xf43fc63ffe0210abfffffffece73ffe0210001318cf420000
  | 0, 4 => 0xfe3ffef0bc03fffe3cfe3f43fc63abe0210f43fdeff420000fffffff
  | 0, 5 => 0xffffffffff33fff420000fe3c3ef541fdeffe3ffef000cc630bc039c
  | 0, 6 => 0xfffffff0000000fff3210fe3ffeffe3f3ecfe3cfe3fe3c3e00000000
  | 0, 7 => 0xfff339cf43fc000bc0210fe3cfe3ffe0210ffece73f433000ffe0210
  | 0, 8 => 0xabe0210f43fc00f43fc00f43318cffffe10f420000abece73f43fc00
  | 0, 9 => 0xbc039cfff339cf43fdef5400000fff3210fe3c3e0fe3338cf43fd8c
  | 0, 10 => 0xf43fdef0bc039cfff339c541318cfff339cabfffff000cc63ffe0210
  | 0, 11 => 0xfe3c3efffffffff433000fff339cfff33fff42cc00fe3c3e0f42cc63
  | 0, 12 => 0xfff3210000cc00f43fc00001318cf420000fffc3fcfe3c3e30000000
  | 0, 13 => 0x1fdef541fdef001fdeffff3210000cdef000cdef000cc00fffc3f0
  | 0, 14 => 0xfff339cffffe10f43fdefffffe10f43fc63ffe0210000cc630bc0210
  | 0, 15 => 0xffffe10ffe0210fffff9cffffe1000001efffffe10fffff9cfffff9c
  | 1, 0 => 0x63ffe0210abe021000001efabe0210abe0210
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 28 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 28 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 134 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 134 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 134 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 134 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 8 0) :: stateWiresD n (ids >>> 8)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 8 0) :: stateWiresS n (ids >>> 8)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 10 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 24
  | 5 => 373
  | 6 => 265
  | 7 => 18
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfee6a3a8f5681616ed3e995ce8c11c1bddc0b8e9d85a0b95cedb7e03c2348408baf58942b99157dda329130a93f2d63674e80beb656a2b7862960e8c5684f0925654a2d0513a0e7a37bc3cda334c16b3284342c02153f807143c3fc80e03d722
  | 5, 0 => 0x22b2576922293856221b3b272207092021a445e6218f9d19211e20f12058882d1fe3ccf01fde185d1f3d77f01ec068cf1e3727311d8f96cc1c9c8d391c5a950c1aa42df11a35da6619e70c8a18adfa9518ab0a55189cad9517cd35041637624e15631b381486021e1358686111927a6110f1d9f40fbc9aed0fbb1d040f873de70f60a4d10f1467160e5993040e1cb8e90cc55c8c0cb0f0eb0c8ccfdc0c6c00250bf5b39a0b7ebe590b5790d50ae4b38b0abfa26b0a16086d09be456309b7aed1093d03770917f063089ae142080fd4eb07e2b15c07a7ca6306e251ba068dd817068ab7ac0642cf5804d7f95f02f5976901e4ea80016319e601066ea2003bb25f
  | 5, 1 => 0x4c79ad074baf03664b6ba3094aa7bd6e4a254feb49c6ff0849a574a348fc82584638ed1d45ffc43645bc6729457bbfa44526ef844471540d42a76e8241ba7c214082079740509edc3fe1672a3f79459e3de6f6463dab58b53d20050d3cd683b53ca844f03b7c5d123ae540d03a87ee683a6e4b8f3974e070390146ef38add2993820e8a238077d9937e3a5eb378a6e7836c8e32435897bd9356a32e53551795033619ad73304d20c32053f4231778844311129da30de43372d96656b2c5ce9db2c1b4d0e2b8ba1be2b88a2c52b5278d729c408ae29bbdf9d282aaa7a27b801ee272398ad271a449826e6be9223e0024c23aeb93423ac06d52352f7d622b2b23f
  | 5, 2 => 0x78a2c74377f7548276c21e42766f35e1765cb82775e2711675960c8175319c50751d7a4174734a6970b8702970b27d536ff792896f855bea6e4bd4ce6df2d7f96d58c1ac6d4390b06b3d15f66a3a5f536a319bb56987f9276927b01c6876804667fa2d7e6753d87e66d3332164898cfa6479090f6411762e61039b11609c96b56053f45a6000a8a45ef7f2b45d5b3ac55d5546bd5cf8a3f05c6ad87e5aedabc059232f3d58ccf60f57cd506c573a180d5684f092567cb6dc5633197754d8108b53d20a0353ae924e53458c9a52fb141951c0294d518c533e517ea54c50c979564f8d13f44f4e687d4ee082824ea5e2764e092d784db21d6b4d851dbd4d0c5045
  | 5, 3 => 0xb1913521b157d460b0e96bdcb08ce0d4af5dab68aec6c33aae586fafad18ecbdacbc36cbaca377fdab56b055aa87ced8a8d66ea8a655bdbca5e2e6eba539095ba46c1a02a4212986a3fe5359a393dc61a21a961fa01848e39f40199c9f0e2ca29e71a83c9e5edf6e9bedd14e9b04e7039a8315989a814acc97660d7c96f365309465961093c563f49301036492fabb62928c67d79211dbba90e98219907dec558f8c23eb8b8325d98b5723dd8af0e00a8ae755378a3b357b8a2101d689562653880a288286ac225d8660ed79864426f9845a9dcb8323cba581c27184814085ef7f47ebde7df8d9917de0bd8c7d1188a57bd105337b64a89e7af1d1cd7a36fdbb
  | 5, 4 => 0xdf8e3852df7434f8df20a3d3dde6883edb802bbad9f00b22d56563ded4cf0666d406fb6cd3ecc7c7d3cdd285d282abfbd23f625cd1fbc53fd1707197d14c2529d1429a56d077e84ecf87386ecf07d619cef45e53cdcb7877cd33dc4ecd23dc38cc7ec2d7cc341275cb373542cad0e089caa49204ca9694d5c9d9e863c979b3eac7276755c6b26861c603fbb4c5e2f266c3dbe2e6c31f879fc2b13414c24d5e49c02c59b9bfe5611ebfae3707bf750e20bf08de57bed87ed0beab9eb8bde69df7bd33dacfbd05d016bc1b317dbad3905db64bcd9fb63dd070b59fecddb58f9209b547ce91b4d9ed0fb4710d48b396c14eb33bce41b2e97848b21358dbb19bec3d
  | 5, 5 => 0xffcdf494ff541501fdb93c9ffd536a39fc99158ffc6d272cfc6186b5fbc0e648faeab9ccf9c06dbff9971360f9684f73f93b1d44f8340b77f8086da2f7f7315cf7ed472bf75bdc30f6c4bfeef64dcaadf4dd7f38f4bf2bfef48d51b7f3e6fcb7f369ed96f3177beaf1ccad8cf04de1f3f012af3df0064bfdee6b30f4ee1ca843ea680634e9450322e8faa5d4e793b512e771acb6e76821e3e65ea7fde59b5ebbe58a98e4e40a2998e3afa93de3609a7ee30ca29ee30317cbe2c63db0e1db7a85e1bfdbcde17ca09de09e49cadfad1a5adf97c325
  | 6, 0 => 0x3c031f573993e2b936a95e29362910ed3468b56d341dbe96341cc62332cbe8e73135faf831010f7f30d5817d303e3dd82e915dd12e91394b2b43d1ba2b02e9f02acabcd62aa13bac2932dee328ca317228770473284bd6bb25dd97ca25905e7a2182bb7620430dda1ca84b1a1c0f7078196f7ac418ef1524183709d6180b7bd41774382f1760dd5a1590f2791570480013e4127213d1ffbe13a671bc1379cf5c133ae37c12c3ee3b12bc9db91249c6e81103754510aca41e1085cab8105d2045103192430ffabc5e0fe011240f2d56380d29f711098208da066ea6de046f0bf603f2196303de45710211824901e5f4470176ab71014eb0a200dc434200804d26
  | 6, 1 => 0x783eeb3e7669934974e14ff7744373fa7325903172c2b7ec704b57ba6fbbb0286f7eb70a6f149ea96ed249926ddf7d246d263ee76c6c579d6b56a6106adaf0ae696d904e68c866b267e1c697663d2296659c91b3659306e06553873963e626d960888b925f214d135f12804e5ed935a35ec92ec75dddb8b65d0008a459a155e65996289b5990c8e2578d0503568a494f568436f955bbd1f454cd250053a251f45246f92351d0eb2d5159c67a4f3d47dc4e181c254bc868634bae297f49ec9e6449a9e39048c179d247cf14f84578083544f99c1644dd4d5e446534ef43306d57422b729440c6c3393f9a6a393d7cca673d22f5d73d08c2323cdfb9a43c2019e5
  | 6, 2 => 0xae08dd4bad92100dace8e794aa87ced8a9b387c2a974081ba82ef62ba806a7bba75d78c5a6bd2373a5e2e6eba542467ea3c9ec13a3330130a0dd3c66a0550c9aa04620249fcf2ae39e3895129e0eb1ed9dc1d6c89d685ced9ceb4dcc997e9dea990c615594a79c29941ee1eb93b4ad2792645f0e92096e9e90e9821990aa02728ffb421a8f1cbef18de77fea8d8b89ce8d251d198c8478018c479de68c3a9fe38bf2a1508bef95da8ae39ac58a68fb878a5d2de1890f98888885b5d18767e87484f7d11f811e803b8092c7077fbddc4a7df95a5e7dc654b37dac210e7d1de78e7cd87af27c76cc327be4219c7ac3fa8c7a847ae57a37419579ebcb45790761c8
  | 6, 3 => 0xf861e2b8f7218548f4ed033ff365db08f3485f3ef0ed9ce9f0447a19eff84664edb8bde4ece08e9decb5009bec1dbcf6ec090fb3ebabc705ea70dcefe9b0a380e7e4b306e71341a8e6a16543e55b1352e540dfade4ecff9ee25e28a0e1cc0034e114841ce07f2fdedbfaeb30d9c7a2bed8c06300d891550bd887ca38d75302a0d6f7db0cd54afb05d3461684d1707197d1024eedd071de20cfc39190cc65f649cc341275cb1e7674c9d9e863c8be71d0c8b628aac5933e73c4dc379ec1ead472c0f8fbd4beed521fbed2ec41be98f3a0be0c4c27bc5f6c20bbb63d2abb8aaf28ba7ef3f2ba154586b7d210b6b710b62fb4d44326b024425faff00714af54e788
  | 6, 4 => 0xff793b59ff3c613eff1c5b1cfe41c9c5fcc6ecd0fc045be0fab4a6aefa5cabccf8c743fa
  | 7, 0 => 0xf150752eede69525d1cd36f1bef1a836ba2e0454a5e2e6eb9661eed3963660d1959f1d2c82092a6e7af1d1cd2659db28236d2b7b1249c6e80f1467160ed4e76f0893e0840322b61c
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x1080000c0200800000000c20200314c42000000000000800000000000020900400003140a2000000040080800000104040062900400000000210100182601000500a038c018008014601503000a300030200518031450300c012a0101c60091300023004a8040318035010028c018a68080600d4244023004a82440980544c8008c012a6800460095048c03006a0220318015011038c012a28004600000400a200
  | 1 => 0x822010000012300800004098040000104c02000012207100000c80388000000014202003240e2000002207100000c5300800004818040000244c0200001906010000091008800006000c40000044062000000c07100000c0038800004081c400000280e2000008207100000d00288000000080202000180a2000019003100000c0028800004001c40000244062000008205100000c5038800004000c4000032406200
  | 2 => 0x1902090000040018800004281c40000314c8200002106290000085018800000910240000304c8200001a203100000850088000068080400000484020000190201000010031480000628804000032002200000a00110000104204800000101c4000020040200001a0011000000202880000400044000030002200001020310000002018800006810240000324c0200002004290000091100800000001c20000400c9200
  | 3 => 0x408800000010040000001922000000085100000006208000000028400000018a2000000080100000002088000000320400000000c20000000c0100002106090000041018800006880440000324022000018a03100000503008000028980400003040e2000010201100000c1028800002080440000304802000018a01100000c1018800002001c40000214c020000080051000009010480000600804000030402200
  | 4 => 0xc1100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x1211100f0e0d0c0b040202030a0908070605020403020100
  | 5, 0 => 0x2d1a2c2b2a29281a271d2625241a21232221201f1e1d1c1b1a19181716151413
  | 5, 1 => 0x2c3b3a36391c2a14252525381b3437303635341a1a33321d31301c2f2f2e1700
  | 5, 2 => 0x3b1e1d44431d1436393729171b1a423941402e3f3e313d2c26363c001e132c14
  | 5, 3 => 0x3b39491417483937403f1a32173e473b2e1a2e321a24463b3f263345171b131e
  | 5, 4 => 0x5150314f374e1b141a2d461a32173f3232134d4c1b391b394b3d4a1a39374039
  | 5, 5 => 0x2a552524144354272e29261b1a32324d431e294b5352292f4c4c171a17281a21
  | 5, 6 => 0x32292636354341591e323a585043291a30291a39572f56311a41520017001a2c
  | 5, 7 => 0x1a131a5e1c36355d5c5b321b1a1b1a341f333b1b3e275017371a311c3b352e5a
  | 5, 8 => 0x376532641b363563623b403f1b4c3b3e6140601a3b3a14171437275233142e5f
  | 5, 9 => 0x49171b67371d521740173f293e1a1f66461737331b1d1b131a1b3a1d3b3a1b32
  | 5, 10 => 0x214949706f416e5200291f146d321d6c4d37461b6b4b336a4a69524313391b68
  | 5, 11 => 0x417339322f434d4d1f17311747284b72354a501471
  | 6, 0 => 0x411f741f747a7a1b767a1b7a78147978781b1a7677761f1b1a4175751a75741a
  | 6, 1 => 0x391b411b76177b1b1b747474741b1a1a4175757c761f1d1b7775741b7b754141
  | 6, 2 => 0x75747d1b79411741391b7e7a1b78767f7c7614417c7e1f7e79411b757c1b7d1b
  | 6, 3 => 0x1f1b807539411b417b1b751f75747a1b7f14781a1a1f141f801b1f7d1b7e1d1f
  | 6, 4 => 0x1b75741a1b7a1a74751774417778741a41777a781d7f1b781f761b751d1b1f77
  | 6, 5 => 0x797b171b7417417476751a417a747a78761b1a7874781a1b807c397775754139
  | 6, 6 => 0x7f7f411f7d1b1f801b1b1b1b79141b7b74411b7d74747676791b7e801a1b1a7c
  | 6, 7 => 0x7a76781b1a41747f751f1f1f1b7e1f7c7f80757d1b1b1b1b1b1b1d1b291a1f7e
  | 6, 8 => 0x7a1a7a7541781f1a7f
  | 7, 0 => 0x1b1a1a1a1b1a1a1a1a1a1a1a1a1b1a1b1a1a
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_51 roots_51 7 s ws hint
  | 1 => checkCutEntry dom_35 roots_35 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 8 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_55 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_35 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_55 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_55 goalM u ys) : RunD dom_55 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_55 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 23 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 23 → Z 4 i = true := (range_split z4_0 z4_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 64 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_64 : ∀ i, 64 ≤ i → i < 80 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_80 : ∀ i, 80 ≤ i → i < 96 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_96 : ∀ i, 96 ≤ i → i < 112 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_112 : ∀ i, 112 ≤ i → i < 128 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_128 : ∀ i, 128 ≤ i → i < 144 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_144 : ∀ i, 144 ≤ i → i < 160 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_160 : ∀ i, 160 ≤ i → i < 176 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_176 : ∀ i, 176 ≤ i → i < 192 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_192 : ∀ i, 192 ≤ i → i < 208 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_208 : ∀ i, 208 ≤ i → i < 224 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_224 : ∀ i, 224 ≤ i → i < 240 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_240 : ∀ i, 240 ≤ i → i < 256 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_256 : ∀ i, 256 ≤ i → i < 272 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_272 : ∀ i, 272 ≤ i → i < 274 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 272 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 274 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 (range_split z5_112 z5_128)))) (range_split (range_split (range_split z5_144 z5_160) (range_split z5_176 z5_192)) (range_split (range_split z5_208 z5_224) (range_split z5_240 (range_split z5_256 z5_272)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_64 : ∀ i, 64 ≤ i → i < 80 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_80 : ∀ i, 80 ≤ i → i < 96 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_96 : ∀ i, 96 ≤ i → i < 112 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_112 : ∀ i, 112 ≤ i → i < 128 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_128 : ∀ i, 128 ≤ i → i < 144 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_144 : ∀ i, 144 ≤ i → i < 160 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_160 : ∀ i, 160 ≤ i → i < 176 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_176 : ∀ i, 176 ≤ i → i < 192 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_192 : ∀ i, 192 ≤ i → i < 193 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 192 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 193 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 19 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 3 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 19 → Z 7 i = true := (range_split z7_0 z7_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 1 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 8) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
  · exact fun i hi => z8 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_55 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_55 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_55 roots_55 goal_55 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_55 goal_55 := by
    have h0 : isConstB dom_55 goal_55 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_55

theorem low_55 : Lower dom_55 roots_55 goal_55 9 := S_55.noCircuit

namespace S_59
def pairsG : List (Nat × Nat) := [(2, 0), (32, 0), (3, 1), (9, 1), (33, 1), (3, 35), (9, 8), (10, 8), (40, 8), (9, 41), (11, 43), (18, 16), (48, 16), (19, 17), (25, 17), (49, 17), (25, 24), (26, 24), (56, 24), (33, 35), (33, 41), (34, 35), (51, 35), (40, 41), (57, 41), (42, 43), (59, 43)]
def r1sG : List Nat := [2, 32, 3, 9, 33, 3, 9, 10, 40, 9, 11, 18, 48, 19, 25, 49, 25, 26, 56, 33, 33, 34, 51, 40, 57, 42, 59]
def r2sG : List Nat := [0, 0, 1, 1, 1, 35, 8, 8, 8, 41, 43, 16, 16, 17, 17, 17, 24, 24, 24, 35, 41, 35, 35, 41, 41, 43, 43]
def mpG : Nat := 0x7ffffff
def pool6G : List Nat := [65125578964992]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 4 => 3
  | 5 => 29
  | 6 => 29
  | 7 => 6
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x8c5a0d428373d3314685e6a0
  | 5, 0 => 0xfb47d377ef14c281e66ca879e237f4cdda3abb6ed5379bcccaaff214c0955f52bbc3b8cbbaf14c8eb90c042faf50e8a6a6e88dcd9975d77492949db7928731698b2bd768889fc2ef811144a67788de675f26cc2d5942b6a64ede100a4c170be73804c3bb32bde3e022396a8921bc0f7914bbb678
  | 6, 0 => 0xf33df63be9732949dc3b20a1d9518d6cd83b7632cb4886e5c51c6662c1f2c1f0b3e831359f150c9a93621e3d8e622ab6826ea7446f4f977465cf38765f90f1ee541ee3ac53f08e0653de03914a25c11449ce25c836af15f82f4793972e98dd2d2b11d46e213b33881c2883c717bf90de06b4a157
  | 7, 0 => 0xcf7e460ebc5f363e9374a8b289a9dbc06ecbae434638bc03
  | 8, 0 => 0xf0260ba
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a0a0a0a0af0f0f0f05050505f0f05050000000050505050a0a0a0af0f00000f0f0000f000f000f000f00c0c0c0c0c0c0c0ca0a0a0a05050505
  | 0, 1 => 0xf0f05050f0f0505505050505050505a0a00000a0a0a0af0f00000f0f0505f050f050f050f0500000000f0f0f0ff0f0f0f00000000f0f05050f0f0000
  | 0, 2 => 0xa0a0a0a00000000000000005050505f000f000f050f05505050500000000f0f00000f0f0a0af0f00000f0f0f0fa0a0a0a0f0f0f0f00000000a0a0a0a
  | 0, 3 => 0xf0f05050f0f0f0ff050f050f000f00d0d0d0d0c0c0c0cf0f0f0f0a0a0a0a50505050f0f0f0f
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x314414188244188204
  | 5, 0, 0 => 0xc8c41c28c41bd94413b54a97ac2e548ea13aa4a20b95e209d4a61883454cc413ac8417294620c60af105ca5488276aa58209d46b09d4a9408275
  | 5, 0, 1 => 0x91ec2754c84172a462d1d46b0b94a9e082754a04172a5eb09d525104ea91ec2e5325e20acc413a97297882a918b4e5
  | 6, 0, 0 => 0x48d613b9932104ea6324620b9923104f06ca4620b9923105d4648c41bb9819188375c8c413dd803105ca50264209d4620c4ea6ca4620dd86209dca6025e209d523105ca6
  | 6, 0, 1 => 0x323104ea618827ba9923104f6648c413e18097882e548c4189d92f104ee60246b09d46209d5063246209d923104f46048413a94091ac2e5
  | 7, 0, 0 => 0x24620b9523104ee6ca46209d923104f7600c413a9523104ea6
  | 8, 0, 0 => 0x9188275
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 34
  | 7 => 34
  | 8 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 60 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xab3ccf9ffa664ff248812a5776ea8ff001e1d1f23311652d5a8891
  | 0, 1 => 0xfcff306a98660ea0f336547f881f4ebf9600dbbb7fe48897e7f902
  | 0, 2 => 0xab100200082207c3a7e4aa41102a8ffcd951ffbb6adf77e801666c
  | 0, 3 => 0x7e7ffeff4eaf95b98f69ffefbbf2a77fef
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff1cc79ffc7f8c000000000e01c00ff001e5c1f033402107ff1fe3
  | 0, 1 => 0xff38601c670c00700e007f9c3f2e3f8601fe77ffc0310007f800
  | 0, 2 => 0xff00c4001c670fcb8fe1800000000ff03801fe77fffffff800e01c
  | 0, 3 => 0x7f9dff2e0f819a01083fc731e007f9df
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 27 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 27 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 29 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 29 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 29 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 29 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 5 0) :: stateWiresD n (ids >>> 5)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 5 0) :: stateWiresS n (ids >>> 5)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 6 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 7
  | 5 => 95
  | 6 => 134
  | 7 => 29
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf13ab988ee36df22b3b5e4189a1087fc7b7ec4f2510407112f7f53b4
  | 5, 0 => 0xb91c8594b2ccb616b1591820b0aa61b6a4c3af8fa30e18f19e978f0c9e95f3639ab08a9f9a6e4a0c99d1156797eb2351967b719a95da5ee89587b76f958294d392e308838e622ab6868ad71a826ea744824f00117e50c0867bf4df697b4628ff78c15956708a2ef46ecbae436cdd46e767c86de06719b776646cdcb05fa83ce75b2c6ff35a4cfabb5960afd658c24627586708a555fe7a2754be4390535eedd750406b274fdb9a3349d93205393d3eaa3320d033314121bc2e98dd2d2d276612294afd3b24e8c204201e6a521fc687291f37eee91d5df8ab17bf90de10bc507b1073af3f102a3ea20f0260ba0ea00dc209db6df9053ff4f8048cfd1802d7667a
  | 5, 1 => 0xf90edd25f63a4f3af5a3ac71f4f4f607f1bd0710f13ab988ef290268ee2c6e83ed690fd4ea0fe47ce65424a3e57dbc3ce292339ddfb3d43dde1ba9b8de1a0e0fdb0f7688d83b7632d7c134d1d55e7994d35782aacf7e460ecf1bf316cd5e1889cbdfaa51ca2b79edc6e304ffc2ee51f3c1f2c1f0c11a98cdbf6bd287
  | 6, 0 => 0x69e39a5d696d0a1367047b956325046a5fa284fe5fa23d215f4ab62b5edd3ff35dd032dd5d39aea359d0c18c518fca975005f49a4db527d74b7aca9c4638bc0344c40fa44370c8e1425b8126408ebacf3f6479383ecca5da3e70bac73de9876c3cfbeaba3ce606333a9ef4f8396d0f6e378eeb7935be69e63527c71d3483af6e30d9886e3060454f305ed37a2d2ec19c2bad960a293946c124076732214ab4031c311d641c2d5a561c2b91e01bc5544f1afd6b9b19c88ee615ba0beb15862d3b1550288014fef9e014ecd21f13d1fcd712edf1a3125ffa720f0260ba0e6d31dd0e310d2b0c94d4dd0bbb604909310292090c821007ff20570447e24702c3087e
  | 6, 1 => 0xf0dd32ccf0dc2aa3ef6113a7e414ccf6e3a77b58e021f484de1a0e0fdd36efa1d9ec5d2dd8ba77a3d6dc53aed6572792d3d117a3d2dbdfc6d2502e8fd19287c9d0c36bd4ce10085dcdeaa29bcc7c29d1cbf582fbc84a408cc354cf67c22ab609bffd4df6bf8fd7bebc5f363ebb78fa15b5871bcfb5238496b1857134b065e4ecaea3e454ac2d6267a74c888ca576a76fa5240f61a3954a7ca30e18f1a30732c0a01711039dae82859d1f6fec9b35481d961dd61195da5ee892e607d592cc13e39257979f8fef09218f97c61e8f5fb4df8a001e738902944a82bb4f188114018c7eb9f2877eb9964c7cdff2217bb003667b0a16d1766ca3b67010d4096d380ad0
  | 6, 2 => 0xfdd207b7fd61eb87fd1d9b12f8f83b8cf4e01087f1098be0
  | 7, 0 => 0xff8168a2ff13f26aebb17d13e4fac21be292339ddf9b2bafdd329d31d55e7994bc640ccdbb341e12b5f0be62a967b5099d544d899113e5437e50c0867d6da2187a230fa478f12a1a771306257407ca1a6cb2dc48638b81de5bafac8c47833b0343cbfcf33d562263104786800f0260ba0d6ebd47
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x48c0200000080e200003000e20100000000010034002200000080e20200304c0202003440220100304022010000002101000000e1010024402201002440e202000440e2020030402200000000000000304c02010024402202002440e20000304c0200000000000200144022020000002100000440e200000080e2010024402200953400230095048c0300d4244023009130402300950080e3000034002201
  | 1 => 0xc110200000c010100000c110000000c0102000000e10000000c0100000000e102000000210200000c11010030002201003040e201000440e201003000e200003040e200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 40 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x61440c2040
  | 5, 0 => 0x2866465143583972165544d238e44f40f38e34c2ca247207
  | 5, 1 => 0x3df78d21618728c19464975471370a65c69370f69b693386
  | 5, 2 => 0x1691e3541a338c4224dc24655339341c68a2cc3d384a560
  | 6, 0 => 0x4097095959905679ab9d59eb2e5565a962e75a9a279a6265
  | 6, 1 => 0x9a596842ca699acac9a1ca6756956a55625655099625ca49
  | 6, 2 => 0x2c99d6a295ad5969ea9499e65969dc7152692e79a6b26567
  | 6, 3 => 0xa499eba6d5559d5a6aa569a85909a9b699ea2499a755c9ac
  | 6, 4 => 0x9899ec98b
  | 7, 0 => 0x1041071c71c40b2cb2cb41c70b7104102cb2d02dc2cb
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_51 roots_51 7 s ws hint
  | 1 => checkCutEntry dom_43 roots_43 7 s ws hint
  | 2 => checkCutEntry dom_57 roots_57 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 6 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_59 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_59 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_59 goalM u ys) : RunD dom_59 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_59 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 29 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 13 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 29 → Z 5 i = true := (range_split z5_0 z5_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 29 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 13 16 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 29 → Z 6 i = true := (range_split z6_0 z6_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 6 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 1 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 8) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
  · exact fun i hi => z8 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_59 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_59 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_59 roots_59 goal_59 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_59 goal_59 := by
    have h0 : isConstB dom_59 goal_59 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_59

theorem low_59 : Lower dom_59 roots_59 goal_59 9 := S_59.noCircuit

namespace S_61
def pairsG : List (Nat × Nat) := [(32, 0), (9, 1), (33, 1), (36, 4), (13, 5), (37, 5), (9, 8), (40, 8), (9, 41), (13, 12), (44, 12), (13, 45), (48, 16), (25, 17), (49, 17), (52, 20), (29, 21), (25, 24), (56, 24), (29, 28), (60, 28), (29, 61), (33, 41), (37, 45), (37, 53), (40, 41), (57, 41), (44, 45), (49, 53), (52, 53), (57, 61), (60, 61)]
def r1sG : List Nat := [32, 9, 33, 36, 13, 37, 9, 40, 9, 13, 44, 13, 48, 25, 49, 52, 29, 25, 56, 29, 60, 29, 33, 37, 37, 40, 57, 44, 49, 52, 57, 60]
def r2sG : List Nat := [0, 1, 1, 4, 5, 5, 8, 8, 41, 12, 12, 45, 16, 17, 17, 20, 21, 24, 24, 28, 28, 61, 41, 45, 53, 41, 41, 45, 53, 53, 61, 61]
def mpG : Nat := 0xffffffff
def pool6G : List Nat := [32010877796352]
def xsM : List Nat := roots_61.map (· &&& dom_61)
def goalM : Nat := goal_61 &&& dom_61
def NN : Nat → Nat
  | 4 => 24
  | 5 => 270
  | 6 => 194
  | 7 => 19
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf75ad447de40b583c7bbf2b1be20dd9eb6f7c573ae1f49eea01866f89b275ff9926829f98d207d038c95aff6799dc601753469455735686048e94d283b67d4b42361b5f81b45cd1917f4da3a14cfa58e1069cc03104c6ed40a52be3c04fcf045
  | 5, 0 => 0x38b2bc8237b9a739374bd85f36fb77fa35b560253552d4f9341b489633cd96f031567aaf31394c6a300a6cc22fc243d42fb5a0612f7217c02f5b2bd52d98a6652be38c872b142d152b1114842908a1ea28c5a6f5281342522716d2512682609f255aeae324469cbc243547ae23bbdd1522778ae52175b34621235ea1211a86c82117028e20e112ab2076b0c920544fc71c822d351b361f481aedf65a18eba29218ce456316a390671610b7f515e856d715cdbd00148109f61480179112d494cb1123e3910f6807b20e47204e0e38653c0e1f18990d7ec6d40d5c65d20aba08580a105bd408290f780653fc8e049f3ceb047c1ab2041d69fa0180eac0015338f0
  | 5, 1 => 0x7d5789437d152a427c469bcb7afb8d177a2a37eb7a1e3f46799dc60178fb772d78fb0fa377ac95e077668221774de5287705bc3a76a3f30574d87a6673388c6772f43fba7032c2506ff2a8526fb0ef5f6b20111f67da18df656bb90264fccc666455fb33643a199f618636ce612786165f4259b05d2a24b85a8568075774a5e957395e095419ff9652fa22df51c9b2864fb83edf4f3626164f0d5ac54f08a7674e2f9c214df625ac4d9774f44aef1ed84a2b3b3246fff75c45b11a8d44d1e89344a534b643e9ab43426cf3df4265108f41f8109a3fe561fe3fab61433f5b00bd3ea21b4e3ba4846a3ba353743b520a7b3a63ed503a053c9838ffc0a538e83da2
  | 5, 2 => 0xbc20f7bdbbfaae96bb06d0d4b7fe63ceb7dad59eb6e40580b6a1207db6451693b4f00b48b35041d2b12a3107b00d03ceaf1d9145aee2e241ae8b94edae2ab2b0adf895f4ad99e53ca9df8752a987d2f8a89a3d87a887770ba8278f7ea796384fa6e58fe0a61bf4f1a50679d9a3e6b599a2c0b708a28f176ea1c8e06da03f2fdfa00122a09fa271e89f501d439e9de85a9e753b549e475f629cea00149aa1fb4799d9dfd49898904d95f4a83795a2539293b661939158140990eecba4908fbf908ed0f6788df3770c8caa87f38c88cb6a8c58334e8a3a337889b06c458815b29a8801feaa87c88d348728da648461cac884546dd47e8f50c57e3fda847deab786
  | 5, 3 => 0xf75ea2e8f543f1aaf4028019f2bc5fc9f1d67e34f17faf14f1258005f0c6e651ee843079ec9530f8ec791f78ec3b9130ec2b8ad1ec24d236eb82f204e9ab8079e819707fe7b62378e6adbb8ce5aeaa45e4c2b443e42d787ae3883bc0e299419fe09cb756de993758ddcdc90add2336a4dcb580eddb1c7941d98488d1d9813583d910d761d7a4d1fed6848165d6052bbfd18accfdcf6ab652cf0c059acd98ca1fcd791ba9cd1a6af1cd167fabccbb0b7bcbb852fac9bd96f8c8248f4cc7ad4639c68c9edcc6482bc7c4ace809c480cbb4c43c89e7c4221afcc330a410c2cce36ec2751a9dc26e32b6c1812462bf0e4edabf0432a7bd5bc485bd38c873bcb67f83
  | 5, 4 => 0xffdcaad6ffcbfddfff780789fe89bae8fd5484dffd20e9b8fc7626e0fc701dbdfbfdead3fb92cfecfb407b47faae0d6df9972809f7820adc
  | 6, 0 => 0x4d74c1dd4d53bf224c0c82974c06e7864a79e72948cb8ba947dcd74c470002204637ada744460e5c4441741444265af944099ede43e2c35c43bf601d43bc545e42e5c3df42871327412fc6e53e0a75e93c4f6d7f3b801f053a9f8aff384811773537f899343d686b33054d3b2f6d269a2f0e75e22efcc05d2d3836de2c9b71eb2c3cc1332baa31592af961742962e93a285a2086283f5fd5270d52a323b7f5d720c4ade91fa5db851f691af11e5e90ba1d02e0851a81b71a1a404ce914afa1aa145db8a3136346e8120450360f6807b20e1f18990dccc3f40d5c65d2098a434006b88e9105cb228a04c36f2003b5e5e9023e0b87018aaa500165ceae0003e16b
  | 6, 1 => 0xb12a3107b0180edeaf7648c1ae1a988cabd57362ab5134f3a8c1066ea3ec1b8ba1ed9534a11a66dc9f9677639f6683e59c25a7509aa1fb4797d046989360afdc92bc0a079132a113909789298ed0f6788e58c91a8caa87f38b84ec7a88fa7fb3857113ac827b89de81357f02802e4f707f6599de7f25c9947e8c62627d0dd7437c5e53997b80e0d179847ba076b88250747577fd71be0765709cc632705bef6e6ed843656e148ba06b9766d06b5a01f66b3e973e6a00ee9669393e0e68c5b7706711cf2a65a209206455fb33640dd2455f542ded5dcf7d955cb7e5695b87a1f45a03f5eb546d3160541d296b523d81b04f81cdeb4ecd458b4e2ffb6d4e2f9c21
  | 6, 2 => 0xfc701dbdfc32b63ffbf13dc3fbdcfa7dfb7e49c5fb439ac1fad67edcfa0185a3f71871dff6b9c127f4a6a8c5f1258005f0bdfbf4efef21a6ed448ad2ed04c123eca0c8ddeb0c2bfdeaadceb4e7146636e708ad03e6a9fc4be66f4d47e4f948cde48a20e7e2065f60e0632a72dff5a6efdea8d90cdb02d8fadaa42842d8d4ca31d5faf238d5fa1723d59c4180d21a5b9ed1358e85d02f1cc8d024fb53cf0e756bccbe6076ccb48c12cc003137c99fd69fc7d0788ec7a5af52c7902569c771c7d6c6cbd1a8c5ba9f02c125c9a9bc141ba5ba2280fcb8c06905b79a6cebb764b8d0b750cc4db6ac893fb67a6c83b61bbbcbb5810d73b51ff5a0b2f1e6d7b1b6a2f1
  | 6, 3 => 0xfffcab18fdf10938
  | 7, 0 => 0xed0bf776e8865fd0e3c1d732d3b21256c7ac3e4dc57e2f84c2a4578bb9bca21db479dde1a323d1d6788d0285782e51cd6888f6dc52aa1f2b390efd9130ead9672f8f29321c168bed1944d73e
  | 8, 0 => 0x653667d8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc880000cc8800030303030303030308888000088888888000000033333333cccccccc000000033330000333300008800880088008802020202022222222
  | 0, 1 => 0x8844884488448847300330000330033888888888888888b1313131313131318888000088880001122112211221122cc88000088880002222000033333333
  | 0, 2 => 0x444444448888888b322000033000000cccccccc8800880220022000000000088880000cccc000303030303333333344cc44cc44cc44cc033003333003300
  | 0, 3 => 0xcc00cc00cc00cf3330000330000000000cccc0000cccc022002200220022c0c0c0c0c4c4c4c51111100111111008888888844444447300330033003300
  | 0, 4 => 0xc0c0c0ccc0c0c0cf333000000000000cc44cc44cc44cc473331111333311118888888888008802222000022000000c0c0c0c0c0ccc0cd111111111111111
  | 0, 5 => 0x88cc88cc88cc88cf0303030333033304400440044004402200220033003300cc88cc88cc88cc8b333333333003300cc00cc0000000003333000033333333
  | 0, 6 => 0x8888000000000003031303130313031cccc444444444445111111111001100c4c4c4c4000000033333333222222228888888800000000000333300000000
  | 0, 7 => 0x88cc000088cc000333333331111111144444444000000033330000003300000000888800008888000222200000000cccc000088880003333000033330033
  | 0, 8 => 0xcccc4444cccc0002222223322222233cc88cc888888888a22222002222220044444444cccccccf300330022002200cc008800cc008802222222222222200
  | 0, 9 => 0xcc00cc00cc008800000333300003300c4c4c4c4c0c0c0c3333110033331100cccc4444cccccccc000332200003322c4c0c4c0c4c0c4c0033003333333333
  | 0, 10 => 0xc0c0c0c0c0c0cccf030323230303232cc44cc44cc00cc033331111000000000000cccc0000888a222222233333333000000008888888b333000033331111
  | 0, 11 => 0xcc00cc0088008b3330011333300110000000000cc00cf3330000333333008888888888cc88cf322332200000000cc00cc00cccccccc000000033003300
  | 0, 12 => 0xcc88cc88cc00cc01111113311111133000000004444444713131313333333300cc44cc00cc44cf333330033333300c0c0c4c4c0c0c4c7333000022000000
  | 0, 13 => 0xc0c0c0c0c8c8c8c8033002200330022888888888888000333333330033003300cc00cc00000003300330033113311cccc0000cccc8889111111111331133
  | 0, 14 => 0xcccc8888cccc888b333333333333300c0c0ccccc0c0c0c333333000000000000cc00cc44cc44cf333000011110000cc00cc44cc00cc44011001100110011
  | 0, 15 => 0x444400004444000003300000033cc00cc00cc000000000000000003333cccccc88cccccc8b333222233330000cccc888800000003333333333330000
  | 1, 0 => 0x3333330033330000cccccccccccc888b333333333223322cccc8800cccc8803333003333330033
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x3070611403120b014060b1104403060b11402060d1040302060f4020e060d4030c0b0140608010440302060a4020100044030906014030608014070601044060501044030201004
  | 4, 0, 1 => 0x3060501402180619402180617403160601415060b144061301044120b01044030613014
  | 5, 0, 0 => 0x2a0229062352818060d045030218270d52618120d045030225060d50302180d00503241806205031806232251806201d045030218210d503020c201f51e18060d04503060d1c1d502060d1c0450302181b0d5030218061a5
  | 5, 0, 1 => 0x225060d0453202063101502180d000452418062004526060d010450302062301503060d013050318060d0850718060d04503062f0b1f50302182e0d50318060b2d50302060d2c503262b060150325060b20518060d05045
  | 5, 0, 2 => 0x18060d080450318060d3a50339060d01502182e0d04502060d2c0450326180c205033818060d5321806313752a29060d1d5030218360d5033518060d50302180634503060b012050325060d1d50318120d1d503021833205
  | 5, 0, 3 => 0x3063f0d1f5032425060d503060b201f5030225062d5320206311f5030206111c518120d1d0450329060b01526060d1f0450318060b115030206231f503060d1f305030206112053e0218063d5033c060d1f503060d013b5
  | 5, 0, 4 => 0x34718060d503180c0d0b503060d1f3b5060d011d0450306310b0150339060d1f503021806465030245060150218064404503020601435032642060d50241060d045032b06011d5022b060104503060d0b11503021806405
  | 5, 0, 5 => 0x60d1f1d045034b18060d532024206315032618062350318060d4a503020631115030218490d50302062f1c5030242060d503180c201d502180c200450318062f0b52a02060d4852a03060b0150324060d01503060b01045
  | 5, 0, 6 => 0x3020c0d015031e18062050318060d4e5030206201c50302184d0d503060b011f5150206310150302250c0d5030218062350324180c2050342060d1d50242060d045034c18060d5033942060d50324060d1f532261806315
  | 5, 0, 7 => 0x321806311d5035418062050318060d5350328180620503060b01145032625062050003060b1143239180631503060d0b1c5031806231d5021806525150218062304518060d3004503063137015035018060d503024f060d5
  | 5, 0, 8 => 0x32418060d52818062004503022506205030218065b50302181220503025a0601518060d3b045032606012050259060d58503020c0d1f53918060d04503071806205030218570d518060b200450318560d3b5030255060d5
  | 5, 0, 9 => 0x32506201d502250620045021812200450326060d1152a1e29060d50302060d5f5032606201f5030206012052a29060d0b53203060b0150325060d0b50318120d0b5035e18060d50229060d5d5035c18060d52a022906205
  | 5, 0, 10 => 0x30601201d502060120045030218610d50326180c0d518120d0b045031e060d015150229060d503260631015030241062050360060d015032818120d55c18060d04503351806205030218330d52418060d045030206011c5
  | 5, 0, 11 => 0x3022b0611502180631655030218640d52818120d0450302060d635060d0b0104518060d1304503242506205030718060150328060d0150302060d1150362020623518060b01045032b060b01515021806315030206013d5
  | 5, 0, 12 => 0x302065201528060d010450302120d01503060d111d50324060120502060d11045034718062050306201f1d503180c0b2050206201f045030218066850302670601503021806665031e060d1f5030225060150307060d015
  | 5, 0, 13 => 0x32406201f502120d010452a0302064450342060d0b50307060d1f503180c0d1d502180c0d04503021849205030631011d50206310104503026a060d503024206205060d0b1f045036918060d50328060d1f5032b0706015
  | 5, 0, 14 => 0x3060b011150302186f0d50302060d6e50324180c0d50302066d015261806200450302250c205031806203056c02060d6b50326060d1c5034c18062051503060b0156918060d04528060d1f045020652010450302120d1f5
  | 5, 0, 15 => 0x30206441f5031806203b50372180620503391806205321806310b503020c012050302060d1c5031e18062351502060d145030271060d502120d1f04503024206315031806230b503020601705320218064350302184d205
  | 5, 1, 0 => 0x318060d0550318750d3052a2629060d5035418060d5000307060142a7402060d503025506205032818060d503022906235032625060d5032618120d502186f0d0450302060d73500060b01044
  | 6, 0, 0 => 0x25918060d0462a036202060d6002a0229060d5002818060d04500030225060d500030218120d50003241806205000326060d01532032618060d603021842060d6037702060d1f60218060d0458632030242060d676030218060d603025918060d60018060d0b045
  | 6, 0, 1 => 0x320218060d04600030218064450318060d0b206320218060d31600030241060d532033918060d60003022b06015030218060d236000218120d0450302060d01116036202060d016000326060d1f503262b18060d60302060d1f6b6030218060d516150302060d016
  | 6, 0, 2 => 0x32b18060d1d6022b18060d0460302180631206037a0218060d6031829060d0b603790218060d6000302180c205780302180620603021806203d6036202060d1f603021829062060003060d011d50002060d0104503620218064460218060d04516320318060d1d6
  | 6, 0, 3 => 0x30218060d2d60318060d0b046030225060d206770218060d0460318060d310b60302187d060d603024518060d6030218060d5d62a0302180620603022518062060003060d1f1d5030218060d43603021806200460002060d1f045030218060d7c6037b0218060d6
  | 6, 0, 4 => 0x3021806201f6002618060d0450003021806235000318060d3052a030229060d615030218060d6032818060d0460318060d0b0160302060d01206030218060d7e62a031e18060d603021806012062a0318060d0b6030218060d6b60302062f0d1f600030242060d5
  | 6, 0, 5 => 0x302060d01046620218060d0460302060d31016000318060d3b50302060d1f1c60302180631016780302060d0160318060d0b1f60302060d201f6030218120d046000318060b205030229060d016030218060d65600320218063153e03021806206030218060d116
  | 6, 0, 6 => 0x3025a18060d60302060d1f046032618060d20600032418060d50302060d311f600030225062050018060d1d045038102060d016780302060d1f6030218062f0d6038002060d1f6030229060d1f603240218060d60318060d313762a0302060d016030218060d7f6
  | 6, 0, 7 => 0x302060d115032618060d31600030206201f503022b180620683030218060d682030218060d6030218060d1c60003060d0b01503261829060d6320318060d0b603740218060d60302060d011f6000318060b015000302060120532030218062062a0302060d1f6
  | 6, 0, 8 => 0x2a0302180623603022518060d6032618060d016000302180c0d500030206310150003060d0b1f50377021806206032b18060d0b63203021806316030218060d3d60318060d201d60218060d2004603800218060d62a032618060d6032618060d0460302060d01146
  | 6, 0, 9 => 0x318060d311d6032618060d1f60218060d3104603810218060d60003261806205032b0718060d6320302060d01603021806520d6032418060d206780218060d04603021806202d62a021829060d6031829060d1d66c0302060d1f603026718060d6021829060d046
  | 6, 0, 10 => 0x30218060d486030218060d4463e030218060d603620218062060318060d011d60218060d0104603022b060d016320302060d1f6000003060b014021806520d04603840218060d603021841060d603022b18060162a0318060d1d62a0218060d0460318060d1d046
  | 6, 0, 11 => 0x32818060d503770241060d66c030218060d60318060d1f1d60218060d1f04603022b060d1f6030218060d1460302180c0d20600031806201d50002180620045030218060d706000302060d1c5030218060d586037702060d016030218060d6d603280218060d6
  | 6, 0, 12 => 0x280218060d0460324021806206
  | 7, 0, 0 => 0x30218060d0162a030218060d6030218060d046030218060d31678030218060d603021829060d6030218060d206000318060d1d5000218060d04503620218060d600032618060d503770218060d6000302060d1f503022b18060d6000302060d01532030218060d6
  | 7, 0, 1 => 0x318060d0b5030218060d1f60003021806205
  | 8, 0, 0 => 0x30218060d5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 52
  | 8 => 44
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 62 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xd43f6000a9b98e38542b6b52002b2b52ffd4d4adf43ff000442b2b5201ab2b72
  | 0, 1 => 0x642bbb5bce14048055eb6b76abbd9eb9542b60009bd444a4d43f6000542b6b52
  | 0, 2 => 0xaa3fbfdbd43f6000ffffffff44000000542b6000a9bbaf7abbd4d4ad31ebfb7f
  | 0, 3 => 0x31c0d02df43ff0000bc00fff11c04024a9b98e38aa14948055c04024ce3f2fd2
  | 0, 4 => 0xa9f98e3df414d000ee3fbfdbfe3ff48955eb6b76542b6000a9b98e38aa149489
  | 0, 5 => 0x75ebfb7fa9bbaf7a8a140480442b2b52dfff6ff6ffffffffce140480f43ffb52
  | 0, 6 => 0x54004000a9b99e39fe14d489aa149489ab9494a9ffffffff55c040240bc004ad
  | 0, 7 => 0x742bf000ffd4d4adaa149489f414d00001c00b7601c00024f43ff000f43ff000
  | 0, 8 => 0xfe3ff48955eb6b7fdfff6ff6542b6b52aa3fbfdbce3f2fd2c43f2b5255eb6b76
  | 0, 9 => 0xce3f2fd20bc00fffabbd9eb9fe3ff480fe3fffdb0bc00ff6abbd8eb831ebfb7f
  | 0, 10 => 0xa9b98f7aa9f98f7eee3fbfdbfe14d4890bc00fff55eb6b76002b2b52f43ff000
  | 0, 11 => 0x31c0d02df43ff00900000000f43ffb5255eb6b76dfd444a4ce3f2fd2002b2b52
  | 0, 12 => 0xdfff6ff6abd494ad00000000abbfbffb3bc0d4adfe3fffd2abb98eb9f43ff000
  | 0, 13 => 0xa9bbaf7a31c0d02455eb6024ffd4d4ad31c0d02dce3f2fd2f43ffb52aa149489
  | 0, 14 => 0xf5fffb76ffffffffabf98ebdfe14d48031c0d02df414d000ce3f2fdb20009009
  | 0, 15 => 0xa00048901c0002dce3f248000000b52fffffff6f5fff024f5d4d024fffff4ad
  | 1, 0 => 0xfe3ff480fffffffffffffffff43ffb52f5fff02d
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf13f6000f9b98e38f1216036001ff6ffffe00900f13ff000cee00900f9a16836
  | 0, 1 => 0xcee09909cee1f93fffe16936f9bf9ef9f1216000311f66f6f1216000f13ff6ff
  | 0, 2 => 0x16036f13e0000ffe00900cee00900f13ff000f9bffeff311ff6ff311e06c0
  | 0, 3 => 0x3101f03ff13e00000ec00fff31016036f9bf9ef9001e96c0fffe9fc9cefe0fc0
  | 0, 4 => 0xf9b98e3ff1200000cefe9fc9f13ff6c9ffe00900f1200000f9b9fe3f001e96c9
  | 0, 5 => 0xffe1f93ff9bf8ef8001e06c0cefe0fc0ffff6ff6fffe0fc0cee00900f13ff6ff
  | 0, 6 => 0xf1200000f9b99e39f13e96c9001e06c0f9a00800ffe16936ffe009000ec00900
  | 0, 7 => 0xf121f000fffe9fc900000000f121f0000ec009360ec00900f1216000f13ff03f
  | 0, 8 => 0xf13ff000ffe1693fffe16936ffe16900001ff6ffcee00900cefe0900ffe16900
  | 0, 9 => 0xcefe09000ec00fc0f9b98e38f13ff6c0f13ff6ff0ec00ff6f9bf8ef8311ff6ff
  | 0, 10 => 0xf9b98efffff98f3ecefe0fc0f12000000ec00936ffffffff00016036f13ff6c9
  | 0, 11 => 0x31016036f13ff0090001f03ff13ff6c0ffe1f93fffe00900ceffffff001e06c0
  | 0, 12 => 0xfffe0fc0001e96ff001e96c9f9bffeff3101f6ffffffffc0f9b98ef9f1200000
  | 0, 13 => 0xf9b9ee3e3101f036ffe16900ffe1f93f31000000cefe9fc9f13ff036001ff6ff
  | 0, 14 => 0xfffff936ffffffc0fff98f38ffe00900311ff6fff13e9000cefe0fc900009009
  | 0, 15 => 0x6c90000003fcefe0900000006fffffffff6fffff900ffe00900fffff900
  | 1, 0 => 0xfffff900fffff936ffff6ff6fffff900f13ff03f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 32 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 32 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 133 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 133 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 133 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 133 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 8 0) :: stateWiresD n (ids >>> 8)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 8 0) :: stateWiresS n (ids >>> 8)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 10 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 67
  | 5 => 404
  | 6 => 265
  | 7 => 18
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfcc31b1df79d21fceabb9292e48a20e7d7e6945bd7c3a89dd147e12fd09c4ca6d03d9beecba74f08be4ff73abe3b28b1ae49a86cab51c459aab9694caaa8ff62a70cd164a3c0c766a11052e49a5b777c955e9d9d8ef45d3c8c6ccb5b8b12d09e8590fe85804e6a987f8682227eded6427ddde40c7d7242c47c49ad317b53e0da79c7240278d0c219758166d773a790c073645f4e72486ca66cd74db75edf43b95dd690c5525957134fdfe750451b41973fcfadcb3e9d400a2c2ded472936093427a3e29e25dc828b257dd1d31e12365a19360352183fbc5714abf8a91285e7de108c563409e32de20777abc8048c9b6e03c59f7503189e6e02959520007f960e
  | 4, 1 => 0xfff99f31fdc977b5fd6ac6fd
  | 5, 0 => 0x22958fe22281808021eb778621b7d9e120c4ade920c192e61d517c1d1d2dcf381c168bed1b3a5fc51ab3a1ac1a25034b19360352191de8ac190e2cc318a15742182dc01e17d6235a177772a21745607716449888163e1f3f1629a7fc15cdd7d914a917f3147a7c80136028da131259c812fb3b9412ded36c12dde290129d76131285e7de11e3318011a9cd7d10ce86c310c09fce0f3051280ecb53810dccc3f40db01a610d0e71fd0cd052730b9a74fd0b5fbeeb0aea80a90ab5ce1e0aa9e3ee09caa6b809844875064b4e4405ec9d8c0547d2620544f1ac051f618004d972d2047f88ad03c451b9034cae9302676ef601b12dfe00c23abc00b386b000b1810e
  | 5, 1 => 0x502ad8154fcc275d4f34ea804dad5bac4d9d18264c67e2d44bf23c7e498284554923d39d4917d201486463da4805b32247f6ff1647d92ed847cb041e45816c3d4452f7e242f70c724262bdf442120580411d431f40be92673f360f1a3f1c42353f00cc063e5686283d5e5b913c9d8fd83c79620c3c1906743bb0bb333a9f8aff39105b2c3821dcf736bfc500358d79d73513348234b483ca34afc3d634ae36db344f862332c201b13206cabd31b7dfc33180b22a30eb419a30ead96730b7226c3025b92d2f298d022edcca142e1a174d2d9b30c72d75a4bc2c4e62e42baa31592b5546532a47f4bb29d0e716285a2086268720932594ed48239fa0fb23121716
  | 5, 2 => 0x7a6f79b879975e75788d0285784a9092782e51cd76b8825076125c2c760b588175a26dd1757710bf7517cdda74f2449374e1386274b91d2273eddef172ac99b2718022f170d877116f41fed76f24dc006eed4d9c6d9a17a76cfe4af36c4506736b9766d06ae5fa176ae319616aa539606a7778196a5fe50c6a32696769970b74694ee28667611a4866ad739965a20920653667d864ff258f64b223c364a074d76432937d640dd24563a6ba4663418e2562dec52562897ce260c210d260a545a15ff5aacb5fa867d15f5c56885ed0ee865e99a3c15930614155d9794754f392c75370ac6252aa1f2b52029b0c51b36901516e14ad514ad87d50ed53ee502ddba1
  | 5, 3 => 0x9de0742c9d4b65289c5decb59bd7e2229ae059c79ac742b69a8df0989a1f96d69916c58d98fdb234988f7d0c9830cc54977633cb9725a34196269a4e95646c7b9520014b94536412941206b99394a72d939064f892522e4791eb983491a03656917bfa1790c8dd7190c5fcbb906a2cb99049607a9003ac318fddbf328f5f2f068e060a2d8d6763ad8d289abf8c55184b8c2061788c1e74948b5bd9fd8b5bc1cd8abea01189c6920d889a57c687899f3b865fba9b85f419538513acae84cb83c08485e9ff845875ba8248fa91815298a88101925c80c4d1c8804bb3d17e033d667d6f620e7ce76f487ca7ac9d7c8fee157c29674f7bf992917be635dd7aca4335
  | 5, 4 => 0xc69284edc4a9cd06c4a64b39c3a22e7bc2da4d8cc240d00fc1e21f57c087182cbf63913dbea92526be017946bdedf2b2bd45b1f9bce358cbbc60b320bc141ba5bb5facc2bb3e2c85b96e08a8b862b6a0b66b4148b59c3810b5933922b4e9ced8b4cb9e62b4b75902b37fc0f7b33b3fdbb02fb024af8ea7f3af8bb244aed078b4ae95cdc0adeb1307ad6c8295ad68396ead0dd1ddac429df5abf9f0bbab433ebca9ea0b8da9d4d7aca9a98d54a9922973a969d6d2a92d2bcca8693be9a8396d62a6597c81a599c4cda50cae9ea4c1fef6a499bb2ea3a93688a27db372a20e6371a166b791a054a4baa048092fa043493b9fe30b889f6cda109e53c3f29e07c590
  | 5, 5 => 0xebdf3936ea74675dea72dd08ea56368ae9cb3128e996c2cbe816ae42e8004a91e7dcafebe3e339b9e3d740b5e3c1d732e3a1651be28d6eb0e28a556ee255572ee23ec048e2356a68e20d2e40e1de198be16258e6e0686aeae0457f2ce00e3467dfe81939dde7c5e2ddba0a70dae03277daa4f1e7d9c9b7bed97e1a80d91e2335d8bf727dd89cbdead897fdf6d86beb13d7c3a89dd7b95473d793fc0fd67f6459d6769ec6d5a019e3d5403d63d464e8a1d4063ec3d3772bb2d2d6c1bdd2b01556d1f87d09d1e7e282d10a0a73d0d189bbd033fa3ccdd9a5a8cdc4382acdb92136cd9b2aaccd37041accb5b8cdcc2ef81cca920f46ca216e47c6d1cdc9c6a2b42d
  | 5, 6 => 0xffaad520fc598220fbfad168fbdce5dffb19ee34f8dbcce7f73e5e0bf7130dc2f6669046f52e8b6df4b7de4bf33d6921f1f34000f0cdb580ef3bd0dcede92845edb99719ed710b64ed6c4b70ed0bf776
  | 6, 0 => 0x438ca306437d8b7f41fba8d2419231bb4149bbcb40a3b3863e500dd23cd43d683a0288b939c39dbf399ca66b393df5b337bbfe18362be9a8358d480d350dc92d34ff152134ecfcee34d6177a34d03973327c7d04327939dc2f9ed8a72e2278742dc6a8722dc3c7bc2b5e9c332682b4e424ef504523bc36542335783b21bc99d521b7d9e121579c2e21232dd12100ebab2001ca001ebff5ce1e85e77f1da82f8a1b5fb91f195f743018e97c3c1886e889171dbb0416d8fd2116bb6d7315d43e8b13e1957a13b9c311124c7d47121598db0ef334200dc9a8f10b8b0e640af9e00c0944114b083f951a05d65b6e05b71bd0052795b2047f88ad01fcf0900182928b
  | 6, 1 => 0x80fde0d480cc67217dce12c67d7242c47d6f620e7d5176857c198fe07be157c17bdf91897aa3c06379bff56a799e7086794d838577e3282076ade485761bee367430f06f7367d0a67276daf270235e056e66862c6dca071d6d53c9dc6cb46a0c6c6881536b5f37666b0b53716a82152d6921a5eb6877815a682a3e6067f9105866c13ad86685bbcb653667d864c593d561c1332d5f3e9b105ee01e1c5c2c0a3659e07bb959ccaf0c58b4109958afb23057eb2f6c5636ac8655fcae2f5474130d545cd50b51b16e5151a88ae2504cdaad4e47719d4c65983e4b29f2c94a93dc0f4a751f1f4a6a4d964a24b512499f19ae494068f645ab9a48444e756c43dfc31f
  | 6, 2 => 0xc3e18351c1ca31ebc164af82c0e48d2fc0ca2c5ebefdb25ebe2129a2be1e0e9fbe12207ebd4d74f1ba123ac2b9c634cbb9baee22b70e598cb4e69fc1b4d3ee5bb2b79cd3b0b46aecb03203c4aeea3562ae1b9b5cad8e852dad43d585ac092051aaff8a01aaf972f6a9550c6ba864e217a7305970a6e0c42ea6821376a5e25b97a4d17b18a3491945a323d1d6a2a16d65a0ffbe869ff788ff9fbd8aa89ed5c8239dbc80f79ad404d69a220ce59a15e7e899574d21994ab40098ec03489852f4fe9816f006974433399734d2d79480bef1928b072690b5a53b8e72be008cba4ab68c7e9ded8a4c3b808946a857856ec4e78538e25f8511c4a4837ea78482281756
  | 6, 3 => 0xf46fc3d1f4610fc5f3ab496ff34c98b7f2f4b397f256cf10f2500e80f24d07b7f21735f1f1fa7d4df1a752f6f09884d1f05e867aedc77011edb99719ed28a316eaf3f0ade902e773e8865fd0e869efc8e822043fe7aeb8d4e7ad1545e702f0b4e68852d7e6804f56e63be0ffe5622edbe5537acfe3620906e23bf65ce236a178e0457f2cdff51e1cdf966d64dd262fd3dbb301e1da7a5398d8f32297d8b6a7a5d7f91da1d7e10fc0d7bf1f4ad61d013bd614e71ed5cb093bd5b63666d5378f5cd51ec44dd210ff83d1ac01dcd1191397d0a97b26cf145b7ccdc86615cd133ccacced4e8ecbc1f1d2cabf3fc5c96b8fbcc7e567ccc72d62cfc5c78888c57e2f84
  | 6, 4 => 0xffc0349aff343c92fb534a36fb2e9981fa1ee6a6f908b37af68c5e80f66afed4f62dadc8
  | 7, 0 => 0xe335c3d3e054aec2dda09adccc9e836fc50133acc2be4c71b673a5c7938a29818cff9f0a85f419536a7778196921a5eb66c80b75653667d8433ec29136487f0126460bbe1acbddc7
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xa8990011808000e01080082090806028004840301640800718080040008804806801460294300403010008220100154c0100c06806488060241200403016a08220180b0012100c05a268080602c0200403010001c20100000400288002c20014602161000e301001002010020040038c05222001c6035100806301a898020180d20c5100c069068880602c52004030100008051000008d10080128208806020021440200
  | 1 => 0x2086090080051008804000501c402001040a201000820710080080100804004001c40200410812010000001080800c500880400000000020004840201001220710080040018804000100c402000000a100640242018090440028c04822001c6024132040301000800110030040028c05802001c602111000e3016418020180b4480100c052220004602400280e3016090020180d04c4100c0480080146034830440301
  | 2 => 0x18205100800c103880400200144020030440201002004290080006038804008418240200104402010019207100800c1300804000000c20000320062010008007100801003148040001014402000080e2010018a621008009101880400000082000034040201000200310080108314804000008020000304c8201001902010080000038404004080c402003148020100122011008000000000000600804020004406201
  | 3 => 0xa001100800c12008040060804402003140a2010018a07100800c9008804004808240200300062010012220100800850188040048180402000400a2010008240100800d1100804004288040200344062010018a64100800410088040040004402003400a201001020710080081100804006280c40200320022010018040100800060288040000004200003000220100190071008008500880400628804020020006201
  | 4 => 0x10a2020000041101000006088080000100404000018a202000000a101000004088080000300404000010020200000c9101000006408080000310404000000c20200304062010019203100800c8104804000881c402003000a2010018007100800d1008804004281c4020032440201001882010080081008804002080c40200320c0201
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x18170a1615140f1300121110010f0e0a090d0c010b0a09080706050403020100
  | 4, 1 => 0xa1c0e0a2c2b282a2917280e0f1c27262524231c222120011f1e1d1c1b1a1901
  | 4, 2 => 0x2f2e2d
  | 5, 0 => 0x344b4a35494847464544434241403f3e0b3d3c3b3a3938353736353433323130
  | 5, 1 => 0x33473a42463942335347413a4949351a5251504f463a4e4d33303e4c49433a43
  | 5, 2 => 0x494160335f5e305d534f4f395c5b5a5933343e43383158493547574956555435
  | 5, 3 => 0x5d536833675b3a665a385d535065586564354b3a5d5335544963426243614d37
  | 5, 4 => 0x6c35653035664e5a4942424f493a65332b3a3e654337356b3f636549496a6949
  | 5, 5 => 0x33383d583d424672424251714150706f6e6d564b3f4142656547634935490f52
  | 5, 6 => 0x4933306d773e3543567630476335526c5b52754234715339465b414935743573
  | 5, 7 => 0x356d54495b58493a49357c7b7449357a5a354379551a3e49785d3d53304f4249
  | 5, 8 => 0x49555d3e533d554968585b7e423a4d35383a584949423a583a3a7d651a3f335b
  | 5, 9 => 0x3a3a4d3a34665a8241816043413a30371a565549343a5235583149804d43407f
  | 5, 10 => 0x875c496549553535683a35865542426584348549313a37844955833f56343542
  | 5, 11 => 0x1a6058773a6d0e5649304050638b495247726c4e4d8a4243613e534135896088
  | 5, 12 => 0x35515065306a49544b307430684d4217428c5539
  | 6, 0 => 0x42963735499197969137959442354693928f4237559165908d8f428e49378d42
  | 6, 1 => 0x3746354237929396978d9446908d3596374255988d8e429496468f42968f9235
  | 6, 2 => 0x428d3542378d3765429355428f3042918e968d984242379142968f9446959649
  | 6, 3 => 0x8f989496464230964242469642428d35428f4293359996423790919794429142
  | 6, 4 => 0x3735379135304242353542963794468d99979649948d8d498d9399303542968d
  | 6, 5 => 0x376599423590469135988f998e93983795468f8d9198428d918d553742944697
  | 6, 6 => 0x429446968f909642469699429497468e493596468f918f429542464692353546
  | 6, 7 => 0x9637944635923591428d4230428d429637378d9542956565998d469637924242
  | 6, 8 => 0x424255964990944246
  | 7, 0 => 0x353542353535353542353542353542353535
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_41 roots_41 5 s ws hint
  | 1 => checkCutEntry dom_57 roots_57 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 8 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_61 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_41 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_61 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_61 goalM u ys) : RunD dom_61 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_61 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 24 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 8 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 24 → Z 4 i = true := (range_split z4_0 z4_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 64 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_64 : ∀ i, 64 ≤ i → i < 80 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_80 : ∀ i, 80 ≤ i → i < 96 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_96 : ∀ i, 96 ≤ i → i < 112 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_112 : ∀ i, 112 ≤ i → i < 128 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_128 : ∀ i, 128 ≤ i → i < 144 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_144 : ∀ i, 144 ≤ i → i < 160 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_160 : ∀ i, 160 ≤ i → i < 176 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_176 : ∀ i, 176 ≤ i → i < 192 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_192 : ∀ i, 192 ≤ i → i < 208 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_208 : ∀ i, 208 ≤ i → i < 224 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_224 : ∀ i, 224 ≤ i → i < 240 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_240 : ∀ i, 240 ≤ i → i < 256 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_256 : ∀ i, 256 ≤ i → i < 270 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 14 256 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 270 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 z5_112))) (range_split (range_split (range_split z5_128 z5_144) (range_split z5_160 z5_176)) (range_split (range_split z5_192 z5_208) (range_split z5_224 (range_split z5_240 z5_256)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_64 : ∀ i, 64 ≤ i → i < 80 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_80 : ∀ i, 80 ≤ i → i < 96 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_96 : ∀ i, 96 ≤ i → i < 112 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_112 : ∀ i, 112 ≤ i → i < 128 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_128 : ∀ i, 128 ≤ i → i < 144 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_144 : ∀ i, 144 ≤ i → i < 160 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_160 : ∀ i, 160 ≤ i → i < 176 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_176 : ∀ i, 176 ≤ i → i < 192 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_192 : ∀ i, 192 ≤ i → i < 194 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 2 192 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 194 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 19 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 3 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 19 → Z 7 i = true := (range_split z7_0 z7_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 1 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 8) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
  · exact fun i hi => z8 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_61 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_61 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_61 roots_61 goal_61 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_61 goal_61 := by
    have h0 : isConstB dom_61 goal_61 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_61

theorem low_61 : Lower dom_61 roots_61 goal_61 9 := S_61.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(2, 0), (32, 0), (3, 1), (9, 1), (33, 1), (3, 35), (6, 4), (36, 4), (7, 5), (13, 5), (37, 5), (7, 39), (9, 8), (10, 8), (40, 8), (9, 41), (11, 43), (13, 12), (14, 12), (44, 12), (13, 45), (15, 47), (18, 16), (48, 16), (19, 17), (25, 17), (49, 17), (22, 20), (52, 20), (23, 21), (29, 21), (23, 55), (25, 24), (26, 24), (56, 24), (29, 28), (30, 28), (60, 28), (29, 61), (31, 63), (33, 35), (33, 41), (34, 35), (51, 35), (37, 39), (37, 45), (37, 53), (38, 39), (40, 41), (57, 41), (42, 43), (59, 43), (44, 45), (46, 47), (49, 53), (51, 55), (52, 53), (54, 55), (57, 61), (59, 63), (60, 61), (62, 63)]
def r1sG : List Nat := [2, 32, 3, 9, 33, 3, 6, 36, 7, 13, 37, 7, 9, 10, 40, 9, 11, 13, 14, 44, 13, 15, 18, 48, 19, 25, 49, 22, 52, 23, 29, 23, 25, 26, 56, 29, 30, 60, 29, 31, 33, 33, 34, 51, 37, 37, 37, 38, 40, 57, 42, 59, 44, 46, 49, 51, 52, 54, 57, 59, 60, 62]
def r2sG : List Nat := [0, 0, 1, 1, 1, 35, 4, 4, 5, 5, 5, 39, 8, 8, 8, 41, 43, 12, 12, 12, 45, 47, 16, 16, 17, 17, 17, 20, 20, 21, 21, 55, 24, 24, 24, 28, 28, 28, 61, 63, 35, 41, 35, 35, 39, 45, 53, 39, 41, 41, 43, 43, 45, 47, 53, 55, 53, 55, 61, 63, 61, 63]
def mpG : Nat := 0x3fffffffffffffff
def pool6G : List Nat := [34218524540928]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 1
  | 5 => 39
  | 6 => 496
  | 7 => 457
  | 8 => 101
  | 9 => 11
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x62c523b8
  | 5, 0 => 0xfb5f58a8f83c8290f7ae7ab5f178d205ed5e1681e5ff9befe4fe9acbe34024b4e067d8c0d7b37ff1cb9c29d2c45ee52cbebbc47dbcc75452b202290baf40b783ab16df69a8ef9c7b9daf1b6f99bd0b2a985eb7668e24dd088a73ff1586c3d87d69f4f37a67cad54665ea5bd1607c2447604456f25aaafee9507aa0544f8cd8b24da2546043831715387a80e936095c0a32b71e8b1ce12dea06f786ca
  | 6, 0 => 0x293c0c3328d349762809916f27fb0c1627d2485226fccbbe26f08544267171da2649b1402636d392262cfa05261e04cc25d1887c2483b2f522de0f6722c71b3721659ebb201892c22014b8841ff1e3f51f19c52d1ee465e11e8d52c71dc42e211d4046ce18319dc41807fad6172dc9291608f00f1557aae5152faee2147c8a62146662e513117ea0126863a61246ceb01209e50111fcd44110acffbb0f58b8c10ea0e6c70dd4b3c70da43c580d615ef60d5301910c806ccd0c1bdfc30bfd00f40b51386f0aa9097d0a7f4ee20a7d1a7f08811ef4081aa76806f786ca0281924d02537e1f023d8e9901e34f9601d2e74d015a91a2013899c600bdc4720086d483
  | 6, 1 => 0x4c41c8424bb59dc54bac5cb54b5052af4af4bc494a5815bb49c360a9497f5cf54835393f47ef3a5347a2e619479c547647795aad46e541f64542a7b645210df04516ee5f445caeba429fdf1f41a6f2a24026f7703fdb8edb3fb9c1a73eb9b80c3d80ef473d7319cb3d48358f3d3ceb933cd717b43c69c2423beb50493ae915a23ab6f3343a9aed4f39df37553975bb45397325d7391304553891521f3777b55b371fff3136aabaf536226f0135bd9f7035bb6b0d33bf6f823366ef973358f7f632eafe2c3209c3cc31e01fea2fd99f2e2e2ecac82dbfe2db2d7bdf272d5003d62c98e2302beb3cf42b87d10f2ae796e72aa393332a9e55982a25714e29527fb0
  | 6, 2 => 0x6a1d44cf69c676d26997d20e691df5cc6904636368bf3fd5687b3c21686fcfa0681ea9526815684267d4108967a812d0679cbe1867252cad66e8624e66bf861a66276630662730d665bc40d064b40bd364a17c8d644ce0b964233296640a4ce36350b78e62b605e961d4467161715132616444ba5fbe18ee5fb4db715fa212945ea540255e43239a5ded89e65d1e70785b170d435abc58c35a7877e85a6a4a8059b10b0159a4c424596d1b5658cde3d355f0581755dedf75559adbc1555f7f1a54119a0453995ca5531098e0524d17775222888451afc26851752420516b4a93513f3af950cccd9350a7ee044fa7f8ef4f7fc19a4eab59b74e76537f4deb832e
  | 6, 3 => 0x8acbb7c18a76bb52898174288799693f86555dd1862692f985403af684e314b283c1edcd839830e48332e5ce812ea8a5811d300380d92c4f80a318bb7fe306127f8dd7367f40b8fa7ed7ad337ecd52bf7e5dc07f7dd1079b7dcaccc77d8b68057d60d9127d523e387cd81b1e7cb623427c686d067bd9e4147b096aa87add8e867a57672a7929d3bc78b1fbae78a4424778016e4c778018d0777cb21876f3ee5376eaad4376a151de76306cea757720257501b13774d433ae74c2ebe374bdad83737389cd736c3eab730ee12572e136a772daa5047080f844705f5e7e70311ce3700490606e981af66e517c236d38c5986c246f6c6b6547fe6b19df696a5e01ee
  | 6, 4 => 0xac070840ab5728aaaacc27c4a97c3654a8166baca707d3f6a647bb36a61bdf14a5e8153fa49b0946a3e292d5a356f603a30fc94ba2bb02a6a26151b5a22489a7a1c2bd52a16ebd78a110b36ba0d7a747a0b570b3a06968ffa0013c719e4d31b39c8797ba9c50bee09be37dac9b6f6d719b1ed1ab9ac1330c9a83b0f29a7d2f5899d66b8499bd0b2a992c910e984e8dab980a89f797ae629c96d2d2ff96c9453495c88e0895b02e66959c527c955b955d9442b3f193235d4b92a9604392637d3b9226b2dc91ca5e1e90d53461909d2a4f8fd73f4f8f8b31478f489d718f01c5668eff20878eb84b138e8f081c8e1a238f8ca295488c4382808af32bff8ae06322
  | 6, 5 => 0xc607df1ac5c9b721c4aa4420c48b5772c46ae19cc38cde39c36cc3cfc348da85c30d60b7c2ecb32ac2e65355c2d807c9c2921ff3c09e976cc09477dbc06e26c4bfda3836be61add9bd08aeacbcf51f36bcef5835bc63a85abba480ecbb91b80fba8279d5ba4015f4ba3d7115ba170c41b8f0a347b854a130b841e606b7e74bbeb79e0ae1b6347cb0b61876cbb60a084fb5d8cfaeb5b50be0b5a59cbdb4bd5a40b406666eb2d0d078b2b1414cb2a00218b27fcfc3b223d471b1e50e4cb1d27a5ab1b08a20b19ff87db0d9a06ab0b54cb4b0819fd5b06db378aff7cef6af890220af003e5baed68172ae66fb09ae4cf411ae3cbcf2ad664aa1ad55bffaad2246ed
  | 6, 6 => 0xe7a1f8e8e6e2d17ae6d0089de66b8207e5c0ca63e4f286fbe4dd538be47f20c0e41a6833e392f1bee39021d0e3259c4ce265ebcae2230e68e21a3b07e20eaf4ee1421c3fe0e3ed4be01f0609dffbaacedf44b6fcdeecc104dec981f7de0f2106dd235edadd10cae8dae0771bdac752aed9a54b97d97b0d80d8a49b2fd8941088d860977bd79ebb6bd69496bfd62f4ba9d4bb4a6ed4ba86e2d493e7c2d44b6d4fd32dd03bd2f6bc70d0d3ca57d0bee070d0b08627cf16e621cf13e6fbcdcaa0f3cd62da35cc4f03f9cc4a570fcc257780cb9210bdcb67b87acafd4b16c9f3dcfbc87a847bc7c5e848c7bf51bec790d436c72255a3c6c49b1bc67245c5c6296926
  | 6, 7 => 0xfff99afcffd23850ffa94659ff6542a5ff64cd6cff60050afe142f22fd49224afd3b43b9fccb40e1fc231ba2fbb234b6fb0b60b2fa5536aff94acfaef9456267f908f181f763ad2bf75d1b88f7576d90f63a61f7f5fb9436f4b39367f421cbc3f37ef7c8f2fda24cf2d3f2a7f2cf24c4f2839d4ef21edb5af19e242ef1462fa8f1074a56ef9ef89eef9a55f2eee798b2ee4bb145ee48ed56ee24a3e3ee165857edd07081ecc9aa48ecc6acaaeca11fd6eb983c1feb8d6cf8e9f15e54e7d32e12
  | 7, 0 => 0x26dbc0be2649b140256c50fc24cddd3722f2b39021f5914321e820aa21c06e8b2014b8841f1122261da213231cceec901c6b1b891c36942c1af5031e1979c0cd195e483818ff269618f4e10a17d653f8175a856e16f399751601a06e159b4cde15613a26151a2130146907d91407416d13a9a77b132bec18123727b511ff621f1002d8c11000ed160f27162b0e5a0b6a0da43c580c578e490b77d3700b66943c0b520c400b1b6c470aecc12a0a5133e10a29841409f96530097f42550945f34c0879c04c081475360670b57b065dec9e061ec7a9049c90df047b87d1040897420400d1a60395147d0392b9e80364cf8f01dd076b01bcd51600bcc889007991eb
  | 7, 1 => 0x4cfebf194ca3ef494b6020f54a4f72b449ffafd249cba35549693c0a48e063b148a0c9da4887d501480d3d1e46cfadf84651693a443d7724435e5c48423d725a4231ea03416690f74147409d409dfa87408610543fbcee743e6a3ca63e0dd0ab3de6cc3b3db339ed3cdb8ba63c5cd0913bfcc4b43acc03f539448f9938df448338b24f59377c24393734a7b8371fff3136b623fe3659bcd535d75d0c35bd9f70355a85df3537b5be348ee9a3340e40b133bf6f8233bc26133380e31e30c4a26f307c5741303ae3bc301c9a442fd598a62fd0052b2ea3201d2e2ecac82dbf2a542d91cead2d6297c82cfd4cb22c98e2302a24bd8729ecf7f1274b73702714abfd
  | 7, 2 => 0x71541dde7150dfa17124adf06fe1c87b6edb83966c75cd1a6c4401986bdc4b156b3a40b6699d812668f18a7b684733c467f8c41b67c3a34567a812d0679b211f67792da0676ea317656ee7d06555e603651e206d6482e0276272f8466245d479620ccf8b61e90b836098d66d605add075fcd3a315fb4db715f4c913f5eaf59685d763cfa5c64fbb55c02f2fd5bb9c0fe5b79344a5b212d615b17efbc5a8e3dc2596d1b565941420a58fd7ae258e8301f58ab8d1058a0e856580cf40057d590a85732b2ed5679d0435618d88a55ad9b265594d99754566bc654119a0453d44d6b53a281e95315d082531098e052bc8da351ccfdab50fc01774e83672f4d267138
  | 7, 3 => 0x9a1dc36299b2b20c9889b7f196bba9709681d8a396789144962b571295cc8b0494726a869415a14793d19d9393a98caf9385845292dc81ee92b77e2e92536f2191f26bdb90ad385e8fe691558ed3aa658e8f081c8e4b49138e49b0f18dc869d08db72a9c8db00d7e8be58ad68af32bff8abc9469889c2aca888b0dc6865f7def865860d185dfea1b85c3ded685b1d8b385a70d90855f745484fc086f83b23af8839830e4838cae8a83079e2782b94e7b82b183cc8232e6648071031e7f4a638f7e9f37be7e66fa527e5db9427dd1079b7d6e9ad67c1ebfe47c0b1e2179e9aa4578db4aa8778018d07739752875ae772d750e8dcf742c69d273f750a3736c3eab
  | 7, 4 => 0xb8591522b802dc33b7acd4f3b77a4e30b73c469db6837379b6498d71b636c494b5d1797eb52b8dd9b3de81e0b369edcbb334a6f3b32ed7b1b2f9adb5b2b6ffd8b2b1414cb2a00218b2209b8bb11e3aa9b00c731faf957413af2bc6ccaedbeef0aed68172ae79ccd1ae45eeb5abf9e0bdabd72b04abcae0e8aacc27c4aa2e0ea5a9eec780a8e1c977a8304dffa8166baca7752a14a75d1072a7319a93a721479da673d83ea61bdf14a5a24703a555cad0a511c71ca3e292d5a34fd1cea34690bea2b50c6da2410eb5a151f049a0ed920da0eca5339f6aba609d4e037f9d3df8079c926e6c9c8f302f9c224ca49bea9eb89bb5bff09b6f6d719a974ea99a8d5802
  | 7, 5 => 0xd73f0427d7097307d7093176d69eb6ddd6957938d4d1b045d3c51035d3531a24d30f1c3fd2b37aa2d26feb21d1b228ccd1966206d12665cdd0eea763d0941b5ed05017aad046aaf4cfed907acfb2958bcf38f447cf200b65cf16e621ce9359fece84e14cce4e19d9ce0a5812cdebb28ecdcaa0f3cc9040d7cc32d0cfcc01b798cb587f87c87c4895c789b6fac729e631c71b4c80c5f87b2fc5d59f37c5cc0ee8c4e571b1c400d2dac39b87c4c36a6e8dc290472fc18f9003c10adb92c0df4715c09e976cc06ea4f4c0210169bfd31a42bea969c2bdbafbd6bd7d144ebce41a73bba480ecbb6e382eba5539c2ba11faf3b96455b7b8fe78c3b8ba750fb87b6d95
  | 7, 6 => 0xfbee8c9afb2be108fab0dfb1fa5536aff908f181f8cfc7b4f8b93ba7f7c43d1bf788a79df696d015f644d949f5d4c644f5471d38f4e8dec8f4d2a7daf421cbc3f2fda24cf2c80788f26836bff136cbbdef7db586ef3f2368ee43149cec1d97a3eb116ad0eac34fe0e9f1eafae9e7ba50e9dbd0a2e7c18b14e7bd6f55e76eb6cde6e2d17ae6ac88bce68f460fe4c29c88e4966ad9e43cc951e3f8c59de3b9be23e3764d97e3259c4ce265ebcae1c1c407e0d36f7fde8a8201ddf55066ddef91daddc3b88edd10cae8dceedaaedb4ac3addb3264eddb1f9c10dad3c4a1daba50fada6a175ada3011aada1a3f7eda17501bd95e4051d93d3743d8f3c676d7e28531
  | 7, 7 => 0xffbea528ff2fc474feb905bffe6c20c9fe4d6ccdfe36d7f7fca924f9fc2cf7f1fc0d22e2
  | 8, 0 => 0xa0bdc9859deb9d439ddb52d89cf9c3bc99661cd897b41da894dbd1b490dec3a290943691905c70fb8d842507881c49d687d517c587a34c4384fccbd17f129df97c3a52056cb455396bf5ec266afb3f02679b211f62ec40496013f4555c5597f6596d1b5655e7a0d64cfebf194a026ac8443331984298d5fc417604ab409f8ab43f1911403ee7f8093c5cd0913b41294f3795ded736fa74a836b623fe34bd92e332b9d0192b7a0cc62aa9504829f7564d2595651922f2b3901ec41a3a1c8d2d2f1b9b06e31a3039c41773f91515303b8812d88d1711f61ac00dd0f89d0c11c00d0a5133e109c8d28f08cb2a350670b57b05c078cc0320d5bf01dd076b01737d88
  | 8, 1 => 0xfffdfc59ff0a3806fe09dc14f9db42bef9d0f0ddf8ec2452f6b22f67f029aa86eb5f51f7e95ac8b5e6b7ca32e6527f1ce5685c65e3412cc1e27a972be069de67ddef91dadb4ac3addb3264edd4034cd6d2b37aa2ce8e225ccddc3d11c87c4895c2d474bfc1cef2b6c169a7a0bfeb7902bfb0bb14bd880469ba11faf3b9a45e1db6498d71ad7136f2a90f5829a8aceb64a5c5513d
  | 9, 0 => 0xee12c54dbc1d1430b3136853b03b1c5f5df820a74e31041e46d957713e51fe3b358f846f242a74e0196926bf
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffffff00ff00ff00ff00cccccccccccccccc55555555aaaaaaaaffff0000ffff0000ffddffddeecceeccf0f0f0f0f0f0f0f0aaaaaaaa00000000
  | 0, 1 => 0xffff0000fffff5f5f5f5ffffffffaaaa000055555555f5f5f5f5aaaaaaaa55555555ffffffffffff5555ffffaaaaffff5555ffff5555a0a0a0a0aaaaaaaa
  | 0, 2 => 0xff00ff00ff55ff55ffffffff000000000000aaaa0000aaaaffff5555aaaaaaaaf5f5f5f5fafafafaffff000000000000ffff0000aaaa0000aaaaaaaa55555555
  | 0, 3 => 0xaa88aa88aa88aa88aaaaaa00aa00aa00aaaa0000aaaa0000aaaa0000000000005555555555555555ffff555500000000aaaa0000aaaaaaaaf5f5f5f500000000
  | 0, 4 => 0xffff5555ffffffffff55ff55aa00aa00f0f0f0f0f5f5f5f5ff55ff5500000000aaaaaaaaaa00aa00ffff0000ffff5555aaaaaaaaaaaaaaaaddddddddcccccccc
  | 0, 5 => 0xf5f5f5f5f5f5f5f5ffff0000ffffaaaaf0f0f0f0ffffffff5f5f5f5f55555555ffffffff55555555ff55ff55ff55ff555555555500000000aaaa000055550000
  | 0, 6 => 0xffffff55ff55ff55ffff5555555555550000ffff0000aaaaff55ff55ff00ff000000ffff00000000f5f5f5f5f0f0f0f00000ffff00005555ffff0000ffffffff
  | 0, 7 => 0xf0f0fffff0f0f0f0ffffff55ff00ff00ffff0000ff550000ffffaaaaffffaaaaaaaaffffaaaaaaaa0000aaaa00000000ffffffffaaaaaaaaf0f0f0f0aaaaaaaa
  | 0, 8 => 0xaaaa0000ffffffffffffddddccccccccaaaaaaaaffffffffaaaa0000ffff000000000000aaaaaaaaf0f0fafaf0f0fafa0f0f0f0f05050505f0f0fafaf0f0f0f0
  | 0, 9 => 0xfafa0000ffff000000aa00aa00ff00ffff00ff55ff00ff00ff00ff00ff00ff550000000055555555ffddffddffccffcc2222222233333333fafafafa00000000
  | 0, 10 => 0xffff5555ffff0000f5f5f5f5a0a0a0a00000aaaaffffffff5555ffff55555555ffffaaaaffffffffffff000055550000f0f0f0f0fafafafaffffffffff55ff55
  | 0, 11 => 0xf0f05050f0f0505a0a0aaaaa0a0a0a00f0f00000f0f0f0fffff0000aaaaaaaaffff0000f5f50000f5f5f5f5f5f5fffff0f0a0a0ffffaaaafafafafaffffffff
  | 0, 12 => 0xff00ff55ff00ff55f0f0f0f0fffffafaffffaaaa000000000a0a0a0afffffffff5f5f5f5f5f5f0f00000aaaa0000fffff5f5f5f5f5f50000ffddffddcccccccc
  | 0, 13 => 0xa0a0a0a0a0a0aaaaf0f0f5f5ffffffff555555555555000000000000ffffaaaa0a0a0a0a0f0f0f0ff0f0f0f0f0f0fafaf0f0f5f5f0f0ffffffff5555aaaa0000
  | 0, 14 => 0xffffffffffff0000aaaaaaaaa0a0a0a0fffffffff5f5f5f5f0f0fafa00000000ccccddddccccccccff55ff55ff55ff00ffffffffffff5555f0f0f0f0f0f0f5f5
  | 0, 15 => 0xffff000055555555f0f0fffff0f0fafaf0f0f5f5f0f0f5f5f0f0f5f5f0f0f0f0f0f0f0f0f0f0fffff0f0f5f500000000ffffffff0000aaaaaaaaaaaaaaaa0000
  | 1, 0 => 0xfffff0f0ffffffff0000000000005555000000000000ffff555555555555ffffffffff55ffffff55fffff5f5fffff5f5ffffffffffffaaaaaaaa0000ffff5555
  | 1, 1 => 0xffffffff00005555000055550000ffff000000000000aaaa0000555500000000ffffaaaaffff0000000055550000555500005555ffffffffaaaaaaaaaaaaffff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x30201004
  | 5, 0, 0 => 0x160302011b51a06010519503061805085031701051051606050815514060105005030613050451206010504511060105105060105040f503060e05045060105000d503060c050b50a0601050450906050807503060105045
  | 5, 0, 1 => 0x12060105105060105100f5032601050050306250510503240105235220601051051106010504516030201215160301201f5160901051e503060c05005161a01051e50306010510516090605085060105101d5060105101c5
  | 5, 0, 2 => 0x601051d045060105102850601051c04527060105045140601050b51627060508506050815075
  | 6, 0, 0 => 0x3922060105006030638052107616031701051b616373601051b6160601051b35609062f051b076000306010504516123401051b60601051b3307616120632051b606010521310761630062f05216060105191b0762e062d052107616030605212c62b032a0105296
  | 6, 0, 1 => 0x1606400521156220601052107603060e18052161630063f05216160601201d1b61a060105210b616122a2f051b6161206180521616302a01051b6162a2f051b0f61636060105216163e090105216163d2a01051b616061805210f63c06010519076160601053b3a6
  | 6, 0, 2 => 0x1612062d051b616120605210862b030601052960306250521076030618051b076163606010529616062d051b0f6162706010519616060521080f63903062505006122a0105210761636060105006160642051b15603060521410762a0105210f0762b0601051d296
  | 6, 0, 3 => 0x39110601050b616270601051b616030601214960306482d052160601051b150763006010545436160326010521603061805001b6160601052147616062f051b33616460306011b60601054544436390601050033609062d05210763903060e0500616064005213a6
  | 6, 0, 4 => 0x16034c010521603060105104b616034a01201b6030605081b07616300601051b61612340105216161206320521616060105441b606010521190761606010545196060105451d43616340105210f616063205210f603060e052107616170105211d616032a0120216
  | 6, 0, 5 => 0x64f2d05210763c0306050807616302a0105216160301051b4e616034d0105216162a2f05210f6163d2a010521616090618051b6030601054543616063f051b336060105001907616031701052161637360105216160601052135616033432051b609062f0521076
  | 6, 0, 6 => 0x65105210f076062d05214707616062d052133616062d0521196092a01051b0762b030618051b6030601050b4b616060105190b6033401051b07611062d052107616060120211d6030632051b076032a2d051b0762e0601051b07616122a2f0521650032401051b6
  | 6, 0, 7 => 0x30062d051b07616062f051b156032a2f051b07639060105001563006052108076030618052107616573401051b616570632051b616030656051b61206510521076160601051b55616060105541b603065105454361653060105196163e0301051b6520601051b076
  | 6, 0, 8 => 0x1627060105216570601051b07606010521150761a0601051b076160601051b316030618052100616062f052133616460306012161611062505216062d051d1b076030659052107616064205213a60605211d0807616030651051b6030658050807616090642051b6
  | 6, 0, 9 => 0x1603343205216162a01051b33639270601050b616034a012021630062f051b0761622170105216160605215d336160306054508639060105003a61a060105001b616300601052165c06010521076165b062f051b616093401051b616090632051b61603065a05216
  | 6, 0, 10 => 0x5003240105216160605215e336390306010510616030105214e60306050008076160601201b0f6390601051c0b616092a2f051b616220601051b6160906180521603060120210b6060105213a0761603342f051b61603060105046090601051b076062f051d1b076
  | 6, 0, 11 => 0x1603602a011b616300651052162b12060105296160605215f1561652062f051b60334010521076030632052107611060105004b616062d0521156032a2d0521076390601051d0b62e06010521076160317250521616120601201b6360601051b0762b060105290f6
  | 6, 0, 12 => 0x160306560521639030601050b62b1a0601051b616060105215561606010521546163e030105216520601052107616030625051b6060105214743616030663051b616065105211d616030605080b60601052162076092a0105210762b0306180521616030661051b6
  | 6, 0, 13 => 0x65300601052161609064205216030601050b046110601051b0762e0651052107630062d05210761657062f051b616062f0521156032a2f0521076062d052144076161a062f051b6160306051b646165734010521603060105211061609062d051b61657063205216
  | 6, 0, 14 => 0x60105471b0761612170105216570601052107603170105004b60306010510006160601051b336060105450f4361a060105210761606010521316036701052107616060105191b6162e062d0521616170105210f6030666052107616032a18051b61603060e051b6
  | 6, 0, 15 => 0x1636062f051b616680601051b6162a010521336163c06010519630062f05210761603063805216030605212c0761a06010521006162a01051b1561609062f051b63909060105006165b062f052161609340105216160906320521612060105454363903062d05006
  | 6, 1, 0 => 0x3606010521076160306051b6b616030605214161627060e0521616062505211d616060120210f616092a2f05216031701051b076160618051d1b63903062f0500616220601052161603066a052161603342f0521616030669052160906010521076062f05211d076
  | 6, 1, 1 => 0x1603066305216000306010510516032a32051b616033401201b616030632201b62a01051d1b07616060e05211c630063f052107616063f05213a6160967010521616030661052161603602a012161652062f05216302a01051b0762b030601054561612060120216
  | 6, 1, 2 => 0x60521080f076161a062f0521616522a01051b61603060e05086160306052164616032a01052361609062d052162b1a0601052161611062f051b61603066e0521616090601056d6160306250521630060105216c62b0334010529616060e05211d62b03063205296
  | 6, 1, 3 => 0x16030605216f616030605081b6060105214707603060120001b61606010521196060105001d4b616032a18052161603060e0521612062d051b07612060521080761106010521076060105001c4b6062d051b0f0761657062f052162b52060105296030601201b076
  | 6, 1, 4 => 0x160601051b3a616060105001962b570601052962e06010545436390601050035606010545190763903060e050b616572a01051b6162a0105211561609062f0521616570601201b61603067005216161a2a01051b6163401051d1b6270601051b076160632051d1b6
  | 6, 1, 5 => 0x160674052115616064f2d05216163c0306050861636062f052161603060173216166806010521616461a06011b612062f051b07616037201051b6711a0601051b6300601051b07603060105004b639031701050060601052100476062f051b0f076060105441b076
  | 6, 1, 6 => 0x16062d0521476302a01052107616030605216b62b0906010529639120601050b6160601051b62616092a01051b6162a2f051d1b616090601201b6031701052107616061805211d6390601050b0f61611062d0521616032a2d051b60601052135076162e0601051b6
  | 6, 1, 7 => 0x1603062f201b606420521150761603062f05766030601052943616032a320521616033401202161612065105216160306322021616460906011b62a0105211d0762b030601201b616362a01051b675030618051b616520601051b616065105210f61622062505216
  | 6, 1, 8 => 0x30601202107616522a010521616062d051d1b6160306590521616090601057865306010519076160605211d08616030658050862b03062f052961611062f052161630062d051b6771a0601051b6062d05213307639032a01050061630060521086062d052119076
  | 6, 1, 9 => 0x16063205211d622060105004b61630062f051b63930060105006163e1a01051b6030601202100616112a01051b6165c060105216030651051b076390306010504639270601050061603067a0521603062d054543616570601051b679060105213a6161a0601051b6
  | 6, 1, 10 => 0x160618051b0f616461a0601216160306050008612062f05210761603720105216030605450807603061805210b6711a060105216062f05210f07606010521440761603067b051b616572a01052161657060120216161a2a010521616340105211d62706010521076
  | 6, 1, 11 => 0x160601052162616092a0105216162a2f05211d6063f0521330761609060120216161206250521603067d052107603062505004b616120618051b616032a2d052161603067c05216162e06010521616360601051b6163e0901051b616062505210f60306010521046
  | 6, 1, 12 => 0x271a0601052161612060e052161603677d052161606400521336164609060121630065105210762b0306012021616362a01052167503061805216122a01051b07616060e05210f6062d052115076030601050004616111701052162a01051b0f076220601051b076
  | 6, 1, 13 => 0x161a060105216060105215507606010521540761603066605216167f0601052161630067b05216030625051b07616110601051b6162e0651052161630062d05216065105211d076771a060105216160306010510616062d052144616067e05213561603062f20216
  | 6, 1, 14 => 0x163e1a010521616112a0105216163401051b0f6160632051b0f62b0306012029603060e051b07616032a01201b616060105218061609067d05216160306011b49612060105004b616032601051b616060105471b61657060105216060105000f4b609062d051b076
  | 7, 0, 0 => 0x16062f05211b0f73906010521000f70016090601052160016062f05211d6001603067b05216163c032a01052172b16090601052171603060105216c716110601052100739120601052107716060105214707716032a0105001b71603060105214b739160317010521739060105210f07716060105211d437
  | 7, 0, 1 => 0x160601051d1b0772b1603062f052171606010545210f716030601052119700163606010521600120601051b07616300601051b0771603060105004b71612062f05211b716032a01051b2973912060105210073916030601051b72e060105210743716030601201b297000601051b0f0761630060105211b7
  | 7, 0, 2 => 0x6010521000f0777116090601051b730030601051b0771603060e05210b716060105001d1b75016032a01051b73916032a010521716030601050043777030601051b077160903062f05217030601054507437163c3006010521716060105001c1b700162a01051d1b6030601054521437161206010545217
  | 7, 0, 3 => 0x1622060105214b70016060105214763916300601052171612060105210b71603060105001b716060105210b0f71609032a01051b703060105451b077002b03060105296160601051d1b2970016030601201b62b16032a01051b7160306510521437120601052100077163c03067d05217791606010521157
  | 7, 0, 4 => 0x773006010521077001612062f051b68116030601057870039120601050063916060105001c716032a0105210070016300601051b67716090601051b70006010521330760016062f051b0f60039060105000f600060105211907603062d0521074371612062d052107716032a01052107716062d05210f077
  | 7, 0, 5 => 0x16270601052100703062d05211b07716032a2401051b700030601054543616300601052107716032a0105212971606010521440770016031701052161657030601051b7160306012021297030601050b1b077161a030601051b70016060105213561603062505214b73916060105001d72b160601051d1b7
  | 7, 0, 6 => 0x5016032a010521706010545211d0770016064205211561683032a01051b7162a0105211b0f78116030601051b700162a0105211d6163006010521007390306010545077168203062f051b73006010545210772b16030601051b706010545214407709060105211b077771603062f051b7773903060105007
  | 7, 0, 7 => 0x30601054521077001612062d052161612060105214b716060105211d2971603067b05218570016062d05210f6162e0306010521700160306012021616030601052184716060105210f4b72b16032a010521739160306010529703062f05211b07771160906010521716122a0105211b73c03062d0521077
  | 7, 0, 8 => 0x1603065105210773965030601052170306582d0521077771603062d052171612060105214370306010545210070016270601052163916120601051b73903062d05210778703062d052107700060105211507616060105210f43716030601052186739160601051b0f73903060105210b71609032a0105217
  | 7, 0, 9 => 0x3062d0521080770003062d051b0762b16060105211d7160306010588217001612062f05216030601051b074b7000306052108076391622060105217001630060105216163003062d0521777160906010521716060105211b337771603067b052170016062f05210f63903060105000b7533006010521077
  | 7, 0, 10 => 0x751603062f051b739160306250521700162a01051b0f6030601051b0743716120601051b077771603062f0521716032a240105217160601051b0f0771603062d05452170016063f0521336165703060105217001603067d0521603060105210b07700090601051b076161a030601052171609062f05211b7
  | 7, 0, 11 => 0x160601051b290f77716032a01051b72b160306010500739110601052107703060105210b2971612060105001b703062d0521000771683032a01052170003062f051b07616060105001b0f7168203062f052170016122a01051b6530306010521077650306010521077002e060105210762b1603060105217
  | 7, 0, 12 => 0x3903060105004b716060105211b157032a0105211b07700160601051b3363c030601051b0777116030601051b700062d05211d0760016030651052162b16030601052970030062d05210763911060105210071603061805211b739160601052133716120601051b2971603060105218970039030601050b6
  | 7, 0, 13 => 0x1606010521330772b16120601051b73916060105000f71603060105454b7162e06010521437160601052119077060105211d07437300601052133077001609062f051b603060105218a0772b160601051b0f73006010521190771606010521333a716030601051b857300601052107437390306010521437
  | 7, 0, 14 => 0x398b0306010500700162a0105210f616030601054543739030601051b0770016220601052160306010521780771603670105218a730060105211b0770306010521004b71606010521003378165030601052170009060105210761603060e05210073916120601050070306010521076c70306010521074b7
  | 7, 0, 15 => 0x306010500074378b03060105210773c300601052107716092a0105211b71206010545210770003062f05210763903060105001b7163c090601051b71630030601051b71603340105211b71603063205211b706010545210f0770016122a0105216030601052119077751603062f05217060105211d1b077
  | 7, 1, 0 => 0x16030601050b43716032a2f05211b7163c03062f051b7030651052107437393c030601050071612060105212971630060105218571603060105451b71606010521290f77716032a01052170039110601050061609060105218a71652060105211b70016030625052160016030618051b6391606010521157
  | 7, 1, 1 => 0x393006010521077161a060105211b71606010521153a700160601052119603060105001b0777116030601052173916090601051b72b03060105214b716090601051b157001603060e052161603062d052143716033401051b29716030632051b29700110601052107600160601051b15600032a01051b076
  | 7, 1, 2 => 0x300601051b0760003060105004b63906010521001c72b161206010521716030601050b1b7392b030601051b7030601051b2907716030601051b6d7001609062f0521639060105211d0772b16060105210f77716300601052171606010521150771603062f18051b70006010521470761657060105211b7
  | 7, 1, 3 => 0x1630060105452171665030601051b71611060105214b7160601054521447000601051d1b07603060105001b2971609060105211b716062f05211d1b73906010521001d71603062d051b077160306052108077163c03670105217160601053b213371606010521001571603062d05211b7391603062f051b7
  | 7, 1, 4 => 0x16520601051b6162e060105210773916110601051b71609060105001b72b16520601051b7163c03062d052171636060105211b71606010545211d70016092a01051b616570601051b2971627030601052173903060105210773916030601054570016033401051b60016030632051b616090601051b077
  | 7, 1, 5 => 0x1603062f05001b716030601054521716090601051b2970016032a2f051b606010521001d07709030601051b0770016030618052161627060105210b71603060105218c71603062f051b07739030601050007706010521001c0773006010521000771606010521003a7163c090601052172b030601051b077
  | 7, 1, 6 => 0x1603063205212971630062d05210772b030601051b29716060105211d0b71611060105211b7391603062d052170016570601051b6168703062d0521700032a01052107600062d05210f0761603170105214b72e030601052107700161a0601051b6163c03062f052173916030601050b716060105211c0b7
  | 7, 1, 7 => 0x60105210f074370039060105001c61603062f180521716030601051b4b700160306052108616062d05211d0771603060105218d71653300601052171603062f051b297030601052100077391609060105217160906010521157160306582d052170012062d052107616091a0601051b7160334010521297
  | 7, 1, 8 => 0x3003062d05210770006010521440760016060105213a61603060105210b70016090601051b60016062f051d1b6392b030601052170039060105001d60306010521290777703062d05210771603060105216d7120601052107437163c032a01051b72b16090601051b71603062d0521087001603062d051b6
  | 7, 1, 9 => 0x16092a010521616570601052129703062d0545210772b1603062f051b7060105211b0f07700160334010521600160306320521616090601052107716530306010521700162e0601052160016360601051b603060105210029716030601051b4371603060105781b7391603062f05217003006010521076
  | 7, 1, 10 => 0x1630062d052161609060105212970016032a2f052160903060105210778103060105210771603062f0521077162a0105211d1b72b03060105210771609060105210073916032a01051b7168b030601051b72b1652060105217160903062f051b71603062d052100781390306010500712060105211b077
  | 7, 1, 11 => 0x1630060105214372b030601052129739160306010578700165706010521600161a0601052160016036701052161603060120211b78f16030601052170016062d05211d61603062f052100716060105211d4b71603067d05218a71603060105218e73916110601050071622030601052170016110601051b6
  | 7, 1, 12 => 0x39160601052135716300601052133739160601051d1b70003065105210761603062f052129716300601052119716110601052107716091a06010521716032a01051b077
  | 8, 0, 0 => 0x16030601051b077391603060105210082b1603060105211b800168b030601052173916030601052107800001603062f052160016060105211d1b700160306010521437003916030601051b700160306010521787163c0306010521008000016090601052161603060105211b29800001603062d05216001603060105214b7163c0306010521078
  | 8, 0, 1 => 0x391603060105007001606010521001c7002b16030601051b70016060105211d0770000120601052107681391603060105218001630060105210770000060105210f0760000160601051d1b6160306010521000780016030601051b297003916060105211d781163c03060105218001603060105001b7000016032a01051b6160903060105211b8
  | 8, 0, 2 => 0x3916060105210f700160903060105217771603060105211b800811603060105217002b1603060105217001612060105211b70016060105211b0f777160306010521788000016300601052160016030601052129700030601054521077000016032a010521600300306010521077001606010521001d7001609030601051b700770306010521077
  | 8, 0, 3 => 0x771603060105210080003060105211b077163c6503060105218163003060105210787716030601052107800161206010521007001606010521000f7007716030601051b700030601052107437001612060105210770016060105210f07777391603060105218000016120601051b6000003062d05210760000160601051b0f600391612060105217
  | 8, 0, 4 => 0x1606010521156391603060105214b8001603060105452170000030601051b076001603062f05211b700390306010521007160306010521000b8001630030601052178177160306010521800390306010521077163c03060105218a8001609060105211b70016030601052185700001606010521336003c030601052107716030601054521078
  | 8, 0, 5 => 0x163c030601051b71603060105211b07839163c03060105218003916110601052171603060105210743800001603062f051b600003903060105006391603060105211b8001665030601052170000060105211d076001603062d052107700003006010521076001603060105210b7000016090601051b6163c03060105211b800030601052100077
  | 8, 0, 6 => 0x77160306010521858001603060105218a7160306010521001b80016032a0105211b7168b0306010521008
  | 9, 0, 0 => 0x3060105210767716030601052170016120601052160016060105210f60016060105211d61603060105210071603060105210770016030601051b6391603060105217163c030601052171603060105211b7
  | 10, 0, 0 => 0x1603060105216
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 60
  | 8 => 68
  | 9 => 60
  | 10 => 52
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x36faddeedb7c3f00ff423ff208aab2324aa594a59733584edf3bbdbaeff2823ffff000003fbf8cfffbfffbefccc3c3e3e0f83f00cca7b0004000410
  | 0, 1 => 0xd7dc0000ffffff335f4fffbffffef3328204831108107335f4edf3bbdfaeccd613ffefffefbffff8cfffffbdbaefffe33ffff31830c00070c9e3339f2c
  | 0, 2 => 0xf0fc03fd29ffc927fffff24148844920001cc0000ce7cf3fff8cedf7bbdbaeccd7d3f7eeff7fbbfca082414800000ff2823b7de000000cca7b120c442451
  | 0, 3 => 0x322823278cce6cb0cca08c946339208332823279c000000cca080004000000ccd610d86331830ffff8c2414884082332823279cce6cb3335f42410884482
  | 0, 4 => 0xfffe33ffffffefbff3f84ed52bbd28accc3c3ebe1f8bf07f3f8424108840823329ef2518ce5863fca08ffffc420413329ef279cce7cf3bbd8cb6b9ed69e7
  | 0, 5 => 0xccd7d3fbe3f9bf0ffca08fffff39b2cccc3c3efedfeffb7fff8f361ccc60d3fffffcd87331934ff3f84ff5afff2cbccd6109042210208cca08120c400000
  | 0, 6 => 0xfffe33fd7bffcb2ffff8c361ccc60c300d7dc0000ef7efbf3f84ff52bff28a00d7dc000021124b335f4fcf8be4fc200d7dc000031934ffca08fffff7bb6d
  | 0, 7 => 0xccd7dfe3e0f93f4bfff8cff56bff28aff2823fd7b000003fca7bfffff39f3c33ffff279cef7ef8000730000000410ffffffb7deef7efb330f0e9f33b9fac
  | 0, 8 => 0x3328236fbddeedb7fff8cb6bded69e73329ef6fbddefdf4cca08dbef400000000003278cce6cb3330f3f8f83f9ffc333c3c181301804f330f3f8f83e0fd0
  | 0, 9 => 0xff2823effd0000000c07b00ad400d75f0fe13fd08ffca2bc3f00ff423ff2490000004821108107fbf8cfffbfffbef1109cd25184a5863ffafb2014080490
  | 0, 10 => 0xfffe33ffff21020b335f4ecf0ba4f820001cf6faddefdf7335f73618cc64d3ff29efffffdefdf7fca08361cc00000ccc3c3e7ecfe7fb3fffffff5efff6db
  | 0, 11 => 0x333c301c1f01800c00073c8e0320f103328201c1f06c0b7fca08edf7b39b2cff2823fbf3000003335f4fef8ffffefcc01c3efedce7cb3ffafbfbff7fbffd
  | 0, 12 => 0xf0fe13fd08ffcb2f330f0fbfb7f9fecff29ec9052001040cca0bdbef77bb7dccd7d3fbe3f93f0800073000037bf7dccd7d3fbe321120bfbf8cb6b9ed69e7
  | 0, 13 => 0x1c32380ce7cb3335f4fbfb7fffefccd610d86321020800000dbeb739b2c33282c0c1d06c0f7330f0f8f83f9fecccd7d3e3e0ffffbffff8cedf7884082
  | 0, 14 => 0xffffffffff211248cca7bc8e4320f10fffffffbf3f9bf4f330f32010080490aaf6324aa5b5a79ff3f84ff5afff28affffffffff31934f330f0f8f83e2fc1
  | 0, 15 => 0xff2820d873108107335f7f8f83fdffeccd7d3e3e0f9bf0f335f4f8f83e4fc2ccc3c3e3e0feffb7335f42010084482fffffc9052ef7ef8cca7bc9e7000410
  | 1, 0 => 0xffebe3fffffeffb40000000000420410000000000deedb7335843618fffbeffffe33ffffffcb2fffffcfffffe6fc3ffffffffffef7ef8cca08dbef442041
  | 1, 1 => 0xfffffc905231934c0358400003ffbef0000000000ce6cb0035840000084082ff29efffff0010400358400000c60c300d6136fadffefbccca7bc9e737bf7d
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfdff39df7fc3f22ff003ff000aab276020084208000000006700071cff0103ffff000003ebfbfc080318820ffc3c3e3e0f83f03fffffc080318820
  | 0, 1 => 0xfefc0000ffffffff0f0fffffe7fdfff0103fe6339c30fff0f0c0e7300f1c000000fdff39df7ffc040ffffc0071cff0103ffff39c30fff0f0c0e7300f1c
  | 0, 2 => 0xf0fc8bfc63ffc30ffffffc08031882000fefc0000c63cf3fc040c0e700071cffc3c3e3fcf83f73fc040c080000000ff0103039c000003fffffff98fff8e3
  | 0, 3 => 0xfafeff0200c62083fff62c080318000ff0103039c000003fc040c080000000000000fc6339c30ffc040c080000000ff0103039c001c73ff0f0c080300800
  | 0, 4 => 0xff0103ffff39df7fc3f22c000318000ffc3c3ffe3f9ff0fc3f22c000318000ffffff0200c62083fc040ffffce70c3ffffff039cc63cf2aac9d8080210820
  | 0, 5 => 0xffc3c3ffe3f9ff0ffc040ffffc0071cffc3c3fffff9ff7c00f0f3f18cff0e3fffffffe63ffe38fc3f22ff18fff0c30000000000000003fc040ff98c00000
  | 0, 6 => 0xfffd8bfe63ffc30ffc040ff98ce70c300fefc0000c63cf3c3f22ff003ff00000fefc0000c62083ff0f0f8f83e0fc000fefc0000ffe38ffc040ffffce77df
  | 0, 7 => 0xffffffe3e0fe3f83fff62ff803ff000ff0103fe63000003ffffffffff18f3cffffff039cc63cf003fbf0000318820ffffff039cc63cf3ff0f0c0e7300f1c
  | 0, 8 => 0xff0103ffff39df7ffecddc080210820fffffffffffffffffc040ffffc00000000000019c001c73ffffff8f83f8ffc003c3c1c0307c08fffffff8f83f8fe0
  | 0, 9 => 0xff0103ffff0000003c0dd00ffc00ffff0fc8bfc00ffc003c3f22ff003ff0c3000000fc6339c30febfbfff803ff820554d89fdff7bdf7ffffffc080318820
  | 0, 10 => 0xff0103ffff000003ff0f0c0e0300f0000fefcfdfffffffc03fbf3f18fff8e3fffffffffffffffffc040ff98c00000ffc3c3e3fcf83f73fffffff98fff8e3
  | 0, 11 => 0x1c1f01c00ffffffc0e0318f200000001c1f01c07ffc040c0e700071cff0103ffe3000003ff0f0fff8fe7fdfffc3c3ffffc03c73fffffffffffffff
  | 0, 12 => 0xf0fc8bfc00ffc30fff0f0fffffe0fdcffffff0200c6208000f0f3f7fcff7ffffc3c3ffe3f83f0003fbf00003fffffffc3c3ffe3c02003ebfbfc080318820
  | 0, 13 => 0xffc3c30380c03c73ff0f0fffffe7fdf000000fc63000000000003f7fc0071c003c3c1c1f07c0ffff0f0f8f83e0fdcffc3c3e3e0f9ff7ffc040c0e7000000
  | 0, 14 => 0xffffffffffc62083fffffc0e0318f20ffffffffe3ffff8ffffffc080318820aab2760200842083c3f22ff18fff000ffffffffffffe38fff0f0f8f83e7fc3
  | 0, 15 => 0xff0103fe6339c30fffffff8f83f8ffcffc3c3e3e0f9ff0fff0f0f8f83e0fc0ffc3c3e3e0f9ff7fff0f0c080300800ffffff0200c63cf3fffffc0e7318820
  | 1, 0 => 0xffc3c3fffff9ff7c0000000000e70c3000000000039df7c000003f18ce77dffffd8bffffffc30fff0f0fffffe7fc3ffffffffffc63cf3fc040ffffce70c3
  | 1, 1 => 0xffffff0200ffe38c0000000000e77df0000000000001c70000000000000000ffffffffffc620800000000000e70c3000000fdff39df7ffffffc0e73fffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 62 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 62 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 144 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 144 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 144 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 144 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 8 0) :: stateWiresD n (ids >>> 8)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 8 0) :: stateWiresS n (ids >>> 8)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 10 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 38
  | 6 => 1305
  | 7 => 1976
  | 8 => 550
  | 9 => 39
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xf7ed0d09f466145fe9400a31e776916be4ed1fcce47cee60d4d8305ed4c89bc3ce2695beccd91507c9cdb51dc8d08755c5f610cbc492dcafbbbfa51bb24a66469515ad9c937d81e2850f09ba78e88ae3774272c071a1bea0652788a961e25b5260ec1a1e5f9e99675b960bb557d3603d5758610f54b10d0b4e85297b353cadcc33308c6b264306421c7d431410127b6a07fbee0d04674300
  | 6, 0 => 0xbdc80730bdb6b530bd641c80ab9643c0a9bfa600a8775170a82b4480a5702b30a28977b09ff92f609a432be095e072d0949d0890927e04f090ff5b908fc29a308ef035a08b3be6708a714d308a590b3089119390850f156076b6a8e0728ceda07024d9d06f3569b06cc847a06b7ff0406a840b7067bb9960673fb500670b57b066fa55d065dec9e06466d8b05e5318a05b52cb605a1709505810d2f0519b5a20517f9ff04f5ccde044be0f304499208040613e803ddfe9703b4fed303695e0f034278a80320d5bf031bc4b302ad0eab0266f7bc021294b40207ae4702044ec301c9fba1017fd3ad00d10f24006ac78d0059885900433d31002afec6000f7f4d
  | 6, 1 => 0x199ab1fe18f2271d185ae1601779271716ea76ee16c2660a15ea9a8f15dfd2d215765f9a156c487c151b466d14e9996b14e36c721487317c1422bef614086f87138f2578132bec18131bd71b12f4569112ead55a12c0a3821296949d128a2b2f12857d861242fa79120c963a11f61ac011acefe91164226e11436a3210e1432b10d003f710c8e6d910bbd8251075cef2103f37af101e2bfc0feca8e60fad31920f9c4c530f7b0e250f6680280f5ea1ed0f256f9e0ef87a470eb39ccc0eaedca20e9ef16b0e8ccaab0e6b1e3e0e581dad0e40923a0e3539a70dfa09a40df0c8940dd56dc40dce5bee0d5b003c0d0683510ce01dd50c8e59bc0c578e490be841ad
  | 6, 2 => 0x26030645259c0b72259669ae254368b52541f722253e0e032508cd5524c2f948247db2c5244eff792429a6872405a11623a8b09922fe8c5c229805da228393bb224689f221e67e7321b2afcb218ddbfc215ac2872104769e20f97df920d921aa209c2a4a205ad164201a7b3f1fd121321fab47c71fa49b991f601c511f5df0211f4ea9931f0b41cb1edfec0e1eda63d71ece994b1ec41a3a1eaf36221e8276931e586d1a1e4321b81ded3a391da213231d5b79221d5031561d4a39ee1d422f4b1cd06c621c5406471c4a6b1b1c3e678d1c07a01a1bd765d11b8427341b461be11b1503341b086a1c1affc0791aa8e6d41a9a75631a4bcaee1a2b50c519f32841
  | 6, 3 => 0x31238218311f250a311bcef33107949030df228d30d05bfc30c3734830bf5dbd30688ded303ae3bc301f720b2fd5cce62fd598a62f5667ac2f3ddc112f08f2262eb0bc6c2e6aca8a2da5484a2d91cead2d89a10d2d6297c82d46e8002c7e1bb82bfaa2d22ba9181b2b694f542b4fd7bb2b48cf422affde792ae9f95c2aca51292aa860ef2a6115a22a20344f2a0ffc612a0116ff29c886fd2981135b296b177b295baf5528ebeb2e28d9225128a847bc2873d73b28345cfc280ab57027f5688927e98ef927ca99c027c602f627a07b212787d25e2747e85b272ba4ae271d49c126ff1a2626dfb19f26d69aa32699cf102692cb87268e3c50264eb8c2263c6b44
  | 6, 4 => 0x3c1f93b93b71ee7d3b5c7c8a3b40ccc73b2fad5a3b1edc8d3abc37383ab95eb33a9b4d9f3a98cf433a93278b3a6f5c953a36cad539dd41f939c4ea2239c11df7396266cc394f9def394dcce83942843d392f1922392c23e73916a58938ea52d9389093ea3874d8c93868e1d2382a07eb37c3ae9437c0834f37b428453795ded7378eaa333768cc06375222dc3726923b3702e51236f282ec3647b10c3612871035b847f6359f1961358fddee3551bbf735453f36353974e6351c8c7934c57b1734bd92e3349c66c4349c57bb344e46473445ac7833c8e16233819ae432b9d01932a9bb1c32a3a44e32a1da2c3247f15731f64f9231b24bde3197019a3173bc37
  | 6, 5 => 0x488e81e4480ebcf047bb02be47991284479899714715b65f46e79ea746d5cc5c46c277c246aa9f1c4690256246894df5468347e8467cbd0f466a228c463e110745dc9cc345a9208a456488d045422dde4540702744e7cc1144a8695e447ce35543d6b92f43ca7d5743c241b543b295d843a4ce57436825b343578b3e4357266d4281398b4252e13e4228c77c41ff874641f7d50e41f1b7be41ecac5e41db520441b3aadd41896c3e41559e2b4112f0cc40b7288d4095eda94021bd003ffcf3ce3fcb38823faa08263f93dd3d3f7a954a3f64f1b93f373c643f25fd303ee6274f3e6a3ca63e51fe3b3e2925e83d7b1e3a3d61a70d3d3ba84a3c9d36163c2adac8
  | 6, 6 => 0x5447410254417a9c542a3bbc541d3785541772df53d84dea5368f10553687a105327df87530c10815304538452cb6ee652900b02528638e95282b6e1525b9a4f5251cda2523d6ab45214eb31518d0950512da42b5119dea350f1a64150ea6af550d4ba3c506808a74fa1e1334f67f7154f1a90f34f0426b94ee701274ed25b374e5ff6824e3b60b84e226b744e0028954dcfd4224d2492844d1023a04ccc2c8a4cc9953f4ca3ef494c8ed9524c4dbe254c42c72c4c2bdac54c2a5e014c25a70a4b9521f04a3425db4a026ac849fdc97049db18c449cba35549ae1850498172464979bf21496814764965b7b04949b26f491250bb48e4e84348e063b14899c9b0
  | 6, 7 => 0x60e5725960e1e6a36089194e6078dce65ff875235f458ed55ed2a7a35ecc03995eb86fcc5e8c49bb5e639d085e0d94dc5dfb4d2f5df820a75dd7767a5dac60e55d82f0b55d33daa75d3318d95d17ebb95c9c22a85c64fbb55c5d75985c5a1f815c0e9e475b9ce1395b8e1bb45b79344a5b5dc2995b17efbc5ad414f15ad074625a67d0695a509c0b5a4742b45a11148a5a01446a59cad44e5936525359227d7858d2465358d1e7d158aab12658a0e856588e54645885388e5849c84f57f8286e5746aaaa5738f3605738c89656cdd28f5685cbb7562849ea55fba6e955ed8aed55cc53fd55be171055b8a97c555e84dd553f678d5506d78b54c2aee554709659
  | 6, 8 => 0x6ada646f6aa342476a8b03dc6a8790286a7fafb36a758cf26a2477dd69ef6c3769c5621769c4211269a81f6a6996c60069904ec96974d5c66931600b6930cedc684733c46833b79367ba0ea267b8600567b44d5967af443467a5972867692b56676820696754c38c67404c1266b1aeaf66771a92666dfde865d71fd165cc907565bb936065b1c191656ee7d0655a7f5b6528d259651f9149651e6d1a64ff6e8564da9d6264a0b75a648dee7d646a747564688049644ec98863cee47863b32957638f6e1f6379ff8a635904d263515b98631b74506311e79a62fed3dd629e7c65628233676243a8c1620d67076203dae161f6a51161b7cbd16150fbae60f69884
  | 6, 9 => 0x7b6a03877b4b54ee7b1c1e097ad7794e7ab6d2f37a5268717a08feae79e9aa4579cf110c79afa97079a7b43a797884e7793fd6d1791547287892cf8978819055785a402e784e742e779c93107701c61f7699cea8760a6ea875e0e0e375ca8ce475982c3d758e91117519695274ec68de74b80faf748a41d7747902a374297a2b7403378173624eea72ef6dca7225ef3572141cea720c87e571ce75f0711aed5170adb601707ec0b5704c9731703e671d703b57fd70261c9f6fca799d6fab97646f2dc9df6f1509bd6ef5db166eebe6e26eda7ad56ecbce456e2a442b6e0cc3ed6df7f9e96dce3ec56d94e3cd6ca5284f6bfd6d516bd43e376b3a40b66b11a1c9
  | 6, 10 => 0x894be56a88e4290e88563c47884c4af98837755787ebd49387d517c587a34c438719ab0186e96e4086db31c78694bfbf868025a9864fdb1d860bdd1a8604fe9385a620f7858eec99857d1c728534d079852ef1ec84fccbd184d9857284ad754a8479b31f844bebf784437937843147e384231a2f840ea2b583cc0418837725b1835640ad827797f782763cb581c41c45818ebf0a8178f5c381664628814f300981009adc80f3b82480a7c6db804a9fa57f839d647f499e817e9c034c7e4a610f7e44ba637df469fd7dd623ee7dce5b907d8f1ee77d7d81777d7ba8437d47851d7d1dd4da7ce14aa27cc5792f7c4e98a07c0b1e217be851097bd215027bbf6ef3
  | 6, 11 => 0x9707f40a9678914496053d6d95c9546a95be004195bd31509550011095183b7a94f8745e94803965942fa81693e1187193ac2f3093858452937af0cb92f85f3092f6b09392e3e7b692b7b02b92a4c2c1923fef8691ef716191a7ed71915d5c4e90f3e91690efe6ac90e9d1f890ad385e905de1d7902569ae8ffff0c48ffa833e8fa3a17e8f826f4b8f1e70e48f00c6de8e6ae59b8e685ed68e059a858df61c6b8d7179de8d4bb7958cb23c068caed9398c5ecca78c23c2e78c2037318bede1128bd191588bc1d08c8bb72d748b9299a78b65f6d88b2d4e918af21be18ac8e40f8abef05a8aaa0fd38aa13e2d8a83df638a3126488a0383b389be1bb68987a77d
  | 6, 12 => 0xa1cb2045a1ca3707a1808fc1a148bf36a113f32aa108dd72a1012a4da0d67ccba0cce19fa0ca1f21a0c0f231a09bdf37a067d746a059dc559fc892659fc65eaa9fa5444c9f8ae0a09f77427c9f4f6d879f2c21d19ee9cb739ec7db399eadc7499ea09f789e69a7589e671a679e3881fb9e2dbe589e08aa719dc4136e9d0b65789ceb01449ce8f44d9cdd57e49c9351859c82001a9c7721939c7707759c224ca49b9804bb9b8382b89aef2d539a974ea99a7fd07c9a5d758a9a2a37709a18cb639a0a1ed39988eb5d994b147b990c9b6e9909a80098e2739298dd896198d9029e98bfb8c7983c068397ca9a6f97a784889785299697431a069742b57c970ca1b3
  | 6, 13 => 0xad6e61b2ad4eff52acf145b3acd99b96accd0f98ac9ab39cac3eeb6aac22f1a5ac1389f2ab591127ab15420bab08d299aad3f128aa280e3baa1e81f6aa0a0d3ca9ddf691a9da53daa9a9a61fa932ba8ba914747ca90f5829a9072a89a8e9ea14a8d175fda8bbd205a8b9f8d1a8477a07a83086a5a81f9b30a7fba534a7e6b692a7b64ffea79a5a4ba726a197a7106590a705aa9da6fdbf81a65a6e97a63adfd7a635264fa615c9dca5f44712a5474f3ca5363430a51ea0cea50e6a9ea4fe9cd7a4d938d1a47e275fa43eec55a3d12017a38d8ae2a35cda5ba34fd1cea34690bea2f25925a2dae39ea2d74422a2d068eba26173e1a25d3b1ba1e95feea1d81f36
  | 6, 14 => 0xbaa8c83fba94fd94ba744244ba218fe5ba17c9c5ba035a00b9e892e0b9a93629b9a6af64b98347cab947f19bb9346cf9b931c328b91edd48b8fe78c3b8f3c6f7b8df3089b8ba750fb8b7cc83b8508f19b83fb890b8041168b7f08c94b7e0a79cb79d1d35b75e463eb73c469db72c31a0b6f8fb28b6f0e79db6d0ea35b6ccfa01b6a44766b66b1d99b600ba05b5facc4eb5619911b552d280b546e47bb541d441b4c00db9b4a9ad63b4942f05b48eda9db3a79167b38b68aab38a9b87b3286e11b3136853b2cfac58b2806e8eb2419be3b227beceb1409abfb0cf4573b06d427aafec467aafebc5d8afa291c4af81c9c5ae146348aded8dffade6d926ad77ae59
  | 6, 15 => 0xc80d889cc80c62cec7eba564c7ea9c37c7c050a8c7a33086c762aa1dc729e631c71d2860c7084d04c703b00fc6fec1cdc6c1d346c6742e42c5d814afc5d59f37c5956750c5399f11c5207457c4e3412cc47f6a52c44daf06c417532cc3a5fa49c3689dd3c2d474bfc126aa06c125c4ecc0cc49c0c066feaac0456a9ac036c4ecc0190d62c00c39dfbffffec1bff46501bfbe89f3bf5d1365bf5442abbf159e0fbeea7fbebecb6112bebbd1dabeb94159be8adee6bde4dd50bdbad0b6bd6a35dabce63dffbcc0ded4bc5b93bebc4f20cebc462518bc2e373abc282286bbeb428abbcb28b4bb74f970bb50dab7bb38d3ccbb1166b9bae1f20cbac80dbdbab4c5e0
  | 6, 16 => 0xd44f714dd3c751cbd38c388bd385ca95d2f4a08cd2f16b9ad2d87002d2524aa6d2391c86d1fa1423d1e0c0dbd19c408ad18e0737d187d1b8d17e368cd151b725d149dd79d12665cdd03e97cad01b9876d0191fa6d0179874cfc4ca7ecf88d76fcf7f965fcf7d3ce3cf60d092cf0874e7cefa53e1cee6038ccecbdb70ce8e225cce84e14cce4e19d9ce308ed4ce16e103ce1594b0cdcd3bb5cd9fc46fcd9f4901cd917726cd684c0fcd154f06ccba9725cc97681fcc5243b8cc3f7adbcc1b0ff5cc0055e6cbb9a335cb982ce3cb8a8ddccb5842e0cb2d15a0cb04af38caff3393cae5d490ca5f1347ca4fe4b3c9c4a462c96a4295c85b5245c849b606c83a010c
  | 6, 17 => 0xe32ccdb0e31ef82ae30ec03fe2e6138ce29c96cce27a972be20b4a8fe1edb90fe1c832c3e1c56b03e13f0a93e0dfec1ce09d1ac5e097f13ae097951ce0853509dfe7fdf1df9693f8df7b13aedf4c6df4deea46edded907b9ded29a59dec9b938de83baeede66be9fde65e230de167681ddef91daddb00e69dda4f3fcdd35554ddceedaaedc742200dc488e5ddc01097adbc3fd0fdb504913db3d6908db3264eddb2a9708db1f9c10daba50fada3b2000d929ea61d92529b4d90b417ad9007a31d8c3f120d8acb240d819ac24d7e28531d76f4521d76ebe1dd70ba530d7097307d7052d65d69761b5d6957938d6519e6dd5b01aafd5665ec9d504eca3d44fcfcf
  | 6, 18 => 0xef5cdaf3ef0d7a60eed64d3deea6ee61ee71e2bbee6f069bee12c54ded379992ece0d81fecd79d0decbf09fbec5dfd28ec3ad689ec36c3ddec2b3f7dec0a9a4eebdce7faebca20adebb80b69eb6d6717eb3d5fd8ea929339ea85bdc1ea343815e9dbd2e5e985b134e928f3b2e9232ddee8eaf6cde8ca1ef9e8878dd3e87b3f71e850d4eae822b1cbe7ff2f62e7ec6d60e7dd868de7b60603e79dead4e781ee6ae758440fe6ebbd30e6b7ca32e6527f1ce64fb747e6082f93e60519a4e5f646c1e5f3166ee5e0ea31e57d8797e5377e64e526e36ee525a8e6e49db6f7e43cc951e4321785e4282f9ae3f8c59de3f61d11e3754c3ee3708c14e3551e27e33ae650
  | 6, 19 => 0xfabde6edfa869987fa524e83fa38a46ffa03a694f9e8df0df9a0fdbff99f6f50f9393ff2f8f8ffbcf8dd998ff8c75088f885ae05f87ac576f7c03bcef7969ffbf788a79df7560a7bf71c6b06f704a79af6607763f624251ef61c71f9f5e0b8fff5cff1edf5b726e3f59d63d5f598700df55b60c6f4bb5516f4a89323f492d0a4f466145ff42e0de8f42c5ba6f4105905f3d7c9aaf3d56555f3735ceaf370e594f358f555f34bd92af3442605f329f5f2f31a1c8cf2dedaeff27a706df26836bff23d125bf2175a51f1f45cf1f1ae9931f19c1916f1298bf2f115b5b9f109580ff10016fff05ec4e5f018b816f007cb53effe6568efca198eef6acf38ef6a9646
  | 6, 20 => 0xfff239c3ffcc4fdcffc97573ffc21017fed1abd3feca8919fec4edcbfe6c20c9fe661fc1fe2fbc28fe20bd94fdfafb6bfd3864b1fd018d6efce583e7fcc62246fcbc871afc9007b3fc4981d0fc1db866fbeca1d7fb7ce858fb577034fb4febc2faee7e76
  | 7, 0 => 0x781522d076b6a8e075792e8073f5a08073325e006dced4306d7851e06d1977a0687df06068118f1067b1f67065b88aa064820340636007b0631ce370620bd3c060c32230609d93005e72f7305df5b2805d92bc005810d2f0577996005674b480560aa7204fa9f7d04fa6d9d04cdd4b004c986460471d68704715e160458ae070455404a043d33b904378c0404196d86040313b203eaa8bf03e863b503afd08103ad58cf034f05360320d5bf02f9226f02f6d6ac02788b3f0265ec62025e557e0245bf83023e5ece0221091901ce877d01afdc76019b811a015f4010012d7bd20122b78c00f211cb00eb207000c0f89400781b26002afec6002a2f3f00284ad2
  | 7, 1 => 0xf232de10ef87a470ee9a55c0ed7bfa40eb39ccc0e75599c0e61175a0e1930460e0866650dd2cc140dd0f89d0db4d9920d6a41550d5447930d4b6ee40d48e4a00d215dfe0ccafe550cbb9b490c9338bf0c9328990c4d96010c11c00d0bdb6b530ba8a9e60ba138d10b9899110b0e6bee0b0ddcf50aee50f20a9cd3050a9a14fe0a7bfb9f0a6f545e0a51d1c70a28977b0a2632930a201aaa0a14bfd50a0dfbfc0a0b71d40a0328840a01adfb09c8d28f09baeccb09a9e36e099aa7e709980d660993718c097a53e00933d49e08f9093008c73dae08c04d1d089658ad0895d519087d4564087a64390875ae1008485be90835910107cb8134079dc0ad0783c94e
  | 7, 2 => 0x186b5e8c18667dc9185ae1601841fcd2181b6ec817f4ab0f17dc6b6817c0a16117a447ba17985798177fd37d17729a95176844eb173b2ce51708713b16b0e2381682538b165a2db3165680a21635ced615c5698315c55c54158342ca156013121540caa615303b8814e168cb14ac3834149a4ea114798f50145b12dd1429475b13b98fff138bc72e1382f6bb1357233a1314ec0512f53f0412e04d5612c03ef81290e850128b84bd12839db912354ac21231c29f11f61ac01182c6e9115e91051157991f114d5ad8110eb72b10f9c29310f945ef10c7913810931f54108dfb00101cf3100fb89c5c0fa403fd0f8878f70f7a32620f5e8c8c0f52f7e70f2e5edc
  | 7, 3 => 0x1fc1b3651facd7a31f99a97f1f904b671f8c9a121f64e52f1f4ea9931f4574cb1f0cbac91edbc3051ed7802a1eceb30c1ec41a3a1e82e74f1e0902fe1df8bf6f1de0bcf31da3b7e81d7fe65b1d7a68e61d64beba1d1a31a91d173a331ce26c131cdbe3ae1cc681a61cc648b21cbc6c011caa182c1c9e78d61c933acc1c6d5f9f1c54452b1c5406471c47a89d1c0dc0af1c0377111bf4d3fb1bd765d11bc92f131b9b06e31b461be11b1184651af585161accf7031ac426e21a76b50e1a5ed89d1a4bcaee1a0a201f1a0397ba19ed676819cbcff719a60036196c97d4196926bf1968ee0f1964b2f519570811191c880719051c8118f4153718828941186b8f5c
  | 7, 4 => 0x279325f427827f7c2773e48626e2372a26ac4a742646785a262b00a12614485f25f5829225b7f02025a95f1225a71505259da416258f05e12571cc682561caf52536770425272f9b252529f324fd744124df9f9524c540d424bc32c9245ebf07243fc645243a18c0242a74e02405f5cc23e95a4623df2d0123d6a2e0238996f222fac33322b0f35f22afc1f52299ff59227475ac22670883225f9e29225abb94221bd38f21ecf4e021883b5721677a512161cccc214d3e85214ac199213b8299212934402104769e20f3c54720edd6ff20e5768320cb0c8a20b45b6820b14afe206d00e3204cfb9c201e3d921ffef4951fea4f221fe31a881fcef5c61fc35d53
  | 7, 5 => 0x2ecf95bd2ea6e4492e8d55c42e8028782e5a15412e35273a2e2364a82e1add622e160d0c2de5036e2dd5e4112da5484a2d9502332d7eac952d7caf5c2cf191502ce519742cd9d1a82cd43f8d2cc4464b2cbe243b2ca651be2ca5acfa2c6bcc602c13df762c06a9392be9b75c2be2ae532bd221472ba9181b2b88a3632b811fed2b6d142c2b694f542b687fcd2b433da72b18b8892b070f5f2afbe5a92ada82fe2aca669f2abf74ef2aa950482a71985b2a5af2ea2a4fab1e2a42f5712a33499429f7564d29f45a9a29ebfa57297421aa290449ee28ebeb2e28e07b2128de2a9828cdce86289694e728668bff2853d837284a95c8284583ac2841347c282ec36b
  | 7, 6 => 0x3709d18b368a398236817d76367e8cd63601d83035ddd68935b7831a35955341358f846f3584da7535835b81354c0f9d353ffe893532e67c352654443508848335075c923502d30834d1c21a34cc7b8334bbfd9234b3dda73491b9973487b4ef34715073346824cf3465f32b3446887b340c055d33e01fa233dabc4a335e31183331e99a3326806b32b9d01932b6afdd32ac8e8132a9bb1c3295e376328aacd0325ebc0c324b5796322dd4a8322a4df631f3ad7631ca8802316e3c87312ec45731177c4e3107d3ae3102705630fab30230e37c8130dccd3f30c9794130ae3005306db3a430341d6c2ff7ac792f8e91a42f8670182f5df3d92f08f2262eee210f
  | 7, 7 => 0x3ed3f7bd3e99e0463e51fe3b3e1c72803e1624123e1352903dd0bcdb3dcc107a3dc87bbd3dc1ee473db3cd263d739b503d6b71c53d5db2783d4d12c53cf600ea3ceaa2313c9ce1933c1f93b93bfa67973bdd30063b7d883d3b6818b73b41294f3b27d3a13b0326b43b02a7df3af510bc3aefec363aea12e13ada9ce13ac40a993a9deb413a720e8b3a48ea8e3a46f6ad3a36cad53a09fe3e39f7320a39f5ae2a39f42c1539dbb15d399389d4397ee2c8397ac58c39752ad4396266cc39385a323918d83838acdaf938aaebca389b03763893beba384ac5ae38367f47382ce5f43805db1037ccaa4a3795ded737904b5c376f6246376f1ca1376a058b371be021
  | 7, 8 => 0x47d40c84479899714794c8ff476d8085474c113d46d9577146d5cc5c46a5aa934697f60b46961e3b469151e14641aced461702c44605170145f4fb8345dc9cc345d1619045b5059c459d7cb6452d3667450fbe90450d58f644f42c3644e7cc1144bf311f448280fb443331984430510f43f8662a43ed625843cb05f943bdd24743b78a8843844783436960f943546aa6434d0023431abbf64304525d42f9159c42cf8889426f3ddc425715cb421be042417604ab41712ea04169412941633bce4132cf254103ace240fdf0b840f552d240eb9e8440b04b7940aa990a3ff31e083fc6f07c3f96f1e83f7518323f6527fd3f610f843f36e8fe3ee7f8093ee60e73
  | 7, 9 => 0x4f2bb9314f09552f4f0945814eea42664eca42324ec7e7804ebdb7684e7a19874e54edce4e3913c14e31041e4e2ff7f04e2f8c764defa2b84deb64974db6a6024db11d064d9deeb74d97cfe44d92e82d4d84da804d7c1ea04d24cf014d121f5c4cde4bde4cc68be54cc3be474c8b8f134c8912274c3ee3be4c36b62c4c2c35264bef9b8c4b9521f04b92e1064b5abdb94b5a26174afd1fdb4afcfe734af0969b4aee95694ae934054ade5a0e4aa208154a77dd5d4a4b0b574a1749a94a058ddf4a04c6984a026ac849ae1850498f53d6498aeb90496ae10d4947538c490997204899c9b0488d51904860daab48558ac14853a48d4833548e48240f18480d16eb
  | 7, 10 => 0x59b750da59b076b3598d1e33592353fc58b4e6fe588e54645874c9ef580aba2257db40a85794d92c578258d0572807ea571c26315710d06856e255e956c051df56b4d23f5675c4ce563dff3856305bee561dc4fa5618d38c56155306560989cd55e7a0d655e0a8aa55d9162255cc53fd5539a68b550243ad54f23209542a3bbc53d8282e53cd319353c3388e5396906b5365b344534bec195339a9a552d1768252bf5a8352b7c42d52996d6752856c845271f78f5270ec6c526d371c52357186522087b85214eb3151556532510843e451031a8650fcb6f250f4e59f50eaed9850e7afa050da5c005073a025503e3f224fb213c74f968dac4f5d25924f5a6fd7
  | 7, 11 => 0x5f9f75fc5f6459b65f6310e05f3975ba5f1e70305f1383455f105a035f0fe0325ef57da95ef2d5ba5edd0b6a5ed1d7c75eb355125e9c81a65e88f3ec5e639d085e2ba52c5df820a75df5006b5dcc475b5d995c535d95abe55d90f5bc5d89a8245d6c25365d6096ec5d3a39e55d08d8905d05c6aa5cb2738c5cb20cc55ca0a62b5c79e38a5c6d14e55c5656585c46243c5c4617e25be7e2d45bdb091e5bcb68945bab6f9c5b8a7ede5b86f3285b4d15e35b35fd075b141d745add230d5acce2325abd5ff15ab8a9c85aa8ca4b5a910ab55a656b815a55be6c5a5206195a4742b45a39c8685a18df405a06035559e91c5c59e37c0159d9e0d559cb464e59be7906
  | 7, 12 => 0x690f0d6968c3f13e6895d632688135c067f8d46e67dbbb9d67db86a467d0bec567b8600567a89e0f677a2ef0677670876739e71166c18c7966650b9c66484149664177426637744d66150a3f655258d665033ab064a0b75a64857a94646a7475640df6756404482963e93c5863d803d463cee47863cd2b80639e889663965c286394ee456374cfd5636b3682633cbe4b633477f262ef299f62ec404962e9c1c962d0213e62b4f35b62ad6d2f629e55bc6286965a623ca5aa622d530961bfce04618c4b076185b90f6150d79e611c271760f6988460995c9c605c2bfe60566de5603fd012602bde886013f455600d094a5ff7d54a5fef18d95fc49dce5fafa101
  | 7, 13 => 0x706728aa7060cb4f703930d670261c9f6ffd81ad6fc727d96fc2e2136f7b6ca96f6ea19d6f4a377d6f2bb2e66f1afbf36f1509bd6f0092436ef0e6666eec8df16ee717a36edf7c9c6eda19446ed1db9d6ec298116e8e79a16e66f0826dbdca856db48a826daf0a4c6dad8e6a6d8d14aa6d05ba946cfba4ef6cefd97f6cd890556cb455396ca18c5c6c873f416c7da07b6c2278c76c0ecbaf6c0241676c00fa7c6b8641e36b5216e16b20fdaa6b0c8cd76afb3f026af75d956ae858b46ad963c86ad22dcb6acfe7bd6aa9d6126a85ebef6a758cf26a41c1ec6a2477dd6a13ecfc6a0b08e569d77ab669b46fdc69a3ebe369904ec96986998d697f875a69548d24
  | 7, 14 => 0x796f8bd67937c4ba78d8d13c789e7b0c787b3073786dfc597862d68978228dfc77e54d0f77b0dc8e77ad50d87799289e77816314776a2b5376fe0e0e76ed0d9476e6e41a76d1319476bbf7e376883f0f767cc2da763b70697631c5f1761777c475f5621175f001ec75d6d46375b62deb756bfef4755c3d4f7539853e74fb6bb774a9319b74730a65744d33b17440dbf1743129e873e4e35673952bdb73603d677352c52f733dc54a73125d1272f65dc372df806372d87a3472a64171729b2e077299f4827261394a721819fb71ece1b871ebea7c71afb55271686d2e711aed5170f3945670e8ab9670e5328170bb007b70ac39d17084376f706c3739706b86f5
  | 7, 15 => 0x82d329ba82c9e5be82c16af282b0af5c8278fa6582771924826c495f8267bbf18220a677820cd8fc819b4b0881957b358189bb9f8162bb068153a394814109e78122b56f80f522dc80f4128580ed68f380de33ee80c6784c80bb9d718073565a806fcaa47ff389307fda735e7fd637837f68fc7a7f68323b7f5e3d1d7f5b88137f348d087f2ae24b7f129df97f04fd857f01891c7e9e811e7e994e2f7e151cff7debcb257daf3cfa7d4c10f97d4334927d30ca3e7ce9ca387c8756477c85f1297c2e85b57c2b1bae7beafb7e7bac4d1a7b8e05407b594b057b46484d7b235cc07b214db87b147ccb7a822e5f7a42774779e7095579d5350479cb08c279bb6d63
  | 7, 16 => 0x8b59fba28b2d69678af91e358addff2e8addc68a8a5549208a22a43e8a1656d289dea0d689dd480289d2c2c289c7447a89b463c2899d86de896e521089469bc488faaf9088d9522788c3bb4f88b602fc8898b694885da751884d31468827582c8820d24187b080f387a34c438794a6e687693cd5874b35dd874a584a873d6cca8720a765870c485c86e9c02a86453eb9861b739b86179e7a8604fe9385cf5b4385a620f785940efa859249518588fb508574e55285721f6a854f6518854695808521cc8f84f3169584ad754a84a52c19846faa3f846eb8568444c72a8413e229840a61a283facee083b377ea839f310e837122888369a809834c23248342a82b
  | 7, 17 => 0x9466b5f39442dd5f940012bd93e8e80893d56e6b93d426c093a637869340ec7093384e8a931a0c2b92f6b09392ed94c292e5ce6792c2d20f924574ec923619c0922ca51291ecb7d991b813ea917a50eb9115af43910e8f9a90e9d1f890be54229099b6c29098cfe990943691906722e7905c70fb90525c3d904ed087903256f68fb451208fa6d0d78f2f8aec8f2545ea8ef1cae28ecc8e8d8eaed1808e99f7f88e9072808e7854128e685ed68e6302838e5dd6d28e5910f58e3d634f8dc083f58db64b228d9ceb668d8425078d5db1a78ce8d8cf8ce1abea8cd297818ccad26d8ca17e4a8c4cf9f68c13567c8c03c8b18be403908bd6858c8b90331e8b6a2f16
  | 7, 18 => 0x9b1a9d6d9b1514779b0132a19ab9bd379ab8455a9a8cd2709a6b6b2f9a56f3b59a43ff869a1ec7f19a1dcd2a9a05b94e99a27bc699712b2e995421089908aa0498fd6fd798f5fe4c98ed5ada98e6199298cdbad2989f8f2f989a8eb09897bb25989508df9836ef269827a1a897d96b0b97d1cea797bbf1099781008d97725d77973444a396d72ef9967e837a96730e92964ecda7964c72dd96444fef9635ae2396305e1096288f3d9619386496109a7e960e384b95feb81b95d6492b95c9546a95c7433b95c5e0b69553881e954d6df6954c91e4954a07bc950e65b494e8795694e625dd94cc010994a18e23949a118394905fde948c7b2d946fb099946f1f6a
  | 7, 19 => 0xa270082aa26fa34ca2633377a241a4fda24016ada22b5e22a227a957a22534a8a206207aa1d908d0a1d18e73a1bb1368a1b636a0a18ed7a9a1605bd4a1477cd2a135799ca12c51eaa115b150a1146739a113f32aa0dc82a6a0cce19fa0c8d7dba0a226f3a09a8ddda09a7092a02770489fc892659fbd4fc19fa6068a9f7f2c7f9f67cab99f487e6f9eef0f369ed37c699ecf8c939e7c15d89e6f30de9e33d4ec9e2dbe589deb9d439dd97e959dcf7e389daa7bcd9d7c50a79d78660b9d6e62f09d6407ef9d49131f9d23c4389d17f9e89d14bd429d0b65789cee05e09ce503cd9c8ac0209c82001a9c8088b19b8ae7bf9b7781649b2dce579b2a611f9b268e79
  | 7, 20 => 0xadd02eaaadcd7a96adb48d43adaa99edad818e10ad466984ad430dd2ad385282acebc603acd64ebbacd4081baca10b94ac99586fac8550d0ac340d59ac203c81aba90259ab4ba39aab49c28aab2ec0f8aaf7e2b6aaf36980aa61b361aa246dc5aa1506e5aa0d79b5a9ed8289a9c34916a9922fdfa9892bd5a9801ee4a967f140a9621619a922bafea90f5829a87357a6a85c2568a82b7fa7a82101fba81520e7a76cd643a7352dc1a73369e3a726a197a7070867a6bc5e71a6964205a64b6ca4a61fe198a5eb6125a5c927e6a571e416a5669223a52559e3a51a2d4ca4addc64a45397b6a44b4e85a3edd501a3e4157ba3d12017a3a86329a3a12717a2dae39e
  | 7, 21 => 0xb48b7ad9b48821f4b484ec52b47e588cb4438117b4188cf2b417a2b5b4122ae2b40e1d66b3f85316b3f5375cb3ddc184b3da3498b3cae623b35f22cfb3520c41b3136853b2ecebc2b2e78f07b2e2d239b2d6c33fb299699db28e60ebb27bde98b27bbd58b26c8bf7b24eecedb227beceb1fc1652b1cb83f5b1a60c98b1678ff8b140e034b135d172b1350c96b1200722b100e4fdb0a5c68ab094df54b0860dffb084e60eb06d427ab06524d7b05b9922b03b1c5fb038e238b00f4313b0053e6bb0039671afc411f7afa392a4af81c9c5af7e5c2daf78aea8af1c4458aedd819caedd696eaeaa630bae92e621ae8912e2ae619d0aae448bcfaddc392fadd89541
  | 7, 22 => 0xbc4e049dbc1d1430bc1a4499bbecc5edbbe6e79bbbc57ad1bbb4f983bbb44349bbabd414bb52bbf9bb31e145bb1166b9bae2b179bac524ddba6ddb7aba4714d6b9f8020cb9ca7d3ab9bd2aa8b9a8cac8b9a6af64b985498cb94ef207b93a9098b8ea9b53b8d02b43b8cbcec9b8b9d042b8b4c543b881a6f5b87a7005b86683b3b838ffe7b7a8f6efb79d1d35b777f113b77698a3b75ab982b74adae2b72f4b60b72bfc32b6e5a233b6e2d1dcb6a525bcb691c8dfb691c51ab6877a37b67d5165b6679c5db645a547b6376ec3b62d6e66b5f29549b5e1844eb5ba85f3b5789ee9b571b591b554a760b541d441b4fc6c44b4f2b450b4f02a28b4aca29eb48e9bc2
  | 7, 23 => 0xc3566e41c3453c22c33c1f16c29ee904c281bd36c2652823c25752e9c24e86fec24af241c23643aac22b236ac200d164c1ff52e4c1fdb18ec1fd94bec1cef2b6c1bcd408c1b2d3abc1b1df49c16eae9ec14d8895c1438dfbc11c4228c114d755c11499b9c10593c9c0e33891c0c3705dc091d8acc08bbe84c062bd7dc019e591c00a5197bfc580dcbfb0bb14bf851e63bf785d50bf5442abbf3fcb31bf265091bf1f539ebf195232bf1361a9bef4850fbee48814bed1f422becdb28fbeb94159be43f634be01229dbdfcbc5bbdd9f758bd9d51f4bd75a0a4bd6af5a0bd5f69aebd55ac4fbd310699bd17c943bd16353ebccd3c32bca58debbc95769cbc885194
  | 7, 24 => 0xcc5243b8cc32a41fcc2cde3dcc2a346ccc2a050dcc234311cbb2878ecba1d31acb9f0c58cb982ce3cb87cac1cb6df321caf06c9ccae45718cacf2217cabe2c2bcab6d1cbca997948ca24a2e4c9f3d846c9cdd9bac9c45eccc9ad15f2c92b40e1c928a34fc91071a9c90c165fc90263fcc900de10c8e85d97c8e2cba9c8b07387c849b606c82744dbc7ec89c6c7db9be1c7c72467c7c09c02c7c050a8c7be95a8c7a6738ac7642874c73361a7c6d98c4fc664df07c5d82793c5cb22fec5b1af57c5b19f3fc532c1fdc4ebc643c4c73bebc45b15b3c446fa92c43bc065c41bd9efc417532cc40c0b60c3ed2349c3dddfbdc3d7e6b2c3b607f6c398bfefc38aa067
  | 7, 25 => 0xd5485dcad534da56d4f171c4d4e5f105d44ab61bd4283aa2d40806fed3cbe778d3b61efcd3b286dad3a8e0f7d39ff413d39eec29d398ba62d3370e3dd300a3e0d2f50777d2e4209ed2cb916dd2b65212d24c11ead24558f5d21a4668d1f34e4ad1e84d7ad1d4b423d18042d5d1793065d160c262d10ff778d0b92cb0d0a94cecd032c21ed0179874cfaa60cccfa9f928cf9d760bcf73c5f6cf6baa89cf33488ecf247e99cf1ed114cf12b045cf0a6f0ecf025101ceb73321cea39575ce99c02dce8e225cce8ad382ce6e4f46ce43ae61ce314510cdfbffc3cdeac098cdd100f8cdb98681cd96781fcd7eb7adcd2585cccccc243accc52a17cc9f20a8cc9caac0
  | 7, 26 => 0xdd74076edd4c907edd437460dd429fd8dd076004dcc9a515dc5f701fdc46d9ccdc15be7adbebde8cdbd32fe2db92e859db42274adb3dab48db11c9c5dae3d806daa03b7eda910cc1da8de37fda803c01da6a53e4da61dd2cda4f6143da28fabad9fa4268d9e8b399d9c76370d9c3afa4d9aa3c93d99fed98d992966dd984ba31d9365cc8d91eb794d916efbcd90aeeb5d9007a31d8f29331d88c6a34d884ba12d8835026d85a9eb2d82f9641d7d7a8fdd7a8fe9fd7899138d75e8d0fd743468ed734ab98d7093c13d707e308d7076ef5d6eb828dd6e2b88bd69761b5d631ba0ed60f5a31d5ebc7b3d5cf8f95d5b41e40d5a576d8d59668bcd58e9e06d55cd284
  | 7, 27 => 0xe68f2b45e64b0094e629d746e60519a4e5f3166ee5d34e22e5b4fe6ee56da3e9e54d9ea2e541dd61e51bd320e50cd6afe4d8e469e4cf98cce4cbb41be4ae5858e40a1f57e38d9811e3518b52e3412cc1e32ccdb0e2dcb27ae2b7708de29557f5e2829312e27552aee26d9beee24ebddfe22f382be221226ae1f74cd8e1e29518e1d015a8e17c9520e16bbef4e1231cafe0addcd6e09d1ac5e09835b3e08e0975e069de67e06992c9e06090f5e04ddf18dfe7fdf1dfd01b60df8b7ff1df6e7151df6ad04adf2b40cfdf138139df0bc77bdf0936b1deee0a6eded930e6decfab6edec9b938dec4d7f6debf749edebc3eecde9849e3de4dbcd2de1bdf38de15f73c
  | 7, 28 => 0xefaeb364efa703a7ef723b61ef57b8faef2c4c96ef20880fef0ec581ef0d7a60eec43870eea6ee61ee91d2c2ee8c72daee838cb0ee73e73fee2e601fee12c54deda378b1eda2ad41ed7b3b92ed53f630ed35b18eed2d3eceecf12439ec99ef6dec8250d3ec65f72cec64835cec489e51ec2b1493ebfcdc57ebe9c0b5ebdce7faebd056d8ebb426e6eba52384eb5983d4eb406b8fea929339ea51b237ea0fa2cbe9bcd5cfe99c786fe96de7a6e94bd022e93d90ece93b0ce9e935373ae93213fee90b5e76e90a9e26e8d9c79ee8d441cde8cf8ba4e89dba3ce849a0c1e844a62de8008769e7deeac6e77fcae3e7589527e7253829e7079fc2e6e489dbe6b7ca32
  | 7, 29 => 0xf7717167f768559bf761f6e7f736251ef6f4507cf6f0d81cf6ee8e55f6c8de6af696936ef6920647f68e4a3df66671a5f65218f3f60d72a5f5e41f87f58b4dbcf574c2f8f53d76fff5314c65f4b54e36f4b303e2f4abfe94f4a4c9faf492d0a4f48e01d5f48d5e3bf4893941f45179e3f43f2e9ef426ae25f42694a1f4211c37f41c0488f3eec415f3e12f91f386524ef37da64df378519af37209e4f31a1c8cf30bd393f2b5a31ef280ddebf27f4f9bf23c1858f23004eef205c88bf1ce1097f187f824f17ad68ff153a027f1266541f1167821f115b5b9f10c1a8df100029ef0efefcdf0d7b66ff0ba83bff0b619e4f0a4ef4bf08ade85efd8e48aefcabd2d
  | 7, 30 => 0xffff0634ffc4e429ff8906a9ff86098aff46578cff115a90feec8043fedd3cb7fed70af0feb1e9e7fe7e7e7afe3de3e7fe3ae099fe35d11cfe30a46dfdf3c631fd776d14fd676c26fd3ce5b2fd1a29dafd0c453afcb46725fc97b23bfc3926edfc1b9f22fbecfc38fba175c2fb88fb78fb50f6a5fb3e6e67fb2abd33fb06a8d1fac727fdfa9f2120fa5100d3fa40a18ffa25ad8bfa237a67f9f82676f9e1e603f9db42bef9c92410f9c6aa98f9bf23b3f9ac9fd4f99373c3f96edf62f9669631f93a5051f934e92ff89b5e56f88f2489f82e5cddf821a1bdf78b4fd6f7813a1a
  | 8, 0 => 0x19959b0d196926bf194eea6e194d07b41917953718ed5c0818b98c20189246be186b8f5c180f157b179ba56816c885cc167ebc1d159b56a6147be17a147387c81418182c1412925b140ddc3213b478a2133606d9131d3b5412b53745128177ed11c9fc5911436a3210eee49c108bef30108a8de8106602d2100de95a100a04a90feca8e60e6b1e3e0db3a33c0d4c5b2b0d359d660cda57470cd4669f0cbae5ae0bcc5a030af1fed60a4a18090a2c5afc0a1781740a0dfbfc09d69a710907828d08b257fc07a3890607852a5a07540f0806940e5505a02dba0544cdf60474ad5604338c7803e5727603cabac202c7e1c60132a60a00f26ece00ccee94002afec6
  | 8, 1 => 0x3d7b1e3a3d41059b3cc117773c05e1c63bcc4b8e3a9cdd1a3a4a87f93a36cad5395780d438f32a203889bf72387f886f376a4f6935db239335a83339343759be33833edf3354954532db8bcc3265f79931c32ec331701ec5315f0dca30bf5dbd300c253e2f75dc922f57be142ea7d59d2c9d909e2c8995d12bb66bb42b384c952a9cb8fe2a5066c52a339e292990644b293216bf292c0d972900b4f728a5bcb427a4a97826c74c062563fe1923d9aee423937e852238b79e21d460ea21a9023c204508b51fd121321f601c511e586d1a1dbf2e791dbda0291d42c60e1d0c61251c91f0b51c4a6b1b1c3bd1d81ae554351a51558f1a4d160f1a4bcaee19b15e68
  | 8, 2 => 0x5bf8a09c5b8a9b545b7badac5a910ab55a4742b45a44828158bcfd2357c46348571071d5567057c4563a363755fdc57d5514da2a53fc1e265325690852d41b9452c0d00a52b2351451a2f1b55169512f5123e01950ba5f8b50637a814f85907a4f1d7d8f4f1c75a54f01e97c4ed13bb34def43ed4c8d80f44c42c72c4be20cd84bba97004b8b4c2a4b0d46544a93910d4a258bc549c137dd4937a4af49370ffd48be36e948a30f48481a343c479295b94749554c4715b65f46d9577145a22c604541e848452bb7f644aae862440fed9243cb072843a4ce57438a011542b0eb2341a234a63ff1a89f3fd89f2f3fd242ec3f99636b3f643da43eca17bc3d9cd9ed
  | 8, 3 => 0x7a6a09bf7a5ac6337a076bf279fc07f679b86a1578f4f69078e4f5a278d7caf178ba6f2e7799289e776a85b476e1ad9c76b73a477663a7c6761caa9c75a3370774ec68de74e1c74f749a204b742c1b037414985b739f2b3973125d1272141cea71e3fb2171cfa26f71801e447082196870227bd6700149d46f36b6b86ef5db166ea16f056dad8e6a6d42739e6ce0bd3b6cd46e566c33a3606bf2d3266bee9c076be3cd786ad542766a8b03dc6a75398c6a314b076a20792e69904ec9690b818468f8c50e67a3692b6722ad006640f86d651a01eb64bb1a68644d152063e020e461c88a106131850560965ffb608a602b604bbc7e60364b425ebd6c475c6c86d7
  | 8, 4 => 0x948431fc93bf864e93080b4c928a057691ffdd07917f8e9791505196903af60b8f95124e8f0950aa8ed4acb68ea1b5b78e72c8808e3118c78e0e71cc8d29a2818ca877188c8c40a78c27a7848c0b847c8b9a7c8c8b3625d88a31264888c8f86088c3fb85889ee77a87263362868b66718646d6de861a5c8185cf5b4385a3bc0f85823cea857f377785276cea8518316384135e9583f3378c83b31a7d83490ab083199136825a76bf824f20f681fea26d81a2fbbd816c4ed8814773118124f5e7810644fc80d29a398077f71980067e947f2d59fd7ed5e67c7e2a903d7df614bb7dd7bdf57db0481d7d57e2b57b7c8fb07b4367897ac3e1087ac297f57a98c065
  | 8, 5 => 0xacd99b96ac6105fdac2bb981abb1a6e8abae1b32aba98afbab2b8525aa6baa8ba9d79ebda9536d8da92e1f67a906a98fa8fc3611a8dc75baa86f1acca6ea9da8a68498dba5ef21d7a5c07eeda54e664ba549f6c7a52b97c7a5095950a4c92733a451de4ea3d3d878a3bebdf8a3ac4ce7a184c90da08ce91fa05927dda039bc459ee8568d9df24a1a9de491ff9dd97e959dd845109d717a869cee05e09ca6bdbc9c82001a9c4dfd449c31e4e49c26fc249bea8a5f9bca85189b4c7f429b0132a19a8d182a9a594c8198fd6fd798a7fe4398440b229839f57d9790a9e0977c745d97181da995f9626495cb9afe956af0e49549597394ea215094e23c719492ddb2
  | 8, 6 => 0xce16f6e3cdef810bcc85cd60cad7f953ca965058ca93785dca86cefdca5896e9c9ad816cc972257ac92fe007c9123a57c90dcec6c8a2587dc7fd48dcc77d5d96c66c1ee5c6579413c5825014c5742e9cc5547d17c52d073fc3d12e09c3753fb4c33bcbb0c3101f35c2157f87c18ac36bc182a07dc14eeb0cc08ae272c088584ac026c9e4bf75efa6be769f18bdb79b24bc282286bb70a784baf2a1aebab4727ab981579cb93140c9b8db3bf4b800f691b6b375dab535655eb51da5ecb5111350b4f2b450b3f4538ab3ef6d88b3c7f7b0b1f1f8aeb1838f47b0bd8805b0b06ff8b084e60eb0316723afebc5d8afe37ca7af8e44b8aeaf7316ae6ff2a8ae08364c
  | 8, 7 => 0xec663512ec01c0ebeb7d2b56eb406b8feac36ef1ea929339ea7e1bbfea64a11fea5d0618ea57a2c0ea0c031de8dba282e85619d1e78c552be72b167be703cb5fe6c3db03e64fb747e603756be5563db7e3a3bb46e337d007e286305de27df1c3e2182b15e1c5cac5e183f5d5df81d1a5df4c6df4df4ab4fcdf1c1212ddf5fcc6ddce86eeddba2f26ddaadc85dd09d483dc742200dbe0235adb42274adae1e332dabcacbbdab6ff36da5a94e6da067d68d916e5cfd90e7f38d7c3a15ed7a6873cd7047ca4d69e5019d676da41d6494dafd6363344d58f793dd3f12e28d35f5289d358ca24d304bc80d271ba71d23eabb7d15e3226d149dd79d118e234cf54f589
  | 8, 8 => 0xff89d50dff257e59fee73185fe3ef46efdf7bd66fdf4a2a0fd8a6278fd1304b1fcbe9363fc4e4806fc453af5fbed5420fb7112acfb1f7172fadbc699fab21684f98cef47f8037aa5f7a272fef76884faf6b00b97f6a010b9f63e7977f5b49804f4ed8e48f4c886ecf4643038f3c7c4c5f36e4cfcf32ada54f2feec90f0715766f071128beecba126ee18b783ed95a377ed6973f8ece124dd
  | 9, 0 => 0xfe971ab2f9554771f92dd199f61649e1eab44034e5f2c308d43a869fc7c050a8c708d5a6c68acfd0c43bc065c0a94172c02871deba47a138b749d50ab40748eeb158ad0fa4234630a0e1879595c9546a9437159c8ff96af68f8b65ae8302b3d677cbd18269904ec962a89ff75d017f5144efaef6448b58423ef2c9303d084ce73ba453602f71dd062b694f54272ba4ae1957081117a485a0167ebc1d
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x31880824604000001643480000809a8801808001a35412300000040a01c60400600d5048c00006a8040918080100059013010012a6000460000001140088000000000000027558c45402400e01328a01c8045d460164010092acaa1801200470954000240200000000042071c3641640100a2a8c1aa012007650c00812400ec2020b2008051c2641640100bb28002c80a009650045002402ec2020b200803d53610004900bb08082c802007650005901402e4b2a86004801d536100009002386aa00012017650005901400
  | 1 => 0x1c20800254c0048c0800ca98001180000590500e301000aa4a8046020040500300c0000c620280180000994500230100000000000000016514008c00002ca2801180800d900812301001320a02460400154c0008c0400c01aa09181000000081220200202801806020046414038c00000ca28011810000045002202000328a01c6040030002048c04004c82c8018100000354022000012a6a82460400464c1048c08002a82a091808010135100300000000a0244000000002038810000000001082000d500812300
  | 2 => 0x20060004600001540e048c04008c182011800000030012200002326a804600006550c008c0000c620209180000000080e202003188a8046020035501048c000001028071800009900812300000000801c408004050c400c00004a9aa01181000d84000230000000860044000026416304c04000012a01100000d543402300002028001c6000000914038c0800caa18091800019530012300000004880440800254d5008c04006c02a09180001180500e300000000101c40000654c0048c08006c8280918000000058c1202
  | 3 => 0x860244000026402048c0400c022a011800011835402301001b20b21a6000036416404c08000018260102000d905900301002180a824604000600e048c04006c8040918100099450023020002a0702460400000d50488000060004091810010c4001230000030070246000000002048800008c0aa011808009535402300001b201024600001550c048c04008001c091800005900812301001b20b200600006010d048c08000021801101000d500812302002000b2026040040114038c08008a980011800009945002300
  | 4 => 0x1320101c60000604d5048c08000a80409180000d945002300000b20b18260200460d5008c00004c82c609800009543402300002304a8046040026402048c0800862280118100055008123010018001024600001550c008c0400c00aa09180800d54041230200318808046000043015048c00000018001100001180080e3020002a0a0246000063101048c04000022807100000d90590d30100000070244000063115008c08002c804071808000035402202000008a0044020040016404c00000a81c09180000d945002301
  | 5 => 0x3004a824604000080e048c04006a98209181000d9058c13000000068004408000014004880000000000000100195430023010012a8602460400000c00088100080a0060181000d905012301001b28a004604002540e048c08008c1aa011810019543012301003188a80460000404d4400c08006c02a09180801180500e3010012a860046000000095008808000aa180918100195300023010031880a006040040416400c00004c82c80981000d925402300000b28a01c60200254c0008c0400c09aa091808009540002300
  | 6 => 0x48a01c6000005402048c040080228011808005535412301002028a182600004050c008c0000caa1809181000d505412302002300a01c6040040416400c08008aa1801180000d805412302001320b1826040040402038c0000ca980011810009530002302002020b2006020005402048c08008082a091810010c00812300000328a01c6000043015048c04000000000000801190080e3000002a0a0246020043002048c04006c82a09181000d540012300002000a01c6040025402048c08000101c091800001503812301
  | 7 => 0x302868046040016416434c04006002c801810018c40402302001a80b200604004050c008c08004aa02091810018d405003000022a8a0046000040402038c08000c82c809810010030012302000aa6a8046020036500048c00006c82c801810018135412300001b08002460400054c0048c00006aa0009181001944000e30200282a021a6040000914038c04006c82c809800018125412302001aa0a82460000154c0048c0400c6202011808010135500300001b20a024604006550c008c08000a980091810005905012301
  | 8 => 0x18201024600002550c008c04000101c091810018043412300001320101c6020043100008c00008022801181000d9058c13020032a800246040026416434c080080004071800018c40500301001320b20260000254c1048c08002c82c80980801944040e300003022a82460200054c0048c0400ca804091810000034402204002028a01c6000046002048c0800ca21a011810010143100301001aa0a824602004600e048c000080a00071808001a3540230000232608246000046015048c08006c82c80980800d9058c1301
  | 9 => 0xb20240000304d5048c000080a18801810009905901301000340a01c60000304d5008c0000ca202071808009545002302002020a01c6000040500038c08008aa28011810001a4500e300000b28a0046040000016400800008c01c09180800954000230200202010246000035514008c080000180011010011900812300001328a01c60400654c0048c040080a280718100000058c1200001aa8000460400600d5048c04008aa280118080059059003010012a800246040043002048c08004a82a09181000020500e301
  | 10 => 0x2024a8046040040014038c000080980091810010c059003020000000000006006050d008c00000d200071810011905012300002026a8046040006814048c00008000409180000003040e204001320a01c6040043100048c0800608040918100100038123020002a860246000036500008c000000200071020010130012300002020a01c6040005414048c0800ca20207181000000500e200002026a804600002550c008c08006aa2a01180001013050030000230070246040026402038c08008080409181001004500e300
  | 11 => 0x320b21a60400000c0038810000000060082000d9054123000012a808046040065500048c00008092a01180000954540230000000800044040035501008c080060228011810001a5010d3020021a010246000046495008c00006092a01180000c1254023020020260a0060400400c0048c00008c182091800010140012302001b0800246000036415048c0400ca20007180000d540402300001aa8000460000304d5048c08006c82c869810018043402300001826a8046040046414048c08000aa18091808001803812302
  | 12 => 0x8a80440200000c14008000000180091008000040500200000008620040000000d44008000000200011000000000002100000008a01c40200354c1048c00000002c80901000954040230000202860246040063501400c08008081c09181001013000230200202a021a6040006514008c00008c02c8018100195400023000012a6080460000000c100881000caa00091808010005012301002028602460000254c1008c080080a1a801800010103812300002026000460000434d5048c000000022071020010d35402300
  | 13 => 0xb21a4040000101430808000002a09100000004000e201000006a82440200000c0008804000001c09100800004301220200000860044020000101038808000020060100800004041220100000608244040000015048808000001c09101000004500e2020000080a004040000000304410000000407100800000500e201000008080440400000d50488080000202801008000043412201000006a200402000010030080000000aa0110080000354022010000001024402000001404880800000aa091008000043412200
  | 14 => 0xa6a0240000000d5400808000021a011000000043402201000000000420400000c00488080000182091008000043100202000008a8044000000000048400000002c801010000030402202000008001c404000014c404800000029880900800000500e202000004a82440400000c1048800000002a0910080000404c0200000008a982400000010004880800002026090100000450c120000000868044040000140434800000012a0110080000404122020000086200402000010c0488040000028091008000040412200
  | 15 => 0x80980402000010d400800000002c60900800000590d20100000a62024040000140434808000018201100800004050c201000008081c402000011430480800001aa8010000000355002010000086a024000000101008800000022a01101000000590120100000808044020000101430800000029a80901000004040e200000008a1824020000115304804000002c801008000030500202000008098040400000c10088000000282869000000043500202000008682440400001153048080000200091000000040012201
  | 16 => 0x180204000000030040400000008008100000000c010000000001822000000000304404000000086880000000010c10200000002182000000000038408000000060881000000000e10000000000242020000000400400000000080880800000010d101000000020220000000004044080000000090810000000002101000000021a2040000000400404000000007080800000010c10100000809824000000141434808000021a809010000040002201000008018040400000d4400808000028086900800004000e200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x441002c0700005000050140f0380b0340c0000502c0a010090000800007000060140400c0200400
  | 5, 1 => 0x101404c0904805
  | 6, 0 => 0xcc320c4300bc2e0b42c0ac2a0a42809c260941a09023088210801f0781d0701b068190601705815
  | 6, 1 => 0x1384d130360dc2212c4a1244811c461144410c42054411003f0f80f0f43c0ec3a0e4380dc360d434
  | 6, 2 => 0x18c621846017c510dc5e1744705441084211705b168591605708856154540a453148510c0500884f
  | 6, 3 => 0x1dc76084751d07319c72120711c06f0ec151b8471b4471b05a1ac1a084201a8690546819c6619464
  | 6, 4 => 0x220371a8872187e054850dc8411c830806b20881200371fc7e1787d1f07b1e815084471e4230fc78
  | 6, 5 => 0x1c8940d041268842641d0fc9126097180960b095250931fc6b24830244792408f2388d2308b22889
  | 6, 6 => 0x2b0152ac9c084aa104a90fca80c8a70bca611ca5290a3288a12809f0dc970849e274791cc9c1b09b
  | 6, 7 => 0xc0bb1a0a62d0ba2a8b907c922e01b1e4b71c8b62d4211ec3f2d0852ccb22c4b00dc212bcae11cad
  | 6, 8 => 0x543f1084f314c430cc2304151e4c0298ae084bf2f831118430845c2f42a2f0a30a4370e03519c6e
  | 6, 9 => 0x364d8144d4084d70fc47358d5350d30545a3489c344d033c1a150ce334b53309a32cca324c831cc6
  | 6, 10 => 0x3a0471d02d134e7398e5090e438c45370e20ece1380df24c4705c6418cde288dd1ac15370db36828
  | 6, 11 => 0x1ac8011444084371b8431f0f016c4e3bcee0fc210f4ed0e8e61d0aa3b0eb088791c4ea2e43f168e9
  | 6, 12 => 0x23cf805421104861686b0fc6a1c8f70c0f63a4e03d4f41f83f0d85e13c843cc3f068f20fcf120c49
  | 6, 13 => 0x36015400ff0c8fe1d0d429047288fd0e09f120973f0210dc6c09c5c298390d0e90fc983ecfa180f9
  | 6, 14 => 0x80b1054c641d0612cad3841a164852b4b30fd053a4b12f8374104740c8d4087a0f8ab084aa08501
  | 6, 15 => 0x288541146d440281ec8f43d0e4350c0e41542cb74285a4249a0cc9405468148b30fc922e0232c908
  | 6, 16 => 0x1641a46d1a154542bc9c4651834117309161fc9a2b89922ca72fc3a320a54542111d1444d1244487
  | 6, 17 => 0x48c171b922268d93241a2cc8a484d4324d74811f47837084d10551d34028208792d51c11c213543f
  | 6, 18 => 0x4a8af0886e10d2b0dcbc4a87408129208aa1e4e34a03f0dce21b01649c9c4992505448490e21a01f
  | 6, 19 => 0x4c931214604152646ce018d300e5211b093064180fc5a4bccc1806b4b92d4b0cc0d84f3cc20208c1
  | 6, 20 => 0x4dcaf0893b4e9394e137269363f06709c6f0d4474d49205c384206c2ed340a91e4b41a398194cc0f
  | 6, 21 => 0x547f268360941a3185e29c202cd4015c7921c211ecb11213f088be31c6e1093e088410fc3e4f53c
  | 6, 22 => 0x2683a1043c5183d4f5450fc4727144190a21506b091431b542269360cc313dd3c0fc281714108821
  | 6, 23 => 0x1a868474372694b528a9200ab178411f11e08821460d0159161cd4927c721209c4b51b1508252147
  | 6, 24 => 0x75510883a0b1502451453c170a4161486a3886c0594e0dc525342448820205061e44b1781a53020
  | 6, 25 => 0x1e08b1c86b2a12d0c9561fc761042f44d55124472995454d52264451103f2bd1033cae0fc792503d
  | 6, 26 => 0x8447221330855b2155a1fc601e51b1e490564410fc6c168b0084870847e2b558134ac55c9e2d460
  | 6, 27 => 0xd02c1b8152f135268a15789d1cc4f2dd33250df084355749205d312d08f2446c054b810d1e2c95c
  | 6, 28 => 0x268994788f2d0ba58d62068ce3d424584220d91b054422e4f1125603003f11c6e28c3f26c7757d4a
  | 6, 29 => 0x264c25a43f50ce5509462f1362fd455a0310e0683703559d330e9662707e594210886b1e5645088d
  | 6, 30 => 0x4ac155b8d82ad6d088d41f16c19c2234c751bce627d464f56b5a89c4b43f3c4c43f1682349a3a464
  | 6, 31 => 0x160725c83f2e4e03583b450153a02105ce738c6d114dc5c437384e01ed4a378be3b4cf5c16f52480
  | 6, 32 => 0x1f85e3310c135535d89a11d750f047171000c8223f9742e8ea304f011cee1946b3e4e6258392f173
  | 6, 33 => 0x683f5e4b8054ab3dc413186c194d61e5782acf35dc3f1185927d17360551505a2f858088d405476
  | 6, 34 => 0x5f4874044a0ed7c0d83411c211e43e2dd7b0a02c0fc340cc9445c210fc791217a244b209d3305ce1
  | 6, 35 => 0x1607e4390d0842a234f71444b47981135803c5182e5600d87f080825fd7e41d1b11ca60fcf72b512
  | 6, 36 => 0x1b4485183f1b05a2fd83084241a0182346e19525594211846050921148381a0bb0d56724c5b6090f
  | 6, 37 => 0x48c6e12d890692b6204734caf1e9871d43f4a98615c20614795141544c1a451844447530847440df
  | 6, 38 => 0x168e34d8190fd244c42144c5821572639054983b054536345222867631201f98b29c200858a41847
  | 6, 39 => 0x1503f29c22269904e4a53a48b0dc974a953259133983f0893d0e4652498f499081ad102e48b2588d
  | 6, 40 => 0xd6061966549c65193380282ac594846c31c395e0ab3cca0649911189f27149
  | 7, 0 => 0x6953f13c2169072671a3688286859c085a01e59b67d9f67c726782810c286759c66d9a665982a997
  | 7, 1 => 0x6a828691b06c5b36c9b16c1a80fc3f6bdae235ad1c8895f5ac0a1ab0fda56a9a96a12d69da60fc72
  | 7, 2 => 0x6f1a208872550216ec156e1ba0c17d6e5b81fd7d085ae0fdb7685b61c86e6c9b51703f21db413532
  | 7, 3 => 0x6a4214c9bd171c56edba7117d6e9ba6edc30c1a7171c1671c22e59c7044d701bf6f9a51fc720c1bd
  | 7, 4 => 0x225a3059ce671c2735cc7099c691c5055a51619872da9729b5670306c1a36e5b9725a5721c7055c6
  | 7, 5 => 0x1c9d4085c4079d3714160a1d20fdb7684281c83f21dd1741cd0fc84325af6ed7d054286b484195cf
  | 7, 6 => 0x68c376b1a40fdb86648368c721c8727603f085d7759b110da3675d51b9a36a43f055b17419c6a815
  | 7, 7 => 0x74db26bdde65dc56edac6943f5f5dd715dc695b76a9a90884d71da276db813dda0ddd97599c73d9a
  | 7, 8 => 0x21030085d80a1e32103f5f443059b974c832a9e2780300a1b36bdae7845878030698aa0a0841b9df
  | 7, 9 => 0x6944f7510c6c9ae6e84d6b5aa211ac6b021225c575de7799c51c84f701e1709d8765e50848d79065
  | 7, 10 => 0xfc372a9281c9c268c166bc2120c301c828769976b9a15f5d77a5a40ddb26ddcb6a9cf211e80fdb9
  | 7, 11 => 0x6edbb0a0aa0fc21685af4fcaa6e4720dc6e67dda1c82872d7d7403767028671d0691aa6e9bb521aa
  | 7, 12 => 0x675bd085a46d828691c470da40a1ed0fc2821caa0a1ad7b1eb729ea6bdc27699d1344d6f1bd085a3
  | 7, 13 => 0x6a5f27c43f7182173db07c1be6f5ef0c1b3705bb0fc72055bb7183f0fc72695bb7847f6a5b77b9c5
  | 7, 14 => 0x2e5a16bc370548d6fde21fc656743f7543f21148745972103f7342376c286f59a0fc3f6eda50fc87
  | 7, 15 => 0x6c9cf68dcd225ec695aa0dda473dc56a5e11e5d2671986a99d0fda66a99d7d0471b9f3054720dcc9
  | 7, 16 => 0x7748d6d981671c57548721021769f7691f67d42165c841e48d7b86e769da05421171bd7586e5f5ae
  | 7, 17 => 0x1b821715cd691b910df9711f85ddbe6eda04c8281fc217484d7897e7e0aa135af6ecaa68c8d6bdf7
  | 7, 18 => 0x161b22a9ed0fc4d0dd48765cf6b59d085a5685fc681c513dfb2e44d694151c8216b5db781d57e9cf
  | 7, 19 => 0x665f0739e066865161dd2a884781b108daf721b70848473dcd685e61717d6ec167f4c92a9a06a92d
  | 7, 20 => 0x685ee691fe6e57d0fda50dddd68dbb68c2c08c7f054372e5b87419c7b1e9211a15f4216b1f021c30
  | 7, 21 => 0x73c2166caa2341510def1b828805a475058059dc801c1709cc1c837715d220c5c6bdca771b27fda4
  | 7, 22 => 0x76caa691ad681f25f472085ba1b84f135d02104d6f08717021628281c815685cf0546575c4f704aa
  | 7, 23 => 0x714876b9ca6ddbb758b96c08d170535f5c50c1d56b19d6903f729c31fda40a08d1002868421759a1
  | 7, 24 => 0x521db0a1bc6dc726ddf46dd9c695a18087f769f16759873c2121dcf6b45c054846b5956b5f11b9a5
  | 7, 25 => 0x695af75dab7e9a57b9d521072171a908c436a9ce11e0370c157b084135b26ec3f211fb1fda3675e6
  | 7, 26 => 0x84214fdc50ddb973d2d6759c6681e6b9a422437171a4325ce6a9a2325a96e9ae4a021324150a1a3
  | 7, 27 => 0x7d5e50a0aa135f6089c52a81e234210fdda65c1e709a3701a6235d9520c96ec28055bb4b5f973da0
  | 7, 28 => 0x135c66842c6ec286e9de7f0aa758726a9af71c22086006741521c2281028664307cdaa811c41c84d
  | 7, 29 => 0x11dbd6b83f235ad20c287edff701db171b62e4aa210aa08daa6944d671a97a5a96b8157404d66df2
  | 7, 30 => 0x6c4b96b99c69021085ad7acb91ca024b5de225b12eda4700217319c6ddb00fda14b5be4b5a90c1bb
  | 7, 31 => 0xa1ab6cdb15f5b92a9c6059b8085b41c9db715c45dc3f80db72e5e2685ba1b9b47d472804726e0b9
  | 7, 32 => 0xfd9c0846e211bd084151c8376edb86e5d4708210dc211b9996ed976847265db27f44d6e9b38159c
  | 7, 33 => 0x6c8b90843f715bd0fd9f6ed7d6e830085c8134846742c325a36bddb709e7085a5685a4325a90fda4
  | 7, 34 => 0x235cf6904f689c0709c20fd7d0a195735a86e6000fd996e5a7669fa6a43f69c4372daa7a1b910084
  | 7, 35 => 0x6bc2c6a8720fdd70847910da5211b1685a50fdb1085bb21d7d709b54b5bb6999b70548709b57852d
  | 7, 36 => 0x72dab084727e86e775a410c8d1e44f690156903710db8058282d8306e0306a8aa731b11fde16b1ce
  | 7, 37 => 0x671e96e5c5735f10852d7748968dcd7f9da6a44f085b10a1320a04f6e1a2781a3758c968dc5055b8
  | 7, 38 => 0x21de6671ba78caa161a30fda30fda372d9877d7d235af4ca020fc280fdb97e9db65c720a1f92e44d
  | 7, 39 => 0x79cc96a9b91fcaa65c845203f7eda5779ce1c8656a9e973de0691c81fe037404d669d21c9c22102c
  | 7, 40 => 0x1c9eb055ec6759c0c1ac055f70c1bb75dc10dda12345c805a14a12d72047171a6671aa6ec3720dc0
  | 7, 41 => 0x13dad0fcaa6bc84699d221dcf054b9695dd6a4285f5ee681b210d9f7d9bb521f86b19c669ac7adf5
  | 7, 42 => 0x7444373c876f5b7691bb0543f6a9c66e5e10fc726a87f10c3f68d772344d1c828729c5715ae08577
  | 7, 43 => 0x721a7211ae0843f0b04013c7f811ba0fc4d085bb709bb0fdd1078877ec4f6912d730720fdba6b872
  | 7, 44 => 0x6d5bd6a99d1343f2242c5f5aa6913f6b9a4799e71c9a3085a4171b9325d61fd9f71015055da135da
  | 7, 45 => 0x6b5fc695a3085ba6a44d20dd85f48d0dde6691770559c21dc10a0726ecb96ed322a9c27a9c874daf
  | 7, 46 => 0x2a9e60fc6e4fc214b5b778df275da1084157e43f161a52119d8119d0844d7d9b2775cd08d281fdbd
  | 7, 47 => 0x6c9c56a9cd6c1986e9aa1c9cf10e026b02c0fda5085a56a4436a5b119600324434a1ab058282e5d2
  | 7, 48 => 0xa1b37c83f7688d2e5f06b1c6709da135ad7c6030846e7f4376e44f055b81c82866c4f6713f171cf
  | 7, 49 => 0x690c975df21604f11dc66bde120e026988471443225bb1b9f78088708de24a1cd655a120c477c5b7
  | 7, 50 => 0x7bdb28048d1945873d7d676037148919415691a1054474b5a87c88408dec7084f80de37e0580a07f
  | 7, 51 => 0x225cf6fdce691d21b821225ba7505c1b99874dd4085cb7d5ad195d773dc1819ef6ac376ec6e6a9ee
  | 7, 52 => 0x1b840694210b2076dc84685a10dda55f4210a07f6cdf56ed9f81d9f6f4c97619d1c9ad72dcf6dda1
  | 7, 53 => 0x1b9a96d5be5f548134306b6076919d661b97d0151c9bb7583f6d821055a505428715a9079c569db2
  | 7, 54 => 0x691a3691a16b84d6ad99685e765c722e5a56edfa6a45c089f2135b76dc210fdba731a1771c1685c2
  | 7, 55 => 0x7edc070c656a9cf66dc31941573db41704f665e62a9f56f17d1620008dbc0a0580b03f0dda410daa
  | 7, 56 => 0x731b168dc96b41575c217b9b80a17d1b8b9161bb5f5bb196041b84d7b8167402173da5055ae7b1a5
  | 7, 57 => 0x324431943f705d771c6e689cd6bdb8714725f5b90dd9c1b8217382269458058286a4211c8281c815
  | 7, 58 => 0xfdb7671b0751a0085f274df56b44f1343f6a9e60a1ff811e76b5d713d95055b00fc5c08c837fda1
  | 7, 59 => 0x84586a8280fc476659721da1801d9729c5761af721aa6b9bd6d8282108d6719e5207220c47715f1
  | 7, 60 => 0xc1da701dd7a8237f07f521b97146568dc575da47144765dc54b47f1fd9b211486e87221db96f9e2
  | 7, 61 => 0xfdaf692001b8287846e661cc6c5bb681d75f421708307385c2119c6eda1
  | 8, 0 => 0xde1685a158520c8421384a1183e08820158420f75a0e8360982c1576dd68320b8201582a0982198
  | 8, 1 => 0x82e0c8360c8660d758150561986815824c975a168620a75a0c840158660c6621884618845db85e12
  | 8, 2 => 0x662196620a0560a8460d6621984e1e82a1384e128761c054378261786a1b3261784e1475a0b75a0c
  | 8, 3 => 0x561085a0d84e0b84c1587a1e836198320d0860884e1b76e1b8321c824b987e17056118521184a0d
  | 8, 4 => 0x8420d75a1b86cc975a080fe0b85e138283784d98852137599883cb975a0882a13825988619884e15
  | 8, 5 => 0x83e0f868210560c759db87a1d32415759db83e1a85e156ba1e8660c86d988719883a1b2e59883610
  | 8, 6 => 0x8541575a1175a1c855d605415661d682e0c324156621d8303786198661db83ddb76e118360f85612
  | 8, 7 => 0x8483783a168660876e120dddb87ddb055988260c85e1a84a120860975a1486a1d75a0c8399884c37
  | 8, 8 => 0x829db862176621c8521175a1585a108560d82a1b86a128420e8301584e1984e13838158699886e0d
  | 8, 9 => 0x84a0e83a0f85210835ae8660c86e0d8220b8220b8461d83e0c82609871db8761c0de17845db05415
  | 8, 10 => 0x82a132e43f055d60fe0a76e1084a0d829db6603f830150861d87cc984e108421d6620c8799805613
  | 8, 11 => 0x561d8221e75a1d84a0c056098320c6617d87c15821db87e1a8297d83612835d6056090fe1b84e0f
  | 8, 12 => 0x8360c8521d87e1f871988561b84a0e8461076e1e0561386a1a83dd62e61505415758378421e6620e
  | 8, 13 => 0x8320c861db83e1286e1985a130861184e1c84ddb868218660c8461182a1375a13839d6866170560d
  | 8, 14 => 0x82a1787e1e851d66621484e1d871db2e6170de1b6621384e0f8520b0560d66210836158721d0560a
  | 8, 15 => 0x76cb976c217581587e088320f86a0a8660984e1e8661c86dae83a12865ae8661b84c1585e0c87a0a
  | 8, 16 => 0x860c9839d6875988457d8621686a1686e0f82c3f8543f8360c8303f8420f8720b75a0c0861e85198
  | 8, 17 => 0x86a1a2e6155f609
  | 9, 0 => 0x2e4b90dc1532437324c92e4b92e4c90dc370dc372e437324c9324c9324c90dcb9324370dc152e415
  | 9, 1 => 0x37324c92e4c90dc37
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_59 roots_59 9 s ws hint
  | 1 => checkCutEntry dom_61 roots_61 9 s ws hint
  | 2 => checkCutEntry dom_55 roots_55 9 s ws hint
  | 3 => checkCutEntry dom_35 roots_35 5 s ws hint
  | 4 => checkCutEntry dom_43 roots_43 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 10 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_35 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 39 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 32 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 39 → Z 5 i = true := (range_split z5_0 (range_split z5_16 z5_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_64 : ∀ i, 64 ≤ i → i < 80 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_80 : ∀ i, 80 ≤ i → i < 96 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_96 : ∀ i, 96 ≤ i → i < 112 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_112 : ∀ i, 112 ≤ i → i < 128 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_128 : ∀ i, 128 ≤ i → i < 144 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_144 : ∀ i, 144 ≤ i → i < 160 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_160 : ∀ i, 160 ≤ i → i < 176 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_176 : ∀ i, 176 ≤ i → i < 192 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_192 : ∀ i, 192 ≤ i → i < 208 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_208 : ∀ i, 208 ≤ i → i < 224 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_224 : ∀ i, 224 ≤ i → i < 240 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_240 : ∀ i, 240 ≤ i → i < 256 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_256 : ∀ i, 256 ≤ i → i < 272 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_272 : ∀ i, 272 ≤ i → i < 288 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_288 : ∀ i, 288 ≤ i → i < 304 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_304 : ∀ i, 304 ≤ i → i < 320 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_320 : ∀ i, 320 ≤ i → i < 336 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_336 : ∀ i, 336 ≤ i → i < 352 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_352 : ∀ i, 352 ≤ i → i < 368 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_368 : ∀ i, 368 ≤ i → i < 384 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_384 : ∀ i, 384 ≤ i → i < 400 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_400 : ∀ i, 400 ≤ i → i < 416 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_416 : ∀ i, 416 ≤ i → i < 432 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_432 : ∀ i, 432 ≤ i → i < 448 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_448 : ∀ i, 448 ≤ i → i < 464 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_464 : ∀ i, 464 ≤ i → i < 480 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_480 : ∀ i, 480 ≤ i → i < 496 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 480 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 496 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split (range_split z6_112 z6_128) (range_split z6_144 z6_160)) (range_split (range_split z6_176 z6_192) (range_split z6_208 z6_224)))) (range_split (range_split (range_split (range_split z6_240 z6_256) (range_split z6_272 z6_288)) (range_split (range_split z6_304 z6_320) (range_split z6_336 z6_352))) (range_split (range_split (range_split z6_368 z6_384) (range_split z6_400 z6_416)) (range_split (range_split z6_432 z6_448) (range_split z6_464 z6_480)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 48 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_48 : ∀ i, 48 ≤ i → i < 64 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_64 : ∀ i, 64 ≤ i → i < 80 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_80 : ∀ i, 80 ≤ i → i < 96 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_96 : ∀ i, 96 ≤ i → i < 112 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_112 : ∀ i, 112 ≤ i → i < 128 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_128 : ∀ i, 128 ≤ i → i < 144 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_144 : ∀ i, 144 ≤ i → i < 160 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_160 : ∀ i, 160 ≤ i → i < 176 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_176 : ∀ i, 176 ≤ i → i < 192 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_192 : ∀ i, 192 ≤ i → i < 208 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_208 : ∀ i, 208 ≤ i → i < 224 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_224 : ∀ i, 224 ≤ i → i < 240 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_240 : ∀ i, 240 ≤ i → i < 256 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_256 : ∀ i, 256 ≤ i → i < 272 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_272 : ∀ i, 272 ≤ i → i < 288 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_288 : ∀ i, 288 ≤ i → i < 304 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_304 : ∀ i, 304 ≤ i → i < 320 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_320 : ∀ i, 320 ≤ i → i < 336 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_336 : ∀ i, 336 ≤ i → i < 352 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_352 : ∀ i, 352 ≤ i → i < 368 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_368 : ∀ i, 368 ≤ i → i < 384 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_384 : ∀ i, 384 ≤ i → i < 400 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_400 : ∀ i, 400 ≤ i → i < 416 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_416 : ∀ i, 416 ≤ i → i < 432 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_432 : ∀ i, 432 ≤ i → i < 448 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_448 : ∀ i, 448 ≤ i → i < 457 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 9 448 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 457 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split z7_112 (range_split z7_128 z7_144)) (range_split (range_split z7_160 z7_176) (range_split z7_192 z7_208)))) (range_split (range_split (range_split z7_224 (range_split z7_240 z7_256)) (range_split (range_split z7_272 z7_288) (range_split z7_304 z7_320))) (range_split (range_split (range_split z7_336 z7_352) (range_split z7_368 z7_384)) (range_split (range_split z7_400 z7_416) (range_split z7_432 z7_448)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 48 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_48 : ∀ i, 48 ≤ i → i < 64 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_64 : ∀ i, 64 ≤ i → i < 80 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_80 : ∀ i, 80 ≤ i → i < 96 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_96 : ∀ i, 96 ≤ i → i < 101 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 5 96 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 101 → Z 8 i = true := (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split (range_split z8_48 z8_64) (range_split z8_80 z8_96)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 11 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 11 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z10 : ∀ i, 0 ≤ i → i < 1 → Z 10 i = true := span_ok (by decide +kernel : span (Z 10) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 10) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
  · exact fun i hi => z8 i (Nat.zero_le i) hi
  · exact fun i hi => z9 i (Nat.zero_le i) hi
  · exact fun i hi => z10 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 11 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_63 goal_63 := by
    have h0 : isConstB dom_63 goal_63 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_63

theorem low_63 : Lower dom_63 roots_63 goal_63 11 := S_63.noCircuit

def target (x : Fin 6 → Bool) : Bool := (11574438543723008307 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 0]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [5, 0]⟩, ⟨.and, [4, 2]⟩, ⟨.not, [4]⟩, ⟨.and, [10, 7]⟩, ⟨.or, [7, 5]⟩, ⟨.or, [9, 11]⟩, ⟨.and, [13, 8]⟩, ⟨.not, [12]⟩, ⟨.or, [14, 15]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_63.testBit r.val = true →
    roots_63.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_63.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_63, Avail mask256 roots_63 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_63 hfan 0 roots_63 roots_63 rfl hsup0
  set out := (execN C.gates roots_63).getD C.output 0
  have hout : out &&& dom_63 = goal_63 &&& dom_63 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_63.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_63 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_63 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_63).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_63)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_63).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_63 &&& mask256 = dom_63 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_63 = goal_63 &&& dom_63 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63, hout]
  have hncT : ¬ IsConst dom_63 goal_63 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_63 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_63 roots_63 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_63 roots_63 0 roots_63 from rfl) hwsD
  have hL := low_63 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_126957__k11_aux

theorem PEqualNP.Outside.V_meta_126957__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11574438543723008307 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11574438543723008307 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126957__k11_aux.upper, PEqualNP.Outside.V_meta_126957__k11_aux.lower⟩

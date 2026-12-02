import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_130362__k11_aux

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

def dom_27 : Nat := 0xf0f0f0f
def goal_27 : Nat := 0xcc002222cc002222cc002222cc002222cc002222cc002222cc002222cc002222
def roots_27 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_43 : Nat := 0xf0f00000f0f
def goal_43 : Nat := 0xaa00aa2222222200aa00aa2222222200aa00aa2222222200aa00aa22222222
def roots_43 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_57 : Nat := 0x303030303030303
def goal_57 : Nat := 0xaa00aa0000aaaa00aa00aa0000aaaa00aa00aa0000aaaa00aa00aa0000aaaa
def roots_57 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0xccaa00aacc002222ccaa00aacc002222ccaa00aacc002222ccaa00aacc002222
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xccf000f0cc003030ccf000f0cc003030ccf000f0cc003030ccf000f0cc003030
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xccfa00facc003232ccfa00facc003232ccfa00facc003232ccfa00facc003232
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_27
def pairsG : List (Nat × Nat) := [(0, 1), (3, 1), (17, 1), (8, 9), (11, 9), (25, 9), (10, 26), (11, 27), (18, 26), (19, 27), (24, 26), (25, 27)]
def r1sG : List Nat := [0, 3, 17, 8, 11, 25, 10, 11, 18, 19, 24, 25]
def r2sG : List Nat := [1, 1, 1, 9, 9, 9, 26, 27, 26, 27, 26, 27]
def mpG : Nat := 0xfff
def pool6G : List Nat := [12142057160961]
def xsM : List Nat := roots_27.map (· &&& dom_27)
def goalM : Nat := goal_27 &&& dom_27
def NN : Nat → Nat
  | 4 => 6
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x9d277db180edf35a6a5fbd6e3ba3f41739a061352543baa6
  | 5, 0 => 0x9d277db1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000fc000c00a0a0a0a0000f0ff0f0000f000f00c0c0c0c5050505
  | 0, 1 => 0xe0e0e0e
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x321543281431574316542154432104
  | 5, 0, 0 => 0x32154
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 28 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3070d0ab60dbf24cf83d2549
  | 0, 1 => 0xbf6
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7fc0abf03ffc0ff8fc0540
  | 0, 1 => 0xfff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_27 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_27 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_27 == dom_27) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_27 goalM u ys) : RunD dom_27 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_27 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 6 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_27 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_27 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_27 roots_27 goal_27 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_27 goal_27 := by
    have h0 : isConstB dom_27 goal_27 = false := by decide +kernel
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

end S_27

theorem low_27 : Lower dom_27 roots_27 goal_27 6 := S_27.noCircuit

namespace S_43
def pairsG : List (Nat × Nat) := [(0, 1), (3, 1), (3, 35), (8, 9), (11, 9), (41, 9), (32, 33), (41, 33), (34, 35), (43, 35)]
def r1sG : List Nat := [0, 3, 3, 8, 11, 41, 32, 41, 34, 43]
def r2sG : List Nat := [1, 1, 35, 9, 9, 9, 33, 33, 35, 35]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [47464405074177]
def xsM : List Nat := roots_43.map (· &&& dom_43)
def goalM : Nat := goal_43 &&& dom_43
def NN : Nat → Nat
  | 4 => 10
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xe9397943cb178e05c291f241bda03d2abc0e117b67d9f5dd4d45e4873869959f36835fef2eb7e5eb
  | 5, 0 => 0x3869959f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0000000a0050500000505f0000000f0000f0000000ff0f00000000f0000000000c0c00000c0ca0a00000a0a
  | 0, 1 => 0xa0a0000000080800000808f0f00000c0c3030000030300000000f0f
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x510c4350b4a350435094510843107435164351043104432104
  | 5, 0, 0 => 0x35104
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 44 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xac149ae147f82a0c5ab6
  | 0, 1 => 0x2a085bf63a41f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe0000e3c7f1000c13ff
  | 0, 1 => 0x3c4c13c43ec3b
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 10 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 10 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 13 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 13 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 13 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 13 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_43 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 10 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 10 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_43 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_43 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_43 roots_43 goal_43 6 := by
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

theorem low_43 : Lower dom_43 roots_43 goal_43 6 := S_43.noCircuit

def isoMv_57 : List (Nat × Nat) := [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_57 : Lower dom_57 roots_57 goal_57 6 :=
  lower_iso isoMv_57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43

namespace S_59
def pairsG : List (Nat × Nat) := [(0, 1), (3, 1), (17, 1), (3, 35), (8, 9), (11, 9), (25, 9), (41, 9), (10, 26), (11, 27), (17, 49), (18, 26), (19, 27), (19, 51), (24, 26), (25, 27), (32, 33), (41, 33), (34, 35), (43, 35), (42, 58), (43, 59), (48, 49), (57, 49), (50, 51), (50, 58), (56, 58), (57, 59)]
def r1sG : List Nat := [0, 3, 17, 3, 8, 11, 25, 41, 10, 11, 17, 18, 19, 19, 24, 25, 32, 41, 34, 43, 42, 43, 48, 57, 50, 50, 56, 57]
def r2sG : List Nat := [1, 1, 1, 35, 9, 9, 9, 9, 26, 27, 49, 26, 27, 51, 26, 27, 33, 33, 35, 35, 58, 59, 49, 49, 51, 58, 58, 59]
def mpG : Nat := 0xfffffff
def pool6G : List Nat := [47464405074177]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 3 => 1
  | 4 => 80
  | 5 => 1433
  | 6 => 1955
  | 7 => 416
  | 8 => 24
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x148bb640
  | 4, 0 => 0x98b02874983c3ac494341a11908a4c398c6e09b08b201199858ed7f182f9449a8068bb197d2ca5217afac2b67998f0637021271c6f7fe38267a277b36548511263b4e0b760c4bfbd6084056f5e32392a5b99d4b25b77606b59d1d9f9596bc7c45417270953a930c1532506824f492ff844ce01a542810ab33e267da73d36c6a63b00afa93abdd10a3a70ebf53789a2f935c5444331b1ffee314b0dda303d26c22ee744072e50a8002624995d23b0a075206712671e8d8ec11e6ebfa91d12e5b21c7e48011b1f200b1828b4f517f4d414155370d01211667e11a5cbf9100ecd360ecc8ddf0bed0d890bbcaaca09f6e3fb08c244f008659dca05ca56e10467d214
  | 4, 1 => 0xf5b081d6ee72c515e1a35c2edcf5f2aaca8e2ff1c8976b29bd499829b3b0d5a4af3647d7ad612d72a4a0a14fa3b2b1dd9fc227be9eab7d189d0e2c5f9c65ba26
  | 5, 0 => 0x690dad9066a6baa0631666d060d93c40602769105ec85ac05d53cb105bb7c0805b543ce058a2ad505805563057a934405746c440543966e053ff4f80511f4c4050a366b04f35ce304a14417048e7e970415b2f00409f1540407348103fd7f7103fb8dfb03e4b47903e46a2703e1e3e503b049b1038e7f950388926e037639970360103903245fee030645ec02f5773902ed56e402e6455202bddf3d02bb925e02a82709029b35fd0285ef89027450ee025a67870256d8170256a570022d87a001f3fbf501e8057a01ce700001680ae3013d9c650135c53900ffb9ec00fc92b200f4492d00ddbd8c00bb919700b6114e00b0b1d7008f80b20051545c0043a4b2
  | 5, 1 => 0xd63e89f0d24242c0d22ddbe0cfbefcb0cf03d490cd86c0d0ccbd5110c8b1a5f0c1d882b0c1a81640c0237e70be138c00bc939240b5e8d930b33c3fd0b09aa240af118bf0abb302e0aba4f400a8a46270a6199e50a47f8a60a46b3ea0a4348aa0a3568b70a1c57880a15b98409de46fb096722e9095a102b0954f4fd0952b51a093bc9f9092c41aa092398fd091aa6ba08ec1d8808deabae08928fd5089081b108897ceb086c1066086ab43e0868bde80843202708166e8307f9d5bf07e4b44307d46081076bba99075692f00750643b07463ce8074547bd06fdb15a06f7557b06f1ba9006ee165606c183df06bf230006b62d2f06ada57b0699f1b30691cb0e
  | 5, 2 => 0x1382dfff137e650a1375b7a6136fec09136e010a13620100132f4e321327eeb413261ca112f72caf12f38fce12e4ad2e12d53e3212cc6e5d12a834d7129c04b7126b16a51266466c125c0ac3124e54a8123d2a1a122761cb1223e4b8120a439511f57e1711db99d31197ce111194f522118f97c011752f7b1160c44310f2052410b098a810946cc510931e26108595451064c85d1054cb7a103b8a611036d839103376390ffa71e50fdd0e790f8d9fad0f4b22e40f3adee30f2ec4b90f134b970f0db0d20f037e690ee049e20edd28e00ed32df00eb2539f0ea4d4280e910d5d0e85414a0e73f74a0e6593ca0e6054b90e50c9fe0e4263a40dc47ac00d79f72c
  | 5, 3 => 0x1a47ba4319f05a7e19e7a80519bde1e019bb0e0419b0dd0619885ce019866d6119780a08196e3e27192af490191f2c1919072ec618f726f618e1ff4d18d96f71188cf6231882c1f918612934181e73271817b20a1805066f17d61d1817b1335c1785ec2c1765cb44174d2221172664cd16df5ee016dd371216d5263c16c9e4121673f6231663a5bf162fc7a01627b41315de612515ca8abf15c4f59515b02226157185381566c35a1559bc5b1551de54154b301315137a7c14e5642014bb15f814a6224014a5d0fb14993b5a1497d20e149228de148ff049146b1ad514669ccc145bf73514554aac13f3439913d9c31813ca5b2b13c34dbd13bea68713954926
  | 5, 4 => 0x22bef5a9228069cc226fb488223705eb22189dec2212da7521e3540021e1edd421d9d8a821d38bff21805a24217c56702160ce472139630420f430e920e91bb020c64b4020719d382057cff220428b841fe5e5a71fb1e4c41f8b85b21f333a431ef5959f1eebcb1b1ee39ef61ecee22f1ea6025f1e993ea81e87e7281e43c5491dfd64731d91a02e1d84da061cd422c31ccd71741cc222eb1ca11cd61c9ed7431c7ed6101c7b10781c5b96101c4da7d01c32a93c1c2b91e01c23798f1c0f4d131bf534511be5a96a1be308d81b7ef29e1b7a3f1b1b71d6391b536f871b53582b1b01376b1af5ae831af0e8511abac19d1a8d275d1a81edf41a6b72a21a5adfd9
  | 5, 5 => 0x2ac1b7d92aac22ec2a5649632a1210ca29fcc79529f9b73729f578c829e5e5c929e1e19529dc9d9e29c8efe629b26bb529af5f2b29a857db294c2031293fc9ca2938fcef2911c53328ff0a8128fe87b228a5e31328a1acb6287a4c7f27f6ccc227d05c3527cb0320278a8e6e27882bf826f5c4cf26cc8f6826c2124f26b6a7ec26b63db826a7b32c26703f37264120f8262d14b52617982726141ec525b8066e25560a5e253e9bad253c66e625063f7924ef615824e81d2924d4cd3224cdcf9e24bedb9724ac30da24980afe248a2cdf24734be9242ac3b224163fa123db69c123cc712323ca7c562373db4a236357a3234f77f02347f0ec2313477322f158b2
  | 5, 6 => 0x329a194d32925883327f0f39325d695d323bc85f3228159a31f8311631e859c331d94a1c31c820fb31c3175731a80ded315e318f30fcb51d30efa5cf30e1651c30aa992d308101fc307f0b663070c6403059db0f3047019b2fdcab6d2fabb5022f962f1e2f91c9742f8eee3f2f5911372f4793972f4426cb2f2344be2f0a08232f0011a72efc129d2ec11f5b2e9ece632e7a80982e4b5b662e4a6ee72e4473822e3bbc8d2e230d932e18d2412da13dc02d6b49f12d5c8ae42d526bb62d0c5c352cbca5fb2c5e76b62c5bdaed2c30095b2bdcd3972bd684932bb71b882bb020b22b9208a32b7470ac2b66eb112b4fe1fe2b49df182b3260b62b1cdd962ac21c92
  | 5, 7 => 0x3a88538f3a8214fb3a7996bf3a685caa3a20c40b3a1af6f339d6cdfe39cd295539bda866398f1fde3981707b397d8db83957e5ce390e34c538f23ffc38dee28838cb87df38b511fc388898a53858689d38229c32381ce000381947ff37f2cccf37de54a437d1c60837c8093e37ae9f9737ad9413370684ab36f8517436bb738c36a933f4368e956d3670acf6362b05f836188193360d5a6935b418e235929e15357a04c63570ecdc351f2d8e3500950d34b3c6b0348ed30f3479cbe0344e528934491b1f343b5f33340c6fb133cc339133c71f2e33bb6f4733a5e27c3366d6d03363b60333066da332dd333132db552632d195fe32c26af432c1fcfc32b7ca4e
  | 5, 8 => 0x42de2fe342d6e5b742d055c0429ff4e4428013bb424ecaf24239bc96420fc2de41ef531641d8f52741c85ab641c5d91f41bb47264182f65441794d3a417783af4162c843415627ee41299b1140ee395f40b6c6e03ffb9e1e3ff751fc3fe7ac813fd444d63f82b0413f7923d73f6f53643f2a2d023f115c793ed9d9373eace9483e978ee83e2a93be3e1987e33e0c5ffa3dfae2383dfa87ac3df6c88c3dcbf9093dbeee2e3d8a7e9e3d6f95313d4fa26b3d3262183d3245243d2dbb403cf3f3da3cd92bd93cb5c9043ca3a3563c901a7f3c844f523c369e5d3c2a20283c022f9c3c006d943bd89ad53bd3a42f3b33b7733b0706b33af92ec93aed32a93ac67f39
  | 5, 9 => 0x4c3d8aab4bfdeb024bc3da9f4b90e8c14b70a6474aed68e94ae9e3b64ab512a24a7d5fa94a499cd74a357ba34a3042bd4a1ef78a49f5047a49c3002d49bbdded49b98363498df06c497e392c496537b849611fad49577c50493a544448fb44b548eb3d9548d23f1148b114b5486b2a9a486908f948647ca048604741481b2f77479fadff477b11114764d5d047490c7946c9626946b04a274685e6a04681cc06463e90464629a79245f756dd45d9bee645b5e43e459941374586913d455eaa9c453c068944f1496844edec8444e1cd9244c40fa444a9eeba4489aa344471e989446a160d4409980643f70da643e542cd437fa8a74375dcc642df4d5042de3be1
  | 5, 10 => 0x53a7f7f653a70fcb53a4c6c75376dd5a53769bcb5372377b5334f326531e234a531963d25316a517530c977153062a015301a33852f0468d52b7b59d52aa374d52841b92527c550c526d6d6f5268c7da523baa2152022d1a5201008951ed40ca51c1e9bb518fca97517433a9512e6d7e511ccb145118e85d50c66b8e506d50f8506d0f88504e46db503d14de4ffdbc724ffa7ba34feb54f64fbfa50d4fb4a0204fa2c30b4f9aa2b64f7357a44f6891984f62ea224f5b530d4f5493354f492ff84f1b50d24f0b9beb4f095f504e9fa99d4e91cb7e4e4e4ac94dda3fa34daca9ec4da20e454d9598764d73cdd24d4d35024cea24e34cda158c4ca22e2c4c789f06
  | 5, 11 => 0x5b9412965b69c4165b2d65085ade32535ad980b95ad32f535a890d215a79adde5a74cf4f5a0ec06059f8788559efe8fd59ee659659d7409459b55020596b9836596a20385967323b5950688d59294264591e500658eeb04f58b0fdf458a7e6b858a18b935856b87a585591695809ee3b57d4b19057cb46ff57c6544357a28dd3571a75da570ff5ad570f4606570c8b4756fea3bd56f3ffbc56e2b48956a69f14566ccc615664af8b55fc460655fa3d9855dad8cd55cd2a8055a6c43b559e301855781a2b5565706f5555b83e5545c89055306ec654c7f5cc548277ed54704c9a546ce641545687e8544c65c654043de354025a9a53ee72d153acaa1e53a8d0dc
  | 5, 12 => 0x65eca1846584c9916583f755650e463164ed762d64dd3dbf64cf317d64737c046462c7a46442f64364212c27641c5d0f6412cc8163a8ed15639fd24e6386ee08637bbfe963748e88635f846d635debe66351dff7632f555b62ec41da62e7e5b262d3267e62bec4c262b6a46d624c83e9623380456217221c61ba06b861b47b7c6158cdc16138032260d12f2660c3122b60784b9560775ed5603aa432603207855fac89ad5f7df9895f7b34a45f61004c5f1988375ef0b6575e9f55455e89f8a35e63b9045e1c458f5e01e50d5ddd265e5da5ccb65d9d9b0e5d6edd435d0f9c055cf78d1e5ce641eb5c751b0e5c6a9df85c2a02e75bc9d6495ba2f45b5b9dc8a2
  | 5, 13 => 0x6fc3f88c6fb7fd956f68efb16f57dd346f43a5286f0328606ee96c316ebb10d16e6b5eb36e59dbca6e47054a6e2da5f66dd799be6dae87966d8244166d699a316d5705866d4b27ff6d3e36d16d3052166ceaeac26cb265a66c73d2fb6c34b1e86c12cc736c1147e66bc6ebaf6bae22d66b9f523f6b4cfdbf6b34f43f6b26977a6ab1241c6a66e48c6a23ebe86a0d955169ec57d069b5d0036989ebae693a36036929262b691683b768a19306689a7c71688cff186880cde468504694683ee7b167e1783767a7b58b679b6e82677733d06771bacb6736e06b670c46a46705693466f3ff1166e40f1d66c6249566c097ad66983946664d234466462cfb663ac298
  | 5, 14 => 0x7b2c26bb7b2270bb7ac0541279fbb8ac79e3a9ac7989d388797e7a267932c0af785db86a779980d1778252f6771a99fd76f88f2376f2f97076e7a8e776c9a38a76bf5c9c76ba60a5768b6e7476688bd2765771ba765576a77640a610762d4ea07600420475f9152975d32cbc75abd38475993557757bc2d9755619cc75532ee5743577ca74085c5673cd35cb73bd2f4473a62799738f977c738ebb1c738adc91735f1aef730ea28e73074edb72b8b354728a884f728178867247a38a7225a9bf71c4cc4671987e7e7175ad2e716387d271280bd0710f2d0970e8bd5170c38b737097f02a707d7bf2706ef9f57053aba9700476ba6ff4e0ec6fcb1c476fc6baff
  | 5, 15 => 0x86dd499086dd2c9f867bed34866a9e39861b9032860c22518571fe5d856f7b2585668197854a14e484b95fc584ae2d528465e83e8451fe75842ea9c1841d242a83f604358374e5d08309d61782f7e0cc82d6d8c582aee3648270b1f38241ea22821e38ae82042e6781c525ea81b5a8e68197b62d814890ae81215cf58105e33b80746b00805ac10c8059b3e1802767c9801bd545800d64187fe2776c7fc44bfe7fb57f947f5bd4d77f0154f77ef958f57ebd20e07e7d0efc7e3677c87e0d12d27e0801c57dc901907d3705dd7d2dfde47d2ca5217cd3070f7c885ba47c6594d77c6129577bf2c4337bf250e97bc9885a7bbeff897b9eec407b5754f37b42e5c5
  | 5, 16 => 0x93e5370793d6478a93bf6698935c6135934fb56f934eb9ee92eb4c6692d7470c928c708f926962d391df1ca8917e5f6791715b769163dfb1915465c99134b934911dc9a99106b8339103b3f090857bd39048c6e98fccb4d28f96e9be8f5b16fd8f502aa38f241dea8ef08a138e3f40948e32b8098e23c4498dbef4008d7f76888d2ce1288cbad1108c5917558c278d9d8c0c6f108bd105188bd08c608bc1a5578b132ca18aa4f7e88a987d948a597b798a4ce0cc8a048e6c89aff1be899be35d8999027f897d3f22896a88e789544481891e9e52891e23da88d9271888c7d53b88bf2a0488a9aba58877aeca88352f618823e42e8813fb1a87b6f1bc87517981
  | 5, 17 => 0xa1549a99a0e5cf95a05549d29fd0c73a9f9f67889f57831f9f4271609eff4f509efd12619eb1d8e99e9e84c59e30ade39dcb61179d4860519d253bd99cb395c49c96a0aa9c6cf0df9c6a5c979c6832109c350fab9b7ffa939b7b0df89b73557d9afb73b99ad80a709a725f059a4a8e8d9a17bed199f1588c99eaee5999e1fbb09997c5d39980fe92996b5d55996b5ccd99032ae498d8264098bae0eb989d9e159896b566986efa21984eeea997ab6a489747a7b5974742ae9729956f96d9e63c96cfc90696bff234967c9f5e967b7ca695d7ce7c95cc276895c2d0f3959aeb579598ab34956dbaf9955e6087950f434594d55c52949cdadc94378b4b94112506
  | 5, 18 => 0xaf799cfcaf2652adaf030810aec7bfd4ae6d86ddae6d5f76ad5b63a1ad5b29d9ad2e8ec8ad272b92acab55c0aca8a3daaca23805aca113fcac7045f3ac19a21eabc16651ab732077ab514e53ab32a909ab100c3bab0d3a71aac99161aaa35cb7aa2a8859a9f33486a9a2bc25a982b264a970727ca8618c7aa841e92ea80e3664a7fcf504a72c09c1a62fe47fa5d356b3a5d13df0a56be60aa55a62a2a4d9c91ea4c1d479a4bf6492a4bc3127a47319dfa4415de9a440a3cba42d9094a42c8516a418fb65a3ed7f3ba3c41ccda391deada382aeb6a348f630a33a1aa2a3124aaea2ffda95a2795f5ea26aa0c9a2624e58a2609d5ca22c1552a2213b44a1614f63
  | 5, 19 => 0xc12c972bc0a91371c08c5fb4bfddce8dbf3f3fc9bf3d2a75bf29ee59bf05d68bbe359676bdee83efbda83bdcbd5f1657bd499829bcf0481fbc6f3d5abc59c047bc2c7b7cbbdffcd3bbb393cdbb9b1559bb429c86bb23a0d7bb20dd8fbadb989bbac59a21baaf405fba8bb9baba83176bba8155abba47e449b9a4f09eb96a34e6b91d0b0fb91069eeb892fc60b888739cb87a7378b75936dfb702ecc4b700b739b6acd563b65ae3c5b63f6a0bb63eb39db5d8174cb5ba88e9b5574768b55209b2b524c170b4247fa2b4247353b41e5804b3b99276b2e46296b259eb5eb2179626b1f6415ab19e285db1591820b12eca51b100dea6b05f5892afcde89dafb9bb65
  | 5, 20 => 0xd6467013d541ca05d51e1bfad4e27b33d3335133d2cc36bad126b251d0df655fd02bf0cdd01c1caccfd749d1ceb6420ece88d7b0ce844c5ecdd4bfc3cdc7d373cdba8b6ecd891e2dcd5ee04ecd430eaccd3cfa1dccf35872ccf26d5dcc9273f2cc38f4f8cc2afee1cc24032acc00d935cb713a06cb0b6f62caf82e98cad8a05aca85e72cca7a16d3c9eccdcec97bff74c91f5a65c88f34acc7e79fedc7a7fedac79815c6c70cc02dc70a0b79c6d4c383c64ad13cc644b259c5ddbe52c5ccc3cdc5639f90c558f95dc54b8323c520da0ac4b6ccd5c46d4845c4146106c34d2613c318c057c29c7407c232fe10c1a2535ac19916aec18aa860c17fdf95c17e328f
  | 5, 21 => 0xf0faf0baf0dd32ccf05890c1f00daec8ef5aa08cedcc4aeded6d68dbec96fbf7ec2317daebc9efc9eb9a2880eb8af2e0eb7e2376eb071d95ea4dac0de9f27bd0e9bbaf1ee968aaa8e9403cb2e906cd10e8aa7334e7a19c45e7020828e65f9d0de5e10666e5458470e5004665e4437f3ee3c4c36de3021ea1e2ea7b42e2b3911de289d01ee1cd7bf0e1a35c2ee18f7e12e13850b6dfa843d8df480ef0df273f63df216bf6de2f87fbdd8ad386dd5d76f8dd4f7bc3dd08e590dcdc7c8adbb73870db7ba4c1daa972adda30cf23da1f4396d9ea5b5ed9db4b4cd8dc8813d88f1b14d7d08b66d7cd31c8d7c05570d79d7051d7800e39d73e9a6dd6fbea58d6a567ff
  | 5, 22 => 0xffa6503aff8fbef3fec89cd9fec35a75feb3bc43fcd1d89bfc24f33ffb34c847fa1df498f8952d53f85d8893f840a0b2f83ed329f74ba2bbf611d793f5c8154bf5722de8f4ca37ddf49411e2f4812d41f37df8f8f2a0566ff274166af223f341f2133462
  | 6, 0 => 0x4ad65a304618c3e0447e2470427d895041cdd4f03c8982503bfc3b603889f9a038420d203421f0d03386ff0032dbbde0327629f032722fd032586150310b7d00304908302f5773902ed56e402d5aabb02d0804902cbea1b02cb5f3402afc82102a977c4027e8f00026b4288023f954002397f4a022b678d0220f662021f64a402042d1101f3c40f01d0d06801d05f2a01bdf15501bbb1ff019e4829019c0628019a6ee701719af301687b65015c6f61014c0b050147a58f01284dc001241de4011a03a60115659b010aa02300fb0dd200dc751e00d3cb8b00cc993000acd78a00a43ded00957d0700634b24005be59c005bb4930050dc39004112e0002f3f98
  | 6, 1 => 0xa4f965b0a46b3ea0a3944d60a3568b70a2989320a0ed7b90a073c3409d6099f09bf808f09844f070970e87a0963e0b90962b60b09596e0a095072be09310292091e0dfe090c821008e3ad5f08dbcd6b08da61fb08da4f7d08d23aaf08cb3f4f0886f90b085cecca084f9ed8083992580833cf5f07a6493b0773b418076bba990756f211074a470c071e81bf06fa278d06f3559806ef289006e2dcbd06d1e9cf06cd22f406ada57b06a72c5f06a4f58b06799a12065ac5f70658de2f0658a6b0063ff759061ae90f0614922405e0ba4605d4d86f05c7104f05bb7c0805b3e9ca05a1b35d056cd5c0055960d80551f826054e1a53053ff4f804e71d7e04ca23c1
  | 6, 2 => 0x1085336310763b8710573e69104a5b170fe8a5050fd568ce0fc5765d0fb6f6d10fa46e150f92c8ef0f5d31030f4980990f39271f0f2fc3760f2dbf2a0edce6180ec24c770ebc3a320eba95810e66b3870e614a540e5af45c0e572a460e5556f90e2739aa0e1569fa0dfd82790dfaa44c0dead9580de702830de22bf40dd0031d0dcc620c0d9ff5990d8c48d30d6cd2af0d595f530d30550a0d1e07a30cfc85b70cc481cc0caa99c80ca80ba20ca777590c962c260c87b5040c83a1b10c3d23900c38be990c11a2fc0bfe31b40bf6aff00bf1221a0bcf80800ba96ca80b7c70d90b731f980b70506b0b1a02500b0ae2730b03c2bb0abdb1d80a7c10cf0a625f7c
  | 6, 3 => 0x162b4c281608a37f16049ca815dfc6a115df77e215d68d4615ba0beb15909bf21589951915862d3b1573a2c6156358d615622bcc1551188c1519e3aa151777671508aa2314f78c5e14ec6f6b14dd986c14daa84914bb15f8149ac900146df2b7146b1ad514691c28146641a114554aac144cd3f61440a44b13f84ed513e1e8cd13c649f313c34dbd13c3010713b469a7139792b9136fec091349877612de679412db058f12d8e15b12ae272a12960c41128acd4e125ffa721232a680122b63fa121d571612184d6e11d974bc11cc8e3711b51add117e30de11795a4f116d5df4114ebebd1112cd7410fd6ee210f72fd110eefb2d10d36257109f5ec710975659
  | 6, 4 => 0x1c3839ed1c311ffe1c2b91e01c2883c71bfaf8f51bc5544f1ba1a5581b9345891b80b92f1acaa00b1abd542f1ab67edb1aa538101a66f0bd1a56abac1a1803f91a13922619f8e03a19e9044f19de084b19c45e5419a710fc19851220197dccbb197221b9196db5571967cd03195100ae194266c4193f66e6190893fe18f0000118b6cebb188e5ab0187f4ee618674ff3185b0bc61830003c182f5a9a182d5b7c17fe623f17f32ae317ce3226179be0b117796c9017780f8117514c74174500a11742376017172a3b1706e5af1700ad7816fb0df316f300fa16ee3d4f16da5d08169c3030167b2a36167789df1675d0fd16531dc21644efd8163bb799162fc7a0
  | 6, 5 => 0x21129f8c21013bc42100409920f7e7ef20f22f9d20a80f5e2092ca612080b46f207e6375206c2ea52067581620584b55201e2275201a5f671ff21fe41fecb6b11fe4649b1fc69b7f1fc687291fc0070e1fa1580f1f892b981f67255c1f65d2121f5925471f4e1a511f30f4751f18947a1efd7a611eea70ac1edfc0371edd7e361ed941491ecceecb1eb61a391eb258871e8d83131e81444f1e69548b1e56de081e4a192d1e43c5491e3e24361e2d61cf1de8f2771de7205b1dc9e2741db907fc1d828aee1d70b7a61d5c6bec1d46cca61d3888941d3543331d3301321cf4ffd41cf39efd1cd9d41d1ccaf3651c8d003c1c75b1181c7034d71c5359861c464cf6
  | 6, 6 => 0x25a6cf0525a2aa0525899bca25587a682551b650254e958b253c66e6253958cd2536ca10252cee752529cf2d2516ddaa24c7c3de24bff3bd24ba301024b27a5e24ad098f24a933f524a7e0ab249d6108248bbf1a245fe4392446271624163fa1240b6c8d23d8b0de23c5c68023b7490b23a03394238d974c23899f8023826cce237f5e9c2371092e2348de19233cc94c22c2f52a22abc024229a83b02295e7262289387d2229f4022228964f2228958c222715d52204311121f581ed21b99f9d21b53aa621a7a34921a6ca4921a227cd21994e852197c5a4218c7c1b2181d8de21805a242177a4e021770e502175934c21732bfd2148cd0b2142632e21269123
  | 6, 7 => 0x2a8256c72a7caa7a2a4967b92a42b86a2a3a5d152a313c2a2a17450d2a1381ff2a1210ca2a0eab702a03675b29e8ef6729e43b7329df6fa129d664f229bb400029b63ba529a857db297038462948f2fe293fc9ca29329a28292cfe5f2923d4d828fe87b228e86c7328e3934428db7cc628cda3bd28aa4f6628a5e31328891898285b7a5e2850bf30283685fa282ab394282aa337282841dd2809c626280370ec27ca300327b50cc02794c97b27882bf827816a08273593ea272cb2cd2725ebd527123fa026ec559326e7813226e16f4a26d1e3a826c25da326af687a26ae608f268cc29c2646969d2626f9a626249d3d2617329f2610cf252601d22825d214ba
  | 6, 8 => 0x30c6c19f30b568dd30a0816f309e3f6e308cb95d3088981930720a493060454f3038415530208c4630146a7a2ff684c22fd9cc532fcff0742fb8a4452f91c9742f8859322f4793972f444de32f238d092f1241d62f0479462f018e2d2eee9dc62eea31642ed66fbd2ec8de562eadefa42e4d6e412e3ee6f02e3d7e6e2e38a7df2dfe9ca52dfe26012dd955e62db3f0242da3d0452d6fa6f02d3a8bb92d183c382cf5e89d2cf183872cad683a2c9b6a952c81a2e62c72e1272c5e76b62c5a14072c55fbba2c1095352bf40b152bd8dfc82ba2c2622b9069172b8b48392b7939922b787f182b752c972b49df182adffb522adbd2682adb6a2a2a971f512a91b36c
  | 6, 9 => 0x363f96a2363d7ee13628cd65361340383606812935f9b5be3599faa5359822ed3596db743593784f359204e53589534f35859041354fe8a03545f5b93543178c351221f1350faa34350c44f4350a18a034d5a15434b5503c3483af6e3471eb10345c3c443459fa433455a186344e52893429fca93418db6533dda83e33c71f2e33b3b60b33a6ace43396f5bd338667e6332a7f1f32ff06fb32ed33b332e6bf9c32baaf1632b129bf32a52d4f329a2e743292909a3270d03532337bbb322a6179321e36be32197c18321041ec31f3adc631f16bc531dffa6c31db292b31c65e7731a80ded315e318f315af402314b8486312dc1c1310e8f9530f4c7a830dfdf8e
  | 6, 10 => 0x3d620e683d442c463d2dbb403d223f5f3cfcad943ce606333ca3a3563ca1f2c73c6e87943c55f3473c51a1573c4c0e2f3c19786f3c046e2a3bb004033b90a2643b85fc253b8099cd3b71aca33b7114933b6609383b303f923afa0ee13aec3d763abd998f3a6c66fc3a586abd3a4d2db03a384ab73a31799b3a0c6b7339dfb77839ce784a39beb7b8399cf32a395843573956a30f394903aa390e198138f3410c38b43910389c7a31388a1b9f385ec8e53858689d385103bb3839e372381ca567380242eb37fc093737f5f1f737e5595537d958ca37cc195f37aaffe937759b88375b8e3537454767372d094236ec77c336ba92de36ae1be536a999033678605a
  | 6, 11 => 0x447bfe154413db3143ea5ecd43cbfcf343c6705143bb62fd43986bba438e0c00437fa8a74358fa1943575b5a43517e49428a6098424f79e04238cc3741ec053441ebb1ac41a15c47418fe6e0417087224141537a41308ef4411f3e6f40cba12440be499d409fc07f4016a7b3401483203fec9ef93feb420d3fe1ed483fdbfbbe3fccda6c3fa297fc3f95b07a3f7923d73f6b74eb3f68b5743f5e69343f564a8c3f3a0b3e3f36f9fb3f18a07c3ee441903ede352c3ec76f313e978ee83e70bac73e65adbf3e48b9c53e3a64f43e33a7ab3e2f8cac3e207f3a3dffed743dfae2383de9876c3dcf84a03d9484743d8a7e9e3d89bbb03d8976753d7269a33d63839a
  | 6, 12 => 0x4bbcd9454ba4ef1c4b7e46c84b7d61af4b71b2034b3a438b4afd35bf4af24c024a9186e64a8c26414a7c03c74a62cf794a0f375949f97ee149e0933549b9836349a811c4496e22d5492eafb84920331948eb3d9548e2baee48ddf57d48ccc04748ca27d748b9f72648b114b5486d7fa7483a8255482c71b647ed4c4247c6f1cc47c3ced547affa75478385df477723644763a75947490c794739b7e24737eb35471dcf6b46fc9e7346fa5c7246e3269a46e2817446d06b6c46a6b7904681cc06467770444675fbde465679f1464470a6463a47db46379b0e4609356a45d9bee645d1d68045bb86d445aef1bc4586913d45107b9544e325f044c40fa4447f78a8
  | 6, 13 => 0x518b372d514b8e6351109bab5102783250f52e1950d4a3db50d2d96950b30dda50a5782c5034b354502f1eb150218ce6501bed8e501bbd64500970c74ffc27244fd37fe24fbfa50d4fb99eeb4fb416ae4f88e7804f67cfad4f674d0d4f1f05124f1736344eed7ac54eb0b9554e9fa99d4e99e9b44e91cb7e4e8861714e64eb644e4c41494e47c7014e3cbab84e2d804f4e21579c4dfd880d4dbc78ed4da6d3124da4025b4d92854a4d6ef4044d5220a44d4aa0e14d2f086d4ca6f86a4ca2224f4c8ac5cb4c7753274c6505174c6215484c5fb6304c2eb4744c2c72734c1ad3d84c1a46d24c1250dc4c0a56644c07bc5d4be8cbfe4bd563e24bce9caf4bc13e3c
  | 6, 14 => 0x58edd83758bcaf235868ac1b580ff8db57e178c057cd0c6357a28dd3579fa2da5797ffcc578e2cb95788c5805774506f576afdaa574f852c571dd854570fab4e570c62ed56fd873c5699bb655696a4f95691195d567257fb5652ffc65637ccb3561e7c6b5601af4f55f9eba955e29c2c55de4e6455af57c25587bbaa5585ae10556fbc0e556e89b055685cdc551ad0d854c0314354bfde7a54b3760854a61864549b8cb3548c8e2f5461b3185459a8be54582400542e167b53f08e0653e3203a537270e75361ed29535478315336961a531963d252d8538252d4f05d52ce356c52ac4ed852aa374d523241d6522fffd5521a129c51bb7a85519b56c3518fca97
  | 6, 15 => 0x5e87feff5e63dae35e61af6f5e6198e25e569d5e5e4ca52a5e493c545e3673335e326b695e2d8eac5e1c458f5dd032dd5d9b55405d8aeeb45d575b645d404ae25d2b39105d06a59a5d01630c5cf4d2525cd8ecc05c97c29a5c6e891a5c6442a35c5a95315c5400c05c4348035c39ce4c5c0de4495c08ee705be93bc75be3ad045bcde4b55bca67a25bca5c615b86828b5b794efd5b6b58315b69c4165b5a05995b3b780c5b361aaa5b31ffa95b17066e5ae429ab5ae2f3835ade58fd5ad164895ab444b15aad7fd05a7ab85e5a5ff9c75a2ff33f5a2e28bc5a0a914f5a0409d359e9e90459defa8559ae457c5960f245595e3bd1590b246559092ccc58f1d003
  | 6, 16 => 0x649e736e647b2ff0646c32f364699eba644448326442f643641bd5586413df9b64112fd063e4147963aaa43e639dd3a963898a7a635f846d63508bcf633b63b76337bb3c631c1442631241766303636d62d3267e62ca450462af5bb562888237627c153d626757bd6236e0eb6233790d6222547d621ae0d7620d532961dc6cb061cfc925619a1df161947c6361923a626186d271617e061f61423f3f60db2c2c60cce7b760c3122b60784b956070df0a606827d560509b4a60400b1f6016b9655fddea125fb8d7c45f99a3845f968c355f90f1ee5f4ab62b5f48742a5f26cc2d5f16e8875f0d46445ef27cb15ef1b2fd5ee4a8225edd3ff35ed9e9945eb3f076
  | 6, 17 => 0x6b80283b6b26dd0e6af1cfe96ae2f22c6ad2e0a26ab698056aaf4e376a970b926a63ce796a2bad056a2b0f5469f5251769e39a5d69d19ade69cefbe269933dbb699167cb696d0a13696424a6695a7f9e6924cc3a6917eec26917403768de693668d5cf9968d18ff568b6b4d468aa788a68a4bde0689a5c576890bb67688cd0e26889e1d1687b766a6872a021685a7c9d68516c6a683fc1926837066f682e6a126818ec6167fe672b67b793fa677733d0672b5cf0670c46a466fabf3d66f07e5966e9e90c66e8985c66e107e366ae241166a3b9b266788788667211096671aa26667079e8663ac2986621170e661f6d8b659ff4b5654ad4ea64e44bba64d30087
  | 6, 18 => 0x72e0633d72b8b35472a6e5e4728a884f728038f47256b4847216ab467215c01771f9652871f0fc117175ad2e716ad64a7162fa98715d64c8714a75a371250fe170f75e9b70d4d1a070bb4b4b70a9fb97709478497075b74f7073125270711bd67068ac50703c5a737016c2216ffec0b26ff4e0ec6fe0c4776f9eb6576f80445a6f5cdb336f267e8c6f1fc9a86efe234c6eecf4856ee96c316ea8c7416e94fd9d6e9211f76e84513c6e5a87dc6e577e8e6e2441e56e0dc09d6e00376b6df7ffd56dc3019c6dbc82246dad31466d93874f6d8fcc1a6d555b306d380ad06d30ddd46d21a3a36cc3679c6c9dab936c6578936c398a5a6c1637726c14712e6b980ced
  | 6, 19 => 0x7b1c70c27b0e85e97aa338077a8f752e7a511c177a1a64ce79f7abfd79eb3b2179e036cc79bd0510798dabdd7927fa5a78ff942178f38eb778c6313b78b7157678b4374978a2ec16787ef78a786c4ce37848f1587846c111783575de782bb0cd78266ff9782094dd77f3bccf77de6bd977c9907d77b4d01277894b7c7788b5fc76c942d876a4443d76a13e697694ec3b7686d7447671a9b3761d4bd876169368758a9bd5754f7ac475467192753a7abb75197609750d6dfb7509aaed7504d45e74c6618e74ba76cc74683ac3746416897417683673d9bc3273cd35cb7393c56373616415735f1aef7358d2ab73260255731b10697317d14d72f46f6372edaf2c
  | 6, 20 => 0x84c0d86c84b2733784af8ebd849d4aff8466ae918440437f83f6043583522d7f8328995782e5501482dd1c408291771f823c0f118225c3c8820530d382042e6781e3952581443cb8812576f380bfb19980b3a66a809ed45e80746b00805c17ea805236f1804dd559803f422b8031d17d802e10b78012ba567fe2776c7f8a982c7f7fb8ca7f758de77f7370107f482ee87f416f007f3072e57f2f1f9b7efc528a7ea2cc317e97c2017e561b497e4844537e3555f97e2a12c67e204eca7e1220117dd5d5b67da3f0187d4c65667d19cb547cd4aff07cb1d5ec7c6460c97c5e4e6d7c3341ee7c03ec477bc9885a7ba45b957b9b29057b8ea1d87b29e2fe7b1e3279
  | 6, 21 => 0x8e02a6a38da572488d92e98c8d84a4218cd761338c8aed638c7897ff8c53daab8c3c2eb08c08ceab8be91fc38bc1a5578bb645c88bb2eab58b939b4f8b8e71108b6eb3528b4eaf9d8b488d9a8b42871b8af5ccaf8aad39468a96d33e89b7579889a9368c897a5527891fcf6288ed226188e27db688c625e088b8b0e888a9aba5888f03a4885445ad8850daf3883e11d288352f6188326e23882d64ee88266d038823e42e87d883a087b2e2e48798d887875e1704874894548747e98186ff2bbd86e6aabc869a76c48697d425869040bb867c16e2865966d0862ad23c861a5b4085f7a37c85f0c72785ebf09885da949d85becfd3855edd958502334884c58c42
  | 6, 22 => 0x96e4b52c96ca345396ad774d96a54a3296a078db96894e1096809876967a59a6965a0c08961dd61195fb970795f88d849581d93c9567e8079560084d94ff762c94e0bec194c8d87f94bcae20948e9e009481bb68944cfcf79443f9269441993994393311941697e993dfc3e1934e8eb59349b826932ceb889324bc1692cc13e392949db7927046749254bd189239a25b921e9ffa91f876d491e6ed5791bd6106919ea00c91715b76915465c99149c1cc912193fb9113e54390840a8e907eb66690753431906c78e590646039904a863a902992d88fa740fd8f8041d08f58897b8f3a1fc18efa29358ee38c028e9bdcca8e99398d8e8bedb18e31b43f8e23c449
  | 6, 23 => 0xa05229f39fced5459fa2c8f09f7f04069f7661b79f150c9a9eff4f509eaf42799eaa6bea9e7b78ee9e49b3ec9e3ededf9e3a08509e30911b9dff4cd39decbbd19ddc4ec19dd6d8d89daac0cd9d9cbb789d7f53be9d5a2d559d4e7ae09d4433f29d386c889d0ef0249cdb76109ccd11aa9ccc103a9cb705f59caf53bc9c682ab69c5ef7f49c5a8d2c9c49d3fb9c2669f99bd8c10a9b9696a99b73557d9b481b8d9b47d6159b091f899a7002119a6feb619a6273a999fdc88a99e31cfe99a00bd0996c41a9995883549953bbe9994fa1e1994e779198e9756998d972209891de1c98845164984a54249840c9cf97bcd79e97aea6de9770f23597583902974adc4d
  | 6, 24 => 0xacd8acdbac4f88f3ac2d6267ac24f7dfab4b065bab28b3b7ab1126b5aac376a6a9e199a5a9d88a6fa981c8c3a9325c38a92371d4a8e00b25a8d44127a8c6c178a8307b8da7d46140a7d30bd6a78dbd31a7824f8da7484e99a7362c47a72fec1ca7286233a6f5d577a6c5ebfca6bbcd35a6aee591a6953519a6887a7fa668c7f6a618ebbba5d8777aa5bb8f45a59f1bd5a5255340a4709ef4a4571b33a440a3cba42f900ba3ff4a9ca3c9c339a3966be7a3954a7ca38717d5a35c388ca355abb9a2ffda95a2bbd5e8a2a44eeaa274cad4a24e5fb0a245ae1aa2080f4ca1fab677a1f3eb45a186b22fa178a9e5a16cccd9a15f84a5a15e443ba10c0ec7a09c58cd
  | 6, 25 => 0xb7b9908ab718d2b5b6f7cfe2b6d6d500b6c6d4c5b69533f7b688f10ab65bb2f5b627fae1b61a55e5b60789a7b5621bceb53e376db4f380a9b4bc8983b401d78fb3b9db8fb3b99276b3ac6dc3b37dfef4b32f5102b32a4245b30fd614b2f16417b2eb0cf7b292bd3ab271c9d8b20453a0b1fe262eb1fb8f5fb1ed2c06b1decb33b1c33376b17b7225b1591820b11aaf36b0e91395b0e43d06b0c9d09db088ee3fb05b3e09b0524cbdb02e1643b010212eafef603dafb924daaf799cfcaf462bbfaf415530af404625af2f9404aeff1badaefed914aee0181aaed38f28aed32463aec7bfd4ae8465b0ae6d86ddae341e43ae1c2f2fae179a1bae163d04ad9cccc2
  | 6, 26 => 0xc4034cd6c3e14e01c3d9274fc3cd37a7c3be0461c3b503d9c363dc01c34d2613c329394fc2f82eadc2b28ebdc2a192a2c2606500c232fe10c2190bfdc1b2a9c7c192956cc1894b7fc18091e4c15b6c9dc14110b2c073dad0c036ca82bffd4df6bfddce8dbfa461abbf8fd7bebf5a3f77beffc195befe0d53bef78abcbec3f718be2ae66bbdfaae7bbddaeb48bdcc1a04bdb2917dbd54a05cbd053476bced8067bccff323bcc07c14bcbe1fdbbc9f2746bc5f363ebc2eb8d0bbe5ae73bbbbbe16bb0efb34ba8e5bb4ba6a0e5dba125e26b9a07002b908dabdb8ee492bb8d27a55b8c09a81b88f6bf2b87176ffb84a9797b849a9feb8286ba5b82706c2b8242229
  | 6, 27 => 0xd140a9ddd0faf1a8d0e99b1fd05dc5d2d05607b8d03d4c84d032dc25cffc0d20cfad4e6dcf7e460ecf30958acee91731ceb3a6d8ce10085dcdce5dcecd8c4f25cd891e2dcd4b8f6acd430eaccd406720cc7d5bafcc4a31becc37459dcc0d623ccbdfaa51cbc142decb5c2bd0caf02a97cade44d0cad8a05aca76e171ca700130ca650e29ca1c9840ca1aedeac9f71dc3c9d5535ec9ade8f1c9ace7e6c96acee8c90e22fcc8514af0c7f19d17c7e37840c7d7ce4ec7b762a3c7b32a69c7b1633cc7a7fedac756d7d6c72311b3c69cceeec6907778c6559e90c64e3bfdc5eeb8e5c5dd817cc5cddd7ac598d3d3c5700b44c51213bdc4bfa05fc4bd01d4c4472eeb
  | 6, 28 => 0xe0eec47ce0a98c45e0800fe1e0232248e0207379dfe30ab0dfcae827df6bc221df182a23df143de3df0656dbdf04e371ddf761f2ddb4abc7ddb46de8dd4f7bc3dd3409badd0563fedce5d9b9dcad0552dca93faadc512c56dc4139a3dc3b20a1dc0fe5bddbb40069db7950efdb675bd1db1ca8eedb1ab155dac958bfdaad3b1dda93e94dd91be07fd88f1b14d81ca433d7f4fe56d7dc76a3d753d634d7529905d750e39ed7030e84d6ad6a45d66bea8ad6306835d602128fd5fe7452d5ef881ad5de26b4d58e1e51d57ca830d5778802d5770f4ad4ec02b3d4e27b33d4790524d443c65fd3f4055ad3d65027d3ca6918d39ab295d39200ffd25b61b8d19a6c09
  | 6, 29 => 0xf4066f6af3fa0dfcf398f932f2afd637f2638794f223f341f1f6115cf18240daf1556dc2f0dd32ccf0dc2aa3f0348999efd66769ef78cf28ef520349ef28a889ee866ba1ee82f3c0ee62b411eded3c29edcc4aeded8e2919ed89aa4aed6ebfd1ed386197ebf51ee6ebd82895eb81f67aeb57be99eacb4e2aea7fbd70ea7f4cafea370bb9e906cd10e905e36fe8bfa89ae81a287ce7456e76e711370ae7066a39e655ccbbe62d59e1e6215e4fe5e5ea91e5db25ffe5d45fbce5520ea9e538c0aee52190e2e4f2db4ae4ddec96e4c27b57e4337a17e3c4be77e38fb40be307fa88e2c3367fe26f0d71e1cc9e4ee1c69957e1ab280de1a27677e15f2816e12c8e4f
  | 6, 30 => 0xff8168a2ff13f26afede5a23fec35a75fdc4daeefdc187effd61eb87fc80537efc719b13fc439a12fc24f33ffc15fb48fb64177ffb051340faff53c3fa6642c8fa37f482fa2f28b6f8ed67e4f840a0b2f7ceb243f72afb4cf71658e7f71429d6f70d464ef6a070bff6895cbbf66e97bbf5ffe320f5dea34cf58ba453f54129a3f4ca37ddf4b2e25af4826a58
  | 7, 0 => 0x1a901e091a4d736b1a14885b1a0fb1cc1a053ebc19c45e5418e499a017d2f6671742376016d7f0e016d186f815ba0beb1589951915862d3b1468f87a1464c7e813a139f0134e83c412edf1a3125ffa7211fc396a11ac5fa510e85762109f5ec7104786800fd568ce0fb6f6d10f0260ba0e72666b0e6d31dd0e6d1e690e5af45c0e310d2b0deeed580d6ebd470cc750e90c3ceed10bd6e5ff0bbf8ee70bbb60490b865eda0b342cee0a625f7c093102920921fd80090c82100718309706b4a15706a72c5f058c315d0564f2f40489176f0458878d0447e24703876782030c6ee302ba013b029e0a340259b6e90239403801e47fac01dfea1000c68e6800591830
  | 7, 1 => 0x35db991834c550773483af6e344e5289344b04db34244cd33416765833dd8ea333c71f2e31a80ded31591f8f30983968308138b13060454f2f4793972dd9fd012dd52a4b2db806ed2d67b4132d2ec19c2cc19fda2c984e7c2c72e1272c18e5692b7939922adb6a2a2acf4e2b2aca779c2ab4762929dfe903292b7fe526ce869c2652d62d264bdd1325f3c55f249d61082476f5f62474b238246fdba9245bffc0240f300f240767322329e7052313ceb721c695812169762d21649f9e214ab40320ac4b2220a80f5e2092ca61207b194c1fdf87c21f67255c1f65d2121e4484171e0163cd1c311d641c2d5a561c2b91e01c2883c71bc5544f1afd6b9b1af627c2
  | 7, 2 => 0x536603795347686952e18de052825055523241d6518fca9750fd74fb50b6e673501b71054d507cb84ca2224f4c71e21e4c2eb4744bc13e3c4bbcd9454b7aca9c4abbda994ab1230d4a25c1144a19b33049ce25c8495a244b485e7ca7480b13b746fc9e7346777044451122b944c40fa444a518904442ab3143cbfcf342e8a51642ab3da9423859804117d9d840d654c540d17e3640bef3c1408ebacf3fa6660a3f6af7753f6479383e9b48293e7591563e70bac73dffed743de9876c3d6f1eff3d4ba73d3d45a29b3ce606333c8ad7983a63065a3983e33f38c9eb16385ec8e5380242eb37b9a1d8378eeb79370b87d33706b14436b7c3eb36af15f8364a4db3
  | 7, 3 => 0x6fe1fc7f6ecbae436decaa006dc3019c6dbcc28b6d7f33c86d380ad06bac95bf6b848a006b7825c16b26dd0e6b1f38d569e39a5d69c0e2516993399b69872959696d0a1368b6b4d46890f39667df950a67920e0d672497d5670c46a46655fe5465a324a764a556906486d202641c84cb64195bca640fd9c6640d73a761acb03860ad68995fa23d215f9e7a135f99a3845f90f1ee5f4ab62b5edd3ff35e6e8b585e63dae35e6198e25e119dbf5dd032dd5d31e4305d06a59a5cf4d2525cc46df85bafac8c5a42a6b55a1cbe715935bcbc59092ccc58f1d0035777458f56fd873c56c48a8d545ec2f5541ee3ac540a89c653f08e0653de039153c2227e539d138e
  | 7, 4 => 0x9e66616499e6bcf1997946b999132926990e529798551e1797e33a6b96a54a32961dd611949eeb84942a33109374a8b292cc13e391784a879113e5438fe0d38a8f8041d08eebea598e23c4498dd2c9058da572488cf801338be91fc38b8e71108a9449448850daf3883e11d288352f618823e42e8816384d8747e981868989578616d16283f3b09a83863a6282d598f5812576f38114018c80ae66f57fad04137f60166a7eb2c7de7e247a307cdff2217cb1d5ec7bd9fea57bb003667b02583c7a28e3a87a0369e279bb6d70795292f678cfe2db775d86a777597b31757f62b27504d45e7407ca1a730a829272b8b3547216ab4671f4eae17023c50b7010d409
  | 7, 5 => 0xde315142de2e8696ddbd1ad3dc502ae6dc3b20a1dc3084fbdbc30ec3d88f1b14d6dc53aed5fe7452d57ca830d4ec02b3d4c381b3cf7e460ece1d5439ce10085dcccf1c41cb9c2749cb321019ca1aedeac84a408cc83e44ebc7a7fedac5dd817cc5700b44c56b0a9bbffd4df6bf8fd7bebe7377f9bc5f363eb9cc79abb5495204b45d1aefb3e83135b23cce00ae49616ead6b8212ace314b5acde3e26ac759e7dac70c7eeac2d6267abdca25eabc163c1abb325faab45afc2ab3e2563a967b509a8d16653a5240f61a477e773a3ff4a9ca3f04d9fa3954a7ca30556d4a2bbd5e8a24e5fb0a17c7881a10c80aea0863de9a0379c47a01711039f150c9a9e99734f
  | 7, 6 => 0xff8168a2ff13f26afd61eb87fb854e1df9248aaef87470a8f7ceb243f76bf9e9f3959187f33df63bf26a795bf1ba812bf18240daf14d9666f1474e22f128d277f0dd32ccf0dc2aa3effdba4bef92fa52eec460d1ee82f3c0ebb17d13ea42dbb7e7066a39e63fe7e1e5ece2a2e59d0667e3c4be77e233b50fe194fb80e09e1052
  | 8, 0 => 0xff8168a2ff13f26aebb17d13cf7e460ebc640ccdbc5f363ebb341e12b23cce00a967b5099374a8b29113e54389a9dbc0771306257407ca1a6ecbae436cb2dc48638b81de5bafac8c4638bc0343cbfcf33d562263104786800f0260ba0d6ebd47
  | 9, 0 => 0xf0260ba
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x303030303030303f0f0f0f00000000f000a000f000a00c0c0c0c0c0c0c0ca0a05050a0a0505f000f000f000f00c0c02020c0c0202a0a0a0a00000000
  | 0, 1 => 0x50505050f0f0f0f50a050a050a050af0f01010f0f0101f0f000000000f0ff000f000f000f0ff0f00000f0f0000f000f00000f000fa0a0a0a0a0a0a0a
  | 0, 2 => 0xe0e00000e0ef0f01050f0f0105e0a0e0a00000000c030c030c030c030000a0a00000a0af0a00000f0a0000c0c00000c0c0000a0a0a0a00000202
  | 0, 3 => 0xd0d0d0d0d0d0d0da0a0a0a050505050000f0f00000f0ff0f0f0f0000050590909090909090900000000f0f0f0ff000a000f000000f0a0f0a00000000
  | 0, 4 => 0xc0c0d0d0c0c0d0d505050505050505e000e000e000e00f0f05050f0f0505a0a0f0f00000505a050a050a050a05f000f000f000000e0a0e0a0c000c00
  | 0, 5 => 0xf0f00000f0f0101e000e000c000c00f0a0a0a0000000030202020302020200f000f000f000fc0c03030c0c0303c0c08080c0c0808f00000f0f00000f
  | 0, 6 => 0xc0c00000c0c0303c0c0c0c03030303c020c020c020c020000f0f00000e0ef010f010f010f01b0b0b0b01010101e0e00000e0e0000202020202020202
  | 0, 7 => 0xc080c080c080c080000e0a00000e0ac0c0e0e0c0c0e0e0000c0c00000c0cc0d0c0d0c0d0c0da0a0a0a00000505f0a0f0a05000500f050f050f050f05
  | 0, 8 => 0xf0a0f0a0f0a0a0af0f0a0a00000000f0f0d0d0f0f0d0df0a0f0a05050505f0f0f0f00050005f0f0f0f05050505c0d0d0d0c0d0d0d000020200000202
  | 0, 9 => 0xf0f0e0e00000000000000f0000000fc0808080c080808a000a000a000a00e0e0e0e00000000e0e0e0e0e0e0e0e8080808080808081010f0f01010f0f
  | 0, 10 => 0xa0a0a0a0000000000f000ff000e000f000e0000f010f000f010fe0e0a0a00000000e000a000e000a00f0f00000e0e0000f0a0f0a0f0a0f0a
  | 0, 11 => 0x303020203030202f0f0a0a0f0f0a0af0f0e0e0f0f0e0e0000000000a0a0ad050d050d050d05f0f0f0f0c0c0c0cc0c0c0c00000000f0f0f0f00000500
  | 0, 12 => 0xf0f0f0f0c000c00f000f0000000000500050005000500f0a0a0a0f0a0a0af0f01000f0f0100f0f0f0f01010101e0a0e0a0e0a0e0ae0a00000e0a0000
  | 0, 13 => 0x10f010f010f010ff000f050f000f05a0a00000a0a0000f0f0f0f0f000000a0a0a0a0f0f0a0af0f0c0c00000000f000f000c000c0010101010f0f0f0f
  | 0, 14 => 0xf000f000e000e00f000f050f000f0fc0c0c0c0c080c083030f0f0303030300e000e000e000ef0f0f0f02020202101010101010101005000500050005
  | 0, 15 => 0xe0e0e0e0e0a0e0af0c0f0c0f0c0f0cc000c000c000c0000f000f000f0f0ff0f0f0f01050105f0f0f0f05050500f0f0f0f0f000f00f000f000a000a00
  | 1, 0 => 0xf0f0f0f0f0f0c0cf0f000000000000c0c0c0c0c0c0000f0f0a000f0f0000f0000000f00000050f050f050f050fc0e0c0e0c0c0c0ca0f0a0f00000000
  | 1, 1 => 0x505070705050707c080c080c080808f0e0f0e0f0e0f0ef0f0f0f0f0f0f00f0f0f000000000000f050f000f050ff0f0f0f05050000c0c0c0c08080808
  | 1, 2 => 0xf0f0f0f0a0a0a0aa0a0a0a0a000000f0f0f0f0a000a00f0c0f0c0f0c0c0cf0a0f0a0a0a0a0af0e0f0e0e0e0e0e50505050f0f0505f0f0c0c0a0a0808
  | 1, 3 => 0xf0f0f0c00000000e0e0e0e0c0c0c0ce0a0e0a0a0a0a0a50500000505000000000000f0a0f0af0f0f0f0f0f0000f0f00000f000000f0f0f0a0f0f0f0a
  | 1, 4 => 0x30f030fe000a000c000000f000f000f030f0300000000303030300005050000050500a000a000a000ac080c080808080800f000f000f0000
  | 1, 5 => 0x1010505010105050050f0f00050f0ff0f0f0f0c00080000f000a000f0000105010501050105f050f050505050500f000f030f030f0050505000f0f0f
  | 1, 6 => 0xb0b0a0a00000000e0a0e0a0e0a0a0a307070703070707f0f0f0f04040404b0b0a0a0b0b0a0ac0c0c0c0e0e0e0e000000008080808e0e0e000e0e0e00
  | 1, 7 => 0x5050500050505f0a0e0a0e0a0e0a00000000505050500f000a000f000af000f0005000500f0f00050f0f0005c040c040c040c04c0f0c0c0c0f0c0c
  | 1, 8 => 0x30f0303030f0303c0f0c0f0c0f0c0f00f000c000f000ca0a0a0a0a0a0000f0f000f0f0f000f00f0000000f0000f0e00000f0e0000e0e0a0a0e0e0a0a
  | 1, 9 => 0xd0d05050d0d0505c0f0c0f0c0c0c0cc0c0c0c0c0c0808f0a0f0a0e0a0e0af0f0f0a0000000000005050f0f0f0ff0f0f0f0f050f0500f000f00000000
  | 1, 10 => 0xf0f00000f0a00000000f0a00000f0a00000000f0a0a0ae0c0e0c0e0c0e0cf000c000f000c00f0c0e0c0f0c0e0cc0008000c000800002000200020002
  | 1, 11 => 0x505050f0f0f0f00003030000030300f000f000c000cf0f000c0f0f000cf000f000f000a0000f000f050f050ff0f0f0f0a000000a080a080a080a08
  | 1, 12 => 0xe0e0e0e00f000f000f030ff0a0a0a0f000000c000c000f0f0f0ff000f000f000500f0505050f050505e0e0e0e0c000c00307030703070307
  | 1, 13 => 0xf0d0f0d0f0d0f0d000050f0000050ff0f0f0f0f0a0f0af0f0f0f0f0f0a0aa0a0e0e0a0a0e0ef0a0f0a0c000c00f0a0f0a0e0a0a0af000f000c000000
  | 1, 14 => 0xf0f000f0f0f000010f050f010f050fa0a0a0a0e0e0e0ee0e0e0e04040404f000f000f000c00f0f0f000f0f0f00a0a0a0a0a000a00f0000000f0a0000
  | 1, 15 => 0xc0c00000e0e0000f0f0f050f0f0f05f0f0f0f0a000800f0a0e0a0f0a0e0a303070703030707f0f00000f0f0a0a00000000f0f0000f0f0f0f0f050000
  | 2, 0 => 0xf0f0e0e00a000a020a020af0f0c0c0f0f0c0cf0e0e0e0f0e0e0ef0f03030f0f0000f0f0f0f0f000c00f0f0a0a0f0f0000f0a00000f000000
  | 2, 1 => 0x505050504040404f0c0f0c0a080a08f0f0f0c0f0f0f0cf0f000a0f0f000af0f0f0f0d050d05f0f0f0f0e0e0e0ef0f0f0f0f000500a0a0a0a0f0f0e0e
  | 2, 2 => 0xf0f0ff000e000e000e00f0f0f0f0f050505f0f02020f0f0202f0f0f0f05000500f0f0f0f05050404f0f0f0f000f0000f0000000f0f0f0f
  | 2, 3 => 0xf0f0f0f0f0a0a0af050f050f000f00505050500000000c0c0c080c0c0c08303000003030303c0e0c0c0c0e0c0c00500050f0f0f0ff000f000f0f0f0f
  | 2, 4 => 0xf0e00000e0e0000c0f0c0f0c0f0c0cc000c000e0a0e0af0f0e000f0f0e00e0e0e0e0e0e0000f0f0a0a0c00080000000000a0f0a0f000000000000f0f
  | 2, 5 => 0xf0f0c0cf0f0f0f0e000e00f0a0e0a00000000f0f0a000f0f0a00f0f0f0f00000a0ac0c080c0c0c080c00500050505050500f050f000f0f0f
  | 2, 6 => 0xf000f00505050505000500f0f0f0f00010001f000e000f000c00b0a0b0a0b0a0b0af0f0f0f000f000ff0e0f0e00000000302030203020302
  | 2, 7 => 0xf0f02020f0f000000e000a000e000a00f000f000f050f0000f0000000f0f404040404040404a0f0a0f0a0f0a0fa0a0a0a08000800f000f000f0a0f0a
  | 2, 8 => 0xf0f0a0aa0f0a0a00000000f0f0f0f08000800f0f0f0f0e000c00c000c000c000c0ce0e0e0e0e000e000000f0000000f00e0a0a0a0e0a0a0a
  | 2, 9 => 0xf0e0e0e00000000f0f0f000f0f0000a000a0008000800f0f0f0f05000000f0c00000f0c000000c000c000c000cf0f0f0f0a0a0808a0f0a0a0a0f0a0a
  | 2, 10 => 0xf010f050f010f05f0f0f0f0d000d00f0f000f0000000000000000f0e0f0ee0e0e0a0e0e0e0ac0c0c0c0c080808c0c0f0f0c0c0c0cf050d050f050d05
  | 2, 11 => 0xf000f000d000d00f0f0f0f0f0f0e0ec0c000c0c0c000cc0f000f0c0f000f303030302020202f000f000f000800f000f000e000a00005000500050505
  | 2, 12 => 0xf0f0e0e0f0f0c0cf000f0a0f000f0aa0a0a0a08080808a0e0a0e0a0e0a0ef000f000f000f0300a020a000a020af0f0f0f0e0a0e0af0a0f0a0f000f00
  | 2, 13 => 0xc0c0c0c0c000c00f0f0f0f0f0f0c00f0f00000c000000f050f050f0505050000000000f030f50500000f0f0a0af000f000a000000003000300030003
  | 2, 14 => 0xc000c000c000000800080008000800f0f0a0a0e0e0a0af0f0f0f0f0f0505f0f000005050000505050500000505000000001010101f0f00000a0a0000
  | 2, 15 => 0xf0f00000a0ae000e000e000000f000f000f000e00303030203030302c0c0f0c0c0c0c0cf0a0f0a0f0a0e0a00501050005010530f030f03030303
  | 3, 0 => 0xf0f0f0f0000030300f000f000e000e300030303000303c0c0c0d0c0c0c0d50005000f0a0f0ae000e000e000c00f000f000f020f02f000a000a000a00
  | 3, 1 => 0x507050705070507003000303030303a0a08080a0a0808f0f0a0a0f0f080840404040e0e0e0ea0a0a000a0a0a00e000e0000000000a0a0a0a0f0a0f0a
  | 3, 2 => 0xf0f0f000f0f0a0050500000f0f0f0ff0f000f0f0f000cf000f000f000f0500000000b0b0b0b50505050d0d0d0d000000002020202b0a0b0a00000000
  | 3, 3 => 0xf0f00000f0f0005a0f0a0f00050005f0005000f000500f0a0c080f0a0c08f010f010f030f0350005000f0f0f0f00000000a000a0000f000f000f000c
  | 3, 4 => 0x5050505070f070ff0c0f0c0c0c0c0cf050f050000000000000000f0f0f0ca0a0a000a0a0000f0a00000e0a0000f0f0f0c0f0f0c0cf0f0e0a0c000c00
  | 3, 5 => 0xa0a0a0a0a0a080800f000f000c0000f0a0f0a0c080c08f0f0f0f0000000300f000e000f000ee0f0e0f00000000a0a0f0a0a0a0a0af0f0f0f0c000000
  | 3, 6 => 0xc000c080c000c08303030303020302a000a000000000000f000f030f0f0ff0f00000f0f0505f0f0f0f00000101f000f000f030f0ff0a0e0a0f000c00
  | 3, 7 => 0xf0f0f0f0e0e0a0af0f0c0c0f000c00000000000000303a0a0a0a0a00080000001010000010100a000a000a0a0af000f010f000f01f0a0f0a0f000000
  | 3, 8 => 0xf0f00000f0f0c0cf0f0f0f0a080a08a0a0a0a0b0b0b0bf0a0f000f0a0f00c0c0c000c0c0c00c0c0c0c04040404f0f0f0f0101050500000000e0e0a0a
  | 3, 9 => 0xf080f0808080808f0f0f0f0d0d0d0dc0c0c0c0c000000300030003000300505040405050404f0f0f0f0f0c0f0cf0f0f0f0300030000a0000000a0000
  | 3, 10 => 0x504050405040504f0c0f0c00000000e0e0e0c0e0e0e0ce000c000e000c00c0f00000c0f0000e0e0c0c0e0e0c0cf0f08080f0f0808f0c0f000f0c0f00
  | 3, 11 => 0xa0a0a0a000a000aa0a0a0a08080000f0f0f000f000f00f0f0c0f0f0f0c0ff0c0f000c0c0000a0000000a000000d0d0c0c0d0d0c0c003030300030303
  | 3, 12 => 0x50005000f000f100010001000100f0f00000c0c0000f0f0f0f0000000f500050000000000f0f0c0c0f0f0000f0f050505050505e0f0e0f0e0f0e0f
  | 3, 13 => 0x5000500c0c0f0c0c0c0f0c303000003030000303030300000000f0f0f0a0f0f0f0000000000c0c0c0c0000f0f00000000d0c0d0c0d0c0d0c
  | 3, 14 => 0xf0f0f0f08080808505050505050f0fe0e0e0e0e0e0c0c00000000f0c0f0cf030f000f030f00a0f0a0f000f000f200020002000200f000c000c000c00
  | 3, 15 => 0x101010103030303c080c080c000c00e0e0e0e0a0a0a0aa0f0a0f0a0a0a0af0f0a0a0c0c0808f0f00000f0f0f00f0f0f0f0f0f0808c0f0c0f000f000f
  | 4, 0 => 0xfc0c0c0c000c000c0000a0000000a00f000f0008000800f0f0f0f0a0a0000f0f0c0c0c0c0c0c303030303030000b0b0b0b0a0a0a0a
  | 4, 1 => 0xa0af0f00030f0f0003f0f000f000f000fc0e0c0e0c0e0c0ee000e000a000a00505050005050500a0008000a0008000000f0f00000f00
  | 4, 2 => 0xf000f000f0c0f0cf0f0f000f0f0c00003000f0003000ff0f0f0f0f0f0f0af0f0f0a0f0a0f0a001000100010001f0f00000f0f000fa0a0a0a0a080a08
  | 4, 3 => 0xf0f0f0f0f000a00a0a0a080a0a0a0800000000a0a0000000030303030303101010105050505303030303000300f0f0f0f0f0f0a00000000000000505
  | 4, 4 => 0xf0f0f0f000a000a000000a0000000aa0a0a0a0a0f0a0f0000a0a00000000f0f0f0f0f0a0f00f0f0f0f0c0c0000f0808080f080808d0d00000d0d0000
  | 4, 5 => 0xf0f0f0f0c0f0c0fe0e0a0a0c0c0000f0000000c000000d0f0d0f0d0f0d0f500000005000000a080a000a080a00000000300000003e0c0e0c0a000a00
  | 4, 6 => 0xa0a000a0a0a000a00f000f000a000a5050505050f050ff0f0f080f0f0f0880c080c080c080c80f080f080f080ff0c0f0c0f0c0000000070700000707
  | 4, 7 => 0xf0f0f0f00000f00005000f0005000ff0f00000f0f030300f030f000f030f000050500000f0fd0d0d0d00000000f0f0f0f0f0c0c0c0000f0f00000c0c
  | 4, 8 => 0xf0f0e0c0f0f0e0cf0f0f0f0f0c0f00a0a08080a0a0000f050f000f050f00f030f030f000f00f0500000f050000e0e0e0e0e0c0e0c000080800000808
  | 4, 9 => 0xa000a00000000f0c0f0c0f000f00f0f0c000c000c00000000007070707f0f0f0f0a0f0a0fa0f000f0a0f000fe0e00000c0c0000303030003030300
  | 4, 10 => 0xf0f080808080808d0d0d0d0c0c0c0ca0a0b0b0a0a0b0b0000000050f050ff080f080f080f08f0f0c000f0f0c00000000000050005000000003030f0f
  | 4, 11 => 0x30000000300f0f0f0c0f0f0f00a0b0a0b0a0b0a0ba0a0a000a000a00f0a00000a0a000000000000f0f0f00f0e0f0a0f0e0f0af0c0c0c0f0c0c0c
  | 4, 12 => 0xa0808080a080808f0f0f0f03030000a080a0808080808f020f020f020f02d0d0d0d05050505f0a0f080f0a0f08f0a0f0a0f0a0f000030003000f000f
  | 4, 13 => 0xf0f0f0f0f0f0f0cf0f0e0a0f0f0e0af0f0e0e0f0f0a0a0000f0c00000f0cf0f0f0e0f0f0f0ee0c0a000e0c0a003000300000000000000000000a000a
  | 4, 14 => 0xf000f000f050f05f0f0f0f050f050f000000003000300f000f030f000f03
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2004003
  | 4, 0, 0 => 0x8040781d4070020100340280206c1a40640400013406002010174058020540440281402000401404000134018120100e401802044104034020100f40180a038074034020000740300b0100840280902007401805010034
  | 4, 0, 1 => 0x282e07c0040282d0082c40180a06c2b40082a0201a4090020a4004018280200740080403c1740280509c0040180a0502640080001c1740282507c004090020102340280400022403021010084028020801f4028040381a4
  | 4, 0, 2 => 0x10000ac17409404000174028040000e401802004084028020001b40180a0d40840182a0202b4008040003440281801022402833010324018040881d40280209c0040a0040201a400831000304034040002b40bc02010004
  | 4, 0, 3 => 0x180a0cc1b4018020a8264028180100e40083d0003c40180a0ec224018020a4034028020103a402818008274030020200740180a0102240082a020004028090102640180200c074028390e0044018020dc084028360202b4
  | 4, 0, 4 => 0x118020100341140204400400804000174028040881a402844008044028040782b40180a0100e410c0a0102241080a0e03f40180209c03402802104004028020d8264008110004040180a0fc224008040003e403433010004
  | 5, 0, 0 => 0x28500102b15d40a084040205651180a1540402140602804020545028531480402140a11c180840451440201008069450060120104c513c0a094040214060a0040204e50180a1340813140605802010085108020c4040214021284b1241d5018021284912140611c210101d5
  | 5, 0, 1 => 0x18160086101140a0080801c68519c0a19804099406028380106550180a190040ad40618c020100851180a0083f021462028020100050186118004131406028020985f51780a000070ad45d0280501000502802010081714060085b0101d51680a1405913145802802010085
  | 5, 0, 2 => 0x28640140400140a010081cc1a51c80a0080400140a008610100f5018120fc080ad40a1a4040981a50180a094491c540a010001307050180a010261bd4460080801c1d513c0a010080ad4061786e0106d51b00a0083f021406178120083f50180a0106b0ad46a02869010085
  | 5, 0, 3 => 0x1e80a008040214061a40801c1d51e40a1986101140a1407801000510c0a00804099406028771284950180a11c04131406034020100850180a1d804021406154040201d51780a0100f0ad44b0c4250100850180a00875099406028690fc085008040981d069406008081d01d5
  | 5, 0, 4 => 0x28020102302140a060020fc0850940402000075406028042080e50180a204080ad442028250102650180a0842601d406028491c42b5028022000801d4060280207c3f5028021fc0400147e1f4080741a50282e0100009941c0280201008502804020001f147b02802010085
  | 5, 0, 5 => 0x1ec0a0086101148c22c83010085018021843f07540a010080008a50180d14002011489028040202b506002020070754060084a1241751780a1a4040014060286922008512c31010080ad4060284a0fc4c521c860088502140a008041c05750188420c0402140a0084a000305
  | 5, 0, 6 => 0x180a24c7701140a07c040002b5018020a46d09940a2481800804502802010321c540a008042441a5010080002b075406240020440851080a010260ad406008110208f502818008610fd41c028500080451180a00829099406028470088e50180a2343f131406028020202c5
  | 5, 0, 7 => 0x2802278000c14060289d094045018020a4260754120080801c1a5028640640400140602855128495090020100027140a0080801c9b526899008040994060283f020825028640084d0694980280501000525c0a1f87d001497028020109652540a08404021406028941f4085
  | 5, 0, 8 => 0x280203c2601d4871a8020440851180a0140801d406028a6010085028a5164082914061b8041b4a350284a0940012540a1b8040201a50180a1407513140a008042885750180a248022854060280801ca05140041301d06940a0b4050100850080001c3007549f02802020075
  | 5, 0, 9 => 0x1e40a1982601d4ad02805010085178021b40706940a01008000ac5008040201d29d40600804020035028050102606940a008042ac1a5018050206d01d406028aa00807502804020a906940a00804020a850180a1403f209406028081246f5028690100829d443028500104c5
  | 5, 0, 10 => 0x180a190022d54b4028040982b50283f0202b069404200080ac1d5028022cc0001d402010001b4a350280207c7d00140a008b2020b150282e0200012540620cb0010085018500c40413140a128001242b502802010002bd406028050fc085048020100826d406010080acae5
  | 5, 0, 11 => 0x20070ac1d069406028382ec045018120e00402140a0084a0100f5018ba008040994060280207cb95028b8020000ad40a008b7020075008040981d15d406028212d80450285201008069406034020980752540a14066011406028930083f51b00a11c020114060140801c1d5
  | 5, 0, 12 => 0x28040002b2f5406028500143f51080a008043114c301008000c253040212c0402140201000074a35028023000400140609002010bf51180a0080817d4420280202007501893008070754060c4250200750180a2f80201146702802010265028020101e2f540602804098bc5
  | 5, 0, 13 => 0x180a1b82902140a11c180080450180a330690114cb028020fc08502805010083294c9028bb010085028a50100800140a010082a4c850184700804075424028020000750180a1f8140214060280831c2b50480212804001406028c6020c55028930600201d45e02805010005
  | 5, 0, 14 => 0x25c0a000070ad467198040201d50900a0080403d406028050a4265018020205f0754060084a0fc1d50180a348d10214060287d020d051080a1400201d406330020101d517846014041b540a008cf0100050180a008ce09940a1404b0104c526886008cd0214060c40801c2b5
  | 5, 0, 15 => 0x118020c4040214060080801cd65028640080435545a0280516408524c180480201146c028210200750180a094041c1469010080741a5018040206f07540b010080741a5108120080402140a12c250200750180a140d41f540a060021283f5128250100007549f028d3010085
  | 5, 1, 0 => 0x18020442637940602804098dd50281800875021443008040201d5018dc00804099479028cc1a40450180a0144d021406028210fc0850180a09c080ad45e028db010005018021d40807540602850010da53640a0080801d406028501f4d8535c020100800140602825124265
  | 5, 1, 1 => 0x1680a1f40832140a008530102651780a0a4000ad467028500104c5018690c404021442178020106d51780a0640400140a008e1010085018ba14004131446008290206d5108500480201140a00808000e050b8040200007540602802098075028640080437d40a12c0801c2b5
  | 5, 1, 2 => 0x180a128491bd40602804020e65018510940402140a394020200750180a09404289442010080ac1d5028050100028d40a010e40202b5060020c404021442028e3010085118020a40807540a06002010305028e20080406945e028210100051140a00804001406028020ec085
  | 5, 1, 3 => 0x3b40a1e0040014061f8121f40853b00201000075442090020109c501802010eb04d40a1a44b01008519c0a0100832140602861010a250180a0e01f1f540a3a8020100851740a0080400140a010082801a50180a3a4e801140a1902d0102b5028020102639d40a008cd020005
  | 5, 1, 4 => 0x1b00a010260ad4023c0040201a501825010260754020200f01c1d50180a0e005011406028ef1f40850286400804001406028040987c51180a010260ad40620c04020ee5000060080400d00a0083f0200f5014040206d069406144040202b50180a0140817d40630402020075
  | 5, 1, 5 => 0x180a008270014060284736c045008040003c04d40602804020f651e466020070754061787e1f46d5008043d41d069405010080741a51180a010082f14120083f0200050180a1404c01d479028660fc085028023d00409949a218f301008527cf220c0402140a008043c4575
  | 5, 1, 6 => 0x3f40a00804021406010082f01d5018050c404021406028fc0080450180a1dc0402140a008083ec1a502818010260ad4fa00804020f953c883128040014f8028020102650280202404021406010260ac1d50c4250100806940a0080001c5f50180a38c040994063dc040982b5
  | 5, 1, 7 => 0x29040080400140640c040202b50189300831011406140120104c54080a0080801d501400020100850282d008042fd431010080ac1a5008043fc080694ba060020100850180a2347d3614060083107c085028660100829d40a00820010085018fe20c04099467008040201d5
  | 5, 1, 8 => 0x2802011080694060280216c045018023380807540a008040210750180a1a404419406028501dc0450180a008040394423c883010085178020a46d06940a0084a0a4005108020100007540602877184045018020100805d406014290206d527d050081102149702805010005
  | 5, 1, 9 => 0x1080a0080443d40a3cc040200050180a4387d021406434d3044085018500080405d40643004020c250180a1904d0ad40a0144b01008542c0a0080402150a028690100054240a0080402140a0cc4b0100853b00a0140400140a164080aca450286400807069402010083581a5
  | 5, 1, 10 => 0x4500a0080001d4180084a0c404544c0a010080ad406028b80982b50180a02c0801d4060282507c2654480a0080402151102804020c85084040201d069406028550100850180a094042ad50a008040001d502802010260694060480801c2b5018830100828140a00910020075
  | 5, 1, 11 => 0x180a468080ad4023c0040205750180a010ab0ad402010001c41d50180a15461011464048020101a5109050081102140a00804099195018c30102630940a460040211750180a458040214060080801c1d50282501008001497028db0100050280209c04001515028e2008045
  | 5, 1, 12 => 0x280201096099467028050100851180a19005011406028640e00451780a00804001400030020100843b00a36c0400140a008040201e5060020101d04d406028a5010265018210c4040214061786d01c2b51b00a1e0040214060285015404511812008040214060080846c1d5
  | 5, 1, 13 => 0x28020102648546c028040207c5008040201d39d4860080801d20547c0a0b4020114c1008040201a51e40a1a40801d467028930080451080a4780201146202802010265108020111d07549a030020100850287e1f40009940a140250100051780a0091c00140a010080002b5
  | 5, 1, 14 => 0x18501e0040754060286e09c08502804020680ad40a140041301a50282112c04021446028040208a501845008110214020c408000075008151800402140a184041301a5008043fc0815d406028cc1a43f5028180104c1c140602802134bf502861010000ad4060104c1c01d5
  | 5, 1, 15 => 0x8610546001140a010080012850180a1408201d40649c93008045404240080400140602802498085028020112502140649083010085028500607801140602802098e051080a19002011479028661d4085018040207c075486009230100854880a00804021406178690106d5
  | 5, 2, 0 => 0x370040202b06940a0cc040007150180a0140801d479198310100851782400804001406260050106d50280209c08001406028020101050180a0cc0801d406010082281d50180a4a8080ad4060280201d29517818008041b540a14004131195008310100803d40a0080403c305
  | 5, 2, 1 => 0x28020100028d4060280233426519c0a0840402140a0081f0007150180a24c0201d52e02866010085060040202b07540604802128495028021284939d40a020070ac1a5178180080407540a3f12d008045018c32e0080ad4064b083020075028020102615d52b008040001d5
  | 5, 2, 2 => 0x184a094490754cb02802020075118020106d28d406028e20102b50180a0fc0828953202804098c851680a33069165406090020a42650180a1400501d40a4c4020fc0850180a11c0201140602808130e0501812008084c1402044080692f50282d0084a01140a1f87d020575
  | 5, 2, 3 => 0x27c0a010080ad4060287e1907d54d40a0080402140602850130e05018120083f09944f02802010265028e80100800145d02855010005028040202b26d45e048020101a502802010f539d406029340100850180a009330c151502802010265018120140402140a0002601c2b5
  | 5, 2, 4 => 0x186e0102607540a010084e42b50180a4e807289513008040981d5008040201d069406140120140450180a0640801d40a0100f0982b51780a008044e540d0084b01008502938010084dd442028020113650180a010081bd40a02c040201a50190514011131406028db020075
  | 5, 2, 5 => 0x409050081102140a1a4040002650080402119075489028020102651080a09404021406028500106f50000a0080407900602821020075028500104c15d406028610106f5178041b42b06940a128040002b5018040202b4f140a0081f4ec1a510c0a00804021406028aa0102b5
  | 5, 2, 6 => 0x1080a010080ad406028fc1540450084a0c40001d406028040213e5028690100832140624c040ac1d50180a010084f5418048021280451180a0082902144202838008075008040002607545e028180140451b00a4600402140a01008000735018120fc0813140a06002300045
  | 5, 2, 7 => 0x180a3cc04099406029400940451e40a0840801d406140120fc4c50280801c2b15d462008040201d50180a020fb0ad406008311840450180a3f0020fd40a24c180102b50193f0080801d47e1f4080001d51080a1f87d0994f20608301008532c5e008041b540617812008295
  | 5, 2, 8 => 0x21c0204408069406008083801d53b046008041b540602825010265028020200f01d40a199420100850185e0a46d0ad40a008b80201a5028040202b45d40a140042081a5008c00c404001406028772200851080a140040ad402010005041351080a0e402011402128310100f5
  | 5, 2, 9 => 0x48020200001d52c20c040201a5414180081102140a06002020e050280212c61011446028023340850280501008069544028020100850180a0e06501d4060286401c2b5028640084d0014060280206c7150180a02d430214020100f074135018040202b3594000280209c004
  | 5, 2, 10 => 0x180a33808529549018020440851680a1dc59021406034020200751880a0084a12540a1b8040200050280201148001402098070741a5140040004c075406028040982b5028690100815d402010080754750180b20c0402140a011460202b5028020fc26069545028500104c5
  | 5, 2, 11 => 0x2802010002ad406008cd0201d50180a3300453549a2182101026525c1800804075406008280100850280207c1100140d008040007150180a010082f1406028ce1f40851080a008041c140a1980801c5655300a0080409940a140050101a50190d52c7d02140201008074575
  | 5, 2, 12 => 0x4c804020c807540630425010085018f224c83011462028330100851740a06002011443028020ec0850180a19002549406190120102b5019510202b07545e02855010005018020a80837945e008001b40750180a5400201140a53c64008045028050100009940653883010265
  | 5, 2, 13 => 0x180a0080441948c264660100850280254c0400153100831010085178020106d03d408000070ac1d51080a098070ad40a0fc081301a5178020000707540a14804020005144021280400140a36c040201a5140020101d15d40a0fc080002b5028e5010080ad406028641a4045
  | 5, 2, 14 => 0x1080a0080428945e0080403c1d50180a55c04021406318085281d55580a00804099418048020fc08532cf220c0402149a554040202b51e45e198041b54060280201cbf5018c1010080ad40a0113a2881a5028020100855144f008040201d50281819002011406028050a4085
  | 5, 2, 15 => 0x2802010eb00140602804020dd5414110202b069406008491c41d5268860100828140602850014295174020c40400140a0084b09807519c0a33069011502028f3010085028021284915d40a128040007350100803c2b07540a1403f1301a5018050100804d4060280209c265
  | 5, 3, 0 => 0x180a56804021442008040981d502802010f515d406028db0a4085028050100815d40a008043902650180a56404021406028500944951a40402000075442028690102650180a1900420940602821011585028050100851d4060084a0a46d55140a1a40402140641493008115
  | 5, 3, 1 => 0x84b01008121406048024700850180a0ec260ad40602804130705028020100839d4420295f0102650180a0106528955e0280201000501905574080ad406414025700850180a3a004099502028040202b513c0a0084a12546c028f3010085028210100825940a008040015b5
  | 5, 3, 2 => 0x180a0b804099406028020116250180a010081f140602838010ab5028041ac2b069406048021840450180a330020fd561028020100050180a1407801140a0e0041941a5028640102b06940602878184045018ba0083b02140a38802010005018f30100807540a5802e010085
  | 5, 3, 3 => 0x3c8830100803d40d008040201a5028640b40413140a060250100850280402000281406028db3340850185e0091c1b540a008f40100851780a0140403d46c028040202b50185e048040ad40602804590a25028023000403d40a14002010e750084a12c3112540602963010085
  | 5, 3, 4 => 0x180a07d3b0ad56700811020005019660100850545e028180080450187e1f42607550a02802165655018040202b075443028020fc0850287712c0402145e028020005f50186109404075405010080006d5070020106d28d4b4008040981d50180a38c040214063dc040202b5
  | 5, 3, 5 => 0x29310080801d43109404020005268861f87d02140602804020225028390080409940602864064045018020c43f02140a1f4085a01a5014040200007540640c020102651e40a010081f140615431010085008040001d2f540602821334085008310102606940a14018094045
  | 5, 3, 6 => 0xc404020000ad40602804020ac50180a1400408940a010000c02b519c0a1dc040214060083122008525c0200007075505008110200f502802020003ed487018f30440850280216426291462034020100851e40a5a404021497028020fc0051680a33002165497028e5008045
  | 5, 3, 7 => 0x1080a008043c54060080801c485028025bc0829156e5b4020100850180a1b80409945e008290006d544c0a008040994060282e020495000060281402101c028020a40850180a5b02101145d028020000751e505198110214060480209807502802010085ad40a008040216a5
  | 5, 3, 8 => 0x2802128040c9406028020115850280218404069487018110202b51740a0080403d419010080001d51080a5800201140a190020000750180a0102b4a540201008000d650180a24c250114065c0050100850180a0ec4c1c1406028b80202b50180a0941f021406048020ec085
  | 5, 3, 9 => 0x182601c2b07540a0080400171502802010082594063c8834700850180a148040994020c4081241a5018120204c01d561028020113950180a24c040ad4060283f0982b5084040200007540a008040002650180a2940402140a0089e5bc085028180080428d406414020a8085
  | 5, 3, 10 => 0x18500484c01d4cb028040202b5018830200713940a0080001c1350180a140d45d940c008040212055d40a0080400140a008040212150180a010821c140a330690101a55d17300804099406028fc008075190120080400140a0083d010005028020117206940602877020075
  | 5, 3, 11 => 0x180a190020b1406010081cc1d5028020108009940a0b4020200750180a0142702140a0604a0102b5304020100800140a011640002b50180a021780ad406028945dc0851080a3880201140a1f4083601a50180a11c2101d40a0080409868526886020070ad40602804130ab5
  | 5, 3, 12 => 0x4280a00888001442028500e004526973008040994060097b0201d5000060280408909a2180b01008501831010081bd4060297a3cc0450600201026075442028aa008045128310940400140a140040004c50180a008045e5406034021247151680a164260ad40a184040004c5
  | 5, 3, 13 => 0x1780a0080001d40a0084a12c3f5028020102626d4ec02818008045028640b40501140a1a459020a45028500080415d497028021d40050180a5f80402140a008610105750180a5f40402145a0296f0202b50180a008085f1406144021284951080a0e0040ad40a0083b0201a5
  | 5, 3, 14 => 0x28040200f0ad4060296c0080450185d0083112540a0084a01119525c020c404001446028050102650180a128491cd4060283f1307051880a0082601d406048020fc085010000ac1d04d402010000757f5028020200732949f028020102650180a1e03f02140a094040200f5
  | 5, 3, 15 => 0x182f0080402140602802610085028020100860d406014040981d50180a60804021406010082a41d5140180104c07549a218021284950180a6040402145e048020100050180a14180011406048021843f544c0201008075406028501e03f5264020100831141804802020075
  | 5, 4, 0 => 0x18241900201140a0603f0202b5028500104c26d40602802098fb51080a0600201140a0080462057561c060081102140a3f0020101a50700a010080ad40a0081f0100050180a01008619402010080001d51080a00804099443028040982b50180a021850ad4040982b0741a5
  | 5, 4, 1 => 0x180a19005135402044086341a50198c0081102140600831020305028020102645d45e010000ac1d51750500811001406028f3010085008040201706945e028040008a501831010260ad40a0084a0118b5168120085902145e008041b4ca5018830218a01d52e02989010085
  | 5, 4, 2 => 0x28022e00800140a140040008251e40a3cc0402140a0102b288575018210102607545e0282d0140450284a0940001d40a154040201a502815010080ad406434831f4085018c30100828140a0080403ca350180a1f40863940602825010085018020102635946c02821010265
  | 5, 4, 3 => 0x180a1904c01d406028470107c54b0830100800140a009900200753c88301026069406414fc008115028020fc08465406009510981d521c020440800150a008310100050185e0080400d4060287d0218f50080801c1d069406028e90080450180a14025011442028500104c5
  | 5, 4, 4 => 0x18500104c35940630402010265028c0010000ad406048021d408501831020490ad4790280901008511805010081b540a0080408c0050180a1e0750214020c404000715008000980707540602802011925028691640859540a00804001915028020fc0009940a39402010265
  | 5, 4, 5 => 0x41402044260694020c404020e75028db01008001402180040201a50199501008375402010084e41d5018640480413140a024040205650180a6500402147953883010085268990080801d406010082801d50180a010084a144302804130705028020102664d4063dc04020a05
  | 5, 4, 6 => 0x28020a40832940a0140801c1a51080a1a404021406008081b4fb50185d0081163540a010086682b5028044e80028945e028020a40050180a0e0044e940a4e0040219950180a0100866140665c830100850283f0200013140a394040204c5028020102665940641455044085
  | 5, 4, 7 => 0x2869010083c5406670020440850180a0ec080ad406304500104c5018ba0080801d402020070745750284700804069406028e801008525c0a060020fd424008040001d541411020000ad40a0083f0205754080a0080409940a1403f0004c5029310940402140a66c04020005
  | 5, 4, 8 => 0x283312804001406028380fc2650180a0e19d01145d028040002b5028044e88028940a010081bc1a51180a1f87d021406008040203450180a0b80402140a580690100851780212c041b544f0285501008544c0a0e0041954060940402048501816008042ad40a140020fc575
  | 5, 4, 9 => 0x1ec0a008042ad44202802011295028380100019540a4102d0080452d0020100807540a0080459457512c040202b07545e014041b41a5028021d408069479028bb0102650280512804001406128310944951e40a3a00402140602869010265060020100835946c0287e1f4085
  | 5, 4, 10 => 0x8310100009946a028f301008519c040202b07545e028020800450180a3f0040ad40a00804678085108020980707545a028640085950180a01008039442028930080451080a0083f099479028690102650283900804021467178020106d51e40a0b80402140a00804020d55
  | 5, 4, 11 => 0x28500600413148c21821010085018110218d0ad4060286e01008544c0a00804021406338080ac1d5018040202b05d406028500100e5304180080402140635c021d40850287d020005a140a1284b1242b5028191280400140a14039008045008290201d06940667c02010085
  | 5, 4, 12 => 0x32c0a0080409945e028180080751797000804001497414020440050180801c2b075406029040084d5019a10081102140a298040200050180a0102213151302850008045028040982b06940a0e0020105750192c20c040994060083f020ae521c06008110995a002802010085
  | 5, 4, 13 => 0xa0240402100600804000175028c01480400140a00804021a4525c0a008cd0014060283f130265018830100868d4020c4080004950180a36c0409940602850148045019a21a404021406090022700751b00a009520214020c4040205755d1730080402149a21802098075
  | 5, 4, 14 => 0x180a498080ad406414110982b501860010080ad4420283801065500811020de0694ec02802334005018c3008b802144f008310100850180a0a4082f140a060690100850287d020003614066987d0201d50340212804001442029a50080450180b0100807540a33069010005
  | 5, 4, 15 => 0x108020c40409940a010000aca35028041307006940a008040209b5028040982b15d57402802010005028640084b01140a14066010f1532c0a14004131406008311247156a00a1a40402140a00804021a750000602804039006028aa20c045028e50640402140a0600207c045
  | 5, 5, 0 => 0x1180a1400501140602804021ab5018330100807546702864008045028500600420940659c0204408521c061a411021406028aa008045029aa010080ad40a140780101a51180a01404021462028020200750286401404069406028470102b501802011a907540a0083b020005
  | 5, 5, 1 => 0x180a010086b940a6b4021640850180a1f4265a1406028640142950185001404075479028aa008045028180083f0994420280201008510c0a010080ad47a028020102650180a1d4080ad40a1980409856501802010f507540a06002010bd501851008880215ac02802010085
  | 5, 5, 2 => 0x280205404099406028640080750180a6c40402140600804020d650180a0144a12540602802011085029b00080402150202866010085028fc008040014ed028180104c51080a0e0bb01140600811021af5028500104c03d46c0281901008525c0a0080407944202850008045
  | 5, 5, 3 => 0x3240a2ec04099406028041bca251080a0102b1c14020200001c1d56cc0a0080400140a1540402000530c04020c20695b202802010085008110200063545e0280203c07502802010001014020106d28c1a53b00a010000ad40201008000175018190100807540a0603f0204c5
  | 5, 5, 4 => 0x1080a0102b289406028020fc715018020f4080f140a008040005f5028020102666945a02859020a9502802020e0069406028500104c50084a010001214060287d360265000060082a021079009510201d51080a010000ad40602802021b652540a140046d540602804021b45
  | 5, 5, 5 => 0x28040202b39d4120083f0201a5000020100005d0064155c0202b51080a0111d0ad49a2182102007501802044084bd40a14c040202b50180a6e40402140a6e021010085018110202b379406009b70201d54080a008040215050081100026500860010080014ed02866010f15
  | 5, 5, 6 => 0x19c02010260754060081102040502802010006ed47902869010085018cc6886901141c02805010085414020440815d406028041f1ba50086105404075531304020100850293401008001479028bb0100850084b010260754060340212849544c0a0e00201140a11c02010005
  | 5, 5, 7 => 0x44c0a010260ad40a010080ac1a54480a00804099406028550102650180a3f00413140602850010825018020458d0995bf0280201000513d05008110215be028660100850180a0080408940a3cc040201a501802044086f540602878010705108020200707540a00804021bc5
  | 5, 5, 8 => 0x1845008110995c1028020100850180a0113a28940a010080ad2154080a3f002011406414f30440851080a0e0830114060280408870502804000260ad4871e402044085028020100870140a010080ad1950180a01461011442414020442650180209807075406028041300e5
  | 5, 5, 9 => 0x60297a00804525c0a060040ad40a3a0040201a5028040202b15d40204408000de502804200260ad44202838008045018501300707540600860010265
  | 6, 0, 0 => 0x180a0083f0201d60180a008200100861680a008040002660180a0107d13026616806028a501008601802010080744e60180a011c30202b619c06008040201d619c0a0080402026602802020070685761080a008047080860180d02802010086268790282101008602802128040200f602802010080018d62680a00808000076
  | 6, 0, 1 => 0x180a0084a12c4961e40a1984a0100860180a0080801cf960180a19804020c260180a140021840460180a0080471408602802014040200061780a014040200060194e0088301008601905010080ac1d62688600821010086168063c88301008602802300040200060180a710040204c60180a0080400013625c0a00804020576
  | 6, 0, 2 => 0x7180602802010086000060283801065500006028640102b502802278080000764280a008040201a60180a248930080461080a008040002660185e028500102b63640a008040204c602804020001b42b623006008040201d6028044e8800202b60180a300520100860180a008610102b625c06028023340860180a00804214266
  | 6, 0, 3 => 0x47c060280201008672806028020102660180a008041302660180d0084a010086724060280202007602802010083c41a600012008040200050180a010080adc860180a020070c02b60180a0100813065671c0a008040201a601802010110212060180a0083101026601802198040981d6028040202b0693760180a33069010086
  | 6, 0, 4 => 0x738060280201026601905198830100861080a008bb010086728060287e1f408602802010081c41a60180a1f87d0204c600006034020100851b00a008047340861680602802021cc602802020077301a601846028020200760180a00804021cb625c060286400804600002010260741a502804020000ac1d63b00602802334086
  | 6, 0, 5 => 0x5e008040006d5029d0008040200064040a064040200061680a008590206d601802128310102660180a73c020100860180a1400413007601802010086d41d60180a0e00207c0460001c028020100850190d028020100861080a5cc02010266000060083f0201d51080a008040209c60000a1980402056501838008040201d6
  | 6, 0, 6 => 0x180a3bc020100860180a008080980765d0060280201008625c0a008780100060296000804000266019050087d0201d60185e028020107060180a0940402000600006008310102650180a009d20102660180a008046200860180a008047082660180a1f87d0201a6019d1008040206d60187e048020100860000a060020fc085
  | 6, 0, 7 => 0x180a010080aca3600004020000ac1d521c060282101008600042028040982b52308b02802010086019d1008040201d60180a0600202007601802010260741360005e008040001d50280206404020006000060287d0216850180a74c040202b61680a008590201d60180a010080ac7060180a008043102664140a008040201a6
  | 6, 0, 8 => 0x28021284b0102660180a5c0040202b61880a008040207161e40a008040981a602802318040200060180a009d50100860000602802010bf502802084040200060180a00804020c560180a009d40100861680a008110200060185e1f8020106d61680a0080402057601802010080c01d6018f2008040981d64c806028040202b6
  | 6, 0, 9 => 0xa0084b0102650180a010080acde60005a028691640850180a008e80100860180a00804099d761e406028020fc0864140a0080400026626806008040203c61080a008040205760180a0082601c2b60180a7580201026625c02010080001d625c42028020102660180a00804098c861080a008040991d60180a14002098076
  | 6, 0, 10 => 0x5a008590201d50180a23402010d8602960010080004c60180a008310204961740a008040200060180a234020100861e4060080801c1d60180a140020ec0860180a1f9d61f408602931140020100860180a1f8d30100860187e010080ac1d60180a008bb010266018120080402049601812008040202660180a0084a010d86
  | 6, 0, 11 => 0x1b00a008040200761e45e028020100060180a00804021d863b479028660100860000a008610540450180a00804020a460180a140041301a60180a010080aca261e532028040202b61180a008040200760180a008040212f60180a14004020a260180a0080001c3060185e02802010a2616806028640080460181804802010086
  | 6, 0, 12 => 0x180a140081300760180a008040992060180a00804020a760180a009d90102660190502802021cc60185e008041b44960185e008041b42660180a0082e01008602802010264ec1a601850048020102661e40a010080002b602864008040200061e40a264660100860188b028020200760180a14002128046018020107d0981d6
  | 6, 0, 13 => 0x60083102049500067028020102650180a010800202b60180a438020100860180a008040207360000a0084a0100f526886008041f408601802010081941d60180a14004131da60180a008b00100860180a0086901026625c06028250100860180a0204c01c2b6018240280201008601802128310204960180a00827020a36
  | 6, 0, 14 => 0x180a0087d020de60180a020070ac1a60185e028020111d60180a07c040982b6019dd028020102660005e028050100050180a0080409857601804020490ac1d60000a008c001000501804020260ac1d6019dc028040202b600042028020200750180a76c02010086028180080402007601802010086281d60185e008040981d6
  | 6, 0, 15 => 0x180a698020200761180a008040204c60180a00804000a360190c028040202b60180a3f00201008600006028d41f40850287e008040201a60182402850008046268790280201008625c06028040202b60180a010084742b60187e0087d0201d616806028023180861680a1a4040200060180a00804021de61e40a00804020a46
  | 6, 1, 0 => 0x3c80a008040200064140a0080402057625c0a00804000bd6019e1028020100861b00a008040204c601850048040204c601824008040989c60180a780040202b602802010080001363b0065c002010086018041f4081301d616842028020102660180a0100877c2b6000f220c040200050194e028040202b600006028cc1a4045
  | 6, 1, 1 => 0x25c06028500102b60180a1a4040204c60180a0100820865679006028020100862680a008040205661e40a0089e0100863b006028040202b60180a00804099e3625c0a008040006d6019e2028020102662600a0080402000601802010850201d60180a0113a0982b6028021284b020496000060287d020d852300602821010086
  | 6, 1, 2 => 0x16806028f3010086018f21f8830100860000a0082902000572806008040201d601802010081301d60287e008040002660180a008042082660180a008040204060180a00804099cc6018c3028040982b61b00a008040201a60280201008001e760180a00804021e660180a0085b0100860180a794690100860180a34805010086
  | 6, 1, 3 => 0x13d05028020100861080a00804164086000060280209807502802010080981a60180a0080801d3063b406028020100860180a048020102660180a00804021bd60280212c040206d60180a020070acc860180a0087802007602818008040204c60180a0080801de9625c0a008040001d60180a128250100060180a009e8010086
  | 6, 1, 4 => 0x180a0080463426626806028020980760288d4c4020100860180a128040002b632406028020100860180a1b8020100860185e0286e01008601850008041301d610c0602802010086019b30280201008602802010080014a600105008110200051680602825010086029310084a01008602802010087a85760180a0081f1f4266
  | 6, 1, 5 => 0x25c060280201070601802010083101d622406028020102660180201026074a360180a008c00102660180a00804020a961b00a0080402096658002010080001d60180a0140402007600006028020ec0850180a1f802021cc60180a010087b42b60180a00804099ec602850060020104c67ac0a008040200060180a011480202b6
  | 6, 1, 6 => 0x180a0140434408602802010260ac1a600097008040001d50180a0106d0982b60180a24c02010076018240280209807621c060280201008616806028040202b602850008040981a60180a00804021ef602804020070ac1a6018027b8040201d60180a0081f02007602802010110002660180a008050102660185e02805010266
  | 6, 1, 7 => 0x180a0084a13049600006048020102650180a0083f0202b623079028660100862680220c040200061780a008040200060180a140020fc0860180a248020100863c80a0080801c1a6018f220c04020496018f220c0402026601846028020a408601802010000981d602802010001242660180a0084a0c44961740a0084a010006
  | 6, 1, 8 => 0x84a12c040201d61e406028021d4086268950280201008626802010110201a60180a0093a0200760180a008520100860180a009f00100860180a048040204c60005d0280201000519c0a008040206d6018021280402048601905028023180861e402010080741a60180a008cf0102660180a128040aca2610806028040202b6
  | 6, 1, 9 => 0x180a0084a1241a60180a570040202b60000212c040201d50180a140021843f60180a01008308a26028500600202007641402010080001d60180a1400413082610905028020102660180a008d302007642806028250100860180a010260ac1d601802020070ac1d601802010083201d602802011c3020006018500080801c1d6
  | 6, 1, 10 => 0x28020200001c30621c79028020100861e45a028040202b60180a008040216560180a7400201026602850010080002b61780a008040002b60000a190020100050180a008290202661780a140020100060180a008040205f60180a008040990f60287e00804020576018c3028020200760280220c0801c1a60180a00804021f16
  | 6, 1, 11 => 0x28040204c0ac1a617846008040201d60185e02802010f161080a00866010086000060084a0c44950192c20c040204c6000060285013007502850010081301a625c0602802010a260180a094040207160180a7cc020200760180a008047c80860180a00804020ee60180a014040204c61e406008310100860180a140120104c6
  | 6, 1, 12 => 0x180a1dc4a0100860180a00804021f660180a009f501008600006048040204c50180a198830102660280201008069f4601905008110202660185e029600080461e40a008040213760180a02c0402120601905028f30100864b806028020100860180a24c020104c60180a010083c42b6018040202b075e9627cf202802010086
  | 6, 1, 13 => 0x168060280204426626879264020100867e406028020100860180a009f8010086018021a4040201d60180a0840402007600067028690100850180a1b804020a360180a1f8640080460180a020077302b6018020100807520600006010260ac1d514018048020100860180a580040202b60180a014040201a67dc0a008040201a6
  | 6, 1, 14 => 0x1802128040201760000a0082001008501955028040202b61680a008590202b600067008040201d50180a008c60102660180218460010086019fa0280201008600006028fc0080450180a0080801cbd602802010110205761680a140021640863c80a0084a010006018450280201026600006028770100850190502825010086
  | 6, 1, 15 => 0x2802010080007060180a20c04021b56018fe028020102660280219804020f160009a218040202b50180a478020102660180201008074576028020100812457600006140120104c502802010080985760180a0e08301008625c06008040981d61780a0080801c1a61e40a0080402165601802010264741d60000a00804000135
  | 6, 2, 0 => 0x2802011fe0200061e45a028021f40860180a009fd0102660280220c4a0100060185d0280201026626806028470840464c80a0080402000601905028040202b60280201008000a360180a011fc0202b60000600804020175019fb028020100860180a24c020200760180a008040204e60000a0084a12c4951180a008040a4086
  | 6, 2, 1 => 0x180a1f8023180860180a1544a010086028021e0040201a602802128040981a60191402802010086019e2008040201d602970008040200060180a140041644c6018044e8080ac1d600006008110218d5108f2028020100860190100804044086018c3010081b42b62300602802010086000060280216c0450180a11c02010086
  | 6, 2, 2 => 0x16806144020100860000a008040981a53b09a218020100861f802010080001d61080a1f8020102660180a6b40201008601802010082081d601802010087301d6018c3010080ac1d60180a00804021ff60280201008000de60180a1f8661f408601802010290201d61e406028040982b60180a190020104960180a19002010266
  | 6, 2, 3 => 0xa1f87d0201a50180a010080adea61180a0080501008617846028050100862680a008040981a60180a00a0002007600006028690200750180a0e002010086028020100803c0760180a00804020a06018021280801c1d61e467028020100860180a234020fc0864040a0084a0100061080a008830100860000602855010085
  | 6, 2, 4 => 0x180a140021283f60280207c040201a6028180480201008601802014040206d60185e014040206d60180a00a040100861e40a1980402007626806028020fc086000060080801c1d50000a094040200051e6030280201008601a02028040202b60192c00804021da60180a094040206f60180a008040220160280201008000a26
  | 6, 2, 5 => 0x2802020001300760180a08404020c460180a010264ec2b6000063c8830102650180a0080402207601802010086341d6268060080801c1d60180a00804021bb60284a010080002b60180a012060202b60900a008040981a60000a0600202007516806028690102661e40a008660102661780a0084a0100060180201008076056
  | 6, 2, 6 => 0x180a1f82501008601898028020102662685e028020100060180a140021d408614002010080741a6028020113a0201a6018f2028020102660180a008c602049601802014040201d60185e014040201d61080a008040442660000a010080002b52240a008040202660180a190040204c60180a008040981360005e02802010005
  | 6, 2, 7 => 0x180a140660104c66fc06028020100860180a0084a0116561085e028020100860280207c04000266028040202b068576018020c42501008610c0a1400201008600804020001241d62680a010080002b600804020000981d610806008040981d61080a0080412426601802010080760860280234c040201a6008040202b0741a6
  | 6, 2, 8 => 0x180a1f8040202b60180a348020100860180a140020103060180a00804020e7602804020000acc260000a0080001c3050190d52c020100860180a095890100860180a008040220a60180a008040220960180a009330200760180a008611800461b00a0080416408602802010081300f630c0a008040201a60180a00942010086
  | 6, 2, 9 => 0x6414020442654040a580020100861680a00859020a463b00a008040200060180a00a0b0100860180a014040a40860180a1f8831f408602802128081241a601a02028021f40860180a00804099366018020c4040202b61e406028020200760000a140041301a51e40a198040204c60289e010080002b60185000831010086
  | 6, 2, 10 => 0x1901028020102660180a094040202660180a1980801c2b61b00a0082101008601a0d028040202b60180a0080801c5660180a00a0c0100860180a2187e1f408601846028040202b60000a00804020a75018900280201008625c0a008040002b60180a0e0040207060180a008040208f60180a008040994a625c0a14002010006
  | 6, 2, 11 => 0x28500084b0100863b406028020fc0860000a0080409857501a0e0280201008602802010f50201a60180a00804020656000060280502007516806028690440860180a084040212060000a010800202b51e406028780100860000600861180045008040201d0f01a60280201008068bd61b006028040202b625c0602802010f16
  | 6, 2, 12 => 0x1680602804020a9601a110280201008601802084040201d626806008830102660192c0280202007601898028500104c60180a008040218a600006028930080750185e028020102660280212c040202b6018f2028500104c60000a020070ac1a50180a008040221060180a0e0020980760180a008040220f61744602802010086
  | 6, 2, 13 => 0x1905008d3044086028022787d020006850060280201008600006028470080450180a060040202b60185e0287e1f4086018660107d0201d60280201008001ed623006264020100860180a0080470c26621c6a028020100860185e0281800804601a13028020100860180a008040221260000a00804000a350180a010080982b6
  | 6, 2, 14 => 0x180a0e0021280460180a140040982b60280201026069376018027f4040201d63c80220c040201a60180a140020118a60185d008040201d61e406178020106d626806028470080460180a140830104c60180a140020106560180a008040221560180a010081314a625c0a0080801c1a61b00a0086601008601905008040981d6
  | 6, 2, 15 => 0x25406028020200762680620c040204c626806010110202b60180a008040204c619c0a008040202b61e406010080ac1d60180a010080acbc60000a1a4040201a500006028040206f519c0a1400201008601a160286901008602802010000981d600067028660100851080a008040200062540a00804021b560180a128040206f6
  | 6, 3, 0 => 0x1802128310100860180a008610104c644c06028020102663c846028020100860000a0b8040200050188b028040202b626802010080741a60000a128040002b50180a20c0801c2b60194e008040440860180a20c04020c86000430280201008500006178050106d51780a008290201a600002010080741a50180a01404164086
  | 6, 3, 1 => 0x180a008040987060180a2180801c2b686406028020100860180a008d40200760188d00831010086000890280201026502802010083c400600006028640104c50180a008040221860180a140020104c60185e028500104c602a17008040201a60180a008ce0202b626046028020100860185e090020102660000602821020075
  | 6, 3, 2 => 0x18500084a0c40467dc06028040202b621c5a028021640860180a009ee01008600046028020a40850180a008610101a6028020200001dcc64c80602802010266018f2028690100860180a00804098a3600002010000981d50185d0280212849625c0a0084a0100060180a010083214a61e402198040201d62680602821020076
  | 6, 3, 3 => 0x28021284b0100860180a1f87d0200062600a06002010086018dc008040202b61080a0081f0102660180a0080402096610802010080981d63c80a06002010086028c6010080ac1a601898008040201d60180a5c002010266028047c8080002b60180a008261940760180a008661284960180a008040221a600042028040202b5
  | 6, 3, 4 => 0x185000804074136000ec028020100050187e008040981d618806028020100861180a008041f40860180a0080801c2b60185e0280801c2b60185d0280501008625c42028020100860000a0084a1241a50180a00804098de61080a008040211d60180a010080acdd60180a1a4830100860180a008040221b60180a14002020076
  | 6, 3, 5 => 0x2802010080685661c80602802010086028e50080402000602802010085a01a60180a00804098a2602818008830100863b09a028020100060180a198050100860180a01008130706018ba028020100860180a008bb0100861b00a008041f408602802010080745760180a008040221c600006008290201d54140a00804020006
  | 6, 3, 6 => 0x87c06028050100860000a014040201a51e4063c8830100860180a1407801008601802010085281d61e40a0080400026601802020070754160180a008040221e6268861f802010086028500084a12c0460180a19005010086000060282501026501901008040206d60000a0080803c075028020100806a1d61680a00859021656
  | 6, 3, 7 => 0x180a0084a0203064b00a008040201a68880a008040201a601901008040201d60180a0084c0980760180a1400413070602802010084ec1a60180a8840201008602838008040981a600079028660200750180a00a200102660180a1e0040202b625c0a008042200060000a008043d41a50180a010080ade960180a128040982b6
  | 6, 3, 8 => 0x88c06028020100860180a0082601c1a60190d028020200760180a140040004c60000602804020bc501802010490981d626806028040982b60186a028020200760180a20c0402082600002010080745750180a008690100860185e028690100860180a02c020100863b406028021d40860180a2e0040202b600006028040982b5
  | 6, 3, 9 => 0x25c060287e1f408600042028020100050180a008048940860180a010260acc26018020100807624602802010000993b601802011c30201d60194e028020102660185e008041b42b626867028020100860180a07c040202b60180a008831284961780a060020100860185e140020106d625c0602802010266018fa02802010086
  | 6, 3, 10 => 0x8040201d0693760180a0113a0202b63b006028020102660185e140020101d63b4970280201000601824008040209c6018f2028930080460180a2180212849619c0a00804020a761e4064140204408616842028020100863c80a010080ac1a64140a0080801c1a60180a0080402226601898028050100862688600804020266
  | 6, 3, 11 => 0x2883010080ac1a61080a008040981d60180a0200001c2b602850060040202b60185e028020000764280a0084a01000600006028050a40850180a0104c0aca262540a008040201a60180a34c040202b61780a140180080461e40a0086901008601802020070c01d60180a1400201057601850010080ac1d64c8060280801c2b6
  | 6, 3, 12 => 0x185e028021284960180a008040222a61180a00804020a360180a0084a010c460180a008040222960180a140044e82b621c06794020100860180a00a28010086029600084a010006000060282502049532cf2028020100861e40a008040205760180a24c0220c04689c06028020100860180a00804020826018c3028040202b6
  | 6, 3, 13 => 0x1802010081b4a360180a0081f1f408644c0a008040202660180a00a2c0100860000600811020de5028040202b5281a60000602804020dd50180a0080409a2b60180a128081242b60180a00804020af627d05028020100860180a014041f40861680a00804020f162680a084040201a60180a008262700760280212804000716
  | 6, 3, 14 => 0x2802010261941a60180a008040218d625c06028500104c626806028020200761b00a008040200060180a00804099ed6028020100815e1d60180a020070aca2602802094040201a60180a094040206d6028028b8040200060180a1400201082602802010083601a61680a580020100860180a1a62d0100860180a008b3020076
  | 6, 3, 15 => 0x5b806028020100860180a00805010086018040202b0743c60185e0280501008602802184040201a60180a010080acbd64c806008040201d60180201008074a3602818008040207064140a0084a01000600042008040981d51680602802010266028020102601c1a61e406028640080460180a0081f04426601802010081c01d6
  | 6, 4, 0 => 0x188d048020100860185e0289300804602802010080002662680630c040202b6108060280201026602802010080ac1a61780a010080ac1a600042028020111d58bc06028040202b601824028020200760192c00883010086018120084a0100860280212804020e7602850008040201a6018f2028210100860190d028d3010086
  | 6, 4, 1 => 0x6028640140450280202007068f960180a140020140460185e028500140460180201008074de602850008040211960180a14002300046018f7028040202b60180a008cf01008600006028041307050000a00804020e750180a8c4020100860180a008040223060180a008044e87060180a24c040202b60180a0081f010006
  | 6, 4, 2 => 0x2802010000982b6018f2140830100861e45a0280201026601a340280201008600006028501e004502850008040002660180a010088cc2b60184a094040201d60180a010088c82b60287e0080801c1a6268790280202007625c060280801c2b601850048021280461780a008040000761090502802010086018c3010080acc26
  | 6, 4, 3 => 0x180a008db0100860180a008043c42660180201026075e960180a1a4040214d60180a008040223760006c028040202b50180a008040223660180a00804022356028020104c0981a6019010281901008601812008040fc08601802010082881d6018f220c040202b600006028040207c500046028040202b50180a008040210f6
  | 6, 4, 4 => 0x3c80a008040200f68e46c0280201008616806028500104c60180a008044e8a261b0970280201008601802010080763860180a008c6021686018020204c01c1d64340a008040201a6000063dc040202b502802010080f01a60180a0082601dcc60180a580020102660180a0083f0204c61e402010080001d61e44202802010266
  | 6, 4, 5 => 0x26806084830100860180a140020fc4c63b406028020200763b0460280201008626806010080ac1d60185e0282101008625c0602869010086018450280201008602802011880201a60000a060040202b50180a0083f0201a60005e028180080450185e028290202b600006010080ac1d50280220c080000760180a0084a000496
  | 6, 4, 6 => 0x6090020109c525c06008040201d6019051400204408601802010084741d60180a14002020e0602804020001302b60180a2640202007601802020070741a6028020202601c1a602802010080023b60180a008c601008602850010080004c60009a218020102650180a00a3a0102661780a008040004c61e4f202866010086
  | 6, 4, 7 => 0x180a580040204c60185d028020100864040a0080800007601a3d028020100861e406028250100860287e0084a0100060190d3c8830100867dc0a008040200060180a19002010bf64c80a010080ac1a61080a008040993b60280220c040200f6019050280201026601905008110202b60180a0081f0111d60180a008040223c6
  | 6, 4, 8 => 0x1e406028040202b60180a008040223e67285a028021640861680a008590204c625c0a140180080461780a0080800007602802128040201a602802010080ac5761e45a02802044086028500080402057625c06140020101d63b406028780100860180a388020102663b006008040201d621c06028020200761e40a19883010086
  | 6, 4, 9 => 0x180a0086618404602802010080692f60180a00804099ea6018020100807640600006008041b4a3500113028020102650180a140027f404601a16028020100860180a0084a0118d62685a01802044086000060284a1242b50185d028500080460288d008040201a61680a794021640868fc06028020100860180a0080801d376
  | 6, 4, 10 => 0x190d414020440860180a90c0202007625c06028021284960180a2a8020102660180a010080ac5660180a010080ad6860180a0080801c5f6019051a802044086028500084a0101a60180a9080201026601802010080f01364c80a010080acc8600006028b80202b50180a00a410100860280201008068a46028040202b2881a6
  | 6, 4, 11 => 0x185e028020a40060000a008040002650180a0080402245600006028a50100850180a1403801026602802010083081a6168060286901008601850048020fc0860180a91002010266028020103f0201a60000a008610101a50180a0084b0200760180a0e0020106560000630c04020c25028021e0040200060280212804000266
  | 6, 4, 12 => 0x280219804020566018f2028024700860180a4100201008602802010260685760190d008830100861080a008040440860000a008040209650192c028040202b61880a0084a01008600006028930102b588806028040202b60180a008040218e60180a010084ec2b600804020070741a601905028500104c60180a0e0040982b6
  | 6, 4, 13 => 0x180a0080402248602802278040002664140220c040201a60180a1902d00804647c06028640080460180a008040218f601a47028020100860180a00804021e760280207c0402000625c0a010080ac1a60189802802470086918060280201008602802010880201a610806008040201d61080a008040204961080a00804020266
  | 6, 4, 14 => 0x804020000ac1d61080a008040982b60180a0080492808602802924040200060180a0e0020104c614002010080001d61080a140020102660180a00804021996028020113a0200060180a0080402136626806028020a40860180a0087d021686428060286901008640905028020100860180a4e0020100860180a0080801c4e6
  | 6, 4, 15 => 0x1960008040201d60180a008040224c625c06028db010086019eb0280201008601914028020200761b0060280201026601802010083c41d60180a3502501008625406028040202b60180a00883184046008040204c0741a6018460280201026642806008040201d692c060280201008680c06028020200760280234c04020006
  | 6, 5, 0 => 0x180a0600201026621c5a018020440863b006028db0100861780a008040a4006018020c4040204c60000a0080402057502802128080004960180a938040202b602899008040201a601802010081c41d60000a140040004c541446028020100860180a218021840463b40a008040201a601a4d028020100860280212804020576
  | 6, 5, 1 => 0x13202804020c850280201008000bd60180a010261942b60180a19002128046018020c4040201a621c0a008040201a61680a010080ac1a60194e028210100860180a094040202b625c0a008040004c60180a010083602b616806028050100860180a1402501008601905028690100860185e028024700862540a00866010086
  | 6, 5, 2 => 0x28022780800049688806028e80100860180a140040202b60180a0080402250602802278110200060180a184040202b60005e02802000075028500083f0201a64140a06002010086428060280212849613c0a0084a0100860180a010080ae4f6028020113a20008601802020077b01d60000a1400201057500804020000743c6
  | 6, 5, 3 => 0x180a140040444c63c80220c040200060180a1f80801c2b60180a330021a404602802010085941a602a53008040201a60000a0100803c2b50180a0084a1247161780a00805010006018040202b0744e69480a008040201a652406028020100860180a008040225161e406008040981d65d0420280201026600006048020fc085
  | 6, 5, 4 => 0x180a140180104c64ac06008040201d61680a0087d0201a61080a0084a0102660180a008049540860180a0104c0982b60185e090020100860180a218020980760180a00804020da60180a140041304960180a1400413026644c06028020100860180a0087d020d860180a008040225461680a010080acc860084a12c31010086
  | 6, 5, 5 => 0x180a00a560102661780a008290200064c806028020100860180a00804020a3600002010080001d50186a028040202b61180a1f802010086168060282101008600042028020102657dc06028020102660180a0081f0207160180a71002020076008040201d0692060180a20c04020a260180a008040207060000a1a404020005
  | 6, 5, 6 => 0x180a14002010a360180a9600202007601a57028020100864140a010080ac1a61080a0081f0100860180a008086280760185e0280209807621c0641402044086028020206d01c1a626802010080001d61b00a1f8020100867e80a008040201a601966008040201d60180a010260ac1a60190d028040202b60000a0081f010005
  | 6, 5, 7 => 0x28c6010080002b60180a00804020a261e532028020100860180a010080acc5621c060088301008602802010085041a60180a008040225a60180a008610100062300a008040201a6028640b4020100860187e008040201d600006028f30100850185d0285501008601905028930080460180a964020100860180a00804020de6
  | 6, 5, 8 => 0x180a24e5b0080460180a234040202b64c80a008040205660000a0083f0201a502838008040201a60180a008040214d60180a128040202b6018021980801c1d60180a1286109404602802010084dc576018f220c040204e61180a008040202660180a010260acc860180a008780102660180a008660fc0860000602825010085
  | 6, 5, 9 => 0xa00804000bd50185e008041b4076019dc028020100860180a00804974086028180080404408602802128040006d60180a010080aca460280201008000566028020100800168600002020070741a500006028500940450180a008040225c60180a1a40402026600006028040202b501a5200883010086028040202b069ea6
  | 6, 5, 10 => 0x1080a00804020bd60180a009e00100864b00a0080402000602802010080c01a68880a008040200063c80a008040981a602802010080013b60180a00804021df60180a0103f0202b602838008040002667440a008040201a602818008040204960281800804020266000065388301008501802128310200760180a0081f010266
  | 6, 5, 11 => 0x180a1f8050100860180a008040225f6018f20080801c1d625c060285000804601a5e028020100860180a0083b0207060180201008504136028500600201026632442028020102663b006028020100860180a008087680760180a008d30102660180a008083100760180a008044e826601804020070ac1d60180a278040202b6
  | 6, 5, 12 => 0x1e54e028020100862605e028020100063c80a010080002b60180a0087d020a463b006028500080460190520c040202b60180a758020200760180a008830fc0861e40a19804020f160180a984020100861080a008040201d659c0a008040200060280201008068e760180a008040226060280220c040981a60180a008040209b6
  | 6, 5, 13 => 0x2883010080002b602850060040204c64140a008040200f621c06028f30100860180a34c040204c60180a010820982b60005e028020a40050180a0113a0204c601997028020100862540a008040200060180a218020fc0860294b008040201a60180a008082700760000a0084b02007523006008830100860184602805010086
  | 6, 5, 14 => 0x180a990020100863b406028040202b60185e008081b40760180a00a630102660180a24c020101160180a988020100860180a00804020ab6018500480202007602883010081301a602804044080ac1a60180a0081f04408644c0a0080409865601802010260743c60180a00804098bd602802010081941a60180a0089e1f4086
  | 6, 5, 15 => 0x1905008831f40861790102802010006018510084a0100860280201008000d86019a6008040201d6108060280201008600006028e80100850180a24c020104960180a24c020102660180a264040202b60180a0080801d20602804020490ac1a602804020260ac1a60180a0099d0102660180a008550100861e50502866010086
  | 6, 6, 0 => 0x60282e01008502802010080002b60180a1403f0202b6028020c4040201a602850008040200061080602850008046018f220c040218a60180a00804022656018f200883010266019d10088301008621c06028040202b602802010850201a60180a0095c010086018f220c04020076019dd028020200760280201000098656
  | 6, 6, 1 => 0x180a010590982b60287e008080000760180219831010086018c30280801c2b601a52028040202b61b006028210100861e4420280201008600006028690102650185d008310100860180a00804020f164080a008d30100860180a1280402073602802010081301a601905028c60202b60180a010080ad3761780a00804020ca6
  | 6, 6, 2 => 0x180a008040215b6000020c4040201a50180a048020200769980602802020076028020100013026625c06028040aca260180a084040204960180a14002010f160180a011f20202b6000061f87d0201d502850008041301a626806008040981d60180a010085942b6268860084a0100860180a94c040202b60000a06002010265
  | 6, 6, 3 => 0x18c3008040201d6018020200001c1d61e4060280201026602802300530100860000a00859020a450180a0083f0200060180a0080502007602802010800202b64340a0080402000657806028020100861080a0e0020102661e40201008075e96008040201d04c1a6168060287d0202b601824008040981d60180a0083f020706
  | 6, 6, 4 => 0x28020100803c2660180a198040982b60180a190020100760180a694020102660180a008040985660180a0080409968625cf2028020100060180a010080ad416000060286e01008523006028040202b600113028020100850180202007074de601905008110204c60180a0087d02165602802010110200f64c80a010080002b6
  | 6, 6, 5 => 0x888060280201026602802010081305760000a010260ac1a50180a008040226761e40a198040204961e40a1980402026600006178021b407501905008110201a60180a24c021e00460180a0e0040986560180a2a8020100860180a1f8c60202b602850008040209b61e40a198040440860000a140180104c502802010081240f6
  | 6, 6, 6 => 0x25c0a008040981a600006020070ac1d53e80a008040201a60185e008050106d617802010080741a600006028520100850280201008000a4602804020000aca260180a010086d42b6000060283f0202b50180a0e0040202b60180a140380100860192c02802010266028021a4040201a60180a008040206f625c0a00883010006
  | 6, 6, 7 => 0x1080a14002010086028500080406857616806028770100860180a010080c02b6028044e8080ac1a6018f2028040982b6008040200001c1d61686702869010086019d1028040202b625c060080801c1d61080a00804098656028020103f0200061e406028500104c625c06028020fc086408060280201008601802544040201d6
  | 6, 6, 8 => 0x192c028500104c644406028040202b60180a190020200764140220c040200060180a20c040982b60180a00a2e01008661c060280201008602802010082081a625c0a010080002b60180a0080801e6964349f0280201008625406028020102660285024c180080460180a008040226861080a008040202b625c06028500083f6
  | 6, 6, 9 => 0x1780a014040201a601a6b0280201008602802300040201a610c0a008040207060180a24c020112960185000804020d660180a00a6a0100861080a0080413026602802010086341a60180a008043602662680a0080801c1a60180a084040207c60180a0080402026625c060280201165617505028020100061780a0084b010086
  | 6, 6, 10 => 0x3e80a008040205765d0420280201008601a6e0280218404625406028500104c601898028020200761e4060286901008601a6d028020100860180a008040982b60000a008040209b502899008040200060180a140020102661080a008040981a63b40a0080402000601802010080766c60180a010081942b61680602869020076
  | 6, 6, 11 => 0x79028660102653b40602802010f16029d0008040201a6028500083f0200060180a0104c0986560180a010850202b601905028fc00804600006028aa0080459bc06028020100862680602804020a06018020c40402000621c0a008040200060000a0080403c26500046028050100851685e0280201000619c5e02802010086
  | 6, 6, 12 => 0x420280201008501905008110218d60190d028020102660186a028020102661080a008bb010266018c1140020100869480a0080402000600006014040201d50180a010081302b60180a00804099cb60184a0c4250100860180a140040204c60192c008040206d60180a198d30100860180a0c4040202b60180a9c002010086
  | 6, 6, 13 => 0x2680600883020076000060c4040202b50185e0280202007601905028550100860180a010260ac70601898178020106d64140a008040981a625c06028021d40860180a140041302b602802011f202000625c06028380080460180a00804020d66028020100859400601901028020200760180a1e08301008602a5300804020006
  | 6, 6, 14 => 0x6028640080750185e028500080760000600804020d651080a0080409857625c06008310100860185d028020118d60180a010000982b6019050080801c1d600097028040002b5428060280201165601802010080757f61740a008040201a64c806028040982b600042028500080450180220c040218d602960010080002b6
  | 6, 6, 15 => 0x180a140021e00460180a670020100863b09702802010006028040202b0685660180a2347e1f40860180a190020140460180a010260aca2602802010080014162300a0080402000600006028020102650180a008041307060280201026069ea64140a010080002b60180a008780100860284a12c040202b61e40a010080ac1a6
  | 6, 7, 0 => 0x32442028020100860180a00804130a260180a008d30100860185e010080ac1d60185d414020440860180a008044e8086000020200001c1d50180a008040227160180a1a4040202b6019be028020100860180a14069010086018020102601c1d60283800804020006108060283800804600006009510201d5018040202b5281d6
  | 6, 7, 1 => 0x180a009e801026600105008110201a500006028500104c50180a140020113a6028020100806999647c6c02802010086019050088301026602938008040201a67440a0080402000601905008660440860180a5c00202007602818008040202b60180a010080ac57625c06028040982b602850060020100860180a010264742b6
  | 6, 7, 2 => 0x190520c040204c68bc06028020100860180a264020102661080a0080416426602802010490981a644c0a008040206563b406028020102660180a00804020bd64280600831010086018f2028020a408602802010110981a60180a0080402129689c06028040202b60180a010082082b60280220c040002660180a14004020826
  | 6, 7, 3 => 0x2850010080ac1a602883010080004c602804044080002b60180a300040202b6028020100800065621c0602802010266018c300804020c260180a14002010bd60180a010086342b6018020c404020716268060280801c2b6018020202601c1d61744f028020100860180a0099d01008632406028020102660010202802010085
  | 6, 7, 4 => 0x180a0113a020a260180a94c0201026602802010850200060280220c0402057625d0502802010006000060286901008501a52028020102661e40a19804020566018f220c0470c086019a1028020100860180a24c020102b60180a0080409937602804020000982b610806028040982b60180a140930080460185e008040001d6
  | 6, 7, 5 => 0x2850008040004c600079028690100851080a0e0020100860180a0113a0aca264c80a008040201a625c06028501e004602802010081c01a602802010080004c60180a010088dc2b60180a010080ae3660180a740040202b6028020c404020006028020100815d9961080a008660102663b406028500104c60293800804020576
  | 6, 7, 6 => 0x6028020112950180a008040205660180a0144a0100864c80a00804020c86000060285001082526806028021284960180a7f4040202b602802010082881a60185d028040202b601905028040982b60180a008c001000626879008040201d602802010083781a60180a00804208a260180a008044cc0860180a0e083010266
  | 6, 7, 7 => 0x1e40a198040202b601905008110200061e40a140660100863b40a06002010086028020100803c2b6000060082601c1d502850008040200f60192c028020100860180a008046d42660000a010080ac1a50180a0e0020102661080a008830102660180a0e0040206560180a3f00234c04600087018020440850180a00811021656
  | 6, 7, 8 => 0x6028044e8a25254060280201008625c0a008040002661080a010080982b602802010080689b60180a9cc0201008617802010080001d61e6220280201008625c0a140020101a625c0a008040440060190500811020de61080a008040206569c806028020100860000a010000982b50192c028500080460196702802010086
  | 6, 7, 9 => 0xa010080ac57525c06414020440860180a010110982b60180a008040986560280201026068bd61080a008040204c6028020100800082600042028380080450180a00804021af600006414110202b592c06028040202b625406028500080460180a14004131b56028044e8080002b60180a008f30100860185d02802010006
  | 6, 7, 10 => 0x180a008040202b60180a140020100861080a008040201a6
  | 7, 0, 0 => 0x64340a008040218061750502802010087168060280220c04021cec0185e028020100871e406028020116f021c000180a00804130266000001e40a1980402140602802010080acc2700006008040201d5058000180a1f802020076168063c80a00804021c0602850008040fc08700000028020100803d4970185e028020100872680602802010080adc9a0180a14002010087
  | 7, 0, 1 => 0x60280201026271806028020100801c1d70000602802128040218060288d0084a0100870180a008040204c5d9ced0180a14002010087168061780a00804021c000180a010080002b60180a008040206d01dc000185e02802010006001320180a010080ad8004140a008040201a6230790180a00804021c000180a00808098076019050280219804021c000180a008040981a6
  | 7, 0, 2 => 0x180a1f80219804021c00018020100801c1d600006028022780402180001824028020100860180a008040206d131c0000006028021840450180a0080416408099c000180a140021280460009a0180a008040218000180a00804020a4600006028040202b289800000060280201008525c060297000804021c000280201008069ea6018f24140a00804021c000180a23402010086
  | 7, 0, 3 => 0x3b0970180a00804021c000280220c040200060180a0086601008125c0602802198040202671e406028020100801dc0001802010081301d60180a0086601011021c064145e02802010087000f2028020100800180001905008830100860180a008040201d069c000287e008040201a60009a1e40a0080402180025c06028040202b60180a008040206d069c0602802010081301d7
  | 7, 0, 4 => 0x21c9a0180a00804021c001780a0080402000600006028500083f0218790180a008040204c70180a2187e00804021c0021c06028020100860005a0180a010080ad8004040a008040200060180a1f80220c04021c0001802010080741a60000a008040204906980000006028020980750000a00804020260698003b406028020100860000a00804044080698063c80a1f802010087
  | 7, 0, 5 => 0x180a2180201008125c064b00a008040204c7019050280201008379c000180a008040216560000602a53008040218060280220c040204970180a0088301008099c061780a1f802010087019050280201008001c000180a008041642660180a0084a12c04021c0001a5202802010086168970180a00804021c063c80a00804020497018f20280201008099c000180a00804021376
  | 7, 0, 6 => 0x180a00804020070adc8c26806028020100870180a140020100801dc000180a008660102660000602802010085058950180a008040204c70008c0180a0080402180080c0602802010086000064140a010080ad8000180a008040204e60185e0280201008125c061780a00804020267000670180a008040218000180a008081b4076018f222c0a00804021c0016806028021f4086
  | 7, 0, 7 => 0x180a0080404408001c000180a00804020306000063c80a008040998000000a010080002b50180a008040204c0adc0602802010590201d7000067440a0080402180602850008040204c7000001780a00804001400000060080801c1d54285a0180a00804021c060287e00804020007000000180a0083f0214000180a0e0020100860000002802010260694970190502802010087
  | 7, 0, 8 => 0x180a0086601008075c000180a010110202b600006028020100819580602802010080acc8725c060287e00804021c0001802010590201d6000001680a008590214001e40602802020076000060287e010080ad85a0190502802010087000060280220c0409980602802010080004970180a0080402000099c0602802010080ac1a700097028020100800180602850008040201a7
  | 7, 0, 9 => 0x6008660100807580602802128040204c70180a0084a0c404021c970180a0080402049725c060280201008099c0602802010080991d70005a02802010080018970180a00804044087000060287e0087d02180002802010080741a626806028020100801dc000180a010081242b60000602804020260ad8000180a008040218a6000061780a008040998000180a20c040204c6
  | 7, 0, 10 => 0x180a008041f408075c5a0180a0080402026700006028020100009989a0180a00804020c470000025c0a0080400140001802010080741360000a580020100800180000006008310100850000602850008041318000180212831010086268060280201008131c0000002010080741a50180a0084a01008069c5a0180a1f80201008700006028020100813189a0180a00804214087
  | 7, 0, 11 => 0x617802010080758000006702802010085268060280201008481c970180a0087801008700006028021a40402180000006028040982b50000617802010081b5879018f20280201008700006008041f4080758000000a0084b0100850010502802010080018420180a008040202670000602802020070ad8000180a140020200760000a0084a12c040218001e40a008040201a6
  | 7, 0, 12 => 0x180a0080801d40602802010080001d71e4061780a00804021c0602802318040202b7000060280201008209800018c3028040202b6000067880a008040218000180a0113a0202b6019050280201008099c00019dd0280201008600006028020100815d80602802010590202b7000970180a008040998000180a008040991d61e4060280220c04021c060285000804164087
  | 7, 0, 13 => 0x25c0602802010082f5c0001802010080001d60000a00804020001258000280201008000266000420180a0080409980002802010080ac1a60000a140020100806980002802010110200060000602802014040218000185e0280501008600006028023000402180016806028020102660180a00866010080adc000180a008040218d60009a0180a0080801d8060285000866010087
  | 7, 0, 14 => 0x9701802010080758000180a008c60100860180a0080404408099c0016806028020440860180a00883010080adc06028500088301008700000018040202b0754000180a198830100860180a008040204c6d5c062600a14002010087018f202802010080adc0000006178020106d5018f20285000804021c000180a7400201008625c060280201008075c000180a010080ac1d6
  | 7, 0, 15 => 0x19050280234c04021c000000a008040201a50185e02802010080adc001e406028040202b60000602864008040218061780a140020100870000a0084a01008069806434f2028020100871680602802010081b5c000180a009fd010086000061740a00804021806028021984a010087000064140a0080409980602802010081242670185d0280212804021c9a0180a00821010087
  | 7, 1, 0 => 0x180a00804020000adc7916806028020100870180a1400201008001c0000006414020440854c80602802010080adc06028860084a0100870180a14002010081c1c060280220c4a010087000420280201008099800018f20280201008600000018f220c040214000000a008040002650005a0180a1a4040218001e40a008660100861e4970180a00804021c002680a008040201a6
  | 7, 1, 1 => 0x1e4064140a00804021c970180a008040202b725c060285000804021c0002802010080001d60000602850010080ad80002802010080693761e40602802010083c5c060280207c0402026700006414020100807589a0185e028020100870180a008040202b289c000180a0080412426600000028020100815d4061780a0084a01008700006028020101109980602802010081301a7
  | 7, 1, 2 => 0x60284a010080ad8001e40a00804020006000000180a09404021406028020100813082700006028020100828980602802010080981d7000061f802010080758000180a00804020de60180a008040206d125c004c8060280201008600006028020100828d80000002010080001d5000001080a0080409940602802128040200070000602802010081c18060287e008040201d7
  | 7, 1, 3 => 0x180a00804020264edc064140a008040202b7019050285000804021c790180a008040204971e4060280201008099c0602802010590204c71e4060280201011021c0025c0602850008046000ec0180a008040218000180a010080acc26000065380a0080402180025c0602802010086000060280207c0409988c018f202802010087000000180a010080ad4063c80a008040204e7
  | 7, 1, 4 => 0x18f20280201008131c000180a580020100860180a0084a010081c5c000180a00804020f1600006008040201d7a580002802010081301a6018f20280201008629c0002802010080002b60000a140020100800180602802198040204c70190d4140a00804021c064146a028020100873b4970180a00804021c000180a008040981d6000420180a0080402189a1680602802010087
  | 7, 1, 5 => 0x180a1f80212804021c0002802010080685760000002802010080014060280220c040201a70180a1401800804021c0602802010081242b70180a00804020260adc0602850008040204970180a1400201008099c001e406028020102660180a0088301008131c061780a008040200770180a00804044080adc060285000804044087018f20280201008069c000190502802010086
  | 7, 1, 6 => 0x185e0280201404021c060280220c041640871e4060280201008159c000185e0280202007600006028040202b0698970180a008040204c7000001080a008040214000180a010081302b6000060285001008131806028020113a0202b70000602802010260ad8000180a140020102660180a0080402000131c000180a0080402026621c064140a00804021c060288d1f802010087
  | 7, 1, 7 => 0x19050280201008131c000180a24c020100860180a0e00201008099c0001802010080743c60000602802010082f58790180a008040202b71e4060285000804021c0000006028500104c50000a00883010080698000285006002010086000060280234c040218000180a008044e80860180a0086620c04021c00000060280201026500006028040202b3218000180a00878010086
  | 7, 1, 8 => 0x28040202b0694000180a0e0020102660180a0080404408131c0602850008040202b70000602866010080ad8000180a00804020566000790180a0080402180602802010080986570000a008040200013180026806008040201d60000002818008040214000180a010590202b6000000180a1a4040214060280220c041f40870180a1f94b00804021c064140a008040201a7
  | 7, 1, 9 => 0x602802010080ad8000180a140020100860000602802010261958970180a008830100870000602883010080ad8ed1e40602802010087000950180a008040218064140a008040218d70180a0080402026069c0025c0a008040201a60180a0080404408069c060280220c04020007000064b00a008040218000000602893008045002220180a008040218060280201008130267
  | 8, 0, 0 => 0x19050280201008625c060280201008600006028040202b50180a008040200060180a00883010086018f2028020100860000a008040201a50180a008660100860180a0080416408600006028020200750180a008040201a60180a008040204c60180a00804020076268060280201008600006028020100850180a0084a010086
  | 8, 0, 1 => 0x180a008040202b60180a140020100861e4060280201008600006028020102650180a008040204960180a008040202660180a008040440860000a00804020005
  | 9, 0, 0 => 0x602802010085
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 34
  | 4 => 44
  | 5 => 54
  | 6 => 64
  | 7 => 74
  | 8 => 64
  | 9 => 54
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 60 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 10 0) :: stateWires n (ids >>> 10)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xcc3c4d5fff0080caac2e033c3b2a895b555cbac3f030238808aa0080
  | 0, 1 => 0x755ff7f410751efc1fc55fc0033bcbac3fbfc0fc44cba3c8f8aab6ee
  | 0, 2 => 0x3e03aafc5fc558ba0080079072502a02aac80f44430038008aa0080
  | 0, 3 => 0x77d7b3b8aa499103f03bbfff0191469723b000ff7fcaac0c0cba0080
  | 0, 4 => 0x33d3b3b75549118ba83e0fd5fd558bf0191bef8ae1cbac0c08ba03a0
  | 0, 5 => 0xfc0fc558ba03a0caa0080c82c4c43453c0f30338913283a2ac85c04b
  | 0, 6 => 0x300381133cc455038072403f03aacfbc3f1ceb4091b80bc4488284c4
  | 0, 7 => 0x38332a03a03aa33e3baa03c032a37d3b2b8aa0191cba4190fffcbf1
  | 0, 8 => 0xcbaf6eefea0080ffdff7fcba4991fff0881fff499137d3b3b0020080
  | 0, 9 => 0xffe0080005000b028322a8aa82e0bbe0080bbebfee028322a47f43bb
  | 0, 10 => 0xb66e0003c0fcbac3e03453c1fbaa00808aa82e0fc0bc44cbaf7fe
  | 0, 11 => 0xcc2c4c4feafeeeffeffee000362e77d4b31fff3baa33c0000fff0190
  | 0, 12 => 0xfff03a0cba00804104110caaf6eefc0fc54fff40918bab7ee880b444
  | 0, 13 => 0x7457c1fcbfc3f1880b444fffc0c08aafeeeffc0000cba03a0441ff7f
  | 0, 14 => 0xcba83e0cbfc3fb33c332acffc4d53043c0efff84c444140113450801
  | 0, 15 => 0xbbeb7eefbefbfa03803203453f3ffff4891fff4990fffc3f0cba82e0
  | 1, 0 => 0xfffffeefc0000033c3800feafcc4c80c0407557d1f33c3b2abef0080
  | 1, 1 => 0x7574991038322afbefffeffffff4ffa00803553d1ffff488033c322a
  | 1, 2 => 0xfffb6ee8aa80c0fff82e0fbefbeacbab6eefbebfee755fd55ffcb66e
  | 1, 3 => 0xffe0080bbe3baa8bab6ee7404800000f77effffcc4fc0c040ffafffe
  | 1, 4 => 0xfc5f8aa0080cbac7f5000c4550150111000340e038322a3453c04
  | 1, 5 => 0x455411137f0bbbfff02a03403c047454811fff4991345fc5f3553f3f
  | 1, 6 => 0xcea00808bab6eefd7cdd5fff0980ceaf6ee33cbf6e000322abbabfe4
  | 1, 7 => 0x3550911cbab7ee00049113403c0ecba4190fc5fc4533c0b2037c3f2e
  | 1, 8 => 0xfc3fcd537d3f2f3443c0e8aab4c4fc5fc4f3403c04f80fc44baabeee
  | 1, 9 => 0x755791137d3b2a33c3a2acbab7eeffa0080015ff7ffffcbf13450000
  | 1, 10 => 0xfc0f44403a03ba000f66ebbebbeacb8c360fbefbea02802200000404
  | 1, 11 => 0x355ff7f0030091345380afc4fc4ecbac2e03457d1ffff80c08aab2ea
  | 1, 12 => 0xbf6e3453c1fcaac0c0038ff7fcbac1d0fd5c951bbe03a0fc7ccd5
  | 1, 13 => 0xffffbfb015011bffff7feffffeee8beb7eecba03a0cbab6eecba0080
  | 1, 14 => 0xfc5fc447557d1f8aabfeebbe0980cbac3e0ffafff48aa82e0c80f444
  | 1, 15 => 0x300bc44ffffff5fff82e0cbaf7eecd7c5d5fc0fe6e000fc44fffc8c0
  | 2, 0 => 0xff6e000b44effcff6efbeffeefc3fcc4fffc3e0feafcc4c80c040
  | 2, 1 => 0x7550900fbeb2eaffefffefc0fc4efff4bb1fffbfeefffc1d08aaffee
  | 2, 2 => 0x3f3fcba83e0fffc9d1fc2fcc4fff4190fff4980fff3c84c80ff7f
  | 2, 3 => 0xffff6eefffc3f075500003383b2acc0c45533c3f2e345ff7fcbaffff
  | 2, 4 => 0xf80bc4437d3f2e038b76effaffe4bbebcc4fea02a0000be6f000033b
  | 2, 5 => 0xff6efff83e0cba0080feafee4fff02aa32c3a2a34549113553f3f
  | 2, 6 => 0xc3707554110fff0081cbac3e0caaf6fefff3c8ffbe0080c82c4d4
  | 2, 7 => 0xfc2fcc43003c0e3453d1f03a03bb3140900befbeef8aa02a0cbaf7fe
  | 2, 8 => 0xfe6ebea0080fff02a0fff83e0038032abbe83e003a03b08aab6ee
  | 2, 9 => 0xfbe0080ffafcc48aa02a0fff4080f80f840304380afffb6eebeabeee
  | 2, 10 => 0xcffc3f1fff43b0fc50000000ff7ebbabfee33c322a33f3baaffdcb71
  | 2, 11 => 0xcba43b0fffffee304380a3453c0fcc384c4cbac2e0cba82e03450911
  | 2, 12 => 0xffeffeecbac3fa8aa32aabaebeeecbac3f1002348efffb7eecbac3f0
  | 2, 13 => 0x33c0320fffffe4fc00000fffc9d10003c1f740fe6ecba80c00410405
  | 2, 14 => 0x3800000280220feabeeeffffdd5fc0480075501110004011fc0b444
  | 2, 15 => 0x3f02aa8ba80c0cbac3e0cc2c4d433e3baacbaf7ee3450811fc7c4d5
  | 3, 0 => 0xfff00913453c0ec83c0d133d3b2b410f77e8ba83e0cbac7f4caa82e0
  | 3, 1 => 0x7554d15041c4558a8b66efeafeee314bf6e8aab6e48ba00808aaf7fe
  | 3, 2 => 0xffafee4740ff7ffc5fc4ecbac3f1000f67f7557b3b0008444caa0080
  | 3, 3 => 0xfc0fc45bef0881c90c150cb8f76ecfbc7f5410ff7f00082603453c0e
  | 3, 4 => 0x755fd5ffbe3baafff0080000ff7e8aab4c4c80b444ffeffeeffa03a0
  | 3, 5 => 0x8aab6ee3453800cba33aafff00813443c0ebff00808bab6eefff0080
  | 3, 6 => 0x38032acc3c4d48aa0080345ff7ffc0fd55fff0091cbac7ffcbac3e0
  | 3, 7 => 0xfffbeeeffcc36000000118aa82e00010011000362ecbbc3f1cbac0c0
  | 3, 8 => 0xfc0ff6efffb2ea8aaf6ffcbaf7f43383b2033c0900fff4191000be6e
  | 3, 9 => 0xcba32aafff7bbb33c0000c82c0d07544900ffffbfafffc0d00003404
  | 3, 10 => 0x7144910fbe0080bbebfee8b883603403c04bbcbf6efe8fe6efbafbf0
  | 3, 11 => 0x8aa348e8aa3080ffac3f0ffdff6ffba3880880804077c7b2a0430495
  | 3, 12 => 0x3453c0f4004010fc03800fff008b4100000ffcfc44fd54911bffbfef
  | 3, 13 => 0x411033e3bbacc0c444cc30080ffafff40003b2a03f008073c7b3a
  | 3, 14 => 0xfff32aa7554b3bbbebfee000fb7acfac7f4bef3c8f88280c0cb80320
  | 3, 15 => 0x441c4550380320bbeb6eebefb6eefea3aaafc0ff74ffffeee37d3c0f
  | 4, 0 => 0xb33c380a02a02a0cba02a0fffb4c4ffc3b2acc3c4c4cebb6ee
  | 4, 1 => 0x22afc1fc45fc53c0f33c3f2e8ba82e075049108a8826003f03b0
  | 4, 2 => 0xcbafbfaffaffe4045040fffffffeffaf7fe0410001fc0fc4f8aab2ea
  | 4, 3 => 0xfffc2e08aab6ee000b444003c4d54414911cc3c0d0ffffee40000111
  | 4, 4 => 0xfff348e000000a8aabeef02a0080ffff7f4fff3880ca8f26a7407800
  | 4, 5 => 0xfff3fafbaa3880c80000077d7f3f40040008aab2e00010001bbe82e0
  | 4, 6 => 0x880b44e345340e7557d1fffafffe32c3a2a36d3e2ffbef8c00170191
  | 4, 7 => 0xfff03b0345080bfc0fc553473c9f015033b77d0000ffffbea03f03aa
  | 4, 8 => 0xffeffeeffffbf08a8b444ffacbf0cfbc3f0fc0c840bbebbea028022a
  | 4, 9 => 0xfbec3f0ff80320000cd55fffbeefbc5bc4fb803800cc2c4d4
  | 4, 10 => 0xfe8322a77d3b2a8abb6ff0007d1fcbaf3faff8ff640000801000c77f
  | 4, 11 => 0x20090ffefff48ebb6ef8aa82e0c80b444000ff74fbafffefbcfb6a
  | 4, 12 => 0x8a8b26afffc4c48aa32aacbac7f477d4911cbaf7fecbaf7f40413c0f
  | 4, 13 => 0xffffffeffaffeeffefeee03e03baffefffebaabae0c820080000340e
  | 4, 14 => 0xcbacbf1fff7d9f000c050cbbc3f1
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xc304f7fff2408e30dbf0f3cfb089e0b600e30dbf0f33fbf79ef2408
  | 0, 1 => 0x610dbf77df6d0fff0ff00ff024f7e30dbf7ff0ff00e3000079efb6ff
  | 0, 2 => 0xf00ffff0ff00fff2408ef3df0700f00ffff0ff00f30fb009ef24ff
  | 0, 3 => 0xf3cfb089ef6d0800f00fffff240892cb208000dbf7e30db00fff2408
  | 0, 4 => 0xf3cfb086104900e30dbf0ff0ff009ef240882092f0e30db00fffff08
  | 0, 5 => 0xff0ff00e30db00fff24080c304f71cf240ff33fbf7f3cfb08e3fdb0f
  | 0, 6 => 0xf30fbf7f3c20ffef3df0700f00ffe30dbf09ef2408ff0ff000c304f7
  | 0, 7 => 0xf3cfb0800f00fff3ffbff00c0008f3cfb089ef2408fff6d08e30dbf0
  | 0, 8 => 0xffffffffff2408ffcff08fff6d08fff2408fff6d08f3cfb0800300f7
  | 0, 9 => 0xfff240800f000ff3cfb0882092f0fff2408fffffff92cb20800f00ff
  | 0, 10 => 0x92f70000007e30dbf01cf240ffff2408e30dbf0ff0ff00fffffff
  | 0, 11 => 0xc304f7ffffffffffffff00000f7e30db00fffff08f3c2008fff2408
  | 0, 12 => 0xfffff08e3000006104900fffffffff0ff00fff2408fffffffff0ff00
  | 0, 13 => 0x1cf240fe30dbf09e0b600fffff089efffffffc2408e30db00000dbf7
  | 0, 14 => 0xe30dbf0e30dbf7f3cfb080cf04ff1cf240ffff24ff00000000000000
  | 0, 15 => 0xffffffff3cfbf8e30db001cf24fffff2408fff6d08ffffff8e3092f0
  | 1, 0 => 0xfffff08ff02400f3cfb08ff0ff00e30db007df6d0ffffff089ef2408
  | 1, 1 => 0x61349f7f3cfb08fffffffffffff8ff024001cf240ffff6d08f3cb208
  | 1, 2 => 0xfffb6ff9efb608fffb6f8f3cfb08fffb6fffffffff610db00ffcb608
  | 1, 3 => 0xffc2408fffff08fffb6ff6104900000dbf7fffff08ff0ff00fffffff
  | 1, 4 => 0xf7e30db00e30dbf700000f700000001cf240ff3cb2081cf2408
  | 1, 5 => 0xf00fffffff081cf24080000000e3049001cf24ff00000f7
  | 1, 6 => 0x9ef2408fffffff0c304f7fff6d089efb6fff3cfbff0009200ff0fff0
  | 1, 7 => 0xfffffff00049001cf240fe304900ff0ff00e30db00ffcff08
  | 1, 8 => 0x1c324f7fffff0f1cc24089efb608fffff0f1c02400ff0ff00fffffff
  | 1, 9 => 0xf30fb00fffff08f3cfb08ffffffffff2408000dbf7ffffff81cf2408
  | 1, 10 => 0xff0ff0000f00ff000dbf7f3cfbf8e30db00f3cfbf8e30db000c30407
  | 1, 11 => 0xdbf700300f71cf2408ffcff08e30dbf01cf6d0ffffb60892cb2f8
  | 1, 12 => 0xdbf71cf24fffffff08e30dbf7e30db00e30db00fffff080c304f7
  | 1, 13 => 0xf3cfbf800f000fffffffffffffff9efb6fffffff08fffffffe30db00
  | 1, 14 => 0xfffff081cf240f9effffffff6d08e30db00ff0fff09efb6f8e30db00
  | 1, 15 => 0xf30fb00ff0fff0fffb608fffffff0c304f7ff0fff7000db00fffff08
  | 2, 0 => 0xdbf71cf24ffffcff08fffffffff3ff00fffff08fffff08ff0ff00
  | 2, 1 => 0x6104900f3cb2f8ffcfff8fffff0ffffff08ffffffffffff089efffff
  | 2, 2 => 0xf7e30dbf0fffff08ff3fff7fff6d08fff6d08fff2408e30dbf7
  | 2, 3 => 0xfffffffe30dbf06100000f3cfb080c004f7ffcff08000dbf7e30dbf7
  | 2, 4 => 0xff0ff00fffff08e30dbf7ff0fff0fffff08fffff0800092f700000f7
  | 2, 5 => 0xdb00ffffff8fff2408ff0fff0fff24fff3cfb0800049001cf24ff
  | 2, 6 => 0xdbf06104900fff2408e30db009efb6fffff240ffff24080c304f7
  | 2, 7 => 0xff3ff001cf240f1cf240f00000f761049009efb6ff9efb608e30dbf7
  | 2, 8 => 0xdbf79ef2408fffb608fffff08e30db00ffffff800000f0fffffff
  | 2, 9 => 0xfff2408ff0ff008209200fff6d08f30fb0010c2008fffb6089efb6ff
  | 2, 10 => 0xe30dbf0fffff08fff2408000dbf7ffffffff3cfb08f3ffb08e30db00
  | 2, 11 => 0xe30db00ffffffff3cfb08fffff0f0c304f7e30db00e30dbf00000000
  | 2, 12 => 0xfffff08e3fdbff9efb6089efb6ffe30dbf71cf24fffffffffffffff8
  | 2, 13 => 0xf3cfb08fffff08ff0ff00e30db0000000f7610dbf7e3092000c30407
  | 2, 14 => 0xe30db008209200ffffffffffff08ff06d0061000000000000ff0b600
  | 2, 15 => 0xf00ffe30db00e30dbf00c304f7f3cfb08fffffff00000001cf24ff
  | 3, 0 => 0xfff24ff1cf240f00300f7f3cfb08610dbf7e30db00e30dbf7e3092f0
  | 3, 1 => 0x6d34d070c304f79ecb608fffff08610dbf79e0b6f0e3000009efffff
  | 3, 2 => 0xff0fff0610dbf7fffff08e30dbf000092f7610db0000000f79ef2408
  | 3, 3 => 0xff0ff009ef2408e30db00ffcff08e30dbf7610dbf700092f01cf2408
  | 3, 4 => 0x61049f7f3cfb08e300000000dbf09e0b600ff0ff00ffcff08fffff08
  | 3, 5 => 0x9efb6081cf2408fffff08fff240f1cf240ffff24089efb6fffffff08
  | 3, 6 => 0xe3cdb080c304f782000001cf24ffff0ff00fff2408e30dbf7fffff08
  | 3, 7 => 0xfffffffffcff0800000f79efb60800000001cf24ffe30dbf0fffff08
  | 3, 8 => 0xff0ff00fffb6f89efb6ffff0fff0f30fb00f3c6908fff2408000dbf7
  | 3, 9 => 0xf3cb208fffff08f3cfb0800000f06104900ffffff8fff24f81c02400
  | 3, 10 => 0x6104900f3c2008ffcfff8e30db00ff0ff00ffcff08ffcff08f30fbf0
  | 3, 11 => 0x9ef240f9efb608ff0fff0fffff0ff30fb008209200f3cfb080c304f7
  | 3, 12 => 0x70000000ff0ff00fff240f6100000ffcff08ff06d00fffffff
  | 3, 13 => 0x4900f3cfbf80c004000c30400ffffff8000db0000f0008f3cfb08
  | 3, 14 => 0xfffb60861049f7fffff08000dbf0ef0dff09ef240f00000f0e30db00
  | 3, 15 => 0xf7f3cfb08fffb6ff9efb6fffffff08ff0fff0fffff08fff240f
  | 4, 0 => 0x7f3c200800000f0e309200fffb608ffcff080c304009efb6ff
  | 4, 1 => 0xf7ff3ff07fff240ffffff0fe3092f06104900820920000f00f8
  | 4, 2 => 0xe30dbf0ff0ff000cf040fffffffffffffff0000000ff0ff079efb6f8
  | 4, 3 => 0xffffff89ecb6f8000920000300f700049000c304f0ffffff80000000
  | 4, 4 => 0xfff240f00f000f9efb6ff00f0008ffffff8fffff08f3cfb08f30fb00
  | 4, 5 => 0xfffff0ffffff08e30db00fffff0f6104900920b2f00030007f3cb2f8
  | 4, 6 => 0x9efb60f1cf240f6104907ffcfff892cb2089efb60ff3cfb0800300f7
  | 4, 7 => 0xfff24f800f000fff0fff71cf24ff00000f7f3c2008fffff0800f0008
  | 4, 8 => 0xffcfff8ffffff89ecb608e30dbf0ef3dff0e30db00ffffff800c0008
  | 4, 9 => 0x1cf2408f3cfbf8ff0ff0000049f7fffb6ff9efb60fff0ff000c004f0
  | 4, 10 => 0xffcb608f3cfb089efb6ff0004907f3cfbf8ff0ff00000000000000f7
  | 4, 11 => 0xf0ffcfff89efb6ff9e0b6f0ff0b600000dbf0ffffffff3cfb08
  | 4, 12 => 0x92cb208fff240892cb208ef3dff7f3c6908ffcfff8ffffff80c30407
  | 4, 13 => 0xffffff8ffffffffffffff00c00f8ffffffff30fbf000000000000007
  | 4, 14 => 0xe30dbf0fff6d0f00000f0e33dbf7
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 28 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 28 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 628 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 628 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 628 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 628 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 10 0) :: stateWiresD n (ids >>> 10)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 10 0) :: stateWiresS n (ids >>> 10)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 12 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 6
  | 5 => 490
  | 6 => 1041
  | 7 => 177
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf74ebd038373d3315e97d67639b32eab313d8092282552ec
  | 5, 0 => 0x166348ac1644efd815d68d46159037ec157c0d0b14e61e1b146286f61430a33f142658f2141197c313c649f3125f0c5711ac5fa51031b6ec0fd50edb0fc343670fb50d6c0f8d10b10f4b90140f1d1df50f0260ba0ec24c770dcc620c0d8c48d30d3ea61a0cf34b220cc69e5e0c824bd60c1ae7650a7860c20a3c9d500a06271309bf808f09a745a209752fde0970e87a08fc96f30886f90b0807446b07c34202076515970756f21106b578e606799a120658de2f06579a7d0634c15905fec56105065d2904d71eed048abfa603bfc3b60387678202c9281e02aaf724022819c501e47fac019418bd016c5313013daa88013926800050006a004f0df6004499dd
  | 5, 1 => 0x2cf183872c5256c62ab44d8d2aa52af02a971f512a3a5d1529bd446b29bd2a2229bb4000292070f528dcb8d128cfbdb92809c62627a4ed90270f455026f0252f26e16f4a2551b65024d5964423c80fe8239c0a9023537b732348de1923403d6f2316739c230ab1c322e4d6ae228cd0dd226fc72f2213f32f220f6d48220638c421fbde4421d1a2d72139c38b21013bc41fc687291f4c9de91eca12771e9083851e03d84a1d416dda1d304c961cfc163c1c8d003c1c45bb811b875bfd1b3a24b71ad678941ac7be181a33d07d19fb4b5f19e9044f196e760a18eb500a18808c31187991da17a6c15d17514c74171b64721717e8fc17065e0f16cd869d16998835
  | 5, 2 => 0x44f886f044eb14224454039343b5b99a438e0c00428a60984261090b420ca50e41cfc7c9419c8b4a4195514041073bce40c856b83e85407a3e844afe3e7cefe43e2875643d30e36a3cebe3cb3c55f3473b33c4383a1060b639ee452d39ce784a39a20f4438c9eb16383e4b9e37cc195f37c82a8637bfedad379d618a36a1ab753673c251366758ce35ddb881355f9c083557ea94355436b63513e61f34ea6a5b34b5032534520cd833b46770338667e63370c08a332b379c329a2e74327fe9003224af413191400531677cfc30c6c19f308138b1307513b930720a49305305c2301873cf300e5b5f2fdd81902fb04c8a2f9bb2642f136dff2ebd7e112e186c99
  | 5, 3 => 0x5a1b94f559defa8559b7eb295825ef81581d26fe5725ac945719075756fe798256d433bc5663798c5581b779556e89b05535ce875523a49554a6961f546cdd79546ba53e53476869521329fd5207504a5116e3ef50a134d8503e60715034b354501bbd644f8b5d604f28c3334eeea4454e4fb92a4e14f0b34db5f0294db2f9444d507cb84d1559874ce3c05c4ca6f86a4c7765ce4c7753274c1250dc4beae51a4be3636b4ba384624ba1a2d74b8f39824b1c51074ad7d6b34a60165c49fa3f1b49ce25c849cd2cb2498a91a949604d6f48451596480b13b747a285db47424cac4737eb35470a7dfd46af15634664de29463a47db4570d1144569fdf945107b95
  | 5, 4 => 0x75f496c87595cefe74f7b0b174b711f8749906a073c9105773706894730a829272b7b15e716c746f715d64c8710468fe709122d66f6e38d56eecf4856edf74846ecbae436eb138976e5a87dc6cbf3a9c6bce67b36a80650d699167cb698a83ac6963383e68a4bde067fe672b668a17636687935965c1137f6583c81c641c84cb63caa1ce63508bcf63108db862c4581b628ec5df624030a461efdc4e61cfc925611866a760f731a86070998f5f98b4af5f791a6a5f26cc2d5ebea8485e59f7ac5dcae6265d8f79b45d7874bb5d6bc15a5d2c625e5d15bada5c95f0d75c8961d65bbf1de45bafac8c5b794efd5b20e73b5b17e11a5afe59c75a4689c05a20126e
  | 5, 5 => 0x92af8586929c288292949db791c0d8e7917a95df9113e543904a863a8f37ac6a8f1fd05c8dec7dd78c89e54b8bbfeae18aff3deb8abd7f1f8ab36c698a0de52d8945f6578922a3a6891ccf5687f4f2748719b2ce86ff2bbd86fee40786e0969e86cd27258612d8ce860d9ee385c34db98547420d850670fd8503dd3b8439767583f212c882314bbf81d2e59e81770de58120a5f680a203277f7fb8ca7f5e77d27f1235a47ee578817ebb4d117daeae6a7d7e3a6a7d75df247cb1d5ec7c28c0ec7ab8bb9f7a5ac4977995a9b4795895f4795292f6794ed83e79133a8a790bc28878e2ccb5785959287820f1af76e1e04776d8e7c9769047987655a3ad76514691
  | 5, 6 => 0xca1904eec991ffd9c888cf7ec888074ec838184ec5eeb8e5c570ed89c4f56226c4e2e351c4a7d1d2c47d3999c4034cd6c325c536c28da5a4c2606500c12e089dc12d61a6c0ccab5abefd6854bcf9f9d0bb843b02ba446ebeb7d22cdbb69d8145b5aa150eb405940cb32a4245b292bd3ab24c9b2bb23cce00b0c9d09dab814fa8ab4b065ba89a9e63a7d46140a73bc18ba7251295a6f5d577a6a66f83a668c7f6a5163b5ca4cffde2a3e32760a247e90ba17aee83a118f110a0160d889ff4b43b9e30ad9b9cc909369cb531549c1f04d39b4ad33499fdc88a99b792b69975d774970d34d5961e6dd795e1f987949df9c0948803ac937a533a932ceb8892e6df64
  | 5, 7 => 0xfb64177ffa6a2a81f7eddcb9f14d9666ef520349ebf1e2a7eb0d0070e8e5de1fe8a413dbe82edeede6b4508fe5ece2a2e4d5dca4e3c4be77e23c4f63e1cea9ade1a1ce09e113c556e0ff092fe0fccb55e0265111dd28b273dc3196f7d91be07fd8e5b845d8e34d0ed8c3c86ed6a6dd69d6146af8d46b313cd3286878d3234dddd25b61b8d0b8ea66cf7e460ece88ea57ce5a38c5ce289070ccdcdf37ccdc8773cbdfaa51ca1c9840
  | 6, 0 => 0x9254cfc090899530900d8d708ae050f08a031c808934339084264a407d83a2c07b1903307a47fc50763d73a06f82c2706ed98ed06d6ed4206b4a157065a2b340657c985065734db0620e99a05f8c1fb05e22e5705d01095059db1ef051a8685050083d804ed5cea04d4520b04cc8d4804bb7a9a046f30c0046910f6045fea230401544503f3e90603ecae3503b99b28039c7ef003876782037892dc034264f00329a5720311055d030abf3202f0aebf02d6846c02ba013b029e0a340294f83d0291afc7021146ca020f275b01f75ba501e47fac01bd988f01a76ad5011f9680010a35cf00cb771000a9147c00a77a69005172bd0048af41002ce2f0001c03da
  | 6, 1 => 0x128d66fb126d3776126c4ef7124e5c66122b0b531227ae881218802011fcc6d211ac5fa511a94aa7115d18f11113eb5810e5596c10e3ee16109eff39109e2fff108dac32107a7381104786801036f8d61018bc3210021b390fe5cde80fb50d6c0f90abc10f6570cf0f457ec90f034d860f0260ba0ef615730eb293070ea8fe420e97f95e0e8626160e6d31dd0e3670bb0e310d2b0dd8f06a0d8bd2710d874cda0d7f935e0d6fd6e10d6ebd470d5eb58c0d3ea61a0d2e41ec0cead05c0cb713c80c3d95280c3a5eba0bbb60490b867f7b0b7065a90b342cee0b1418d30abdfc790a91ce750a7860c20a18841b09ca308909906b9a098c191d092cab4c09276523
  | 6, 2 => 0x1da6a1521da634e51d9cf4b11d8a274f1d233deb1cf5db511c69f4651c311d641c2d5a561c05ee941bf81fe71bd6a7411baf44f01b74ee211b4126aa1afd6b9b1afb19c01af43be31a9f25361a7060ed1a4d736b1a3e97a219f76e581993179a19728f3619692a42192975a318f3d89918a3deac1875628f1853e7a018515b8117f5d2b717d2cf8b17a4b39617694329172d69d01717e8fc170178b316f75cbe16d7f0e0169419ea163b502e16117ecb15ccc0cc15c7fb38157e6d0b1579076f1550288015427bc51524e27914d1ad7314b756061499c52c141d527a13efdd511370a18213678060134e83c4133e03fc133a87d812f44c1b12edf1a312eb68dd
  | 6, 3 => 0x25b35b5b2567c375255e8f3624f6735524f316ae24ee49e124dac6a924bd8a78249e0b61247e8c362476f5f624235ad2241454402407673223ef640e23e460e723dc654323b31ae523af95f123ad8938236c3ec32367cd802313ceb7230ff026230eb097230ab1c322fac6a922e0944b22e0546122cda0f022acad782293c06d221cab4a22023d2821f45fcd21d1a2d72178b5eb214ab4032144faba213b3388212a218120fda1a120c14186206cfb8b20468c922040f09e20397d00200c27cc20077bd51fee193f1fd327d51fc404171fc06cba1fb09a1a1f9077f21f7c90401f46ac961e9b99321e9259a21e82c0e11e4484171e03d84a1dd968d71dd84764
  | 6, 4 => 0x319ed7e731749bf4311e216530d9886e3090ba6d308138b1307b20c2305ed37a3054c72a2ff901a02fde02f32f7d21752eed953e2ee8e9472eb592e72e7b555a2e26d17a2de6a1c22dc139c72db8c6b32db703bd2da41d8f2d2ec19c2d0d8fb32cf0728d2cdb97702cc19fda2c9b20842c994e662c18e5692bf8e1a42b677d2f2b668b9f2b11d46e2af376052ab476292a5724562a504de02a35bb552a34818f2a29c19429ff991129dfe90329ccd3fb2985507d2978858729474ddf293946c12911ba1b28fd76b82883f1af2855c5392840f8fb27a1c114273e44c226ed5a4126ce869c26b767c0269efcc72699a8ff267d42212664c1e6264af73325fed93e
  | 6, 5 => 0x3c0e5f793ba5e51d3b9172373b85705c3b6f67ed3aa69dd83a84da2f3a7603c63a5a46793a5581a13a3a9d8c3a083b2739ee452d39e3e82b39e1dfc439a20f4439850f543983e33f39259661391adaf538f7fc1738c9eb16384ddf9b3801582137b4e1ea37a30f80378eeb793779f31f3764a056374c325e373ca02136ca673136af15f8369c8b833693d9ed367ac55b363550a73620751b361b97073602625335c8286a359ed1963599c398358bed07353c831b35213e0f34ea6a5b34c5507734996d1434834e923482c89a3466ecb9341676583409ff2033f70296337fcc2a333e902e332b379c3325af8f32ddc31b3284d8ca324a523932160f3631b46b40
  | 6, 6 => 0x4586417e456653f044f886f044f4e47844ded3804490b63d4478b1b0446acdf244397adf440f497e4402fc7843b523ec43b2969e43a1bb24439d5e304370c8e14329276942fab73742c99c0642ab7d4b42ab3da9428e2cdb423b31984214f660420ca50e4208fff341c7dbd741a37f5041753a05414c956e414c79f7414229e9408ebacf40799bdc4011cba04000214e3fe170503fb0e5293f6af7753f6479383f35d7db3ef06dd13eef82d43e7591563e10334d3df7d41f3df77bf03df499f43d6f1eff3d5622633d45a29b3d3c72e33d1fc4d43d13eaed3d07e0063cef90243cebe3cb3cb567293cb40ec83c9d40cb3c96b9413c55fb053c4e5fb53c37b4fc
  | 6, 7 => 0x4e8dae5a4e01e5014dd92e0b4db9b6b14db72e954db527d74db387d74d85fc1d4d5a0b6e4d507cb84d4c5d104d46bd5d4d315df74cd2d8134c7765ce4c2c264e4c203b1a4c170be74c0bcfb04bb1ccb44ba1a2d74b7aca9c4b2dd0a64b134b8e4aeaf2734a4217254a25c11449dac67449ce25c84990a23b497e799e4969e1b8495a244b494facb1494e4b354917f17f48e1dfff48b5c54f48a13400487f33ce486077cf485e7ca7484f567a480b13b747e0507d47bdad0447b56ecb479e03b54791c5ee476b39a24766bdaa474761fe4736db1a472c5938472abae54701029e469a2b4b46420c6b4638bc03462120fb45f5cded45d6b78a45bdf29045866252
  | 6, 8 => 0x5984d7215962fd67593ff35e583b28065839124b5806fcef57cc3bf857b176285777458f56ecc68a56d433bc56656bd8563964ef56257a3d55ef288255aac549559e46e254eb482a54dabbbe54ba8aff54b253e854b10f3154a8fd255477bade546ba53e5460c207545ec2f55440208d541ee3ac53de039153733af653660379534768695305155753000dec52c3d8de52c357c252845c1352746d435221e1e951e9145251a864c7516e34e75156f08a51515a2f5116e3ef5105c44d50fd74fb50e6d35750d6d75f509cb3185067279d50398716501b71055013ab7250088d655000fdb34fe1dfde4fbaf9fa4f71fcbc4f0c0ed24efe11f44ee56d614e95a27e
  | 6, 9 => 0x6635d6ce663580c965ea372365e3a3aa65b8ffe165b1c52f65b14f3e6590277f6588c3636569e05f6561aa916521c88b64d756da6431d15f641c84cb640fd9c663aec485638b81de63452774630bb27962d9dead62c4581b62af1bbc61d22e4b61ca7c3661acb03860945da85ff87fd45fe7d3aa5fa23d215f9e7a135f5524415f4f60e55f2064ad5efc45c85ebcee5f5e6e8b585e6c397d5e655ba05e119dbf5db2fbd25d6d0d235d2b16f85d15bada5d0e41fb5ce7b5af5ca27d795c9a95605c0095205be6824c5bc632985bafac8c5baae2225b97805e5b7c3a935b6311f55b1a7daf5af908cd5adbde9a5a7f27315a20126e5a16176d59e520e459b7eb29
  | 6, 10 => 0x77ab11c27793d3227761c1fb774eaa587726f5cb77130625765adcbd7625c62175bfde5e75b96b53751af396748ec37a7456b706743ecf717421e4377407ca1a73ec407f73a6e3e6730a829272ea92c172b73f2c725bed0971f4eae171ba33bc719455f5716c746f7157c17f7132e48d706119737010d4096ff9f7b56fa5a3d76f8de01d6edd81b96ecbae436ea1ab9f6e6361866de87f5a6dbcc28b6daaec266ce8fb826cb2dc486c1006be6c0b11836bf5116c6bee72e36ba54d7c6b84add26b7825c16b2a98886b01fc116afdfc4f6afd7a776a6805c66a5f2a9a6a0ac8bc6a01ab776955c54168d8e33267df950a67aab76d676083cb66b4d85a668c46c9
  | 6, 11 => 0x88af39d8889c4b4e87f9af7a87617f4a8726de0a8715e09a86cef43186ae57a28656c7a486312f1185d09cf08532615e850a59d583d0b4bb83afff248397c9698376170b835f4543834d673082df5b5282d598f582b8141b82a9e1d4828ee54e825d0df6824210418220f82181d2e59e819b2a128168f3dc8133097a8120a5f68114018c80e9ba737f9f83357f60166a7ed4f0ce7ec7cfe27e6600e87e36dafb7dcb66367daeae6a7d7e3a6a7d40a7707cdff2217ccd0e8f7c96c6097c8bfab27c61dcbb7c3888587c27d5d37c0e91497bb003667ba6d3ae7ba43e617b85c2767b099a8b7ab1c5a67aadbfde7a9e4498795292f679133a8a78a1d94f77beef83
  | 6, 12 => 0x99cd72c099b8b3589975d774996e65f498d51edd9839b91a98062e53971a50bc96e8bbf3952c7fa0949eeb84948fdb08948803ac946707909462ba9d946078b4942a33109415261493e8db669374a8b293621e3d933760fb92e31c7992d0ea7292ce6ccd927a0d8491fece1791e7e5cd91b17c7e91904fa8913cefcf912db88d91266a8a90a4daa590a2d5f79084617090455ee4902821038ff67bcf8fb3395d8fa7507c8f9484608f6d99ee8eebea598e632f128e17670f8dcd551c8d9b619a8d70c49e8d6d6b188d30c6878cf80f258cf17c328c6457688bc46c398b1be5f789bac38e89a9dbc08996c1818970b1b1895ee120891b8e748902944a88d773ad
  | 6, 13 => 0xb3a7511ab358a598b32bc2a1b2a23ef6b23cce00b1f9dd17b1b261dbb027f085b0249487b01bb922b0153d82afb5a218afab2d67af6f43bdaea3e454ae60163fae29fe85ad845ad2ad2358f7abfca97aabd51d39aba0569cab3875b0ab28ef96a9ef0e9da9bb8dcda967b509a95b56e0a8817ce3a85bc88ca81e7703a764e8d0a69ca420a5a79369a5240f61a4f218d4a4c1b390a4be3201a4a5e337a42360aca3f04d9fa3e7da8ba37eb0fba34cb811a2a985a3a1b9746ca15aba3aa15648f7a1394498a10086f2a01711039ff4b43b9fa5260e9ee61ae09eca61939e686f469d87372a9d21b5ba9c9434db9c0102859ba1e79b9b705a969b1bb5e89ade2045
  | 6, 14 => 0xcdfcb2bfcdb717c0cc43321ecc323ddacc15e9dccba31473cb4886e5cb41734acae68d00cad4fd86c991ffd9c861cffbc84a408cc838184ec8256e88c7efca69c7790d20c741d478c73372eac67e25e3c63dd1f1c61f4bddc61b0191c6080e36c58abfd0c5824d6ac5597508c4852149c3388216c2f55b28c2e35fefc2a32c36c29bfefbc0ccab5ac09cd82dc0886331bfc72a69be3f898abdea1b94bde482a3bd59f062bcf9f9d0bcf662f9bc8681fbbc7785f2bc640ccdbc2edf20bc1dcfc6bbe5f767bb341e12bac25656ba4d68aaba446ebeb89abd4db85437f9b8025fd4b76866b7b6aaf19db6891b2ab551434db519087eb4a69a53b3fe264bb3e83135
  | 6, 15 => 0xeff9c748efb48fd2efa8af33ef8e2955ef768df2ef463cf6eec460d1ee833659ed369c59ebb17d13eb8db9c2eb2562e6e918b326e74b98cbe749b6c4e6df2e23e6b8a1d7e63fe7e1e5ece2a2e5d29d2ee59d0667e4296e8ce40b20fce3a77b58e35c799fe1e56e82e1995538e0ff092fe0099d8fdfefd46fdf09ba00de989329de939c05de2e8696ddd9cb45ddc5ebefdd4a9d64dd0a8d56dc502ae6dc4511f0dba26987daf47542da62517ad983641bd9518d6cd6dc53aed6906108d6146af8d582b8dcd531df9dd459ef53d413f5b4d3a77301d2b38d5ed24f3d7ed13af710d10f967dd0f87920d0e47674d0692ee2cf69d0a3cecf0dfdce600c02ce1d5439
  | 6, 16 => 0xfe9d7f3bfe204cf4fd8f2cebfbc820fcfa3b7485f996c049f9725b3af9248aaef7caefdcf75950f2f71870d7f33df63bf32b6bc6f2fa8b55f14d9666f1474e22f13c76c4
  | 7, 0 => 0x3bdf02243bc27ef03aa69dd834996d1430d9886e305ed37a2da41d8f2c1b9e9a2b11d46e29ac770a299f5f70293946c12784bbb7272e7be4264b9d4424bd8a7823f69cd22344c37d231b176622e7d85c22e0944b21f45fcd21eb28ab21af24e5213b338821116d4c2093db7d203987721fcb8a671dfc70dc1c69f4651addd6a11a7060ed1928c95d18db69e817fbc88f177e87ac170178b3163fe2eb161143ed1550288013567e69128d66fb1227ae8811785a7410ed2df11041971e1036f8d60fed498e0fbd3f360fb40f7e0e1c23b80cb688a20a79df860a435b17091bc92c0911589f0874fc7307e169e4074316e906c5ef240657c9850620e99a027ee22e
  | 7, 1 => 0x895ee1208902944a8749fe0e8715e09a86ef544e82fcbece7ccd0e8f7c8bfab27a364fe07a007ffe788f6c317713062575b96b5374be4a5f6df8020e6daaec266cb2dc4869adfebf6895ca256658f819638b81de61f7de6b606fa20a5ebcee5f5d6d0d235d0e41fb5b7c3a935af908cd58810f4c57aeab8f56c9611c5599726154a8fd2553f9087250d7a08f4efe11f44ee98b7b4ed5eb084db527d74d0b67864c2c264e4c0bcfb04b9dde8f4ab5f99c4a4217254989f50f49860ae14961f8a1494e4b3547abd11a477de1c94638bc0345de45e044a0950f43fa8ddf4370c8e142ab7d4b429401824238069141a37f50403a9e373d5622633c55fb053c1cffa1
  | 7, 2 => 0xf1252440efa8af33e9732949e7fdc9d6e75a574ee5da3f9de474636de3a77b58de32fce4daf47542d9518d6cd413f5b4cf1251a3ceac30c8cd7a4b3ecc7c29d1cba80f32cb4886e5caab03fbca6f9eefc354cf67c2e35fefc13bfd6cc0e03709c00146e5bd59f062bc640ccdbbe5f767bb341e12aea3e454adcb6826ab810374ab064e80a4a5e337a3e93791a15648f79d790b7a9ac1dd279a4d9cda9792e6ef93621e3d8feb42498e8a03fc8e347da18d956ca98bcce9078bc0cecc8b553ef589a9dbc0
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xc9100411020a101c5101c810248102401000e1028010140101c4100021008c102061020610008100021010a1020e101c810106101c010184102c110202102c0100801000a1000e100000020000000001
  | 1 => 0x41018d1000410008101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x82000040
  | 5, 0 => 0x29239120f40104a3c438034630b2ca089207086045004083
  | 5, 1 => 0x14a6401181822c41410575820461900441d5194013442205
  | 5, 2 => 0x54254f60019a08f5c118e3806571d918225908d64e05238e
  | 5, 3 => 0x14609519d7112996555536015c52426c26141c03d1108611
  | 5, 4 => 0x3130e05df00218400f0c149260b18304e54460279808b186
  | 5, 5 => 0x442462552418070c20c620508304e194014001386803287
  | 5, 6 => 0x9d6040480c128e00a2080120827410400435c008d240017
  | 5, 7 => 0x65909101261f00208784138000139508b75279108c1d5441
  | 5, 8 => 0xce44100a0d719451244728115a6193c618e1411102815c2
  | 5, 9 => 0x4183151820402827591d83c735445d7d83d104f3911d4040
  | 5, 10 => 0x11608008638e09918108709405234104605454f646008180
  | 5, 11 => 0x401c704e0d514e38218b1870575cf0c94c1011606046506
  | 5, 12 => 0xe23462845071c239450b0413430c80463421ca68508730b
  | 5, 13 => 0x4c60a30971c10025071031d91c24420021cd18265164a2c2
  | 5, 14 => 0x8245a1ce3d905a18a3837417da0463837021d138e08139d
  | 5, 15 => 0x44f0827c208139d
  | 6, 0 => 0x401d800208208204200004128074a08138361104200a001
  | 6, 1 => 0x144000b0c10810850411d404008304244204204208300a
  | 6, 2 => 0x15f0c03c228f08004108004019938274838f10208f4c001d
  | 6, 3 => 0x300404155104e04128001708000104314148f082041080
  | 6, 4 => 0x48008028100100000904038204150104009d3d711d04d082
  | 6, 5 => 0x4f0800180c13c4354003683081280242198486002046
  | 6, 6 => 0x821827820020474814810811803c20000c1001042082000
  | 6, 7 => 0x5d209800274209d0420540885410c0391042000001042080
  | 6, 8 => 0x4208100a0001822c17c10820040814522cf051043080012
  | 6, 9 => 0x400020413404820820460023ce0837801c0047002280042
  | 6, 10 => 0x821c25120810812c175508104208a040186081181051042
  | 6, 11 => 0x48a0197000823590000010003040020815425173c10810dd
  | 6, 12 => 0x911c12d704d5010910027415c14511131c10420de041302
  | 6, 13 => 0x10e04e58604108104048208265f000600241040041240042
  | 6, 14 => 0xa00244d4c10024401810d13d42d600060200008104234b
  | 6, 15 => 0x3800820806803820021080420020840022820001cf0821c6
  | 6, 16 => 0x4104275808208f0820420800010140441ca4415c3002542
  | 6, 17 => 0x4400810970c204e00a2ce00e20200e60004000e002087180
  | 6, 18 => 0x4a44019a18100100200475204200100100e0c12050825c2
  | 6, 19 => 0x10108438009805101444f0012c13c208109401d080058181
  | 6, 20 => 0x4608605200004254208108e04265d21b0861c04810c2014
  | 6, 21 => 0x4e04404008208104204204028f000094091102398042180
  | 6, 22 => 0x800800823c02810945010023c1102514180000184041301
  | 6, 23 => 0x8408d0000010840800470420470802920c1357002042002
  | 6, 24 => 0x54008104d54008104201e30c28d0470c21c000204000108e
  | 6, 25 => 0x1cb0810420800817470820c408754208119404038108204f
  | 6, 26 => 0x4309104e04700420e0060814813c1080040082142047040
  | 6, 27 => 0x1d415d08008050009d0ca04200138208718c1cb04204009c
  | 6, 28 => 0x821810410440820536410000010c2081082091500081082
  | 6, 29 => 0x9348208108204008138209100700d05318200e602141082
  | 6, 30 => 0x8210e4d111208209e08d0410c004204208239f00704104e
  | 6, 31 => 0x30422c23820421d718218d0c008244f002502041042100
  | 6, 32 => 0xe0820811c5751087082082042
  | 7, 0 => 0x40082000040040001001042081042001040041042081082
  | 7, 1 => 0x81001080001080002042042000042042040081080081002
  | 7, 2 => 0x42042001000082001000042000082040002001001081041
  | 7, 3 => 0x2040041042000040041080081042041080080001080041
  | 7, 4 => 0x82042082081081001040082042041080002042042001082
  | 7, 5 => 0x2042082081082082081042081
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_57 roots_57 6 s ws hint
  | 1 => checkCutEntry dom_43 roots_43 6 s ws hint
  | 2 => checkCutEntry dom_27 roots_27 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_59 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_59 == dom_59) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_59 goalM u ys) : RunD dom_59 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_59 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 48 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_48 : ∀ i, 48 ≤ i → i < 64 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_64 : ∀ i, 64 ≤ i → i < 80 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 64 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 80 → Z 4 i = true := (range_split (range_split z4_0 z4_16) (range_split z4_32 (range_split z4_48 z4_64)))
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
private theorem z5_272 : ∀ i, 272 ≤ i → i < 288 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_288 : ∀ i, 288 ≤ i → i < 304 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_304 : ∀ i, 304 ≤ i → i < 320 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_320 : ∀ i, 320 ≤ i → i < 336 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_336 : ∀ i, 336 ≤ i → i < 352 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_352 : ∀ i, 352 ≤ i → i < 368 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_368 : ∀ i, 368 ≤ i → i < 384 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_384 : ∀ i, 384 ≤ i → i < 400 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_400 : ∀ i, 400 ≤ i → i < 416 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_416 : ∀ i, 416 ≤ i → i < 432 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_432 : ∀ i, 432 ≤ i → i < 448 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_448 : ∀ i, 448 ≤ i → i < 464 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_464 : ∀ i, 464 ≤ i → i < 480 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_480 : ∀ i, 480 ≤ i → i < 496 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_496 : ∀ i, 496 ≤ i → i < 512 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_512 : ∀ i, 512 ≤ i → i < 528 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_528 : ∀ i, 528 ≤ i → i < 544 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_544 : ∀ i, 544 ≤ i → i < 560 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_560 : ∀ i, 560 ≤ i → i < 576 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_576 : ∀ i, 576 ≤ i → i < 592 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_592 : ∀ i, 592 ≤ i → i < 608 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_608 : ∀ i, 608 ≤ i → i < 624 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_624 : ∀ i, 624 ≤ i → i < 640 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_640 : ∀ i, 640 ≤ i → i < 656 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_656 : ∀ i, 656 ≤ i → i < 672 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_672 : ∀ i, 672 ≤ i → i < 688 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_688 : ∀ i, 688 ≤ i → i < 704 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_704 : ∀ i, 704 ≤ i → i < 720 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_720 : ∀ i, 720 ≤ i → i < 736 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_736 : ∀ i, 736 ≤ i → i < 752 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_752 : ∀ i, 752 ≤ i → i < 768 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_768 : ∀ i, 768 ≤ i → i < 784 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_784 : ∀ i, 784 ≤ i → i < 800 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_800 : ∀ i, 800 ≤ i → i < 816 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_816 : ∀ i, 816 ≤ i → i < 832 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_832 : ∀ i, 832 ≤ i → i < 848 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_848 : ∀ i, 848 ≤ i → i < 864 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_864 : ∀ i, 864 ≤ i → i < 880 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_880 : ∀ i, 880 ≤ i → i < 896 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_896 : ∀ i, 896 ≤ i → i < 912 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_912 : ∀ i, 912 ≤ i → i < 928 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_928 : ∀ i, 928 ≤ i → i < 944 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_944 : ∀ i, 944 ≤ i → i < 960 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_960 : ∀ i, 960 ≤ i → i < 976 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_976 : ∀ i, 976 ≤ i → i < 992 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_992 : ∀ i, 992 ≤ i → i < 1008 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1296 : ∀ i, 1296 ≤ i → i < 1312 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1312 : ∀ i, 1312 ≤ i → i < 1328 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1328 : ∀ i, 1328 ≤ i → i < 1344 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1328 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1344 : ∀ i, 1344 ≤ i → i < 1360 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1344 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1360 : ∀ i, 1360 ≤ i → i < 1376 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1376 : ∀ i, 1376 ≤ i → i < 1392 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1376 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1392 : ∀ i, 1392 ≤ i → i < 1408 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1392 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1408 : ∀ i, 1408 ≤ i → i < 1424 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1424 : ∀ i, 1424 ≤ i → i < 1433 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 1424 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 1433 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64))) (range_split (range_split z5_80 (range_split z5_96 z5_112)) (range_split z5_128 (range_split z5_144 z5_160)))) (range_split (range_split (range_split z5_176 z5_192) (range_split z5_208 (range_split z5_224 z5_240))) (range_split (range_split z5_256 (range_split z5_272 z5_288)) (range_split z5_304 (range_split z5_320 z5_336))))) (range_split (range_split (range_split (range_split z5_352 z5_368) (range_split z5_384 (range_split z5_400 z5_416))) (range_split (range_split z5_432 (range_split z5_448 z5_464)) (range_split z5_480 (range_split z5_496 z5_512)))) (range_split (range_split (range_split z5_528 (range_split z5_544 z5_560)) (range_split z5_576 (range_split z5_592 z5_608))) (range_split (range_split z5_624 (range_split z5_640 z5_656)) (range_split z5_672 (range_split z5_688 z5_704)))))) (range_split (range_split (range_split (range_split (range_split z5_720 z5_736) (range_split z5_752 (range_split z5_768 z5_784))) (range_split (range_split z5_800 (range_split z5_816 z5_832)) (range_split z5_848 (range_split z5_864 z5_880)))) (range_split (range_split (range_split z5_896 z5_912) (range_split z5_928 (range_split z5_944 z5_960))) (range_split (range_split z5_976 (range_split z5_992 z5_1008)) (range_split z5_1024 (range_split z5_1040 z5_1056))))) (range_split (range_split (range_split (range_split z5_1072 z5_1088) (range_split z5_1104 (range_split z5_1120 z5_1136))) (range_split (range_split z5_1152 (range_split z5_1168 z5_1184)) (range_split z5_1200 (range_split z5_1216 z5_1232)))) (range_split (range_split (range_split z5_1248 (range_split z5_1264 z5_1280)) (range_split z5_1296 (range_split z5_1312 z5_1328))) (range_split (range_split z5_1344 (range_split z5_1360 z5_1376)) (range_split z5_1392 (range_split z5_1408 z5_1424)))))))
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_496 : ∀ i, 496 ≤ i → i < 512 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_512 : ∀ i, 512 ≤ i → i < 528 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_528 : ∀ i, 528 ≤ i → i < 544 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_544 : ∀ i, 544 ≤ i → i < 560 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_560 : ∀ i, 560 ≤ i → i < 576 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_576 : ∀ i, 576 ≤ i → i < 592 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_592 : ∀ i, 592 ≤ i → i < 608 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_608 : ∀ i, 608 ≤ i → i < 624 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_624 : ∀ i, 624 ≤ i → i < 640 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_640 : ∀ i, 640 ≤ i → i < 656 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_656 : ∀ i, 656 ≤ i → i < 672 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_672 : ∀ i, 672 ≤ i → i < 688 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_688 : ∀ i, 688 ≤ i → i < 704 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_704 : ∀ i, 704 ≤ i → i < 720 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_720 : ∀ i, 720 ≤ i → i < 736 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_736 : ∀ i, 736 ≤ i → i < 752 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_752 : ∀ i, 752 ≤ i → i < 768 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_768 : ∀ i, 768 ≤ i → i < 784 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_784 : ∀ i, 784 ≤ i → i < 800 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_800 : ∀ i, 800 ≤ i → i < 816 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_816 : ∀ i, 816 ≤ i → i < 832 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_832 : ∀ i, 832 ≤ i → i < 848 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_848 : ∀ i, 848 ≤ i → i < 864 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_864 : ∀ i, 864 ≤ i → i < 880 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_880 : ∀ i, 880 ≤ i → i < 896 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_896 : ∀ i, 896 ≤ i → i < 912 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_912 : ∀ i, 912 ≤ i → i < 928 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_928 : ∀ i, 928 ≤ i → i < 944 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_944 : ∀ i, 944 ≤ i → i < 960 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_960 : ∀ i, 960 ≤ i → i < 976 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_976 : ∀ i, 976 ≤ i → i < 992 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_992 : ∀ i, 992 ≤ i → i < 1008 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1296 : ∀ i, 1296 ≤ i → i < 1312 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1312 : ∀ i, 1312 ≤ i → i < 1328 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1328 : ∀ i, 1328 ≤ i → i < 1344 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1328 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1344 : ∀ i, 1344 ≤ i → i < 1360 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1344 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1360 : ∀ i, 1360 ≤ i → i < 1376 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1376 : ∀ i, 1376 ≤ i → i < 1392 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1376 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1392 : ∀ i, 1392 ≤ i → i < 1408 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1392 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1408 : ∀ i, 1408 ≤ i → i < 1424 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1424 : ∀ i, 1424 ≤ i → i < 1440 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1424 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1440 : ∀ i, 1440 ≤ i → i < 1456 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1440 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1456 : ∀ i, 1456 ≤ i → i < 1472 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1472 : ∀ i, 1472 ≤ i → i < 1488 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1472 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1488 : ∀ i, 1488 ≤ i → i < 1504 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1488 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1504 : ∀ i, 1504 ≤ i → i < 1520 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1520 : ∀ i, 1520 ≤ i → i < 1536 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1520 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1536 : ∀ i, 1536 ≤ i → i < 1552 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1536 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1552 : ∀ i, 1552 ≤ i → i < 1568 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1552 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1568 : ∀ i, 1568 ≤ i → i < 1584 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1568 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1584 : ∀ i, 1584 ≤ i → i < 1600 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1584 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1600 : ∀ i, 1600 ≤ i → i < 1616 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1600 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1616 : ∀ i, 1616 ≤ i → i < 1632 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1616 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1632 : ∀ i, 1632 ≤ i → i < 1648 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1632 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1648 : ∀ i, 1648 ≤ i → i < 1664 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1648 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1664 : ∀ i, 1664 ≤ i → i < 1680 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1664 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1680 : ∀ i, 1680 ≤ i → i < 1696 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1680 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1696 : ∀ i, 1696 ≤ i → i < 1712 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1696 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1712 : ∀ i, 1712 ≤ i → i < 1728 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1712 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1728 : ∀ i, 1728 ≤ i → i < 1744 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1728 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1744 : ∀ i, 1744 ≤ i → i < 1760 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1744 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1760 : ∀ i, 1760 ≤ i → i < 1776 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1760 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1776 : ∀ i, 1776 ≤ i → i < 1792 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1776 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1792 : ∀ i, 1792 ≤ i → i < 1808 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1792 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1808 : ∀ i, 1808 ≤ i → i < 1824 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1808 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1824 : ∀ i, 1824 ≤ i → i < 1840 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1824 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1840 : ∀ i, 1840 ≤ i → i < 1856 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1840 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1856 : ∀ i, 1856 ≤ i → i < 1872 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1856 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1872 : ∀ i, 1872 ≤ i → i < 1888 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1872 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1888 : ∀ i, 1888 ≤ i → i < 1904 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1888 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1904 : ∀ i, 1904 ≤ i → i < 1920 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1904 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1920 : ∀ i, 1920 ≤ i → i < 1936 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1920 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1936 : ∀ i, 1936 ≤ i → i < 1952 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1936 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1952 : ∀ i, 1952 ≤ i → i < 1955 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 3 1952 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1955 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split (range_split z6_112 z6_128) (range_split z6_144 z6_160)) (range_split (range_split z6_176 z6_192) (range_split z6_208 z6_224)))) (range_split (range_split (range_split z6_240 (range_split z6_256 z6_272)) (range_split (range_split z6_288 z6_304) (range_split z6_320 z6_336))) (range_split (range_split (range_split z6_352 z6_368) (range_split z6_384 z6_400)) (range_split (range_split z6_416 z6_432) (range_split z6_448 z6_464))))) (range_split (range_split (range_split (range_split z6_480 (range_split z6_496 z6_512)) (range_split (range_split z6_528 z6_544) (range_split z6_560 z6_576))) (range_split (range_split (range_split z6_592 z6_608) (range_split z6_624 z6_640)) (range_split (range_split z6_656 z6_672) (range_split z6_688 z6_704)))) (range_split (range_split (range_split (range_split z6_720 z6_736) (range_split z6_752 z6_768)) (range_split (range_split z6_784 z6_800) (range_split z6_816 z6_832))) (range_split (range_split (range_split z6_848 z6_864) (range_split z6_880 z6_896)) (range_split (range_split z6_912 z6_928) (range_split z6_944 z6_960)))))) (range_split (range_split (range_split (range_split (range_split z6_976 (range_split z6_992 z6_1008)) (range_split (range_split z6_1024 z6_1040) (range_split z6_1056 z6_1072))) (range_split (range_split (range_split z6_1088 z6_1104) (range_split z6_1120 z6_1136)) (range_split (range_split z6_1152 z6_1168) (range_split z6_1184 z6_1200)))) (range_split (range_split (range_split (range_split z6_1216 z6_1232) (range_split z6_1248 z6_1264)) (range_split (range_split z6_1280 z6_1296) (range_split z6_1312 z6_1328))) (range_split (range_split (range_split z6_1344 z6_1360) (range_split z6_1376 z6_1392)) (range_split (range_split z6_1408 z6_1424) (range_split z6_1440 z6_1456))))) (range_split (range_split (range_split (range_split z6_1472 (range_split z6_1488 z6_1504)) (range_split (range_split z6_1520 z6_1536) (range_split z6_1552 z6_1568))) (range_split (range_split (range_split z6_1584 z6_1600) (range_split z6_1616 z6_1632)) (range_split (range_split z6_1648 z6_1664) (range_split z6_1680 z6_1696)))) (range_split (range_split (range_split (range_split z6_1712 z6_1728) (range_split z6_1744 z6_1760)) (range_split (range_split z6_1776 z6_1792) (range_split z6_1808 z6_1824))) (range_split (range_split (range_split z6_1840 z6_1856) (range_split z6_1872 z6_1888)) (range_split (range_split z6_1904 z6_1920) (range_split z6_1936 z6_1952)))))))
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
private theorem z7 : ∀ i, 0 ≤ i → i < 416 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)))) (range_split (range_split (range_split z7_208 (range_split z7_224 z7_240)) (range_split z7_256 (range_split z7_272 z7_288))) (range_split (range_split z7_304 (range_split z7_320 z7_336)) (range_split (range_split z7_352 z7_368) (range_split z7_384 z7_400)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 24 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 8 16 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 24 → Z 8 i = true := (range_split z8_0 z8_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 1 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 9) : ∀ i < NN s, Z s i = true := by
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
def RootG (s : Nat) : Bool :=
  scr dom_59 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_59 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_59 roots_59 goal_59 10 := by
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

theorem low_59 : Lower dom_59 roots_59 goal_59 10 := S_59.noCircuit

def isoMv_62 : List (Nat × Nat) := [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]
theorem low_62 : Lower dom_62 roots_62 goal_62 10 :=
  lower_iso isoMv_62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59

theorem low_63 : Lower dom_63 roots_63 goal_63 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaaaaaaaaaa, 0, 1)] (by decide +kernel) (by decide +kernel) low_62

def target (x : Fin 6 → Bool) : Bool := (14770119005079351858 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 1]⟩, ⟨.not, [6]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [2, 0]⟩, ⟨.and, [5, 3]⟩, ⟨.and, [4, 3]⟩, ⟨.not, [10]⟩, ⟨.and, [12, 9]⟩, ⟨.and, [1, 11]⟩, ⟨.and, [8, 13]⟩, ⟨.or, [14, 15]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_130362__k11_aux

theorem PEqualNP.Outside.V_meta_130362__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14770119005079351858 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14770119005079351858 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_130362__k11_aux.upper, PEqualNP.Outside.V_meta_130362__k11_aux.lower⟩

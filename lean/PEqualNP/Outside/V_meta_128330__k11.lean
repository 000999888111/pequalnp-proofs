import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128330__k11_aux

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

def dom_41 : Nat := 0x30300000303
def goal_41 : Nat := 0x5500550055ff55ff5500550055ff55ff5500550055ff55ff5500550055ff55ff
def roots_41 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_42 : Nat := 0x50500000505
def goal_42 : Nat := 0x3300330033ff33ff3300330033ff33ff3300330033ff33ff3300330033ff33ff
def roots_42 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_44 : Nat := 0x111100001111
def goal_44 : Nat := 0xf000f000fff0fff0f000f000fff0fff0f000f000fff0fff0f000f000fff0fff
def roots_44 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_49 : Nat := 0x3000300030003
def goal_49 : Nat := 0x555500005555ffff555500005555ffff555500005555ffff555500005555ffff
def roots_49 : List Nat := [xs256.getD 0 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_50 : Nat := 0x5000500050005
def goal_50 : Nat := 0x333300003333ffff333300003333ffff333300003333ffff333300003333ffff
def roots_50 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_29 : Nat := 0x33333333
def goal_29 : Nat := 0x55505ff055505ff055505ff055505ff055505ff055505ff055505ff055505ff
def roots_29 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_46 : Nat := 0x555500005555
def goal_46 : Nat := 0x3c003c003ff03ff03c003c003ff03ff03c003c003ff03ff03c003c003ff03ff
def roots_46 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_54 : Nat := 0x55005500550055
def goal_54 : Nat := 0x3333c0c03333ffff3333c0c03333ffff3333c0c03333ffff3333c0c03333ffff
def roots_54 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_57 : Nat := 0x303030303030303
def goal_57 : Nat := 0x55555500555555ff55555500555555ff55555500555555ff55555500555555ff
def roots_57 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_60 : Nat := 0x1111111111111111
def goal_60 : Nat := 0xfff0f000fff0fff0fff0f000fff0fff0fff0f000fff0fff0fff0f000fff0fff
def roots_60 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_30 : Nat := 0x55555555
def goal_30 : Nat := 0x33303ff033303ff033303ff033303ff033303ff033303ff033303ff033303ff
def roots_30 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_58 : Nat := 0x505050505050505
def goal_58 : Nat := 0x33333300333333ff33333300333333ff33333300333333ff33333300333333ff
def roots_58 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0x33303c0033303ff033303c0033303ff033303c0033303ff033303c0033303ff
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x11101c0011101ff011101c0011101ff011101c0011101ff011101c0011101ff
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_41
def pairsG : List (Nat × Nat) := [(32, 0), (9, 1), (33, 1), (9, 8), (32, 40), (41, 40)]
def r1sG : List Nat := [32, 9, 33, 9, 32, 41]
def r2sG : List Nat := [0, 1, 1, 8, 40, 40]
def mpG : Nat := 0x3f
def pool6G : List Nat := [45256758263808]
def xsM : List Nat := roots_41.map (· &&& dom_41)
def goalM : Nat := goal_41 &&& dom_41
def NN : Nat → Nat
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x9ed424699a38feac80d00bcb54598ea84435cab706d08434
  | 4, 0 => 0x80d00bcb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0d010000010180000000803030000000000c0000000f0300000300c0000000c020200000202
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x8e70e3841c34e066883
  | 4, 0, 0 => 0x1083
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0x291ab557faae
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3f90301f8e06
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 6 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 6 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 8 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 8 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 8 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 8 then wireAt i else 0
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

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_41 goalM u ys) : RunD dom_41 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_41 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 6 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 6 0 = true)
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

def isoMv_42 : List (Nat × Nat) := [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_42 : Lower dom_42 roots_42 goal_42 5 :=
  lower_iso isoMv_42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_41

def isoMv_44 : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_44 : Lower dom_44 roots_44 goal_44 5 :=
  lower_iso isoMv_44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_41

def isoMv_49 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]
theorem low_49 : Lower dom_49 roots_49 goal_49 5 :=
  lower_iso isoMv_49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_41

def isoMv_50 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_50 : Lower dom_50 roots_50 goal_50 5 :=
  lower_iso isoMv_50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_41

namespace S_29
def pairsG : List (Nat × Nat) := [(9, 1), (17, 1), (12, 4), (13, 5), (21, 5), (9, 8), (12, 8), (17, 16), (21, 20), (28, 20), (25, 24), (28, 24)]
def r1sG : List Nat := [9, 17, 12, 13, 21, 9, 12, 17, 21, 28, 25, 28]
def r2sG : List Nat := [1, 1, 4, 5, 5, 8, 8, 16, 20, 20, 24, 24]
def mpG : Nat := 0xfff
def pool6G : List Nat := [14349703905537]
def xsM : List Nat := roots_29.map (· &&& dom_29)
def goalM : Nat := goal_29 &&& dom_29
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x86580566
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccc00033003300c0c0c0c22222222
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 30 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf92e6db5c5bb
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf80c6031c01b
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 4 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 4 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 4 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 4 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 2 0) :: stateWiresD n (ids >>> 2)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 2 0) :: stateWiresS n (ids >>> 2)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_29 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_29 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_29 == dom_29) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_29 goalM u ys) : RunD dom_29 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_29 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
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
  scr dom_29 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_29 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_29 roots_29 goal_29 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_29 goal_29 := by
    have h0 : isConstB dom_29 goal_29 = false := by decide +kernel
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

end S_29

theorem low_29 : Lower dom_29 roots_29 goal_29 5 := S_29.noCircuit

namespace S_46
def pairsG : List (Nat × Nat) := [(32, 0), (10, 2), (34, 2), (12, 4), (36, 4), (14, 6), (10, 8), (12, 8), (32, 40), (34, 38), (36, 38), (46, 38), (42, 40), (44, 40)]
def r1sG : List Nat := [32, 10, 34, 12, 36, 14, 10, 12, 32, 34, 36, 46, 42, 44]
def r2sG : List Nat := [0, 2, 2, 4, 4, 6, 8, 8, 40, 38, 38, 38, 40, 40]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [50775875125248]
def xsM : List Nat := roots_46.map (· &&& dom_46)
def goalM : Nat := goal_46 &&& dom_46
def NN : Nat → Nat
  | 3 => 3
  | 4 => 55
  | 5 => 75
  | 6 => 12
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xcb5c1b437383e2ed03b3f05b
  | 4, 0 => 0xf915be2bce350cd4c7d1e963c7740c56c35f6814bb858efba77d6b62a65d76a89e99a41396fbedc195235cd494fa375180dd61287e81edef7b5cfa9b798516377541cbb36b0c4e716746d21f652d22b75da319855c8324cb5b75a4d757585a55563047b8528307634fc9408f4b490af74abdeb40492b09a64213718f41d3be993e621d493b9413b63713f7913677dc1a358115f733be15462f5795e52c9d4ea82b6779d621b3188e1c52a9351b47722218d54f661859cc131755beba0a8099ea063dfbef05ffbd8504656b0201aba42e01567bdd00ba606600477dec
  | 5, 0 => 0xc18ebb72bd0342d0add82a4bac5b00f5a77d6b62a65d76a89f9010259d0f5e1e9d02cda69b4ce1c895235cd4935719a092691a7990d638df8fba1a448fa0640d8f6b1d3b8c6a931a8384e4dc7a71b73d7541cbb374064b2268a9d461666241e463fdd86e61c522d95fd4c3135fba8dea5283076351728feb517273c4513395144a21cfc94960507843c997ca3ce666dd37ed3f0a3713f7913677dc1a358115f7352869cb2f426f552c32fd6d28fbc0d728346dc2265277da260cd5ed2251dd661f950f771eb48afc18cff49b1844a583180f5eb115e03c0d11b726b21045286e0ddf2e570c29427908a8b58604656b020315f8b302d28e4a01b299900058ab0b
  | 5, 1 => 0xff830720f0787fbceca219e4e97fda4bda16d161d97ab5ead096ee9bcb7fbc56cab7b305c9660ceec35f6814
  | 6, 0 => 0xd97ab5ead2ed3719c59b7b69add82a4b9b4ce1c87bc1298c72c78a155fba8dea528307633677dc1a12a8842b04656b02
  | 7, 0 => 0xc59b7b69
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa000000ab540000000156a8000002a805050000050558888000088ab41400001414222200002222005500005500
  | 0, 1 => 0xab110000011102aaa80002a80550000000000a0a00000a00155540000000088880000888850500000505
  | 0, 2 => 0xaa000000011114000111142828000028044440000440000000000aaab54000001555622200002220505500000000
  | 0, 3 => 0x222200002201540000015002a8000002200005500005555aaa00000aaa150000001500088800000888000000005500
  | 0, 4 => 0x2223554000014142a2a00002a2a445500004455aa880000aa89555400015512aaa8000002ad55500005400
  | 0, 5 => 0x88880000aaab55400000000000280000002d05000005555a0800000a081555400011112aaa80002828545400000000
  | 0, 6 => 0x40400000406aaa00002aaa555500005454
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x608131440cc20403
  | 4, 0, 0 => 0x34205743412074285096414921343450554142513448204743450914150081434508340811cf4345081434508e434c2c1428b04742892074
  | 4, 0, 1 => 0x29b68142852d441420534142393414120f434c08941422574285508428509944820584342507434c081428204741420574282387448204f4
  | 4, 0, 2 => 0x811d7435208141420cf414204f43452d44345508428509f440204740481d34342047429e081435d081434205c448504840481d7414250f4
  | 4, 0, 3 => 0x8420574345248430204f428508340811d3480508144850814
  | 5, 0, 0 => 0x2850819d4a0811d352a6142054d142047500d142250d2850485345942054a15a08152829011d4a30204750050484d003450814363142054a48508152820475d623450815
  | 5, 0, 1 => 0xa0891d050811d752a50811d4a16c08152a316b054034c081400a0811d0014205742a30811d4d14204f584a1420569a85081514c0814d69285089534a142514a1680815
  | 5, 0, 2 => 0xa14921050814d85a4a0811d4a8c5048500d0811d050af05352ae14205450811d352850484d4a14206d51650814d4d28508150050814d0a14c048536914205631420535
  | 5, 0, 3 => 0x88a142054a6c594152850814d4ac45081501214205000811d74a450814d6128204752850a4054a14c08150050813d30285081534a302054a14205754850814d4a1412075
  | 5, 0, 4 => 0xa14205852850813d4d1420535285081c94d14c08152850811d4d28204752857420540345094428508171400811d34
  | 6, 0, 0 => 0x2850811d4a165081500a142050a14205352853020540285048429b142054d28508150050814d002820474a4a14205403450814
  | 7, 0, 0 => 0x2850814
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 22
  | 4 => 28
  | 5 => 34
  | 6 => 34
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 47 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1c57800e3aacb8699acb869987ff
  | 0, 1 => 0x1862ffff800b2e3f159665347
  | 0, 2 => 0x1c55b674d1da6603ab8ea699af15
  | 0, 3 => 0x96678eae1887fff3eb8ea92600ea
  | 0, 4 => 0x223cb8fbf9f77ebbbffffc57fff
  | 0, 5 => 0x6bbbc100c16cfaa2a3f77fef7e14
  | 0, 6 => 0x101fbfbfff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x38ff13fc700e3f38fce383898ec0
  | 0, 1 => 0xfce20ff031003803f00c7671c7
  | 0, 2 => 0x3800e27c700e0003ff1ff3880e00
  | 0, 3 => 0xc703100c400effffe0000c7600c0
  | 0, 4 => 0x367f3838f8e3fff9bfe6fcfff00
  | 0, 5 => 0x3bfff00001ceff3883f26fce0e00
  | 0, 6 => 0x31c1fffbf3e
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 51 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 51 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 51 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 51 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 6 0) :: stateWiresD n (ids >>> 6)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 6 0) :: stateWiresS n (ids >>> 6)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 8 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 31
  | 5 => 53
  | 6 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xcab7b305c59b7b69c40287299582a09d8bedc36c86bc523d8282ce868195e58f7bc1298c7b8083657977755477562a9e75e4eac86f7198c04d4e6ee84abd15324a21cfc94765043c45f305f83461345b2c8be08d2939bca8261893f3234238921f2db7d5180f5eb1120df76a0d1d6d5008a8b5860201d803014e7e27
  | 5, 0 => 0xd78a43d0d2ed3719c70f3051c59b7b69c28cd7a4b5913e77affedfb7ac0bf34ca09a2a2a9445a1e291bdf24390721d768bedc36c8912e53c7cef55427bc1298c77418a417496914d72c78a15705d0d966a5a76ce68dee1a561d03a9160e429f95720b1b75388206b52f402aa528120304f74639e4e4f4b854aedceac471eeb6d4278ca713ed72c81393cb159371afb2f3369385531e6a98a31af75a22ed1b8e12b13c02428ed383827b2434b1c3cda6d1b93d6601616e85512a8842b0cc8905f0a72a17e089b14a3087d073903b1bcf70156c73d
  | 6, 0 => 0xc28cd7a461d03a913ed72c811b93d660
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x21010a100851010610040100401010210085100000000a1010000106101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x432a335112839033847645045423210
  | 5, 0 => 0x310311ba83aa111803981343313331b4
  | 5, 1 => 0x13333331919131213315a
  | 6, 0 => 0x3113
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_44 roots_44 5 s ws hint
  | 1 => checkCutEntry dom_42 roots_42 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_46 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_44 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_42 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_46 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_46 == dom_46) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_46 goalM u ys) : RunD dom_46 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_46 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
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
private theorem z4_48 : ∀ i, 48 ≤ i → i < 55 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 48 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 55 → Z 4 i = true := (range_split (range_split z4_0 z4_16) (range_split z4_32 z4_48))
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
private theorem z5_64 : ∀ i, 64 ≤ i → i < 75 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 11 64 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 75 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 12 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 7) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_46 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_46 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_46 roots_46 goal_46 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_46 goal_46 := by
    have h0 : isConstB dom_46 goal_46 = false := by decide +kernel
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

end S_46

theorem low_46 : Lower dom_46 roots_46 goal_46 8 := S_46.noCircuit

namespace S_54
def pairsG : List (Nat × Nat) := [(32, 0), (18, 2), (34, 2), (36, 4), (22, 6), (18, 16), (22, 20), (32, 48), (34, 38), (36, 38), (36, 52), (54, 38), (50, 48), (54, 52)]
def r1sG : List Nat := [32, 18, 34, 36, 22, 18, 22, 32, 34, 36, 36, 54, 50, 54]
def r2sG : List Nat := [0, 2, 2, 4, 6, 16, 20, 48, 38, 38, 52, 38, 48, 52]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [59606462103552]
def xsM : List Nat := roots_54.map (· &&& dom_54)
def goalM : Nat := goal_54 &&& dom_54
def NN : Nat → Nat
  | 3 => 5
  | 4 => 31
  | 5 => 14
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xee778998e7859a929232012655c5ef6754df5c55
  | 4, 0 => 0xec9d1d5beaee6283e65fbd94e228e26bded8652bdb6e22dec9e3a111bd9da288ae8edf57ac2b3b0eaa26c36ba10907868accb9d58577aaa6813190c9804afdb77f361e4e5e5f960059976d4f58da7b674fdb270f490b98e748cd6ce9482505d53d61d52821c0a5701f8ba60d1d2b5b9019064a3f0bd579700a31d992
  | 5, 0 => 0xfd778312e1d84cacd27dd8cdd19745bbcf0cd7f9a56c3aed9f5e47599f2d00d69ac8fd79359d7af4165a03e51198c2390ee9ea8c0b24ce3b
  | 6, 0 => 0x86e9c2f8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x22002a0022002b5401540110010000000002a802ad5005500550000aa000000aa000154015400000002200200022002000005500000055
  | 0, 1 => 0xaa008800aa008910000001100002a8000000000005500000044000000000a0000000b54015401100002800280028002844004400440044
  | 0, 2 => 0x880088008800000001540000000280028002a802ad10051005100512200220022002350014001500142a80280000000055005000550050
  | 0, 3 => 0x550055004400448800880000000000000000000156a8000002a802ad5005000500050
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x867330c263094c830988203
  | 4, 0, 0 => 0x1266041a516410ea844a005410e93410e48424068414468414100413d2e423528413128422500410d0b450d284008613
  | 4, 0, 1 => 0x20d37410d0141d5054e0d3b41a51a4c8d2844a01641a665416068414073410e88410d37414061480d05420d334
  | 5, 0, 0 => 0x280d0821a5055010694200494010434a1ca410d28510da94289e34a14434a00a010d33410d289a886946d4034a0a9c10d285
  | 6, 0, 0 => 0x10d284
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 55 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1e37fff01cbfffe1cbf8de1c878d
  | 0, 1 => 0xe5db872e0038720617fffb963976
  | 0, 2 => 0xe5d878db9eaed91a27e7af823e7a
  | 0, 3 => 0x3fffe410000e1cbe58
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xd3bff9001fffe0d383f802c40b1f
  | 0, 1 => 0xffd8000d203480001ff80bd60b16
  | 0, 2 => 0x2c00b00bdffff9d3a6f58fe03ff8
  | 0, 3 => 0x3f962c0001fd3fffd8
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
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
  | 3 => 1
  | 4 => 21
  | 5 => 11
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xa31d992
  | 4, 0 => 0xc7447f5bc65dec49c2f8f302b52fa6eda3d5e3928cc7052f86e9c2f87d22532a784b703f699b9118661374c74579d94340b6416b3fcfae592a64218229a7630828c0cff6167df75c055195bd03b0911a026300be
  | 5, 0 => 0xff2f4bbff5222b96e8206d5cde134d339f7c71e186e9c2f885bd89af7bb069865d3dccc23870716c0784a33b
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x210085100061000a1000000040100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0x46e5a51284763251
  | 5, 0 => 0x49249249
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_50 roots_50 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_54 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_50 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_54 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_54 goalM u ys) : RunD dom_54 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_54 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 5 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 31 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 15 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 31 → Z 4 i = true := (range_split z4_0 z4_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 14 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 14 0 = true)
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
  scr dom_54 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_54 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_54 roots_54 goal_54 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_54 goal_54 := by
    have h0 : isConstB dom_54 goal_54 = false := by decide +kernel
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

end S_54

theorem low_54 : Lower dom_54 roots_54 goal_54 7 := S_54.noCircuit

theorem low_57 : Lower dom_57 roots_57 goal_57 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x300030003000300, 1, 9)] (by decide +kernel) (by decide +kernel) low_49

theorem low_60 : Lower dom_60 roots_60 goal_60 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x1111000011110000, 32, 48)] (by decide +kernel) (by decide +kernel) low_44

def isoMv_30 : List (Nat × Nat) := [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_30 : Lower dom_30 roots_30 goal_30 5 :=
  lower_iso isoMv_30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29

def isoMv_58 : List (Nat × Nat) := [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_58 : Lower dom_58 roots_58 goal_58 6 :=
  lower_iso isoMv_58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57

namespace S_62
def pairsG : List (Nat × Nat) := [(32, 0), (10, 2), (18, 2), (34, 2), (12, 4), (36, 4), (14, 6), (22, 6), (10, 8), (12, 8), (18, 16), (22, 20), (28, 20), (26, 24), (28, 24), (32, 40), (32, 48), (34, 38), (36, 38), (36, 52), (46, 38), (54, 38), (42, 40), (44, 40), (50, 48), (54, 52), (60, 52), (58, 56), (60, 56)]
def r1sG : List Nat := [32, 10, 18, 34, 12, 36, 14, 22, 10, 12, 18, 22, 28, 26, 28, 32, 32, 34, 36, 36, 46, 54, 42, 44, 50, 54, 60, 58, 60]
def r2sG : List Nat := [0, 2, 2, 2, 4, 4, 6, 6, 8, 8, 16, 20, 20, 24, 24, 40, 48, 38, 38, 52, 38, 38, 40, 40, 48, 52, 52, 56, 56]
def mpG : Nat := 0x1fffffff
def pool6G : List Nat := [50775875125248]
def xsM : List Nat := roots_62.map (· &&& dom_62)
def goalM : Nat := goal_62 &&& dom_62
def NN : Nat → Nat
  | 3 => 8
  | 4 => 71
  | 5 => 321
  | 6 => 524
  | 7 => 167
  | 8 => 18
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xfd831a3df440240af2fd4245e2cf7234da05a7547d65f8037a82ebd9535ed0fe
  | 4, 0 => 0xe44322e0e3eedec3e1736f92dbd013dfd8254a45c6b4986fc045487bbd623c51bb77277cab19ebb0a923abf2a8d1c48aa6409fc8a4124e07985a355e98332c3c966ba248913caf3086ae2f1f85dba2738445e0658430bf7a8382d5ea836a7ec37e0a26807bfe3326786271f976d7e0dd73e42fe1708ff8ec6df398a46db2760065672f07644732045ced91e95bc4346c5af2853257a1522148dd74f84485f3464140c1b440f62b0d39b82332375877db3673f3b83666d4443398da2432451dce2e1040bf2ca87be22b25cb23293bf32226e326992658e6f8248e789d24001a6f1ce4f7cc1cbe242f131dc6c70fd8ce910d97daa5096c5dcb05c35b43053eef67
  | 4, 1 => 0xf8277bcef51ed113f37dcd5bed4c7a2eed457818e9ea1f9de9215fad
  | 5, 0 => 0x2fcaf9222eb695b72cc29b332cbd5f6026abba0e264a9bf825a95b5724db514823b4b5b4226598631f850a7c1f4712be1ee8a57a1ec6565e1dbae6ef1d9d496d1d8c50f31be6fe8d1ba3ad441b4d40fe1a5919f3178e432116c3fd3816102f2d157848cd149a1106148e55be14706a151438a9811339c7871295a3bc12953ca3113b868d10f3b14b10e23a58109d60e00f83ac800f505e9b0d21195d0b16f98f0ac84cd40a3e0d330a24c023095af08008739ed808735f46083062ed0807732007efd83007e540aa07a607aa072b7f8f06d41c4006ad18320653af820584a3930484e54803e16c610376c7840334f6a402c4632f02503bb101d006aa0093bb5a
  | 5, 1 => 0x6815e5b56767fc2566c725c466b2509e66b144f36600d737601676d55e73a96a5bd0788d5bc18cad5b8f47b45b37f40e5b1af45e5a5dc033598a47b5590881f458cb54685817f4cb5804f3aa57c9561c56a0d54a560af3be54435a0753e7f7e3535f94f452626e2752260f8251a1dae650daa35650abf02b50696bfa4ef912544df7972c4cc109c04c7c4cc24a7e2f394a71495049994098485c3eea47c431ea46037261458301e5449aca3f443409a242bef75742444937423ed26b42110dc7413643553f5e44813f333f8e3eb9a5c63e07ebc63b86785c3b0ceb65378ed67234575063341f785732ae054c31fc7c7c31f9ec203166465b305957502fdf96c1
  | 5, 2 => 0x97fde5a0976589029712edb596cfd89096bf08a695c01abc95bd75039500c478948aa16a93e2360c93674e339248aca9921db84e9170b0789161c4288ffb9e2d8ffb76878f9d58598f4db49d8e9ef13b8df05b3a8db098058d186a5d8af40ed78a9905298a58bcbe88764feb886e145f87efa6b4871d6bce85721fe5854ba23484f80f61836288278256476081ba08a180b901427faf0e947e750a5b7d3bcc477d07731a7c5072c77c1852777ad8d5637a42a9397886adde7840c8dc77195f2d7635d6ba76207c0b74ff129b742bb22d7280dc35725777217217f81e7124565670ef91376eb500446df75fe76d1374386adeb35769c0c8ae687b03806859a9a7
  | 5, 3 => 0xd31053b0d1c06dfbd1abfea4d1149389d09c07e7cde23ba5cb8c1b06cb04e8d8c998607dc82765ecc800b1bcc64247ebc55895cdc4f9cea9c3982ee1c20595c2c09e5d47bffaa757bece98e2bceaaa0cbc5ff3bfbba442a0bb924bf2bab8d475b80cb2dab6a4c58bb5568e7bb483053cb3c37c6db2a28d47af810941aea55442aea1425cae34b5a4ad7a52a7ad50dd6dac2212e8abe656b2abd3aff5ab2b3d5eab065859aae65484aac95b34a9e2bbeca9a50eeca91bfc13a86d1cb5a8234c2fa7f2914ea5ac7451a4a61dbca3f389dca361fb8aa295f6f9a19a1ae69ed519419e23ef1c9c1e0b699c05cd009b03aaf79ac619c19a54030a99b8f39898b67e61
  | 5, 4 => 0xfe12faaafda2d7d7fcb0f8c4fc3ed132fbc7d744fb2884c3f9cc8aeaf91056cbf88ccfb5f8465b0ff7a3aab6f76c94f5f702ed02f6cf35e4f6cac03cf696c14af68bb23ef6535ec2f5d19e1df4ccf45df4c09e8cf4a7c461f49e4d8ef3bdf4ccf3694013f21f1f6bf1cb29aff1a073c9f129b575f0c53cbeef4e7f2ded3e4e45ec9b25d8ec63742bea1bd105e8a9c876e81f2951e624c432e5a738e2e59f1f7ae547489be50a248ae28e524ce1d22ecce1cdf528e0fd4c84dead96cbddf7c5d6dd381d5ddc9ff5d5dc9cacbedc405a4edbd013dfda390ef4d9e63bded965ce4ad903f74ed78d6f55d6732312d66d4b19d51b4e21d464abcfd43bcc69d3840b6a
  | 5, 5 => 0xff21dd5c
  | 6, 0 => 0x264b8dc72454e25e244a7dbb23b97cfb22db36ae22c72bd022599ba022454aa020f8cee720ccea9c2083f4d82045ccf71f1e690d1ef211a01e2b284f1e1568dd1e03f1c71dd9511c1cbee03b1c62e90c1c185e931bd82a011aa300021903f26318d65f53187edffb18172fd717c2accb17238b551686284a16102f2d15e144e91535736813ae7dfe1352fa2212a1467012919c9b10faba9710ab230e106259890d12b0d20b720d5e0b35d49f0b0f7ecd0aa12e860aa029c40a5091310a1df86909163248075629a806e549f206b5c95e06748bf10659af34064abe9e0613459605ae739b055b447004206e240419fed8038ba2ac01a8ac2d0192db440184ec12
  | 6, 1 => 0x4222113941f6ba4b419c6f6e40a5bf4340349f503fff155e3fd2bdf13fbfd65e3f43a2e53ef92b593eb9a5c63e489acc3dd9225f3d6f6df03d0342383c5e25813c54258c3c27ce1f3b0bd35b39a9b8e539710a1739468ace389bb611383e2cc3381c1c0338169c0937a4d1d93776972c372806df37162ba836f964833695becb36803f97363ea1a235eace6f35d29d323584a3573494fb7934712c31346c0669343c8eaa339d336d331c8576324a10ac32121dc432117f9c309c0ce3306fb5762f7b71f22edc39222e7f44792cc2cad32ca4a10f2c333d3a2bdc9f842b8ea5a92a30746c29e4ff8029afe9d128db244828b3edc02855b5e22759126426ba6f6e
  | 6, 2 => 0x5e9626a95e2b8efb5da8fe335d3a2cd05c7df8b15c25ef175bfa719b5bd72df55bb0a1155b744dae5aa52a6f5a5c78185a3862225a117ffd58d916965815664756672a00565f5fcd563ad293559d74af55365ec354fbaba853dafe9553a66054529c0b0151b1c349517e5000517a3bf2510d353d50abf02b50790f264f97a7cb4f841d304f1cb44d4f133d7a4c5d15204becb7f94bdbbb414bb9f4bf4baf63d44aed78b64abed99b4aaf11574a82b9ea49917edd496552ff48b25dcc4865b64347febe8c46d7ca184698ccbc468fb42f467dde9145ab0d3445a9382c447f7b98446cb854444378e043f8c1e643d434ac439ad267437354be425293634226af0f
  | 6, 3 => 0x821c4db48214c710801e4b43800e7cbe800c60e87fd2c5617f8fed157f604e8f7f4766e77f2997437f114f2a7ecb75c87e18c1f77cda884f7cbe872b7cb7da467c1adfd6795d6f1d79457aea790cea7478e5eab37772ae7876d1c53b767031ce7664350b76523c357602de8974b82ee374aa74a37454483f73fe109a73476e4872e4da97720e8b32718497e870be844f70922ce26ff756026fc7bc226f4a1e906ead996d6d54d1cb6c21c9426c1c0fcb6bd4ccef6bb439126bb3bef86b68a1376a35f78e69584e5b694622a2687b0380674f0e4767461c026555266864ecd3c36420fd6e62c5624062bbeb6d625a3096611079bd60d21a07603074d4601d232e
  | 6, 4 => 0x9d0a80149c9eefc89c9a718e9c85fdb39c08f21d9be701279b843def9b0e52829ae068b29a95a8c59a0445c29a0360b199cb3bf599c6162d99a82f7a99a2f189990bcffc983c11559820f8ea97fe358997decf979790d5bc97318283961ba73295bd75039547f5d894cba568944e765993d9543d93c6f93693ba856793933d4493389b08931feee8930e45b79211739991c82abc91bc226e91a3e369908336428f6355e58ef200888c83f8ac8c716c688b8648a18b7de8518ab21ef28a8086eb8a3fe90e89ee9fe1898998b2890a896e88e3414b8894802988769fd48767d63f861c1907860715e785c73d86854ca25b849e738583706a158289dde482564760
  | 6, 5 => 0xb7540012b645f7c6b58fe44ab4f9b9c4b44b7e5ab427bc99b37c4f8fb376b4b2b3711837b27557a9b1a3da30b14e0770b146c7bdb13c0f57b02eaba6afcc2618af33a48aae1cb33dadf8ea5eadf05bd0adc60a59ad9e12c2ad774937ad50dd6dac80810aac31d9dca92e4470a8f0a3cba86ed877a84df372a7c436e6a7c3a70aa7a633b7a77cab4da750ca0fa687ec6da66a4e0ca5ac7451a4e4ec07a4c3e8a5a483a891a3a24136a39960d9a31d8de2a2e32719a2b6cfaca244bbaaa240d1b5a217b91da1ae3550a181dde3a1589e6fa11f2ae9a10d2983a0cba32ba01a1a5b9fc48e2a9f2d7bef9eeaeb9a9ec65e609de897019d64524b9d40fb9e9d143aed
  | 6, 6 => 0xdf12a890de8c7be6de66fa38de4106fadbc130ccdb9e7d72d9efadded9d1d6f1d9be2d60d9b4d8c6d980993cd8cadb5fd8bb7148d71ff410d5ab5d94d5859a04d57d8bc2d554d661d45a3f82d434f584d4317395d35a8fe7d2e0127ad2170171d11134d3d081161ed04908d4cf740287cebfb199cccc670dcc5228fbcba021d9cb28ecefca7352e8c938923dc85ee1aac7f99dbdc693857ec6229189c241fa26c215a2b9c1faffcec1dcec11bf6d94c8bec6c7dbbe96ad05be1b54d7bde5520ebdcb6219bdac654dbd808013bcd8682bbc8870e1bbec0b50bbc139c4bba8e237bb94e257bb729590bb459590baebbd33b91db8afb9186adcb900745cb8a97b08
  | 6, 7 => 0xfaa1968bfa720a2dfa01e3dff9f0b11ff9c77aaff99b2342f96a02dff94a3a3ef9287e23f879feacf7eb446df7cdb544f6e7b623f6e46e85f6e2df4bf6b81718f68bb23ef58397c3f4de525ef4bd65a9f40bf5d3f3d131d4f3694013f2dfe3bdf2bb5683f1d2df89f0bd3a20eea8de87ee9a3e45ee2c1a9dedd0af98ed38fe9febe7310eeb243947eaa36485e9fa5f1be9e42a3ce9c2a489e98691f7e936b535e92639b5e7e3eda8e7765d78e734855be7033ddae6efe625e5716a20e56670ace46fda14e4537499e4517931e39e9008e3764ab2e3584e08e31cb07ae2e3044be2dc6315e2431af5e16c80f4e135a46be11de200e0751500dfc09220df3735ca
  | 6, 8 => 0xff854910fefabf0efe1fa604fdc0b28afdada46dfd962119fd6b527cfd647821fd26957efc7323d6fb4756a6faa44f26
  | 7, 0 => 0x7b304eb174685c7d6a90c1b56787a0be65eb53236505540265007d2a60fd819c60d8f46260bfae8a5e0f38715cb7dc245a555809582b078f57e336d5564d85a35520dbb95494958f53dc7c3d5242a5305175ebe74eaee8914d54d3a94d30466f4c93db9b4c8498174bd84eaf4a70dfc0490f2e3147dbcb3f46e8793e46c5efee42a4d7b0422df7a841782dc64014b6a63f2ed2b23da594033b0dd74538eb2da837f56e21370f05cb36c831cd3490b0e3346e472e3441efc1333fcb4b2d8b32a72990336f1f59ad361a9e1ee912a146700fcbd32f0f9f7bc20bb0ff430b5e997d0b31d8cc0b281df3080324a10718dce905ae739b0439451102588d80015638e7
  | 7, 1 => 0xd72cca32d5e93bbcd54d5e5cd4191629d0c273b1cf600c8fccb3c488cbf33e0ec8c2c84ec738785bc6330426c4193c32c1a4b069be012b86bdd4d419b9f95920b9d7929eb9cd01b3b90b1695b6cffbabb28a5633af57cabfae4c141aae1cb33dadf05bd0ac1fffb2abf6c03eaa71c36baa456bfea76663cca650ab2da62ee4aba62453c0a5170262a3a24136a067ae8b9ec973069eb9aac29e8d53559d20215c9cf12cd89c0957f79b89bde99aa366279a74054a9a47addd99ac4388984e124b98029d5f97dece179409aec993dd575c93bdb5d990f8d48d8f166cc68c48c62e8c26b56e8c218fa68b32a04a8b03fdee8634cdb684a4a26480af3a7a7cb5547f
  | 7, 2 => 0xfd38dddbfc7971e2fb3ca939fb1051ccfb08b190fab9f06ef7e3568cf7892ad9f77f7000f728274df700df2af6b21e08f67be79df529c454f424b3c6f2d0f7cbf18e07f4f115197feff19a92eeafdf8dee8379feee1fc0d8edad8af4ead57825e72a8853e718df22e5228cf2e48dcfade3583137e3097015e2d339aae02c2911df8881bcdde55a01db726faada7712e5da3f6721d9d1d6f1d7c1ea25
  | 8, 0 => 0xf9219bcdef945754c872f5e8c46b2382b9f5ec8eb88e7d9fb4e38dcdb0c2758fa92b7524a4e5cfac9e7b792b5f32b75e4a8681083ee011902957f7c71a3d9d9102274ca801faf53b
  | 9, 0 => 0xc99170a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x88888800888888000000000155555554000002a8000002ad555555555555500a888a880a888a8815555555400000002aaaaa802aaaaa800111011501110115
  | 0, 1 => 0xa0a0a0a0a0a0a0a1111111104444444682028202820282ac444444444444444000000aa000000015555555551115102aaaaa802aaaaaaad040504050405040
  | 0, 2 => 0x88888888888888ab5555540000000002800282828002800555500005555000000aa00aa00aa00ab4101410140014002aaa80002aaa8888d500550055005500
  | 0, 3 => 0xaaaaaa00888888011111104511111046aa22aaaaa802a80550055555500550022222222222222235511551155115512a2a2a282a2a2a285500550055005555
  | 0, 4 => 0xa000a080a000a0814101410141014002aaaaa800000002ac444445544444455002200220022002200000155555554022222222222222000505050505050505
  | 0, 5 => 0xa8a8a800a8a8a801414141414141415402a8000002a802ad0505050454545458282828282828282040404140404041400000000000002ad050505005050505
  | 0, 6 => 0xaaaaaaaaaa00aa001414141414101410000000008888888d0505040505050402222220022222201414141414141400222222222208a208d555555055555550
  | 0, 7 => 0xaaaaaaaaa8a8a8a95151515000000002020202020202020444444440000000000000000222222ab5555555511111002a802a802aa22aa20000005500000044
  | 0, 8 => 0xaa00ab11111111555555540000000222222220055005500540054aaaaaa88aaaaaa8911111101111111002828282828282805555555511111100
  | 0, 9 => 0xaaaaaa014141414141554156a802a802aaaaaaad0505050500050000a0a0a0a0a000a015554000155540046828282a800000005050505050545054
  | 0, 10 => 0xaa222222ab5555555541414142a802aa22a802aa25544554455445500a8a8a8a8a8a8a8a94141414141014100080808080808080d051505150515051
  | 0, 11 => 0x2200000023551155100000000282828282a2a2a2a0011001100550055aaaaaaaa8888888955555555551155122222222220022005544554455005500
  | 0, 12 => 0xa080a080a080a08444444444444440282828282828a828d050505050505040aaaaaa880000000111111111115511540000000002200225050505040404040
  | 0, 13 => 0xaa00aa00aa22aa2341414141555555540000000282828280000004400000044aaaaaaaaa8a8a80155115511410141028282828000000000000000005050505
  | 0, 14 => 0x8080808088888889111111151111111400000002a2a2a2a5500550054005400aa00aa00aa0aaa0b111111110101010222222002aaaaaaac444445500000000
  | 0, 15 => 0xaa00aa00aa02aa024444444444444554000000000088008d051505150555055aaaaaa00a8a8a8001414141515151516aaaaaaaaaaaaaa20000005555555555
  | 1, 0 => 0xa0a0a0a2a0a0a0a24444444044444442aaaaaa222222222050405040500050088888888888888815555540141414002aaaaaaa8000002ad555000055550101
  | 1, 1 => 0x222222220000000014141414040404042828282028282824444444454545454a8a0a8a0a8a8a8a91111111111011102a80aa80aa80aa80d555550055555511
  | 1, 2 => 0xa0a0a0aaa0a0a0aa4444444444004402a2a2a2a222222225050505051515151aaa0aaa0aaa0aaa15555555555515552aaaaaaa880808085454545450505050
  | 1, 3 => 0xa8a8a8a8a800a800000000015511551202020202aaaaaaad511551155005500aaa8aaa8aaa8aaa955555541414141402828282800000005555555555505550
  | 1, 4 => 0xa0000000a0404040414141416aaaaaaaa02020200001000100010001a2a2a2a2a0a0a0a115151515111111100000000000280028404040404040404
  | 1, 5 => 0xaaaaaaaa002200235555555155555552222222222a2a2a29111111110101010a8a8a8a8a8a0a8a0141414141010101000000000a8a8a8ad554555455005500
  | 1, 6 => 0x20202035555555555555540080808088888888d55555445555550080808080a0a0a0a15555554000000002aaa2aaa2aa82aa81010101010101010
  | 1, 7 => 0xaaaaaaaa0808080955555554040404062002200222222225554555450505050
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x10d0c308070b30a0103309080730103063020305304010330201003
  | 4, 0, 0 => 0x201033011c0f1b4180f0c05402080705402081b05404010807401080c0b40401081b4011a1906401180f1740901080c40416080c401150c0b4140f0e13401120c06411100f0e4
  | 4, 0, 1 => 0x9100f214040126214150c050b4011c150c425100f0c4021608074020108244020119234100f0c224080c05064040108214011c0c204021f080c402100f1e41d0f0c054020119034
  | 4, 0, 2 => 0x14102c0c414102b0641c0c2005401080706402011a2a401080c29401081b06401180f21402150c0541c0f1b05401180c204100f210b4080c050b41410281b402270c05401180f1b4
  | 4, 0, 3 => 0x11d0f0c402301a2f404080c05401180f0c41a0f070b4091a0f074021a1905404011a19401182e0c41c150c05402120c054010f0c2d40401120c401100f0e414100e204020824054
  | 4, 0, 4 => 0xf0c2d0540201083340118320c414100f31402010821402011a03401102e174
  | 5, 0, 0 => 0x43100f0706504011a0f1b501100f420650401100c4154001100f0c501180f0c2953f14103e3d501100f3c35501100f0c3b53a01100c2050210340c05501390f0c06502100f0c3853714100c36514100f0e355040110340c5
  | 5, 0, 1 => 0x37144d4c0c50416100f1b514100c4b065374a100f0c5100f0c070b510490f0c055021a0f070550110320c295021a0f1b05504011a0f0751410480c47501100f46455011a0f0c0b501100f2106502140f0c44504100f0c0b5
  | 5, 0, 2 => 0x14390f0c4750210320c0550416100c2050230102f0c5021f1a0f0c5021410532b51410520c0650211100f0c5021a0c200550401180f0c502011a0f5151410500c0650901100f1b509100f0c4f5144d4e0c47504011a0c205
  | 5, 0, 3 => 0x401101b2055a14105259502011a0f245020158120c50416100f21502011a2f0f501100f1b0b51a0f0c0506502110f0c1351410081b06502100f0c5755611100f0c50901100c20502550f0c0550401540f21504011a0f215
  | 5, 0, 4 => 0x2100f075f55a015e0f0c514104e1b4750214104e0c501105d0c06502161a0f0755b0201080c5021f100f1b501100f172955b14104c3c502101b2005514104c1b0650230011a53502010f0c5c501100c200b55b141059205
  | 5, 0, 5 => 0x4011a080c5100c2005065020f0c230550214100c36514100f6261504010f0c235020110340755b14104e0c5020110341b5040110212053f1410603c55b100f3c055100f0c052950401100f175021f100c205100f1b05065
  | 5, 0, 6 => 0x24a100f0c53a1f100f0c502011a1b2051a0f0c050b502011a0c6755b11100f3c50110190c06511100f1b065371410480c50201100f665371410650c51f100f0c065021a080c05504100f0c055040110640c50263100f075
  | 5, 0, 7 => 0x11a0f0c295011a0f1b0653714390f0c56b01100f0c511100f3c355011c0f0c0b50110340c065020110321b537144d4e0c5011a530f06502016a0f0c5024310340751410691b68502011a072050201080c0550201500c235
  | 5, 0, 8 => 0x14106e1b6d50401540f0c5100f1b050b502011032215100f0c0b6c5144d0f1b475011a0c2006516100f0c2950002011a194140f46134555b14100c4b55a141059205140f3c13355011a0f07065021410500c50410320c055
  | 5, 0, 9 => 0x5a14104e0c50201530f2350901100f0c502011a190f55b141072205100c20050b5040201080c501100f0c715144d0c204750214102b515021a0f240555b14104c59501100f700c50110320c0655a0201080c537146f0f0c5
  | 5, 0, 10 => 0x2580f0c0557901100f21501101b2006504100f0c7851410537706504011a320c50401580f0c50201100f76514106e0c7555b14740f3c50201730f0c53714104e1b5020116080c502011c0f0c502011a500c501100f1b295
  | 5, 0, 11 => 0x3714730f0c514100f597d50214107c0c502100f246c5041610320c502011a0807514105d0c0650002080c0540201102e0c5027b100f0c502011a081b514100c7a065000401080c45b01103c20502010f0723501100c20295
  | 5, 0, 12 => 0x211100f1b5021f100f0c51410120c06514100f59355145d0c130650280100f0c53714105d0c50401100f66502147f0f0c50401100f7e5561410601b501100f2129500011c0f0c4021410650c502010c202354001100f1b5
  | 5, 0, 13 => 0x3714101b4b50482100f0c5011a080c06514104e0c47581100f0c0b51410280c68502100f210555a14100c4b502100f42055040110321b55b1410523c5144d105d0c514101b20475010f0c230650443100f0750401100f425
  | 5, 0, 14 => 0x40110322150110490f0c50201100f8650285100f0750214100c8450201100c2a537144d0f1b50201100c4155a14104c5953a100f0c0551c0f0c050b5371410521b50401100f8350211100c20514103d51065011c0f0c055
  | 5, 0, 15 => 0x1102e0c2950288100f0c509100f0c05502015e080c50214104e1b53711100f0c50214101b675021410280c5100f700c0550201180f0c5144d4c0c47537144d0c205041a0f0c055020110870c53f14106972511100f0c065
  | 5, 1, 0 => 0x201580c20514108b0c065021f100f3c50214740f1b50001180f0c40216100f215000201080741410520c47502011a0f335000201081b4021c0f0c0555a14100f8a50201080c2350201890f0c5561410280c514100c4b475
  | 5, 1, 1 => 0x1580f0c0650201100c8d5001c0f0c05409100f0c2950214100f0e514106e8c0c55b1f100f3c514100c67065000214102b43a16100f0c504100f1b05514104e620c51410600c6850401102e0c5001410280c40201080c065
  | 5, 1, 2 => 0x3714104e0c514740f0c0650201100f17514100f72355040110190c5141b201306514104c1b47504161a0f0c501100f0c295041f100f0c55b140f721350001080c0645b14100f0e5144d108b0c514100c8e06504100c20055
  | 5, 1, 3 => 0x9100f0c07514104620455021410521b504011a530f50014100f0e4144d101b20514103c20355020110212050243100720504100f210550210190c05502145d0c13509011a0f0c50214101b4b55b143c201350409100f0c5
  | 5, 1, 4 => 0x21a530f055
  | 6, 0, 0 => 0x370214100c4b63714104e0f0c63714104c0c4760201100f0c78602146f100f0c60201100f0c8f6141a100f1b0660214100f0c7d63f0214100f0c604020110320c6140f0c1b130660214100c20476000214103d515021410536e0c6144d100c200660002011a080c5
  | 6, 0, 1 => 0x401100f0c056021410940f0c63f02140f0c1360214100f0c35602149310531b6141a100c20066923714100f0c60201100f0c3360014100f1b4755b0211100f0c63714100f0c616910214100f1b6144d100f0c1b614100f620c4760201100f0c4f60214900f0c136
  | 6, 0, 2 => 0x14106e0f1b0660214104c0c596003714100c4b50214100f1b9660211100f0c3565614100f0c3560901100f0c06600040110320c5565b140f0c13614100f0c7706614100f461b0660014100c204755a021410080c61410950f0c066000211100f0c53714100f0c8f6
  | 6, 0, 3 => 0x20182100f0c602141a10500c6029a01100f0c60214100c722060214100f1b9961410460c2006614100c2006686021410530f236980214100f1b6790401100f0c6024301100f07602140f0c133565602011a0f0c65b02011a0f0c6024301100f1b60210970f0c056
  | 6, 0, 4 => 0x561410690c1b60014100f0c9d501100f460c06602149c100f1b6149310530c0660401100f0c296021410533e3d60214103e0f1b6370214104c1b602145e100f1b60037144d0f0c5024301100c20614106e0c2006602019b1a0f0c6021473100f0c65a0214104c0c6
  | 6, 0, 5 => 0x210530f0c0560214103e0c2063714109f0f0c6021410533d5160214100f1b51602145e100c2060201100c3c20601106e0f0c0660214100f46356040110530f0c614100f0c7206602141a10081b60214104c0c1b614100f0c069e6560214101b2065b0214101b206
  | 6, 0, 6 => 0x560201100f1b65b0201100f1b69814100f0c066000214100c67502140f0c13456021410a30f0c60214100c202364301100f0c06614100c3c20066021410a20c2063714100f0ca16375b14100f59614100c20a0066021410533d06614100f691b0665b14100c20996
  | 6, 0, 7 => 0x565b14100f3c60201103e0f0c60401100f0c076000201580f0c50214100c205165614100f1b0665b14100f1b0665b0214740f0c60401100f0c1b63714100f0c726000214104e0c502149310900c6003714104c1b502011a0f0c0560402100f0c0560214100f0ca46
  | 6, 0, 8 => 0x14100f0c230665b0201100c206a514100f0c0665b02140f3c1360216100f0c05600000201080c43f5b14100f3c602100f0c0705602140f1b130663714104c0c0663714100c3c20601100f0c3c066040116100f0c63f0214740f0c63714100f0c96602100f0c1b056
  | 6, 0, 9 => 0x214104e0f0c602140c20130660214104c0c476141a10080c0660201100f0c516375614100f1b614100f1b066d6375b14100f1b602144d100f1b6001410533d0655614100c200665b14100c200660214100f3c3560214100f0ca660002141b201355a5614100f0c6
  | 6, 0, 10 => 0x5601100f0c066375b14100c2065b01100f0c06602144d100c2065a371410520c60401100f0c2163714100f620c63a0201100f0c65b14100f3c3565b14100f603c63714103e0f0c63714104e0c4760201100f0ca760004100f0c05514100f1b0635614100f0c51066
  | 6, 0, 11 => 0x144d100f1b514100f0c3c4760201102f0f0c60014100f3c355000201100f2155a02011a0f0c6000243100f07502011a530f0c6000201100f4253714100f0c5160201100f1b056a514100f0ca96005b140f3c1350214a8100f0c6920214100f0c600140f1b13065
  | 6, 0, 12 => 0x2011f100f0c602300110530c600144d100c20500021410500c5003a01100f0c55614100f0c8f60201100c20056000214100c4b50201100f240c600140c20130650014104c0c4750402011a0f0c60014100f464550214100f0caa65b021410520c614100f0c06756
  | 6, 0, 13 => 0x216100f0c0760214106e0f1b60201100f0c5f65614100f0c4765b14100f0c47602145e10080c656021410691b6371410ab0f0c6020901100f0c6021410531b2060214100f461b6561410690c7260201161a0f0c60214100f1b68602140f0c8f136040216100f0c6
  | 6, 0, 14 => 0x21458100c20602ae01100f0c6021410500f0c6020110530f1b600021a0f0c0550214100fad0c6021410460c20600021410081b50214100c206860214100f1bac60004011a0f0c501100f0c050665a3714100f59614100c2006456021410080c236021489100f0c6
  | 6, 0, 15 => 0x201100f0c6860214105d0c0660201100f0c0b614100f1bb006601100f0c064560214100f0ca16040201100f1b6021410690c516026301100f0c65a5b14100f3c6000416100f0c5af0214100f0c60214109f0f0c6021410080c0660214106e0c2061410530f1b066
  | 6, 1, 0 => 0x40201100c20614100f0cb306602b201100f0c6020116100f1b65a3714100f1b6371410530f1b60201106e0f0c61410530c200660214100f0c9e6000214104c1b514100f0c066860214b1100f0c637144d0f0c47600561410691b50201100f460c6000901100f0c5
  | 6, 1, 1 => 0x401100f1b50110530f0c06614100c1b200663714100f460c6810201100f0c60201100c072063714100f0c686001410080c0650201100c1b2063714104c0c3c60214101b8f2060214104c0c06602430110340c61458100f0c0663714100c592060214100f0c966
  | 6, 1, 2 => 0x21410900c2060201100f1b8f6985b14100f0c63714106e0f0c63f021410533d63f0214100f1b60230100f0c0560002100f1b0550014105d0c065040201100f21602140f0c72136043001100f0c6140f460c130660001100f0c0b5020116100c2065a3714100c206
  | 6, 1, 3 => 0x1493100f1b0660214100f0cb560214106e0c68602100f0c050660214100f620c614100f1b8f0660214100fa20c65b021f100f0c602149c100f0c614100f0ca006602b401100f0c65b14100f0c99602140c3c20136146e0f0c130660214104e0c4760401100f0c066
  | 6, 1, 4 => 0x1439100f0c0665602140f1b1365b02140f1b136375b14104c0c601100f0c070665b145e100f0c60002100c200550014104c0c0650214100f1b6d65b1493100f3c63714100c1b20601100f0c1b066000401100c2055a021410520c602149b100f1b6565b14100f1b6
  | 6, 1, 5 => 0x1100f0c050b602100f0c056c602143e0f0c13614105d0f0c0663f14103e0f0c600021f100f0c514100f0c59476020110900f0c60214100f1b3560214100f0c5160214100f601b60116100f0c0665614103e0f0c65b14103e0f0c60201100f1b3363f0214100c206
  | 6, 1, 6 => 0x214100c203565614100f0c0663f0201100f0c65b14100f0c0665a14100f0c4761410536e0c0661410530f0c4760014104e0c47502141053691b65b02140c20136140f0c3c13066000401100f2151410900f0c06600020110190c5565b14100c2063714100f1b8f6
  | 6, 1, 7 => 0x149b100f0c06601100f0c064f6021410690c68602011a5e0f0c6371410900f0c60214100f0c756565b01100f0c602100f240c05602141a100f516021410530c9963f14100f0c066b60201100f0c602140f0c511363714100f1b47600100f0c050650002011a530f5
  | 6, 1, 8 => 0x2011a0f07514100f600c066373f14100f0c65a0214100f5960230011a0f0c63714100c2047656140f0c1306614100f8c0c0665b140f0c130660002011a0f1b50214100f0cb760201100f0c35614100f0c1b476020110190f0c602011a0f0c2360214100f0ca96
  | 6, 1, 9 => 0x21410a30f1b63714100f0c356001410690c6850214100c204560214b8100f0c6141053690c0660002011a0c20556144d100f0c65b144d100f0c614100f0c4761602011a0f0c0660214101b20996561410690c68614100f0c0635614104e0f0c4763714100f0c7d6
  | 6, 1, 10 => 0x5b0214103c206985a14100f0c6790201100f0c63714100f1b9663f0214100f7260214101b200660214100c592060214101b205165a0214100f1b6005a14100f5950214100f0c5c602100f0c050b6020110970f0c602144d0f0c4760014100f0ca9502145810120c6
  | 6, 1, 11 => 0x201100f1b0665a3714104c0c60214530f1b1365a145e100f0c65a0214100c2060243100f0c0565b021410080c60214100f0c686023001100f1b6565b14100f72614100c2099066983714100f1b6044301100f0c60214104c0c3c63714104c0c59600011a0f0c065
  | 6, 1, 12 => 0x214100f0cac60014106e0c6d50401100f0c3c63714100f0c4565614100f460c6000201101b20500100f0c050b5370214104e0c65b14100f0c68614100f0c590663f021410690c65b0201100f3c68102100f0c05600144d0f0c4750201100f0c296370214101b206
  | 6, 1, 13 => 0x144d100f0c4565a14100f0c0663f561410690c614100f0cb90663714104c0c1b60201100c200665b0214104c0c65b14106e0f0c6005b14103c20502140f460c13602140f0c1368602100f0c3c0560014101b20065565b1410690c6021493100c516140f0c1306456
  | 6, 1, 14 => 0x3714104e0c502141a100c676005b01100f3c502140c1b201363714100f0c8a63001100f0c0660001100f0c295003714101b2050001100f1b065ba0214100f0c6375b14100f3c6023001100f4263714100f1b06614100f0cb006602146e0f0c136028501100f0c6
  | 6, 1, 15 => 0x214100c8f20602146a100f0c63f021410600c65b14100f3c2065602100f0c0565b02100f0c0560214100f1b4763714100c200665614100f1b8f614530f0c13066021410500c23614100f1b2006602141a101b206045601100f0c6144d100f1b066045b01100f0c6
  | 6, 2, 0 => 0x565b1410600c6144d10530f0c6144d100f0cb96b60401100f0c69814100f0c47602140f1b8f1360001100c200650214100c20aa60002010f0c235021410950f1b6bb0214100c206141a10530f066
  | 7, 0, 0 => 0x2011a0f0c5003714100f0c4760002141053690c6000214100f0c356005602140f0c136005b02140f0c136370214100f0c4770002149b100f0c600565b14100f0c6001493100f0c0665b0214100f0c3575b0214100f600c7003f0214100f0c6000002100f0c055003714100f0c1b600000401100f0c5
  | 7, 0, 1 => 0x370214100f1b6021493100f0c3c7000214100c20066560214100f0c1b7005a0214100f0c602149b10530f0c700000214101b205005b0214100f3c63f021410530f0c70214100f690c1b7000214100f1b0665a5b0214100f0c756021410530f0c75b021410530f0c798370214100f0c7000214100c20996
  | 7, 0, 2 => 0x14100c200655b021493100f0c702141a5e100f0c70214100f0c2006700000201100c2050002141a10530f600370214100c206000201100f0c06600005b14100f3c5000214530f0c136000214100f1b206000014100f1b065370214100f0c06700023001100f0c600983714100f0c600000201100f1b5
  | 7, 0, 3 => 0x14100f0c47500141a100f0c06600021410950f0c6000214100f0c4760014100f0c200660002141a100c20600144d100f0c06600003714100c205000001100f0c06502141a100f0c067000214100f0c8f6003714100f0c0660002141a100f1b60002140f0c1b13602141a100f0c23700003714100f1b5
  | 7, 0, 4 => 0x2145e100f0c6000201100f0c3c600560214100f1b6005b0214100f1b6370214100f0c3c7000214100f0c99600980214100f0c600024301100f0c6000214100c3c2060014106e0f0c066000214100c20a06000214100f691b60014100f460c06698560214100f0c70002149310530c6560214100f0c727
  | 7, 0, 5 => 0x375b0214100f0c70014100f690c066000214100f0c5160002141a10080c60000021410533d500560214100c206005b0214100c206021493100f0c1b70214100f0c3c207000214100f0c2360014100f0c3c06600a50214100f0c6560214100f0c0675b0214100f0c067000214103e0f0c600370214104c0c6
  | 7, 0, 6 => 0x14100f0c066d600375b14100f0c60002144d100f0c6000002140c201350002140f0c130665b0214100f0c2070000a514100f0c5005614100f0c066005b14100f0c066000002140f1b13500003714104c0c500560201100f0c6005b0201100f0c6003714100f0c3c637560214100f0c70214100f0c066d7
  | 7, 0, 7 => 0x21410530f0c067021410530f0c5170014100f0c3d066000214100f1bb0600021410530f1b6560214100f0c6870000144d100f0c5021410533e0f0c7000201100f0c05602149b1a100f0c70000140f0c130650214100f0c064570214100f0c3d0675602141a100f0c75b02141a100f0c700375614100f0c6
  | 7, 0, 8 => 0x1410530f0c06600020110530f0c6000214100c1b206560214100f0c3c70000021410080c55a370214100f0c737021410530f0c70214100f0c1b067000214106e0f0c600021458100f0c60056021410690c600021410530c206370214100f0c597000214100f460c6000214100f0c6860014100f0c06456
  | 7, 0, 9 => 0x565b0214100f0c7021493100f0c06700020116100f0c6005a3714100f0c600371410530f0c60014100f0c1b066000201100f0c07600000214104c0c5000201100f0c1b60000561410690c500021493100f1b6000214100f1b8f6370214100f0c1b75b0214100f690c7003714100f0c59600040201100f0c6
  | 7, 0, 10 => 0x2140f0c3c13600021410900f0c63f560214100f0c73f5b0214100f0c75a02141a100f0c702141a10530f0c70214100f0c1b207
  | 8, 0, 0 => 0x2141a100f0c6003714100f0c50214100f0c2060014100f0c065000201100f0c5370214100f0c6000214100c2050214100f0c066000214100f1b5021493100f0c60214100f0c1b6021410530f0c60214100f0c3d60002140f0c135560214100f0c65b0214100f0c6
  | 8, 0, 1 => 0x214100f690c60214100f0c3c6
  | 9, 0, 0 => 0x214100f0c5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 28
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 60
  | 8 => 52
  | 9 => 44
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 63 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x5b816e30001ff5801f0053fffffffff83feb7ffe00a7fe0ffac00f8029
  | 0, 1 => 0xb5e2d782dc94862d60b5a0b722dce007c014fffffffffe0ffad6b05ad0
  | 0, 2 => 0x5b916e77fc00002938a4e1f207c84197c656dac14943e40fd29cd07352
  | 0, 3 => 0xff816e32df6b79ffffe6f7cdff37ba46e918ffc9ff7bff8ffedcd07352
  | 0, 4 => 0xa4829285ac16b43fe00000b7fadef006c010803ffffd6e45b9c943a50f
  | 0, 5 => 0xff83feb5af16bc064019096bc2de6118c460800e002400000016bc2526
  | 0, 6 => 0xffff9bda50e943c000a4216b05ad0a4029085af16bc16e44295ffc7ff6
  | 0, 7 => 0xffffffffff800a04601180b72000800029087ffeb7bf9a0ffac00f8029
  | 0, 8 => 0x6422dc9ff780005b8c32f8cadff93fef2dc0b7192874a1ffffd239
  | 0, 9 => 0x3feb5af17bd39a0ffad6bc52704a1d085fc81f212d7f00536bc5ef4
  | 0, 10 => 0x7e91cffff6be79a4e6b5ff27fdefff3fff5af16bc000300036bddaf1
  | 0, 11 => 0x6c010ffc80022d78ffec00d8ca5fffd6f7fffffffd6e44295ff2735a
  | 0, 12 => 0x4a11287523748c6d78b5e16bc5af0ff900042dc8b73800019096bc08e0
  | 0, 13 => 0xe6839a95af1ffd8000b5a00020008fffffffffc96b62d7800400002506
  | 0, 14 => 0x11816e32dceb73c000ffadcd07352e683bab2dc823216e0ffacb7f8029
  | 0, 15 => 0xe6839a9523748c400000016bddef5ff83feb250eb73fffffffe00fffff
  | 1, 0 => 0xb5eed78d23148c3fe45b9c942210a5b916e77fc16b43fff0053f207c84
  | 1, 1 => 0xa46c010a50e00252844a1cb727fdef7e3ffb2dc8a72b9a3e6a7ff07fd6
  | 1, 2 => 0xb5fed7cd23748c7ffc5bdd6bc5af0f7e3df97ffffffffffa473ffe5af8
  | 1, 3 => 0xfff39bd0001ff58460ffadcddf373fff3fff7ff16bc12870013ffffbfb
  | 1, 4 => 0x1c0048006941ffff11d20018001b5eed78adceb73c0000808942250e
  | 1, 5 => 0xfffc014fff9fff96e45b9d48dd231fff3dfd250e943c000ee2dffe737a
  | 1, 6 => 0x7ffffffc003a423ff27fde1182d687ff00083ffcf7f548c5230
  | 1, 7 => 0xfffd297fffe00a50a05b8dffe5af8
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1fffc06c01fffffff0001b00607ffe0003f93fe01fc9ff3f
  | 0, 1 => 0x31f0c7800d9fcc406c01fe03600ce01b00007ffe0303f93fffe03600c0
  | 0, 2 => 0x1b007fff26000006c0001f097c0039f8e7f80d80003e12fe638c0e300
  | 0, 3 => 0xfe4c000000000c71edc6018f6e300fe4ff98e3db8f38c7c31e18c0e3ff
  | 0, 4 => 0x1b006000d80003f9301fe03600ff3848e1880d9fc0006c00019c1e70f
  | 0, 5 => 0x3040c0018f863fce1239fe63e67cfcfbf3e0e7079c3c00001fe63e670f
  | 0, 6 => 0xffff18067078c38000fe6263e18c0fe4ff8018f8600006c3863ffffff0
  | 0, 7 => 0xfffcc7f18f8000006c018003600000003ffffffe0003181c79c03600ce
  | 0, 8 => 0xe7f80d9fffc000019c73f18fefffffe700d80303383ce01fffff00
  | 0, 9 => 0x3f8018f873ff181fffe63e0000ce0f1807c25f0c4c7c000063e18fe
  | 0, 10 => 0x1b3ffffffe63c31edc79d8f6e30031f0c7f18f80303383ce0273f1cf1
  | 0, 11 => 0x18e3da0000c7c31fc7091cfffffc0677fff8f3806c00018f6e300
  | 0, 12 => 0xc6071877f27fc00c7c39e263e18c0fffc00000d873fc000019c63e00c0
  | 0, 13 => 0xc607f9898f9fffc00031e003600cefffcc0063da0300c7c0000000670f
  | 0, 14 => 0x1b006700d8033c00031fd8c08000c60738780d80300000fffe0360000
  | 0, 15 => 0xc607380ff27fffc000386273f1cfffe4cc0067079f3ffffff9c0367fff
  | 1, 0 => 0x31f0c78ff27fcc3fff019d8c0e30001b00607f266003fff01fff097f01
  | 1, 1 => 0xfe4c00067079c07383ce1c03618fe31f0c7f00d80303383ce03fc9ff31
  | 1, 2 => 0x31f0c7fff278c00c7c019c63e7ff1f7f7df87fffeffbfff306063e18f0
  | 1, 3 => 0x31f000000018f3806cfffffc9e300f7f7dff7ffe63c33830001ffffbf0
  | 1, 4 => 0x7e7079c3ffff01801010401fffcc7867de0338000081e000000e
  | 1, 5 => 0xfffce18fffffff806ccf9ffc9983031f0c7867060038000fe7fefee300
  | 1, 6 => 0x3380ffffffc3383fe63fffff0001b0c787ffe0003dfdf7e06081830
  | 1, 7 => 0xfffc0077fff9c04000019defe98f0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 29 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 29 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 188 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 188 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 188 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 188 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 11 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 62
  | 5 => 629
  | 6 => 1666
  | 7 => 488
  | 8 => 16
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfb9b4504f9269b37f8b838daf2ebcf22ecc1f102ec521d52ea1bd105dfd27815df65a9f5d9036db3d6206189ce496ed4bcd8bcfebcacc720b5c2627fb0f82656ae151a2cad2be7d1ac458dc0a9906e159fe17a799dd4e2669d1955139ac619c1946f9c538e611b7e8d91bf5e8c51bc5886f80d8e85a5d1c57e12631b7bb996927a50266077dc66727502b40770ef9137703a1c066e5677466979e7435e82255e5922b32e583af45557e8738e564df57c563fa70445ab0d3445a1d53c426575bd4080bc6a3edab8293e27efe1392cebb535a31d0434dec97530a92f832eb46f3c1b3cb7211859aaf716cf70cc11a001260d97d5a70bdb7c77
  | 5, 0 => 0x17c7f16616bf28eb15368cd91450052913d813c013cc7e131382ad8d13275cd7119099651130293310c57a4310c169aa0fb80d840f92c26a0ef851c60ee9792b0e8524590e65f2150ddf80430dad76ef0d60aaad0d55dd860d374a860cb41d6a0c99170a0c0d14ab0bcdeaf50b0fd9030b0662300acad7540a8690e00a78d3060a39b48f0a27522809ccfbea09be13050920727107984a0f072b0d6606f1779506e09d6c067901b305c91330056213420508118b0487a43204394511043038c503f6c0e0038ba2ac03765bb203453dec0282d8e5026aeb33023004a50206295801ea152b01833b9f015638e7010dc69a00f49a5200846a44006231c2005fdd0a
  | 5, 1 => 0x372f6081372cc7fb3692faa935b8be4c3516d1703449bbd13353bf8f332868a331aa9ceb3191118131490a412fada0622f52e9172f496ddf2f401d8e2edc39222e518caa2e423e462d27e55d2d030ebc2bbae0d82b2de57c2a8233402a6366c22a61d7b929afe9d129add0f12990336f2988c2542986fb7728a64d7e279fd72426a878ea268bba302635e086261c05862583e21c25673352249995542488943e2425cd332377ccc022fd4d1b2158907a207de983204d0ff81f242a5c1ebaa8911e91e1621d7c4df01d1045951cfa99141cbee03b1c2d19961b64caf01ae143da1ab737591a9c590b1a97735419f629291954f71e1901cc5218bc3b091801d7f3
  | 5, 2 => 0x5081e4c25058bc3e502c4c664fab604f4f77c0ba4f64d7404f1b06ba4f0af8ae4dedb3aa4d49d6c44c93db9b4c5e84324c5e2c4d4b7da8e64b2850394b26dae94ade72344ab867df4a70dfc04a5df82d49bbf2e149b12f2749b04b674864911e482203a64790729d474e3f6c4718515d46c5efee464e55a145d1e8c9459b4268458d05be4587954d454ddd5844c7c4c144b01e16449e854d44708fa743be583242736f00426ad12e413deceb413d199f40c46dcb402e763b3f5810e93eead87c3eb168713e3f71213df821693df0f24f3dd9225f3c8c2dd33c80bfa93c6855643c6617373b3942d23b0dd7453a30559339a9b8e538cdad0537afa2a337a5f387
  | 5, 3 => 0x67132f3c65c5185165c38597658884d5657ea6ad655b899764ecd3c3649346906348c33f62bbeb6d6269edf16261167862095aab62026a2461a26f12616076f160fd819c60d8f462603e1a9d602fcb7b601fffea5fe4ed3d5ee420845edac9355e9626a95e5076b25e348b1c5e25f83f5d8e515c5d7e80c95d3a2cd05d2b0bdc5c7df8b15c11839d5bb0a1155b066a7659cdf4ae59c797e159aff1c358ebb97e589dafa35875f5fe5863602256968add567b59d8564d85a355f4ae96559b5430555edac85520dbb95502797154cadc965476b28852adcb75529bd24152406e96521f6d475193a65e5175ebe75169ab5e513642ae50fa352650c251d25098e762
  | 5, 4 => 0x84bc3fe784696ed18414b85583b51ff88398773281cdfec480e6c8c580a083d47ff3a9757f3779877d3594bc7d2d24317cc67f6f7b304eb17b0aa60c7b0710107a429262799c545c7930adac78cb8ce177f207ba76eaa929769e2eb7761f8a07758ba26e74f394ce74da3dc4749c9fbe743b90cc74057a3473ca600c7348eeb372fa960072915a4a723bfb2571c32b35718fffae71830900714ce3c2706071f47036e2936fd18ec06fc68f016f157de56c733bab6c3aad306c1ac0806bee32be6a986c186a227f3869b5f12f699ef822698af8006955279c694622a268e4871568c4fa8668829d9768656945681f6c9e67d7760a6750d153674f0e476734c5b1
  | 5, 5 => 0xa0dd218fa07f2c879ed629019ec973069e3f46b49e27bcc99dee1fb29dc58eed9d72cb139d39ad389cc5395c9c7b393e9b2a5a809b2702f099396da297035d65966e08a19669a10d96402440960056d895f9bcfe952020159504bdcd93cc774c93c6f93693ab9c6e938694e393659dc0931592f49114f09c91110e0c90fd898e8ffacde78fc285378f3df9788f08f79f8eabbad08e268a5f8e03c6158dafd2858d0d9a748ccc78d58cc78b398cb5d5b18c9deb5c8c7119eb8be43f4b8bbe0ca88b8a33718b2c50e08a35cd0389e4933489adb66f89695eac89216adb87da883587c5b30887c0debb87be41548780825f864d8d9585f143bb854f366b8512893e
  | 5, 6 => 0xb81cca73b7f48289b7b43e18b766443db713ff22b6cffbabb6952a52b64d85b2b5f279f9b5b209fab55d2795b46a81dcb43f6144b3c5249db350fad8b2e495a8b26de1a2b2501252b1b2ae18b1a228c2b15f7eddb135c7beb11661d9b0c53e47b0b62e35b082c39faf6bc116af019ff7ae7029b2ae4c141aae1fd0b0ae1201efadd3220badbea0e2ac80c320ac7a9820ac458dc0ac1fffb2abf6c03eabd6196fab8d1d88aaa76e44a99db6f6a8f0a3cba84df372a81715e5a6da8fada5d1111ca5cb3be2a5b1134fa54a65daa540dc19a53e9fbca4a87d2ba4336658a3c02db9a2eac694a2e82fb8a2cb2feea26759b0a20382b9a1ed8ca9a1cd6f93a16b7fbd
  | 5, 7 => 0xd485df7dd3b59c54d3733ee5d2a85fa5d2882164d279c101d266d890d17948b1d150430ad1483bd5d12a9e53d0a7173dd081161ed05d46b7d0166e5acf8bf1fccf8beeddcf00c6c7cd089951cce4fc74ccb3c488cbe6ffddcb6e973ccb361b8ecb170c78c9bc075cc938923dc911c2a2c66ab076c6330426c50956fec46b2382c453f28fc3f9b65ec3b79e50c39ff76dc37d6733c37c78a7c3201750c30d747bc2ec446ec2589d58c2164036c1ed3a8fc11231b4c10c951ec0be9b43c00d238ebfd198b2bf0c0b63beaf7011bddc578dbdd3322dbd925fa9bc56d6d6bbf4b0f5bbf09aa1bbc08f6bbb5daf24baf563f4b9ca1a98b89ef350b8748fbeb84866ce
  | 5, 8 => 0xe92e35fbe91f726be8becd8fe857e6bfe84f83e7e7d710b7e73b6666e720969de7041c89e6f05647e6534614e6239922e567a0c0e54db939e4e04b0de4b461c0e48dcfade48497b5e38e3cf9e32e3a24e31cb07ae318a4cfe305bd3ce288613ee280ff65e1faf4a5e1f42fa8e1f352fde1b5e043e0751500dec3178ede27b086de259ca5dd586b3bdd55ee94dd0ab25adcb17747dca46edfdc8e5429dc003f03dbfbb3e9dbf6c830db939148db6073c0dae4743adabc7e0ada4b5680da0465c7d9f6af82d91f0fd7d8bf15f0d8a34aa6d7eac4a2d7d1036cd7a932b2d726afe5d6dd18c4d6d9ae58d6750993d62e867ed5d0bca7d5c82adad50621a0d4e0eded
  | 5, 9 => 0xff41f2aaff299012fed45344fe9503b2fe2b61a2fcab46d8fc1eb4d2fb191737faa2d076fa763a19fa5d65a1f9a546abf9317068f877cbbbf842ff2ff71db6cef6f89e5df64dc438f64982a0f5e1f1dff5a695bcf5a50910f5642582f530b7f5f516ea67f4da8462f424b3c6f3cc7bcff342d912f309505ef2e02731f2a86ef0f2870cb0f1f7fb20f18e07f4f17bc55df0fcd48ff0c13701efb3bec7efab0e91ef0d6dfdeef54ab2ede39a81edc8a0c8ed8c8b38ecada228ec529d18eab0b348eaaf0c5be9eaf06ee9d73471e9c80e6ee9b09530
  | 6, 0 => 0x86ddb35086dba79085149890843a1f70838bf6e0805797807bba8f2076a446207231fcf07022f1706c5d20906c29d7e0680f509064369ff05acf62505acc22d0583fe060577b48a05619231055c6c690520fb44051db2d3050252e704f89b5504e1d92204ccadd404b3f35e04a6481004a565b1048dcf9c0488738c046d7d0d046142ed0456a48f043edab1040f8ba003d607f503cd5ae303aa5b27031dd3dd02ce4adb02b0f06402a6875b029fcecc02588d80024f5588024652ac02274ca801faf53b01cacaa301c93a4d01833b9f017aad24014cb06a013330d300f56bd000e5b46e00c8800100b6531b0085318b00757e520071b204005dde9e000bfeef
  | 6, 1 => 0x1188ef0e117fa3d5113d7a22111d5ed810d5a56910aa37ee1072c22710595416103de8d0102fa63b101cc54c1012106b0ffd14070ffd05e50fd217810fcf02680f968ca50f653ef20f5363bb0f369c960f3428470efabf6e0efa62fd0ef7f5280eeab8d40eb222920e35c9e60e260ec10de22c090d7e31780d63118a0d603d620d60139b0d4fcac50d4af3ed0d448b8c0d232e080d1b819a0d18341f0c99170a0c8c108c0c8b73b90c6952100c1718ae0bb9703f0b5e997d0b332e2b0aa9d6310a9fd0e70a904c020a4d508c0a33b1500a236adf0a049f0609f3cc5a09e0b10209c9ff7b09c3bbe2097b2e910947f85f094534ad090390ad0889008e08858e99
  | 6, 2 => 0x1b1217ba1aede2491ae5c04d1ad708e01a9e1ee91a7efe611a7549e11a46889e1a3d9d9119e1629c19aa5ef619a28b4e1965a1f8190981021903200418cca47a18583342183c4d71180ff60418044fc917f4878517dfa02517c83018175ff165173c0c8517190f9a16d91d1416d4ca3316c23c9a16c101f21618b83216073bde15e83f1315a061c515752718154434ba1539161d152b733514dabd0514c49aac14561a161415655113eb7c0713de42ea13da2e3313d59fb313afef9c1397d12f138a1125137d0753135f2e6513490b6e1331049412e7204b12db387812d962fc1295a8a6124f637c1249a9471227648111ddcb9811b7df7611b6feb8119de6b2
  | 6, 3 => 0x23d5027a23bac90a23a0ff8d23963d75237ac574234c314a233f3a98230cb23922fc11ae22f4252e22ec496a22bff1fd22ad710922a0a31b227b39ab227b3543226a57272262ce2d2185844b21241d3821218dda2101821b20f825ce20b8053b20b75e5d20a1408f203bf69f1fc821ea1fc11b181fbfc6a11f83464d1f5b853f1f59ad361f4d64dc1ed604cf1ecf1d1a1e993ead1e7626251e724e891e51df251e1519a41e09178f1df4c1611ddee2301dd9dabb1dc3f88c1d895ef51d7eb7131d47506a1d15026b1ce4d0a11cdd1df91cd7607a1ccd8d441cb2d3401ca9f0671c80b0f31c5e06571c44e65d1c353c071bcd7ad21bc1fa9d1b86b2901b338b2f
  | 6, 4 => 0x2e6589b22e53d65f2e31ce162def36912debba182d8b32a72d6c200a2d6900662d2c239e2d29a9422d17d6712cfe33bd2ceeb0ed2cd3c2232c85c8482c851c6b2c19fcc12c0fc8bf2be23d4d2bdec4bd2bcc83902bc532f62ba8cae02aa20e302a702a0b2a6cf5ea2a2c0b2429ce69cd29c1303829a9911929804a332965a47b2957f7c728fa8eab28f9b13d28ede2bf28da1bf1289078e8288d24352842a57027d4dfde27a24e3c27965c082786f0dd2759ec60275790002742a8a0272b389326e8400426a8758126a7d8c826a3a134269f15002679b96f266bae4c2606041d25a1788a258704d92583e21c2577a8ba255adc7525319d0125205f60249a4d33
  | 6, 5 => 0x391c605e391585ab388146f23832c1f237868d633760e389375dead53735c4413735186437342a9e37233e3a370a2d8f3701c3ad36c831cd36bcf4db364db460362b356435e61fde35e423cd35d2c0ef35beacbf35980e7135690c983520260434d70fb4347e0d9d347955b334435c4333e7804633b1d433337d170d336b1a85334e74b1334ba6d9333435e3333381d4331f4e83331ba82a33126f613307de7632e91f0332d04c7a32af39c5327bbae3324f3ba73245f3583210798432013b4031f2a4993173b69d316304a630d5410e30d4066630763b373071bfac30529e5a300ad86e2f7195a42f6a8f6e2f5d5ce72f1584722f0449f32ef0b2372e7415fa
  | 6, 6 => 0x4207434d41d4ccb341d33a3341c2ee9641a9607c4199e8ef41782dc6417462a74170a97b4145b27b4121e2c0410996904108e3c340da0f134098890e40975ee0407c7016404d1422402e763b3fec2dcb3fb9d1ee3f6de0e93f5840843f2ed2b23f1c20c33ee1380b3ee011903ed999b13ecbdd173ec217a23e8bdfa83e4ef0c73e074dc53e04f8863dfba2d23ded1f673dc0fd6b3dbb96503da32a103d8d94bb3d3db53d3d255f503cee3b223cd0dfb93cc0757d3cb1e6f13c7bb87f3c7436733c39e95b3c07026e3b90409f3b8f81e83b6642743b4d48c63b4545c83b2fb92e3b029a533a7df89a39fe3046398f139f395f8f703948c5ed39434b503933b751
  | 6, 7 => 0x4c89cfa04c4e34804c4a8f804c49e4e84bd84eaf4b9b19df4b86bb114b8432314b3c7c314b2f986d4b2850394ade72344a8681084a5df82d49fd507449cc1cbc49b12f2749844f91496ce947496a3a9e4959e1b748f6738948cae10548b2254e48ad984f489d1b604890fd4948788e264843d4e8482203a64721ebab471834fc4713e9c94704218546e8793e469820df465fc7b7464f142c463f7de1460647aa45f541c145eea14b45c740d645a9309f45a1aa1d456bb98244c30f884493d5c844832e7f4453ceba441ad2a643f803f443c5fd5743934ea7431c11f54304acc242f2d18b42eddcea42d60a6642befb0e4236b408422d7c104224afd742126254
  | 6, 8 => 0x558051c655482c78552d4509552707355517c06254f5125954b326ae54ad4c6d548cffc5548a12e2546a76755441370153efd93b53db646f539ebd56537a43e45363c82753624ab45340f942530cb3b452b9417a52a7e716529db19d5275729f5274c6c251f7c9e351d1e7a45169ab5e514bd803513642ae510b347750fcc6e850f935375084eb3b50495e374ff924524fdb3a8f4fd4a9d74fb0da8f4f85b29f4f7626f14f6d0dd34f413d3c4f2cc5764eac7fc24ea399c94ea037d74e9d50f24e99f7c24e883b1f4e7949704e6da0554e5e85e74e26a68d4db1f9424d67cbca4d6179254d5eab4d4d53f2ec4d30466f4ceb065c4cd9fb694cd359394cb547b1
  | 6, 9 => 0x5ce4cbbd5c61911e5c536f185c4358d95c2346be5c21ba875bf046185bd5ca355baced635ba8e99e5b8951055b5ef81c5b34e7345af95a305ae4de1f5ad7736e5ad4ccf65aa351e45a866d6d5a4fa6e35a339ca55a1ad178598e9f25597cd536596cacad596705d4594e6dcc593b5130592f25375912aaf65910d8c9590e81e0590b04d45909f39e58c35e7f5879016a586bdc58584bb4d15839bb03583577ed582b078f5826f4095821cf9758132ffe5810a0ca5802179157de613357ccb80257cadca257575237572036c456d2e56556c5a056569b7f7e56968add568bb73a5675849e5669f0b8562a26dc5627f8aa5600a49855f4ae9655a2865c558e0723
  | 6, 10 => 0x66249935661062df65eb532365dd9d3465dab9996594da18653fc740650bcb1a65007d2a64cacd7164c69a8964aea47b64904d84645ec7b9641054e863f2412563f20c2a63ed46ad63c2a6ef63bb20646384d0ab6352f643630bf6df62cfe87562c09cc362a401bd6243cfe36240d72f62406351622dadc5622209616217f8a962177876620f562461f9b5fe61ea19ae6176687c616076f161558d58612dc773612c77da611abaf760e55db260b2c9cc6053bbe55fa50e525f8dc6625f7d01775f6e3b385f32b75e5f1a726e5eb46f9c5e9893475e8fcdf15e7205c95e1246ad5e0f38715e0475995dc8ac705dabaf6a5d9230305d2b0bdc5d12e8915cf26ea1
  | 6, 11 => 0x716ae3dd70e54dda70dd230d70ab74437082808d7080437b706cf367703bbbed6fecfacb6fd725a26fc965866fb6c4606fa0a1186f506ea46ea208236e7d7ae96e060cf06dfa3c5a6d7f859e6d7d85bd6d754f286d5f90896cbd94ee6cb2a1916c8979666c0e94456c04b4b96bf9cc2c6b72dbd46b4b7dca6ace96a36ac9c2566ac8e4b76a90c1b56a6c73d46a5c62ab6a4ff6426a2c69756a25f2f869d669f669a44c46699f68a3695895aa693fc9ea6936b516692c7755692c3e3d68f17cbe68e551e568da9bce68cfb52868c06e5568718a5b67f9de9067ef0ea067d09f1c67b8d37467a26a9a677d9d6d6765f6e8675a9d9b672fc07d66ecffdd664ea613
  | 6, 12 => 0x7ca4f2b37ca02d3b7c8c1dfb7c638cec7b990e0d7b9439c07b936a437b3e03167af2d96f7aa9ae6b7a5f98b67a5095a47a2fde807a109a0c7a07b8ea79cf196279c09e62797a2a457951f50b78fa3c7578ea5ebf78e8753378dc7fe678a42ebf7857526e7835483c7705731576a20982768536797684105c7673ba9e7658df0c76034a8c75e0b18c75bc92c175b44ea5759a9bf97551b7707547b827752c2745751c6fcd751148f774fe3b4b74f7e29374efdf0c745818c1744e303e7444c8987424393a740b5db073fd51e373c7a546738fd9aa738662d773557bac7325af6a730c666072d5975772a9da8972a503b17258893f721cb9b171dfbc7671c7f906
  | 6, 13 => 0x88f2e98388f1c89288da588588d4d53888d00fbb88b9f6ea88b72e32888da366884e34f2884d673a883f886187ff007b87d2f87f87a99a8d873aa93887271ee1870c26758707f13186eb0e1586e09c9386beb6a886b9d330867dd0288642689e8634cdb6862fd0c4850401d1849976408482f789846cb58f8462fab68405dcf283d04dc483bce66d839435fc8304813282c05f7a829c0a61824015da820ce304816b7c83816b23b781445a2c8136192b80fd8a2a80ac108a8094d4c68090ad858082a451804d91ff800222f98001b3697ffae2447fa48ab47f6299947f5991607f2fb7357f0e61d27efd9a867ee9505e7edad6217d991ba47d97d51f7cf88745
  | 6, 14 => 0x9284610092739566922eaf8c92259b8b91c960dc918b31699169cf29914a00fb91475464913d47c5912a074390f8d48d90d58546907e117b9070b0a290364a409031ab058ff3b6008fdf97088f9138258f64bbe48f4f3ce28f479f7c8f1b3ffc8f1782ca8f166cc68ee127158e9b87628e9681408e5e24428e5bd4038e53c1018df030768db093b28da777998d99ad0a8d3e50bc8cfc241f8cdc88a38cd846708c6f4db18c3d5b5d8c218fa68beb22a18bdc23338ba17dcc8b9126ce8b7cdfbf8b52bcaa8b45c03a8b32a04a8b1ddcfa8b0949aa8a7063158a4ab77589e1124389df987c89dac09689be5dcb899e9d038951344d89378a1889216adb8906aff2
  | 6, 15 => 0x9aa366279a6096739a5a149f9a1b218f9a10e11599ed4cb599d87eb799c77ec399ac4388996f689d995f90429953c1c49921664698d8ca0298d726d198a8847598a02c6f989489f9987f4501984e124b98029d5f97ef2f6e979de812978c849c975a8e3497182c8a96f92c2296d3e51896d18d51966a379b9643a50e95ebadde95b86a1695b7667995959ff79531419294f78f7694e33b3994cf07369477902c9457a8a49442e2f4943ae17f9433a9b8942b5137942a0d1d9428b4cd941c2e4493fe71d793e2189493d8fbac93d3a2d693d21a6a93ad2cc493a7717793965a02938d2eb99377c982934d38a793447c2292fd633392d6768292b70fc59298b53c
  | 6, 16 => 0xa4e5cfaca4cb1d88a4767aaca4584518a3da49b8a3d99ddba3adf24ba3583023a304cd06a27d9a6ba278afdca248c500a2204af1a2056289a184f5dca180fa22a17114b0a1659b5ea14dadaca0e95a3ba0ccd7a4a09d2757a099e5e9a0778ad6a067ae8ba046d68fa02a6d619fd86c919fb048b99fa226a89f4b55ed9f429f839f3174549f207a229efc94cb9eda09169ed0bd919e9d5b149e7b792b9e78a8d49e6f53fb9e5638aa9dc919de9db5e1989d8ef5799d7782b29d670bbe9d21e7d29d0e50169d0e241b9cf465ba9cd597849ccb26469cbaf34d9c8327919c6f2a899c5fdc259c5a6d279c5980089b97afb19b152edf9b01774b9ad498dd9acf11b7
  | 6, 17 => 0xacf8c0f9aca97d87ac945d33ac903968ac7a36b1ac6df98dac6c8ea6ac5e3149ac401158ac389fffac0abd46abf6c03eab97c7faab5d056fab490b7fab39ea67ab261b9eab1f4566ab1b1122ab0feeadaaef51d1aaa30443aaa2f621aaa02849aa88688aaa85f343aa748a23aa5ec3c7aa2b891fa9f29b7ca9adde7ea9858d68a95a6b62a92b7524a91752eaa90a14a1a8e725f7a88db02da862a396a847ecaea84740d1a80334eaa7f0f797a7ba7c0da7a956c1a7a461b3a79544cea76663cca7660ec5a6ef8d17a6c60f6aa689b3dba65b22eda647abaaa6115a92a5f298d2a5e04b98a5a723e6a59bcad5a59251bda583549ea57f976ca55c8f58a4ec9cd2
  | 6, 18 => 0xb5ae107cb5aab425b50aea53b4f0e189b4e38dcdb4bffec5b4601f95b4535e4cb448b408b43c87cdb4211040b4109693b3fa4bd8b3ef86a8b3dfdacdb3a91040b37294b6b369fbc8b366c638b33dfb61b2e86137b2e562a0b2bb88e9b2aedf22b28a5633b288a279b2688431b23c2cc4b22d4bf5b2260a6bb20acbb9b1bdd14fb1b7ca0ab1961a95b0e491c5b0c2758fb0833631b0588846b0525b3db0424db6b004fd6ab0030e90affe92a4affcee64affbebbeafd72382afd3cab4afce7564afc40c13afaf04d2af96aa89af611934af583767af0dcb3faefbe236aefa33c5aeb30e6bae4c141aae495cd2ae12029cae0c3512ad67e6d2ad32e140acfbd0cc
  | 6, 19 => 0xbe3b8545bdc126debdaee5b1bd934d47bd882a90bd3870f7bd3017c5bd1dcc50bccf93f1bcbe7e73bcb43c9abc922706bc5f1069bc5bc974bc0e6d45bc0b5189bbf3080ebbf09aa1bbebd524bbdfb473bbcf9721bbc468fdbb9fd106bb298edcbb1175cdbafad075bade4529bab30a89baa76d7fbaa472fcba6c38d5ba01757bb9f5ec8eb9eb7105b9d9ae84b9d7929eb9cfb1bcb9bfc0bcb9b5e2e2b99b46c5b94478c8b93c494bb90cd62bb90b1695b9033e77b8d8eba2b8ae3703b89ae6efb88e7d9fb8817721b869af75b81649f2b81545e2b7e9f285b7e8663eb7db82a1b7076a2eb6444ac6b62d1fdbb62ca2ccb6178b31b60ef98cb5d61797b5cf415f
  | 6, 20 => 0xc8c3a215c8c2c84ec872f5e8c872a6b1c86f7047c86b84cdc869bdf0c8301681c7e9c554c7e535c0c7c685eec7ac3d04c7a423f9c79ddfa7c79a7315c7890ff7c77c1925c771883ac74b6eb9c728f1c4c6d77658c6af9d1cc68fb06cc68a796ac67464f6c666839dc66322aac63f6d76c612a84dc5ceb85ec5bf74dac5b43881c5aacc6ec5132b72c4efe745c4eb87aac46b2382c40084bfc3f2941fc3abbc83c3a3d2fdc3950681c37c78a7c361715ac330a5f5c3201750c2f59bf1c2e895acc26b024bc1fca273c17b271bc15479bac10dd798c0d59d25c03d0b26c0235601c015ae6fc01323efbfa55631bf6ffabebf4075edbf317ddfbee46ad9be652dc4
  | 6, 21 => 0xd4191629d416fa53d3d2c530d390a12fd39034ccd344c788d328149cd3051ee5d2e18739d2c84910d2c7d003d2b7250ad2702b61d26519f1d1b89430d192f2b7d1877251d165e452d112f85ad0ee5fc9d0e3555ed0b736bfd0aac6a6d087c082d07df535d040244fd02cf403d01753ddd00aed57d0020e74cf8ba40acf886266cf4a4275cf246f1aced30339ce5bb87cce118e6fcdfcd987cdc9ef05cd97bd51cd0b2295ccb3c488ccb0eb11cc914749cc8cb90ecc5f1ea4cc405069cc2d6971cc0b3292cb7175c0cb100c80cb0e23c2cb0af4d7ca96f26dca7d597bca20aa4dca1bb5bfca0ef032ca0de3f7c9e179d8c9890b30c9027bfec8e4d72fc8dee06f
  | 6, 22 => 0xdeaba4fcde87f6b1de4030c5de3dbac4de3b59edddf9394cddf8a6e2ddef2c9fdd672103dd5bbeb3dd2e4048dca5fa80dc7abcefdc5da637dc30f5aadc17da39dc0146c3dbfc4072dbc44d8adb8cd582db8917e0db449a95dae18d41da584b0fda538592da3f6721da385e5fda1c054bda176a0bda0bd09dda0547a8da0309a7d9e061f6d92da1b8d8377f3bd7d697c1d7cbdbaed7c1ea25d7b1a20ad7a932b2d79de9ded787d69fd74e1ba3d74a1534d7457652d6ed08f3d6eb9f61d6d7ea33d6864647d670ba5dd6674ed5d640989ed631f18dd5f2b8e7d5e7cea2d5dcb4bbd5d5a96ad5be1fbbd575bd22d56235b5d530cd1bd49b80c5d489483ed47ef07f
  | 6, 23 => 0xe9744500e972a545e937f2aae916f631e8f5d2abe89429f9e8930de0e82492e3e7d710b7e7aac1c5e78262ede7794975e718df22e70fa72ae7068e69e6722318e65ead90e64ada2ae5bd07d9e55d3f1fe53ba0aae4f919cee4e0943de4c0bd65e4a1ae3be4905defe46e2959e46a57c6e426a328e3e1d537e3cfedeee3cb9e78e37ad758e3535220e2f1e4e3e2a11aabe2741aa8e2626dfce2619e03e241d719e20dc4d8e1f5724be1bd9cb0e19b9b5ae1640949e11833dfe102bf3fe0d2b2b9e0c27d81e0ad3889e0930ea0e0798811e05d5bc7e0599904e02c2911e025acc1dfeac8fddf8881bcdf87792adf73fa7bdf262fe6df1242e2dec91222dec44907
  | 6, 24 => 0xf422c572f4184c1cf3a3ec26f39b32c9f38767a8f358ca9df34d38eef330271df31ef1a6f2d0f7cbf2c7bfd3f25c8498f2325634f1da8a92f1c4a67ef1b9cefff1b32c7ff1587ac6f0fea3d5f0c1c9d4f091a75bf06d03d2f0539d12f04a527deff19a92eff0ecd0ef945754ef700a3bef32f001ef214919eec3605deeb9a409eea04230ee25bafaeddebdaaedda8daceda33940ed8a82e0ed53b403ed2d0843ecca297eec8c8f9cec781e65ec4b622bec397e18ec289b94ec0252a4ebd8ded5ebc76ee0ebc3ba88ebba3f66eb89e088eb776096eb4146abeaef4e73eaee2445ead69ea0eaa1db28ea9ac4f6ea812acbe9fc872ce9eea853e9d347b8e9b2e964
  | 6, 25 => 0xff975a82ff6faa79ff328e7bff30b509fefbe589feb9a006fea8ad87fe97fc66fe1084d6fdfd34e7fdee97d9fdd6f5e2fd5b9757fcdb49b8fc7971e2fc76e857fbc4475ffb52117bfb2bd1b5fb1cbfe4fae52918fa60b367fa38bf41fa08c080f9ea173df9dbaa87f9d94fc5f9d87793f977435bf95d325ff94ebb82f9219bcdf8d74d7bf8d5b6f3f8b0b727f8acbddef8a6cf61f8831ef4f882a432f7f2c500f7f1ff9bf7da7c6df7cec1bff74144bcf700df2af6f95f54f6c9e178f67be79df67abcecf6776ad9f672afa5f662e342f6368bd5f5f82614f59f4a6cf59e203ef582c2c8f560d4c8f51dec03f4fe3a72f4cf0edaf4ac8325f46b2b74f435bd2f
  | 6, 26 => 0xffadd7b7ffa81281
  | 7, 0 => 0x1eb9d5f81ea18bd81e20ac6f1e19899d1dec13431d44b5ab1bb1da701b5608241b0c963c1a2c5dcf19b565d919a66dcb1943b97d193ce34517b655ee1704c3d616463ad9163958e91619e36c15e07c8a156fc06113afef9c133c174a12461eb011b6feb810f7918b106662df0fda308c0fc70db20f9ab6450f1004450f0569e00ec7ac510df60a700de22c090d603d620d4f12330d4089fe0c99170a0c8f8ce20c5338110b12039909b54d90083b58230838bf6e080f00b6077d2e2107715fa306c6225406c15cd706605fe6064f7d620629c0a7059b0b8a0594355204ef2b30040787cf03b34585036994cd035c15e302587f5e0247aafc00d4ada40043396a
  | 7, 1 => 0x3ea55e613e55aa113e288b363da600453d76e5f83d3394073c2f2c4e3c04803e3bb55b303b5ae7103a7cbc833a6b1b713a5fb8e9392bc1a138fce69d389af75a36fe234736fc7e4e36f7b8d1364db46034f5143734ab6a4a3484217c345551e23430462c33f562683330c95132c4db0d328a33f032261acc31c95a62306ed0592fb477982f6c03422f04ff6d2eb68aad2deafb612d81c1522d70dece2d5e13cc2d4f1bbe2d0b3c932bcc83902b6896532a7fdd4329fd525229e206dc29186e5428b7b11127dd5e9b275849e826d2e27b267fab54258313ae244abdba23bc3a9b22dd9ca422ae17d3226651e721db51da214c6644204ae9d41f7c0f2b1ee62d65
  | 7, 2 => 0x601e48095ea56f395e1f4b135df839d15decdf255dce554d5da4eeb55d844b105c4358d95b9ef24d59e50cbf590cec52590bc224586bdc5858264212581a250b57e2781e5719467856f90c6b56ccb4fe54c0ecfc547c4b6f546878095467a6c853daa5b852feffc152013f2e5157cf37509a8c8350071d664f6fd5cb4e0866dc4df35b904dc79a8a4ce1e6e64ca594904c7fd29a4bbb3c214b4bde274ad47ae34a8681084a7d491049656ec44822e58747fdffd546d25122463c5ecc45cf3fe94563143145093d4044fabd9644f41d0b44661717445e367d4391c3384236b40841add2ab40d4c2e940c995974082b7d04031f7c54003d4223fe85f393fd77cb5
  | 7, 3 => 0x86b9d3308659eb50862d93e3861b12ef85fd3e04850e409184dfda7984de9fd181b7988c8176b97580f700db8045026080241e067f28e16c7f03d98a7e7f6fcb7e29b78a7deca0477db42a847d543a757d1800dc7ccd7b8e7cbc990a7bf1981b7b62296b7b4d420b7b35d1fe7aa9ae6b7878e1b3776ab97b76e7eac776bb935a75cfcb6c754bf8cc73ca600c73c6f5fc7351a58f731bbd6f72b13d5d728c1fc37284e5f0725c789071c7f90670bd6cab6de239ec6db4f8616d4e52e86cd73de56cd278686cb59a456c9c546d69ab8c82696f52e968e5567068cf341767f61572674561c567347f4166a042116546c2d96454f5736304fc6862406351616ad6cd
  | 7, 4 => 0xa544bec8a540dc19a503cea2a4e5cfaca48f84a6a403bdbda2c7f440a292d48aa1bc92ada196db97a1958652a16c1290a16944b8a13cec62a02e17639fd82e499f91547c9f7764109f5840cb9e703c399e1895e69d4afa529d0f3ed89c8327919bfd17b49bfca26f9aa2ba4a99ffdb2c99e1e87c988dc7ea98620f5397a135e5979de8129774de7896f7d6d196cb22e996c7b56e9659465695ba35b495b3f9e795aa51e39560467f93b1d15393787a549196cede9179b1e4916e546f916a7771915cd87790cb0ee88f4fdf338e9b850a8d99ad0a8d943e6f8cfc79258c8569708ac78e468973a60388f4a6bf88911e038863088287e10ff687271ee1871dc1d0
  | 7, 5 => 0xc401fdd4c3c15dcbc312b038c2881454c283c206c1c2af5fc17fe893c009f809bf471f27bf456216bed1e104bea2891abe66fc16be623699bdab1f0abd4a6355bcda4e93bcc137a8bc7c23c6bb3a59e8bb1071bdbaf79948b9f5ec8eb9475bf0b904bdddb8c779fdb89ae6efb81aee53b7989143b76246e4b6e1c6c4b6d6810ab6cb362eb6ae9b28b53f898ab4fb7aabb4ce3527b48fc164b41dda91b4047721b3a0afafb378d4a3b29a675cb28590b6b13225f5b0f3a845b0128facafb786ceaf93ea70af84222caf6a0245af3f809fad8a966fad39bea2ac1b3a35ac0abd46ab6e3632aaf9db27aaca5296a9ad1fc7a962e3a7a91889b5a904a889a67e7151
  | 7, 6 => 0xe7d99207e797c824e707fc9ee531d6a5e4f63585e3fe4f6be36f554fe3655606e2c25726e1b00d1ae12a043fe106bd8ae0c13591e068bd5ce0006a45df74b22cdef91588deccbe1bdc91e419dc5800a5dc4a21ccdc1cdc17d9f6033ed93b0483d88a11b3d86d9421d7784025d733f118d70f1a9dd6b4cd4bd6177c6fd612b6f2d5f364add459facdd4204ce7d3f3557dd20faa09d20ae48cd1a26e8ad037b560cfbca813ceb91fb0ce870163ce4f93c6ce14dabfcd81564cccad6bd0cc662034cb871708cb100c80cb0af4d7ca7f2efdca0de3f7c9027bfec8386f57c79a7315c795ad98c7611001c73048d5c6b0cfe5c6847878c62e3ea9c5ea55e1c4e163c0
  | 7, 7 => 0xff679edaff35a748fdfd34e7fd3520a9fd34185efc0dce55fbc51578fafa2682f9b78f6ff8a8b3abf89ee378f7d27408f70f6671f68850edf66b0519f5a862cff5584717f4d7710ff4aca09bf490117bf34d38eef2fbb2b0f2cf5b43f22af4d0f19c03f3eeafd16beea23994eea04230ee9efd09ee6b2fdeede17b04ed2bffb1ec3ce714ea4e3e79e9f601d5e9c6e66ce99a8effe98c72b6e84d7c5fe7de3c41
  | 8, 0 => 0xfd6d7d12f438b0cee96adfead1229a47a21300479c08994090cbb5b285d3f3cd8159b5297d2307bf616ad6cd4a759e8420b8053b1a38d81412ad22850c99170a
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x288409006060034504204c0c000008205101000003244120200100680146060024480038c0c00a010a07181000000100a20200000648084040000012324808004a9a0051818000000000001ca980091828060000000000014000008042900e5440048414030028042814605953101231500c000000005080000c940085302002884081c60600000851008040000082071010000000000004000000000420000000000000000000000030800000000085100000000008020000001043008080000008071010000010485202
  | 1 => 0xc0501c60600000c9028808002a820071818000000085101000000000820400000d0018808000012207100800003400a203000006201c40400000c400880800a09920118180141314c430300288648046060000100214808000018a07101000c13000a303000000001c20400000c0018808000000c07101000020280e3030000000000006000000a03880c00000a20710100144424c1303000004001440600000c1300808000000000001000000000210100000091924060000002018808000019240101800000080e202
  | 2 => 0x6810a4040000002028808000019201101000d51040a303000006410040600000d0028808000000000003000000000000700000030044040025412324c0c000010207101800000000e10100000821924040015412324c0c00001a240101000d52040e30300000000802020054440038c0800001926410180000000061010000002004404000010420480c00a81920318180000400c9202002886481c6060040504324c0c006a9020318180000400c9203001820919260600000812008080020880071818000014402202
  | 3 => 0x409192606000009000880c0000000010820000014480202000000910a40800000c101880800001a242902000000180e203001aa0801c60600000c4300808000010003101800c10180a303001800918260600000c1008808000002003101000000180a203000000101c40600000c902880c000010201101801511000e3030002c688806060000085028808006080405181800c1410c9303001880918a60600000c921480800001220710100000324c8202000000018a2020040500324c0c000000405101800020180e303
  | 4 => 0x42804408000000000840800a220264981800c5304c43030000042804404000001102880c0060a08409818004004841303001220301c6060000041008808000018a011010000021441204000000501c40400000c1038808006480403181800910080e303000000001c20800514c1300c0c0048982071818014834441303001826000c606000001230480c00001202090180006048c9303000004001c406003040a038c0c00288a00718180000420c1202000008418a4060000104304808000010240101800000180a202
  | 5 => 0xaa0910260600344c9104c0c000008242902000c1400c9303000220801c60600510d1204c0c000018202101000c10080630300000829904040035441038c0c00a099203181800000400e202000006800440400000d120480c00a899220981800001440a2020028a6080c6060000806028c0c00000002088100149304c0303001aa2088060600504c5008c0c00a810203181800002140e204000008001c40400000c50288080082024649818000032406202000006498a4040031504304c0c000010a0710100000304c4202
  | 6 => 0x1922040000000214408000018a621010000000006102000006000c406000005103880c0000000428820000021441203000000019020400000c910480c000018a031018000004006203000006200440600000d110080800000004008100000000c11020000064804406000001231480c000018260101800000008110300000001882040000012214808006298801181800c93040630300000001802040051081008c0c006099201181800c10180e3030020209192606000008510480800608040718180148414c1303
  | 7 => 0x6480c40600000c903880c0000192629018000034441203000006201c406000001210480c00002026490180000404c5203000008298240600000c101880c00000040310180000324c0203000000910240600000c503880c00001a22010180000000c5102000000018a20800000d010480c00000000508180000410c920300000681024060000000018410000008220101800001400e203000006280440600000c100880c000012207101800000000a102000006800c406000004101880c0000180071018000034485203
  | 8 => 0x4888240600000c530480c00000a260101800003140a203000008498240600000c002880c000008262101800001400e202000000000c20600000c120480c00002026210180000414c92030000048980406000000003840c000010a0710180000204412030000020804406000004102880c0000000408810000014002203000002081c406000001103880800000220710180000204062030000064982406000008500880c00000a00110100000314c42030000068004406000004003880c000018207101800000400e203
  | 9 => 0x180206000000021440c00000002008100000000c51030000000182206000000031040c0000000200818000000041103000006090a406000000000840c00000826210100000304412030000000190206000004003880800000000288100000410c1203000000019220600000410188080000000400818000031406202000002088040400000c131080c000018007101000003040a203
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x181c280d098480c11080401e0d07034180b0500c0603038141208038180a04018080200
  | 4, 1 => 0xa120201c3e0d0a878081d0e06c34040c8602e11030502c03038542611038441a0a
  | 5, 0 => 0x19894640b18850602f100945c2d160ac5429030905027130344a24100184616030884220
  | 5, 1 => 0x30348a442190864411681c80121f8f87a12030f0163b068247439158e0562d1b8d86a34
  | 5, 2 => 0x29948a206158b4a04f270c42c4d16100984b038ec943c2481c90421001c6425238f08046
  | 5, 3 => 0x1297852252a174a45c2d8acb4370308878591b12cb057038fc243a021582455128f01454
  | 5, 4 => 0x35894d4691c9a00c25339980c6500850280d03150c863199881a6110018c03c03004a25f
  | 5, 5 => 0x3a9504a123a0f0242b2f098e606148d81020040345825310207837179c8e270379b8da6c
  | 5, 6 => 0x1e2087881030d8ac0b401641a06151fcfc293e8fcbc7c3d9680c7a2e9e4f0063b8c8ec1e
  | 5, 7 => 0x100344a12472340c8446034768b12a287689440a8c0463e21c1a86101b8a83d42a10a883
  | 5, 8 => 0x4b0e92a2d1583528371e01ca4934908122900312078421e0c85a8f4791c960624048247c
  | 5, 9 => 0x188896120522d343c1e01d32124c2204c0d149b81226030b52e401c944120d120204a59
  | 5, 10 => 0x328b40e9e4e8bc1054049a12c6406848946103149380d128e0289b0301930913f8281a20
  | 5, 11 => 0x2ea3c52411e00408881328064961123c289f3801474062482128201c0d808073f81c7888
  | 5, 12 => 0xe0dd4c01030b14a07521654644091b0122a02818bc2b1200424612b011445d2d284b238
  | 5, 13 => 0x3e14956aa198fc90033e18c40591b89908a9030582820248f150080e808c0a7381acc424
  | 5, 14 => 0x4990564b1148216025290d55eae03150a82d111840ca91500cd6ad030f00e291e2b1280d
  | 5, 15 => 0x4ae060261e0cd6eb61604824811304824071e0356aae5a0191e8f2a1c11eb3068fc7425
  | 5, 16 => 0x131517c075e8100c3f1e2940e0d31af17620068a8700629a40280d06ae8e6065c8181a3c
  | 5, 17 => 0x29254a072a1f9860514818103650130282d0593d847d1c30580294b850e25a5f958a849
  | 5, 18 => 0x570181a0d0291d8c96068c04a220699ce2221c0a58c9562891889e5f900062938818283a
  | 5, 19 => 0x33650a52a0664818e4c63e901903c6380c1a6e31250e60d
  | 6, 0 => 0x2a2b5a62a030940ed268b40c69e6798c28ce450ad9606668ec46cc0432c783b4f0bc5e59
  | 6, 1 => 0xa051c0cb178f024df0401810de56931ba9e0a371b6da6c9845ed16c35dac2568095aad4
  | 6, 2 => 0x12b705ee72a151cc2b0a0f00c2f38ab410e511b95c8e3041644a787138410dc2a380244a
  | 6, 3 => 0x76051d6cd1288c56db3182028254f3a85e6f4f351d2d312b7cde066c9501a08740ac282a
  | 6, 4 => 0x3bd1bef312b8c5ee13e895e4f178050288f748bd5ae077bb80c6f478180c9e768181059
  | 6, 5 => 0x7c021eecf041e00cdc1518cf04a798515a2f7239dcce96abd5ec2b120204a087a81c0c59
  | 6, 6 => 0x118bde2e57e051defb0209010ee04128f061158904afa6e3e45e61760bd9aeb6e2cc0c59
  | 6, 7 => 0x432c7859178893cf1748f1aaf6110189e3c250185e08178980a25763d1e6fd118bc2806
  | 6, 8 => 0x811855a080a0941a067d0bcfaf1383c8df0115019d0062a40010f5253fc56dd30bb1fc4a
  | 6, 9 => 0x4f1e168dc4f38ca8e5568ae082f7605028e61e2c9eb03800a80cec3681848041e0bcfacd
  | 6, 10 => 0x3b99fa0867ab5d107222b440634539440ec3c418287806be5a0613804a09056e2793c06
  | 6, 11 => 0x2cb715ada153c1e0087b051cc2f779bc54c7159f53c637f164df080a2c85ee9040940c06
  | 6, 12 => 0x72851ec9e033c4110172b78b25516bfd3c140a3d13c6176094de06383c44a541d98c0d09
  | 6, 13 => 0x43a9ec2b47984f0e57633c4406768ed96ec0a31c2806118a828d0739661624852793cf5
  | 6, 14 => 0x3019e1016e8f0e0da3c3955ae92ca7856062aa7a1a5978a3c0c06030180efc860504825
  | 6, 15 => 0xa3713c707a95223104f4341008378961ed5041c41b078732c0c3b7ab713c2f638bd9e3c
  | 6, 16 => 0x68813c8f0331d8e083185010220a01c57097ec0a1d070a3c4de5906c06191282279a0f9
  | 6, 17 => 0x6f094482f2543c28e2783693ccb6fa7a13090a399b8ce78099ec0683835fe0604405e300
  | 6, 18 => 0x76896264c0a43076593084898d43788db2247e02208e4638180c060323c0cdf030945425
  | 6, 19 => 0x89a795a257288cfadc150211e0816b713cad178521d1466b3d9e076e3689507791859c24
  | 6, 20 => 0x68050284a0a0945e147645878267ab8a2a2a81445b82b6808212f681b389406068960e7d
  | 6, 21 => 0x8c130f03c0a37196fd72bfc78ec2a36a16e14f33ce1131e3a5f22f3c0bde0f08bb941b04
  | 6, 22 => 0x820213c2f83020283c2a465e02d12c0da022760905e4a2a27856cb0682078ef221505f04
  | 6, 23 => 0xa1645e7d253b0c6f96b021986f02851b82f8d9f5f62f80bb008250a32c46148d3d41008
  | 6, 24 => 0x479b4b31d8e1860c2f6e0205e2f12b1cc6ea81818940806834562a31bc5b82f729511eff
  | 6, 25 => 0x3164c607040219ee3150500c257a83494067ab4e0f0c7ab2db62b760191e06790f23501
  | 6, 26 => 0x17819d82d221f5d02f8d0a45ead82475c9080a0d8c6706385010dc0427846fc0a0b81a3b
  | 6, 27 => 0x8e986402f11820762f261bdc26363b900e141e411e02468279ca3a2c8184d1f12c7a2208
  | 6, 28 => 0x4a8940e9e15c853c3b4f368b207453e4542f6b11048f115b340cfc12965b8ec12820291c
  | 6, 29 => 0x3848e08969109445060a39410e32cab53c240a154451f150bdde4c67bc1b82a14bac28ad
  | 6, 30 => 0x38191e24030ac762b041e0fad90a33c28f48e27a32789040d5acb7d83428063c0953c3c
  | 6, 31 => 0xa0dcb22015c340cff2c8ad3c7d178940c079208d96ec6383410dc639859e8a03b1ca8d2
  | 6, 32 => 0x4f3c55aff8c818ded063bdd9b0203021b82512820c326763c24acb1d895e69e77818111e
  | 6, 33 => 0x150b64625044782808150ac0ccf318940c59040981a3c10021b8fa2516600617f8bda020
  | 6, 34 => 0x761e094254f095c806900c40c0d849c078c72c8bdc606033715acb0a31c5e1463c9c46c7
  | 6, 35 => 0x7f895be3b63819ea062c8244aec7ac4514b237a7828d047a79b31e380ac11288d0b53ce5
  | 6, 36 => 0x4f0141a23178500c24041bd962f4f1f410f576164486115c800cd702050103a1d8180cd1
  | 6, 37 => 0x128bd8e5415a79a42f7ab2c0cd1118ac4aad178211f0b91c801a0815349e0d003b3596e3
  | 6, 38 => 0x3c0a9c68f0a1844acb17834462f74895d8141515164f012b41eaad154793c068235cf0dc
  | 6, 39 => 0x9540c285972ba9becd0447219201dbf848e425019e2cf379be522f639be38780a0501006
  | 6, 40 => 0x3c3d4b20611851a06f56ba010b256b90280669164b2cd6c451bf1465b90a8dc7a9bcdeed
  | 6, 41 => 0x3bb4aa081e09428148832d3ccf17bc0e04f06b40de59678bdff003c01dca4c3eb361c06
  | 6, 42 => 0x4f4805e78038345f0f128bc4a06820881a3b8815010cf78ca9ea4c030bc1078034ac4a4c
  | 6, 43 => 0xa0485511368219ee9884085f0f030d8b2cd7f9863f0c2a438b2f50a0bc28147a8bcb2cf
  | 6, 44 => 0x37b74b31b6e950da144f4b13d0367818e4fa11819da1415bf9e04c033fc524a17894b259
  | 6, 45 => 0x719b6100672820280671019eae96c985e208968ed96cb8a020b22f72965fe080a395a68f
  | 6, 46 => 0x30181a2576412110366bfc0e7a66895ba2f11b2c280d47894b28f37b1c4a063c3a4110f
  | 6, 47 => 0x7103610066f8f0280d4f42c0cd07a8900c2d4f2799e0666bb0b2ec1e1e00c250a3e58f15
  | 6, 48 => 0x6a08008062a88c4ac7858206e2f0a3c5dee4678944606770193ccf2c8ecf00630c69d808
  | 6, 49 => 0x3bec29236b050c2251e4b878441d8e8ab1315bf92405783fc1ac78188dc2d0782b62ad9
  | 6, 50 => 0x858b4103b6b18cfa4c764bc1a78682b4a86f043fca8f068379b8ff380211e24569c04725
  | 6, 51 => 0x7ac240c6f2ca78109e6a1c18e1404094281463b7d5a2b12b6d96066c3b5dee7871663afb
  | 6, 52 => 0x1bc05
  | 7, 0 => 0x6e3b4102f12b2c56080a3b44af017b404a08034c828cc98c484a0812b1e60250449c4a25
  | 7, 1 => 0xa4d624258b896612e12cc62f12890965c2578449a008890525c25044d4562b9a4ce5d2e
  | 7, 2 => 0x984d66b17970526f178932c28088bc9e2512043b65c2b56c9c4b3612cba2e14938182808
  | 7, 3 => 0x8b8222f279ab300d36984b84ad08949d99179901a621493cc80d12044ba2e9e56a7a2414
  | 7, 4 => 0x65cba60cc980205614970522f32890964ecc9389410ad638526208660ae6e2593cd02933
  | 7, 5 => 0x9ba780c06660ac2934128524e25938525ced66021e0d0030944acc93ab66c594f4da2f12
  | 7, 6 => 0x349c4b3712cc2685999cc80c259945e24259b0944b32890966e2b0a4c410259bcb80ced
  | 7, 7 => 0x4f4d2669e8bcde2e068905224250a4c26f179a8ac4b328905260089a4ba66142c8226933
  | 7, 8 => 0x44cc0d338b85224088bc495aed9a018b33312b725d320a49d982f76cba4f32971642806
  | 7, 9 => 0x660ac0d124f02269319749db80699c9c5ecc9b0513ced9881a6c25040526717988ac4b34
  | 7, 10 => 0x8b8964e060449e6e25984c53d12030184aed0402260dc98cd25c250a0be2eed890181008
  | 7, 11 => 0x63cba60250a05056dc974de622f12c9e64dc128182814970962ecc17cc42930040526625
  | 7, 12 => 0x994c2653612c9c0d319b4b84b306e0185f370a0202825040964e068bcb9db3499c481025
  | 7, 13 => 0x6e0ae2e140a331db36890180c2565cde5c149a4cc4b2e9b9665c1412cd80cc76e0204acc
  | 7, 14 => 0x17c5c29177685224c7040966c2f4f4d26736780226c1493b2e62250405264f06849e2f17
  | 7, 15 => 0x15b2db9279b8940c25
  | 8, 0 => 0x15894562b158ac562b158ac4a2b128ac4a2b
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_50 roots_50 5 s ws hint
  | 1 => checkCutEntry dom_60 roots_60 6 s ws hint
  | 2 => checkCutEntry dom_54 roots_54 7 s ws hint
  | 3 => checkCutEntry dom_46 roots_46 8 s ws hint
  | 4 => checkCutEntry dom_58 roots_58 6 s ws hint
  | 5 => checkCutEntry dom_44 roots_44 5 s ws hint
  | 6 => checkCutEntry dom_30 roots_30 5 s ws hint
  | 7 => checkCutEntry dom_42 roots_42 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 9 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_62 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_50 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_44 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_42 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_62 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_62 goalM u ys) : RunD dom_62 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_62 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 48 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_48 : ∀ i, 48 ≤ i → i < 64 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_64 : ∀ i, 64 ≤ i → i < 71 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 64 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 71 → Z 4 i = true := (range_split (range_split z4_0 z4_16) (range_split z4_32 (range_split z4_48 z4_64)))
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
private theorem z5_320 : ∀ i, 320 ≤ i → i < 321 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 320 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 321 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64))) (range_split (range_split z5_80 z5_96) (range_split z5_112 (range_split z5_128 z5_144)))) (range_split (range_split (range_split z5_160 z5_176) (range_split z5_192 (range_split z5_208 z5_224))) (range_split (range_split z5_240 (range_split z5_256 z5_272)) (range_split z5_288 (range_split z5_304 z5_320)))))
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
private theorem z6_512 : ∀ i, 512 ≤ i → i < 524 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 512 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 524 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112))) (range_split (range_split (range_split z6_128 z6_144) (range_split z6_160 z6_176)) (range_split (range_split z6_192 z6_208) (range_split z6_224 z6_240)))) (range_split (range_split (range_split (range_split z6_256 z6_272) (range_split z6_288 z6_304)) (range_split (range_split z6_320 z6_336) (range_split z6_352 z6_368))) (range_split (range_split (range_split z6_384 z6_400) (range_split z6_416 z6_432)) (range_split (range_split z6_448 z6_464) (range_split z6_480 (range_split z6_496 z6_512))))))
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
private theorem z7_160 : ∀ i, 160 ≤ i → i < 167 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 7 160 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 167 → Z 7 i = true := (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 (range_split z7_96 z7_112)) (range_split z7_128 (range_split z7_144 z7_160))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 18 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 2 16 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 18 → Z 8 i = true := (range_split z8_0 z8_16)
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
  scr dom_62 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_62 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_62 roots_62 goal_62 10 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_62 goal_62 := by
    have h0 : isConstB dom_62 goal_62 = false := by decide +kernel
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

end S_62

theorem low_62 : Lower dom_62 roots_62 goal_62 10 := S_62.noCircuit

theorem low_63 : Lower dom_63 roots_63 goal_63 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaaaaaaaaaa, 8, 9)] (by decide +kernel) (by decide +kernel) low_62

def target (x : Fin 6 → Bool) : Bool := (76844592805249535 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 2]⟩, ⟨.or, [1, 6]⟩, ⟨.not, [5]⟩, ⟨.or, [4, 3]⟩, ⟨.or, [7, 0]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [9, 8]⟩, ⟨.not, [11]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [12, 14]⟩, ⟨.and, [13, 15]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_128330__k11_aux

theorem PEqualNP.Outside.V_meta_128330__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (76844592805249535 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (76844592805249535 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128330__k11_aux.upper, PEqualNP.Outside.V_meta_128330__k11_aux.lower⟩

import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128221__k11_aux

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

def dom_26 : Nat := 0x5050505
def goal_26 : Nat := 0xccccff00ccccff00ccccff00ccccff00ccccff00ccccff00ccccff00ccccff00
def roots_26 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_30 : Nat := 0x55555555
def goal_30 : Nat := 0xfcfcfff0fcfcfff0fcfcfff0fcfcfff0fcfcfff0fcfcfff0fcfcfff0fcfcfff0
def roots_30 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_39 : Nat := 0xff000000ff
def goal_39 : Nat := 0x32323232f0f0f0f032323232f0f0f0f032323232f0f0f0f032323232f0f0f0f0
def roots_39 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_43 : Nat := 0xf0f00000f0f
def goal_43 : Nat := 0x77227722ff00ff0077227722ff00ff0077227722ff00ff0077227722ff00ff00
def roots_43 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_46 : Nat := 0x555500005555
def goal_46 : Nat := 0x3f303f30fff0fff03f303f30fff0fff03f303f30fff0fff03f303f30fff0fff0
def roots_46 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_51 : Nat := 0xf000f000f000f
def goal_51 : Nat := 0x44442222cccc000044442222cccc000044442222cccc000044442222cccc0000
def roots_51 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_54 : Nat := 0x55005500550055
def goal_54 : Nat := 0x3c3c3030fcfcf0f03c3c3030fcfcf0f03c3c3030fcfcf0f03c3c3030fcfcf0f0
def roots_54 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0x37323732fff0fff037323732fff0fff037323732fff0fff037323732fff0fff0
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0x34343232fcfcf0f034343232fcfcf0f034343232fcfcf0f034343232fcfcf0f0
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0x44447722ccccff0044447722ccccff0044447722ccccff0044447722ccccff00
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0x3c3c3f30fcfcfff03c3c3f30fcfcfff03c3c3f30fcfcfff03c3c3f30fcfcfff0
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x34343732fcfcfff034343732fcfcfff034343732fcfcfff034343732fcfcfff0
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_26
def pairsG : List (Nat × Nat) := [(0, 8), (2, 10), (2, 18), (24, 8), (16, 18), (24, 26)]
def r1sG : List Nat := [0, 2, 2, 24, 16, 24]
def r2sG : List Nat := [8, 10, 18, 8, 18, 26]
def mpG : Nat := 0x3f
def pool6G : List Nat := [26491761461256]
def xsM : List Nat := roots_26.map (· &&& dom_26)
def goalM : Nat := goal_26 &&& dom_26
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x78668e32
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x141400028002804040404
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 27 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x38a06
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x34af6
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 6 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 6 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 3 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 3 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 3 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_26 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_26 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_26 goalM u ys) : RunD dom_26 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_26 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_26 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_26 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_26 roots_26 goal_26 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_26 goal_26 := by
    have h0 : isConstB dom_26 goal_26 = false := by decide +kernel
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

end S_26

theorem low_26 : Lower dom_26 roots_26 goal_26 4 := S_26.noCircuit

theorem low_30 : Lower dom_30 roots_30 goal_30 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x50505050, 0, 4)] (by decide +kernel) (by decide +kernel) low_26

namespace S_39
def pairsG : List (Nat × Nat) := [(0, 4), (1, 5), (1, 33), (2, 6), (3, 7), (38, 6), (39, 7), (32, 33), (32, 36), (35, 33), (38, 36), (39, 37)]
def r1sG : List Nat := [0, 1, 1, 2, 3, 38, 39, 32, 32, 35, 38, 39]
def r2sG : List Nat := [4, 5, 33, 6, 7, 6, 7, 33, 36, 33, 36, 37]
def mpG : Nat := 0xfff
def pool6G : List Nat := [43049111782404]
def xsM : List Nat := roots_39.map (· &&& dom_39)
def goalM : Nat := goal_39 &&& dom_39
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x76e5fe7b
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00000000f0000000f0cc000000ccaa000000aa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 40 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfe0c60e78a56
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf84d7b078ad6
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_39 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_39 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_39 goalM u ys) : RunD dom_39 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_39 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_39 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_39 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_39 roots_39 goal_39 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_39 goal_39 := by
    have h0 : isConstB dom_39 goal_39 = false := by decide +kernel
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

end S_39

theorem low_39 : Lower dom_39 roots_39 goal_39 5 := S_39.noCircuit

namespace S_43
def pairsG : List (Nat × Nat) := [(0, 8), (1, 9), (1, 33), (2, 10), (3, 11), (43, 11), (32, 33), (32, 40), (35, 33), (34, 42), (43, 41), (43, 42)]
def r1sG : List Nat := [0, 1, 1, 2, 3, 43, 32, 32, 35, 34, 43, 43]
def r2sG : List Nat := [8, 9, 33, 10, 11, 11, 33, 40, 33, 42, 41, 42]
def mpG : Nat := 0xfff
def pool6G : List Nat := [47464405534728]
def xsM : List Nat := roots_43.map (· &&& dom_43)
def goalM : Nat := goal_43 &&& dom_43
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x84da1713
  | 4, 0 => 0x3869959f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f00000000a0a00000a0af0000000f00c0c00000c0ca0a00000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x88b4
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 44 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfe0d36c20f38d20
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfc4576ebba38544
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 5 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 5 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 5 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 5 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_43 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_43 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_43 == dom_43) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_43 goalM u ys) : RunD dom_43 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_43 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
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
  scr dom_43 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_43 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_43 roots_43 goal_43 5 := by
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

theorem low_43 : Lower dom_43 roots_43 goal_43 5 := S_43.noCircuit

namespace S_46
def pairsG : List (Nat × Nat) := [(0, 4), (0, 8), (2, 6), (2, 10), (38, 6), (46, 14), (32, 36), (32, 40), (34, 42), (38, 36), (46, 42), (46, 44)]
def r1sG : List Nat := [0, 0, 2, 2, 38, 46, 32, 32, 34, 38, 46, 46]
def r2sG : List Nat := [4, 8, 6, 10, 6, 14, 36, 40, 42, 36, 42, 44]
def mpG : Nat := 0xfff
def pool6G : List Nat := [50775875388420]
def xsM : List Nat := roots_46.map (· &&& dom_46)
def goalM : Nat := goal_46 &&& dom_46
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x5ab4c0cf
  | 4, 0 => 0xc59b7b69
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x55550000000088880000888954000001540282800002828444400000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x88b4
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 47 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff0f3cc20e30f30
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfc053cdaaa75500
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 5 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 5 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 5 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 5 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_46 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_46 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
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
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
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
  scr dom_46 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_46 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_46 roots_46 goal_46 5 := by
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

theorem low_46 : Lower dom_46 roots_46 goal_46 5 := S_46.noCircuit

namespace S_51
def pairsG : List (Nat × Nat) := [(1, 33), (2, 18), (3, 19), (16, 18), (17, 19), (51, 19), (32, 33), (35, 33), (49, 33), (34, 50), (48, 50), (51, 50)]
def r1sG : List Nat := [1, 2, 3, 16, 17, 51, 32, 35, 49, 34, 48, 51]
def r2sG : List Nat := [33, 18, 19, 18, 19, 19, 33, 33, 33, 50, 50, 50]
def mpG : Nat := 0xfff
def pool6G : List Nat := [56294993170962]
def xsM : List Nat := roots_51.map (· &&& dom_51)
def goalM : Nat := goal_51 &&& dom_51
def NN : Nat → Nat
  | 3 => 10
  | 4 => 29
  | 5 => 13
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xea58c7b6d52d5e5475851b0f630c19e45d3717e04ea2f6f24a010afb11df59150d1d04cb04a65480
  | 4, 0 => 0xd9ab9915d52d5e54c5df4773c44b4a8eb6e75c00b2508c7e9a4086d695e2481f919da5498b24474a820e46477ec5719375851b0f5d3717e059a7d6be587818bd4508472e4213af593cb7aae63c98e9ec3bb6269229ed628429c5ac2a236823631f36c27514005df31236cd4a0fbb9e570f14337d
  | 5, 0 => 0x9a4086d67edf20c85d3717e057b2db944b5405dd4213af592e5ade2929c5ac2a26366b082368236318e3986409463f3009277e36
  | 6, 0 => 0x29c5ac2a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x3000300030003f0000000f0000c0008000c0008f000c000f000cc0000000c0000e0000000c0000c000c000c000ca000a00000000
  | 0, 1 => 0xa000a000f000ff000a000f000af000f000000000000f0000000fe000c000c000ce000e000c000c800080000000050005000f000f
  | 0, 2 => 0xf000f000f0000f000000000000a000a000a000000000000f000ff000a000f00005000500050005f0000000c0000a000a000a000a
  | 0, 3 => 0xe000e000e000ef000f000a000a00000000a000af000f000500058000800080008a000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x76198283081866580cc10199493320e66280c830188203
  | 4, 0, 0 => 0x18203218204bd83046983546860c43041443040746864c49982046983046983246c43046982f4698284718204698074
  | 4, 0, 1 => 0x6907040182833065443040846c0ec4e182046982043061b4d183243041943041843046040040c3
  | 5, 0, 0 => 0x698204e34c1828006080da60c32ad304705034306234dd0c140d30608d218305034c19234c18015a60c28ad306075
  | 6, 0, 0 => 0x698304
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
  | 0, 0 => 0x559d388a4fbe820920aa69a0
  | 0, 1 => 0x9bfdbdfe02c7ba6ba68a065f
  | 0, 2 => 0xff8d209b001fdb864ad209b5
  | 0, 3 => 0xbb7ff5015fea8a4920
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1c1e3ee3ee3ee3ee3ee3e1c1
  | 0, 1 => 0x1ffffffc11c1e3efff000e3e
  | 0, 2 => 0xfffe001f503efffe0ae3e1f5
  | 0, 3 => 0xfffff5034fcb034000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 30 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 30 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 30 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 30 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_51 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_51 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)], [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14), (0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)]]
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
private theorem z3 : ∀ i, 0 ≤ i → i < 10 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 10 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 29 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 13 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 29 → Z 4 i = true := (range_split z4_0 z4_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 13 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 13 0 = true)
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

namespace S_54
def pairsG : List (Nat × Nat) := [(0, 4), (2, 6), (2, 18), (38, 6), (16, 18), (16, 20), (54, 22), (32, 36), (34, 50), (38, 36), (48, 50), (48, 52), (54, 50), (54, 52)]
def r1sG : List Nat := [0, 2, 2, 38, 16, 16, 54, 32, 34, 38, 48, 48, 54, 54]
def r2sG : List Nat := [4, 6, 18, 6, 18, 20, 22, 36, 50, 36, 50, 52, 50, 52]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [59606462366724]
def xsM : List Nat := roots_54.map (· &&& dom_54)
def goalM : Nat := goal_54 &&& dom_54
def NN : Nat → Nat
  | 3 => 2
  | 4 => 9
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xdcdf346b4b0d41fd
  | 4, 0 => 0xf5222b96d19745bbb2cf278f86e9c2f83eaa60193e52eb7d359d7af40ee9ea8c05db203b
  | 5, 0 => 0x86e9c2f8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa000000aa0000000000015401562002200220022440044000000008800000088000154015400000002800280028002844004000440040
  | 0, 1 => 0x50005000500050000aa000000ab40014000000002a8028002a802811001100110011
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x14332103
  | 4, 0, 0 => 0x275c4215b471a54271547154429154271847156421534
  | 5, 0, 0 => 0x27154
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 55 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf1c0037cd3b348c103fc8c923248
  | 0, 1 => 0xdb70e3f248f9e0cb1
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf5d007f55795005553f80abad55e
  | 0, 1 => 0x15140a2ea80fffeaa1
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_54 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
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
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 9 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 9 0 = true)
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
  scr dom_54 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_54 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_54 roots_54 goal_54 6 := by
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

theorem low_54 : Lower dom_54 roots_54 goal_54 6 := S_54.noCircuit

namespace S_47
def pairsG : List (Nat × Nat) := [(0, 4), (0, 8), (1, 5), (1, 9), (1, 33), (2, 6), (2, 10), (3, 7), (3, 11), (38, 6), (39, 7), (43, 11), (46, 14), (47, 15), (32, 33), (32, 36), (32, 40), (35, 33), (34, 42), (38, 36), (39, 37), (43, 41), (43, 42), (46, 42), (46, 44), (47, 45)]
def r1sG : List Nat := [0, 0, 1, 1, 1, 2, 2, 3, 3, 38, 39, 43, 46, 47, 32, 32, 32, 35, 34, 38, 39, 43, 43, 46, 46, 47]
def r2sG : List Nat := [4, 8, 5, 9, 33, 6, 10, 7, 11, 6, 7, 11, 14, 15, 33, 36, 40, 33, 42, 36, 37, 41, 42, 42, 44, 45]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [51879698760708]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 5 => 3
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xd975ad847bde9db21016d69b
  | 6, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccc0000cccc00000000ffff333300003333ffff00000000ff000000ff00f0f00000f0f0cccc00000000aaaa0000aaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0xd7196342ac6885
  | 6, 0, 0 => 0x46b85
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 48 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff8ff800001ff007007ffffe00f80e003983600ff8f802722d9c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x310ff80003fefcef007fffc010f94e52b18b6a53100002326d9c
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 26 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 26 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 1
  | 5 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x78b4e5cf
  | 5, 0 => 0xf2e99ebdddfd62dfcec1e1d5ccf4fef049b826cb3b576e79058fe465
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x20000100000c0100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x2e95
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_46 roots_46 5 s ws hint
  | 1 => checkCutEntry dom_43 roots_43 5 s ws hint
  | 2 => checkCutEntry dom_39 roots_39 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 2 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_47 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_47 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_47 goalM u ys) : RunD dom_47 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_47 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 3 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 0 = true)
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
  scr dom_47 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_47 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_47 roots_47 goal_47 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_47 goal_47 := by
    have h0 : isConstB dom_47 goal_47 = false := by decide +kernel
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

end S_47

theorem low_47 : Lower dom_47 roots_47 goal_47 7 := S_47.noCircuit

namespace S_55
def pairsG : List (Nat × Nat) := [(0, 4), (1, 5), (1, 33), (2, 6), (2, 18), (3, 7), (3, 19), (38, 6), (39, 7), (16, 18), (16, 20), (17, 19), (17, 21), (51, 19), (54, 22), (55, 23), (32, 33), (32, 36), (35, 33), (49, 33), (34, 50), (38, 36), (39, 37), (48, 50), (48, 52), (49, 53), (51, 50), (54, 50), (54, 52), (55, 53)]
def r1sG : List Nat := [0, 1, 1, 2, 2, 3, 3, 38, 39, 16, 16, 17, 17, 51, 54, 55, 32, 32, 35, 49, 34, 38, 39, 48, 48, 49, 51, 54, 54, 55]
def r2sG : List Nat := [4, 5, 33, 6, 18, 7, 19, 6, 7, 18, 20, 19, 21, 19, 22, 23, 33, 36, 33, 33, 50, 36, 37, 50, 52, 53, 50, 50, 52, 53]
def mpG : Nat := 0x3fffffff
def pool6G : List Nat := [60710285739012]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 4 => 9
  | 5 => 99
  | 6 => 127
  | 7 => 17
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfa7a62e9ef703036be970b8fadab44b4845c07ba7e6b7cf44a973ae63f220d951075122e
  | 5, 0 => 0xbdc77784b59fecddb59c0c79b0de8765af4377c3aaa30485a8793428a644f84ba23f25c39f0e2ca28ddf12438c46f8e98a4af614885206a2864426f9822b93ff80cf00267dc689e77c030c48793cec1372efed3670d051ed6eed9fc66c060c7268d4ea05688ac3ec682b9c8165bd9720641ab4a75df5e72a5d3b13185b9cbdc15aedabc0570ef66154a977ea51fbbae9518c533e4cf391774b7a95a349a574a348af5d53488a720145773634410ff40e3fc7338536ce09ea2e6bf1732e06b6102bcad2352ac9351b29a1abf825920885242293fe21c92a14219d163e1f0485c91cab73fe192493dd10d7a64f109eab7a0fbb1d040605fdc90329e49801ea025e
  | 5, 1 => 0xff276191fc534415fba6b2a3f9c06dbff7ee39fdf79fc622f6acfcfef4c50839ed66e41cea5fdeefe9e6352ee62dbc88e5fad4d7e58f5a5ce5812b16e4c90a49e085f5a2dfcb022ddb65f815da9d333cd9f00b22d9a8ae12d851d1dfd580fe3ad3ecc7c7cdcb7877cd21186acc728784cad0e089c9a57aa0c6f68fcdc6123ee7c419d1f6c22c4a52bf0963b6
  | 6, 0 => 0x792c266a782db9a375a9ceb274c71c5273991315732590316e01e2966beba39968c866b2688ac3ec68111a2b64ee17b563cc237f63069edd602887c15fd736de5f214d135df5e72a5d68cb145d0008a45c4907235acf0d6c5a3bd4ed5a37d1f3566a035454cd25005246f923511544f24973cb5a47cf14f8459eca2344a985df416dcc4a3d08c2323c111c863c031f57355327d8336d847a31d366d82f7892332c7c9cd62b4844bd2afc17e62a78abc325dd97ca25cd91e922afdb2821ce839f216887d11c0f70781b3fc826186a9eb31617511114a6b23410aca41e0ffabc5e0fa80a5c0dced23309fa3b3c046f0bf602faf5b5026fef6e02524f2000d1709f
  | 6, 1 => 0xfe3581f2fc39995ffb295814f05af2a0e9a5e9c5e80e2744e540dfade25e28a0dfcb022ddeffb08ede1e2226dbfaeb30d9c7a2bed84aa7b3d7dd32b9d3806238d32be2dfcb1e7674c635aae5c3d1ff8fc257229ac1d0a0cdc16b656abeb385e3be4f6e8cbdf21882bde63789b9c2216cb14e5d99b0fbe088b0102358afbb20acace8e794ac3a71beac319b0dab07f9e6a912d827a9108defa6a2efcea52812d99adf2fac996aad239519b073941ee1eb93679564928aab738f79c49e8f028b4c8d251d198bef95da87ac8133863cd90784d010b882112b2681b750a6802b286e7fcce0a17fb17ead7e36a1b87df95a5e7dac210e7a7e291279d197a0
  | 7, 0 => 0xfc6186b5f7570b67f150752ed8f9f269bf98b147ba2e0454a3f876e667d0cec255bbd1f444608fe2408207972932dee327b801ee2352f7d61249c6e811927a61003c1023
  | 8, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc00cc00cc00ccff000000ff0000aa00aa00aa00aa33003300cc00ccff000000000000f000f000f000f0cc00cc00cc0000aa00aa00aa0000
  | 0, 1 => 0xcc000000cc0000aa00aa00000000ff00ff00000000cc003300cc0033ff000000cc0000cc00cc00000000aa00aa00880088ff0000000000ff
  | 0, 2 => 0xff000000ff00000000ff00ffcc00cc00cc0088ff00ff00ff000000000000cc00ccff00ff00cc0000cc00cc00330033ff00cc00000000
  | 0, 3 => 0xff00ff00110011ee000000ee000055005500440044330033003300ffaa00aa00bb00bb55005500550055aa00aa00ff00aa33003300330033
  | 0, 4 => 0xff00cc00ff00ccff00ff00cc00cc33003300ff00ff000000000000ffaa00aa00ff00ffff000000ff00ff00000000ff0000ff00ee00000000
  | 0, 5 => 0xaa00aa00aa00ff00000000ee00ee0000ee000000eeaa00ee00aa00eeaa00aa00ee00eeff00ff00330033ff000000ff0033cc00cc00cc00ff
  | 0, 6 => 0xbb00aa00bb00aaaa002200aa0022ee00ee00000000cc00cc00ff00ff33003300330000aa00aa0022002233003300000000ff00cc00ff0000
  | 0, 7 => 0xff000000cc000000003300330000330000003311001100ff00ffff003300ff003333000000330000ff00ff0033000055005500550000
  | 0, 8 => 0xee00ee00aa00aaff00ff00ee00eeff00ff00ff00cc0000ff00000000ee00ee00ee00ee00000000550055ff001100ff001155005500000000
  | 0, 9 => 0xff00aa00000000ff00ff00aa00aaff00ff00ff00aaff00cc00cc00ccbb00bb00bb00bb11001100110011ff00aa00aa00aaff00ee00ff00ee
  | 0, 10 => 0xee00aa00ee00aa00005500000055cc00cc00880088cc008800cc0088ff00aa00ff00aa0000cc000000cc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x60808e40c088854160850e4200878e41a08605416085094100838540c08284406080804
  | 5, 0, 0 => 0x1a181073aa343020a7146821c60ba8d160838951a1810736a501820215468b041cd286041cc9650c0850e30a3430202014105305cb28d0c08a855280c10700a181071c4d4686040472920c085055
  | 5, 0, 1 => 0x1a9c10f34a98582141543020e392a8d16085055060838548a2c1070a5943024660b2a2041c2a1540181070aa7c3020e1546823c14c28d20087855041c7172ca345820a6141071438ba860438c165
  | 5, 0, 2 => 0xc083855ca34107125d46820e156a8d0c083ac51a1810756a1810714255506041c728d0c08498520181071ca34302021546a9041c2a8d160838e51a181280aa343020e8d4107465cb2823c1c2965
  | 5, 0, 3 => 0x1a1813630a501820e6941353c1c2a8604d029354c085052ea343020acd468604c8c2aa0c082b151ac010f0aa353821e39468304042aa60c0850951a181075ea98302146953821e14b286041c4965
  | 5, 0, 4 => 0x541810e30a3410f0af543020e15e286041c01654c181054aa34107005d46bb0415d2b90c0829854c1810a1ca501820a614686048cc286041c50051a1810770a343026e6146860400c28d0c0809a5
  | 5, 0, 5 => 0x280c1071ca34107805d46c1041c2a8d041d61750c083ab2ca181350a6143020214b2860468c1651a1814030a341010a5d46820e15fa8d0468c1750c0850f1ca1810a0af943020e8cb28d041d1975
  | 5, 0, 6 => 0x9a870a5d43020f00b2820e68b965
  | 6, 0, 0 => 0x1a0a1870a5d86a7041c78560c083852c4d8a0d0c0838061a9c3020e69a28d0c0838561a181820e6986820e14bc461a181430a618686041d19661aec3020e15800d4e0878551a181340e158a0d0c0838e654343020e158686041c2c26
  | 6, 0, 1 => 0x4e181070a5986a7041c29761a883020e158303041c29661a181070b29930d0c08389600983021415530d0c0839a61b243020e1586a70c0829861b203020e158a0d0c0808561a181820a618302861c29661a181470e15a30d0c083856
  | 6, 0, 2 => 0x501820e15400d0c083a351ac03020e158686043c29861a1810746159306041c29661a181070a9186a70c0838e64c341070a5d8686060838e60c083852c8586cc0c0838564c1810714158686041c79a61a181079615930d0c082986
  | 6, 0, 3 => 0x9c181070a598686042878561aec3020a61a70d041c29764c343020e3983020e3c296654343020a6186d10c0829861a18107345d800d0c080855003430234614686041c2d061b3c3020e15a70d0c0829869a343020e15930d0c085056
  | 6, 0, 4 => 0x34105305d4a0d060838561a181071e398686041c2be61a18107a4158302681c2966a2181070a59800604d438551a181070215830286d438561a1810734618006041cd1651a18105305d86d1041c297600343020f01400d041cd175
  | 6, 0, 5 => 0x1a181350e158686041c71761a181073459800d0c0871850c0838530598686041e985624343020e1586820e14c17600083852e594686041c51a61a181070a4d8686041c2bd60c083852e5980060414c1651a181070b118686041c2b16
  | 6, 0, 6 => 0x28343020a6186820e14b96600345820e1543020e2829661a181071c618006041c71651a0838a0a5d86860414c1661a181550e158a0d0c0839a600341071c5d5106041c29661a181070b518686052c298600181071439468604282986
  | 6, 0, 7 => 0x130d160838561a403020e1586860414c3161a181071c598a06041c29661a181070a958a0d041c29761a083852f418006041d19651a18107143983020e8c29661a1810530e9800d0478385528181071415868286783856
  | 7, 0, 0 => 0x9c343020e158686041c78564c343020e1586a70c0838561a181820e158686050c385628343020e158686041c29661a181071415800d0c0838e51a181070a618006041c296500341070a5d4686041c297600343020a6146d10c083856
  | 7, 0, 1 => 0xd0c0839a5
  | 8, 0, 0 => 0xd0c083855
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 46
  | 8 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 56 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf1d387e3f88fe009932e59838b0078fe238003860c180f1d3860264cb900
  | 0, 1 => 0xf003800264ca100ffff8603c03e007fe238003c74e18099328583f88e07f
  | 0, 2 => 0x1dc07fc0001e7ff1d38783fffff80000001e3fffe180f1d3fe1fffce180
  | 0, 3 => 0xffff9e07e08f80066cd026038b1e7f9932fd9d9b346999932fd9838b1e07
  | 0, 4 => 0xfff3ffe3fffe1f80e2c79fc000007f9932fdfff88fe7f00007803ffce180
  | 0, 5 => 0x9932e5fc000187e01d007fa67cb9fe9932e5fbfffff87fe23f81fc74e1ff
  | 0, 6 => 0x9f32fd9a608b806f9f38603c74ffff0e2c780264cb9060e2c0003ffcff80
  | 0, 7 => 0x1dc07e00001e07000c001c1831e7ffe2ff81c3881e00fffffe019b34680
  | 0, 8 => 0xf9f3e79bffff9feffffffe00770180f9f3e7f80000619fe2ff8059b34080
  | 0, 9 => 0xff338403ffff9e6ffffff9bffce1f89f3efd9c1830601ff33e59bffcfffe
  | 0, 10 => 0xf933e5980330099f1d38783c44e160ff33fd9807401f8
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3243afe3f90fe508936e59b36febfcfe400003362d5ab3243a94224db844
  | 0, 1 => 0x3243a94224d0004fffc0010cffea57fe43a940c9000008936a593f9001ab
  | 0, 2 => 0x1bc06bc000fffb3243adc3ffffe540003afe3fffea543240500ff900000
  | 0, 3 => 0xfffc1016e90fa5076c90a6336f15af8936f59ddb246998937fddb36f1407
  | 0, 4 => 0xfe43ffe3fffebfccdbffffc00001ab8937fffff90fffb0003f943fdd0004
  | 0, 5 => 0x8936e7bc000fbfa013406ba24db9ee8937effbfff1407fe43f94cc90ebfb
  | 0, 6 => 0xcd36f59a24db846bb740010c90fffbcdbc501224d1006cdbc0013f90fe50
  | 0, 7 => 0x1bc06b0000140301bc001d122fffbfffff95f3001400fffc5011db24610
  | 0, 8 => 0xbb76e59bffffbfefffffff006f0004bb77eff80004699fecbf945db20000
  | 0, 9 => 0xff740013fffb966fffffddbf90ebf8cdbef59d1220401ff76e59bfddfffe
  | 0, 10 => 0xbb77edd802200893242a580c90eb70ff77fdd800001a8
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 30 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 30 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 86 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 86 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 86 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 86 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 7 0) :: stateWiresD n (ids >>> 7)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 7 0) :: stateWiresS n (ids >>> 7)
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
  | 4 => 1
  | 5 => 117
  | 6 => 208
  | 7 => 17
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x67e72388
  | 5, 0 => 0x8f4b2bce8a2849c8880dd9638567ef5184bd50d781f9508681b750a68102e5397a7e2912757b72e47466c36a73c6752373b7aa937335e43e70b27d53708d6a096f616b0b6d6cc1456c148bff695f3f2767ba10b0626b331162430489601e2a465da0ed965d5546bd5beb59115a8b1dd95a540e8a5751e74e54b51dcc5217e40e5121a7004ba2cc3748a8bb0440fc2eea408207973fe1672a3e4624383cc9a0b23b7c5d123a5b975c356a32e53217f7b0304642882e86251829bbdf9d2832294127b801ee2458022c23d3c0c52352f7d622b25769216f93cc1c5671521c18706719f6a65f15ae28cd1388b304120ca1b411927a6110f1d9f40c8ccfdc09e2f466
  | 5, 1 => 0xff419536fdb93c9ffcdbae08fc6186b5fbc0e648f8086da2f75bdc30f66f65e3f2af764aec6f14d3ec563131e79e3ee7e793b512e615087ce59b5ebbe1626cf8dcab91a3db802bbadb13d2c1d9c7a2bed835f070d818a8f8d68a38cfd6498d46d3b39ee0d2252eb7cfa1ef83cbc7fcabcb1e7674c8e457c9c545cc0cc52ef6bdc4a3b220c257229ac064b142bd7f879dbd3895d6bd1ed061bc713771af5dab68adb02d8aabcf42dfa84e93f1a5e2e6eba4961b4ba0610c409ae2d86497286cc6967dce4c95eb9fa1955dce0792a2b62592290c64
  | 6, 0 => 0x4f3d47dc4e181c254dd5ab3149a9e39047bc2be140c6c3393e9797923d7cca673d22f5d73c61b9213bdaaa453baa6c9a37f33d3e37b848e4379e153f36a95e293660e9cf362910ed341dbe96326207383135faf831010f7f2e91394b2aa13bac2a54025c2932dee3284bd6bb267978ee2182bb76216efda020430dda1ca84b1a1ca1fe751b6867671b3338d019b85bdb190dbd61183709d6180b7bd416a4c38515704800155351c313d1ffbe13a671bc12c3ee3b12bc9db9128b312f1249c6e81085cab80fe011240e9757710b0410e4066ea6de044a20d503f2196303de45710392d44e0311e4a20211824901e5f4470176ab7100dc434200804d26005678fc
  | 6, 1 => 0x8f1cbef18c44f85a8bf2a1508ae39ac58a68fb878603f16f84f7d11f81ac4a31811e803b8092c7077fd3c42d7dc654b37cd87af27c89c1b17be4219c7a847ae57a37419579ebcb457824b79974e14ff7744373fa739c8f0d72c2b7ec704b57ba6fbbb0286f7eb70a6edab9be6ed249926ec086196e98fec86e78821b6de3f2776ddf7d246d263ee76c6c579d6b56a6106b4ba6a06adaf0ae6a99f9d0691c5f1e66643a2463f25c0d63a4733162457c065f12804e5d5db04459d128af59a155e65996289b5990c8e258aa7b6657227ddb56baafed568436f9567cb6dc56438df555bbd1f4551d18f754cfd6d554b51dcc5496adee53a251f4534ad11c51cff427
  | 6, 2 => 0xece08e9dec090fb3eb919360e9d907e1e9b0a380e96d8581e9576554e55b1352e445f68de350cf1be114841ce0ba0062dd1e0fa6d9d115ebd891550bd887ca38d3461684d071de20cf4fe8d5ce10691fcafa4c56ca278bb4ca21c25cc8be71d0c5933e73c53e9485c1ead472c0f8fbd4c0aa4293be98f3a0be0c4c27bc45387bbb2ae187ba154586b4d44326b437223bb1990b34af4f0081ac2e5e41aa84bb06aa19ff0ea82ef62ba6bd2373a65d0e3ea5e2e6eba542467ea3c9ec13a3330130a13b8999a0dd3c669e3895129dc1d6c89adb30cf997e9dea990c615595f8d0d39553dd50954c8cce92096e9e91f62c1391e8c0fb90aa02728ffb421a8fd40b78
  | 6, 3 => 0xff793b59ff3c613eff1c5b1cfea998f5fab4a6aefa7716b0fa5cabccf8c743faf365db08f23c6a10f1f15a20f0ed9ce9eff69d78eea47b14edb8bde4eda75e71
  | 7, 0 => 0xfab4a6aeede69525d1cd36f1cffad924bef1a836a5e2e6eb97e340d89661eed3963660d182092a6e6e2182753ed527902659db28236d2b7b0ed4e76f0893e0840322b61c
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x1c202003144040003080800c010100000002d000880404071008080a2010100c40285210805a020900800021000001c201043248059264100c20c520160014402000284000040080310c02016000c402901048058a621008280e2016001c402000000080000000000c01000301c402060288042207100b0080200
  | 1 => 0x64880800851010019020200310404004088080041101001822020021040400010808000a101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x44440f1c71853cd38434c2c820a2482071061440420c3081
  | 5, 1 => 0x10d0435d610214434755418c3d33c914c1862c12522ca145
  | 5, 2 => 0x4d32ce3942864cc11a4d40c64132505596da199218181497
  | 5, 3 => 0x154d86596985861c451449739104c344
  | 6, 0 => 0x16275f85f7c686082080e1a079b1458606df75e75d6dc6c5
  | 6, 1 => 0x8061687df15da2015d6e719f98514519c19d95d86192375c
  | 6, 2 => 0x85d720345705505185862a6175c99b15e1457d414515f75f
  | 6, 3 => 0x74e75c7e07db9207e58531541613a37667c67e689d186985
  | 6, 4 => 0x1866d3a049d419f7606df81c1606dc1458e4805745a531a0
  | 6, 5 => 0x8463a7a058e99e21851546e17c616478514614599c4e970e
  | 6, 6 => 0x81b8058456e51a571f4dc745
  | 7, 0 => 0x56db6db6db6db6c515b6c56db
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_54 roots_54 6 s ws hint
  | 1 => checkCutEntry dom_51 roots_51 7 s ws hint
  | 2 => checkCutEntry dom_39 roots_39 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 6 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_55 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 9 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 9 0 = true)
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
private theorem z5_96 : ∀ i, 96 ≤ i → i < 99 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 96 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 99 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96)))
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
private theorem z6_112 : ∀ i, 112 ≤ i → i < 127 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 15 112 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 127 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 17 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 17 → Z 7 i = true := (range_split z7_0 z7_16)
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
def pairsG : List (Nat × Nat) := [(0, 8), (1, 9), (1, 33), (2, 10), (2, 18), (3, 11), (3, 19), (24, 8), (25, 9), (43, 11), (16, 18), (17, 19), (51, 19), (24, 26), (25, 27), (59, 27), (32, 33), (32, 40), (35, 33), (49, 33), (34, 42), (34, 50), (56, 40), (43, 41), (57, 41), (43, 42), (48, 50), (51, 50), (56, 58), (59, 58)]
def r1sG : List Nat := [0, 1, 1, 2, 2, 3, 3, 24, 25, 43, 16, 17, 51, 24, 25, 59, 32, 32, 35, 49, 34, 34, 56, 43, 57, 43, 48, 51, 56, 59]
def r2sG : List Nat := [8, 9, 33, 10, 18, 11, 19, 8, 9, 11, 18, 19, 19, 26, 27, 27, 33, 40, 33, 33, 42, 50, 40, 41, 41, 42, 50, 50, 58, 58]
def mpG : Nat := 0x3fffffff
def pool6G : List Nat := [65125579491336]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 3 => 3
  | 4 => 126
  | 5 => 237
  | 6 => 126
  | 7 => 17
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xc84e7b938e19d2862e194c9a
  | 4, 0 => 0x82cbf8c37f53c1b87f31dc437dfdc99e766df03e746712d56d674f9f6d15c8e465fe383b624059a061b0db4e5f1efdcd5e9a96325c6942d759f15f305848c14f57603b5456d4c96a5626e2e74f492ff84e6cd6c94bc0be3849a9d19748d81d0b435fb10043089af7406a007d405738983e0ab1d73ddf6a933d9aa7df3b730c783aff3d7e37a93caf36c2c71f34082b8031c2f8d42ecd6bb12db5ab9b2d80ccb72a256ddf28052deb268b9e2d2646fe842373db4a20687d121656868f12b01c25128c4e9c1223209111d2cc130fb5b64b0f28bab70ea20d7d0e7d5d230cee6c900b9b757d0aafd8f109c83f1205a7cee705081b730502c9290300758002971f9e
  | 4, 1 => 0xfba38529fa6aa95bf8a91f4ff8998dc3f422c2a8f0b930cff0af86ecedae96bceafbf0dde9caeca2e7286463e689d6bfe676e145e193d6dee141021ede997104dd53c45cdca5642cda97b322d7c05570d6f1efb4d43ff3efd348f5aacf84d23ecbcabde3c26f158dc00ddcaebf74afb3bed5ab77bbf53c8cba5ad15bb85f676cb8188140b78b85acb6ce6331b5a87bdbb56d9178b4a9ca22b312a3e6b2bf2a29b2a9710aae53041bacde90faacab6760ac377f15ab606038aac2f7afa865fa5ea77daeaaa77576d6a084d8be9b1a229b988d1a139873d04694ce0cd893faee808f248c8e8e0d83f38b2b9c4d8a47f3b18965069688007cd7
  | 5, 0 => 0x2bac77be2bab559e2add618e2a5f052f29a62c00283ff3ee27fb79e82780d8452673aaae264be71625df7998255e5978218527f721805a242078eecd1fc687291c3734541b63cac119e9044f192b552818ef2065179bac551656868f1648b54215f4ba8b15038f7c14dac1cf146b1ad514554aac1429459f136fec09134e4f6812c377e1115285e3112a62aa107ce4f51075862f0ec24c770eae89f60dd0c2a50db4d2390caeed630c21f1cf0b9b757d0b19ae590b0bd0fe0b027a3b09bf808f091b329d08a10fa3087c2e6107f5e53007a91009075bf54807191dcc06ada57b064cf36d061686e2053ff4f805287eff040ea4ed04015445038be1c9033776bf
  | 5, 1 => 0x60784b95603145285ffd09795edefbe85c6507fc5c32d1865bb8ae8c5b7b4a765b794efd5a49cab55960afd65917bf2f589d1d8c57afc60d5694ef7a56591820556ba3f054243bc653adca9f52aa374d528b833b52755a5c501bbd644c7753274a45b0a04a3471a1493f84eb48eb3d9548b5eb4448b114b54842de0b47490c794716126644d37b1044349e3343575125424fa239421f50a941e7ee26408571bf40660bc93d48d1643cebe3cb3cb7bac43b5bf5a539ce784a39bd54ea391de90e37cc195f372a7c5d35f56ada35b9938034c8ca3f33c71f2e33716f8c33659c623325bc4c31ebfe9b300df2c52fac100c2f61d1172e8324fc2e5456d92dec5318
  | 5, 2 => 0xb4585468b3988f76b0c9d09daf68e3cbac6e7df1abfbd37daadbe76ea6022c49a1d57b8da07c214ea07b4c549f3fd01a9f22a62e9e33cf829da0603b9a75783999e87ca59941c67098efb2e2967b719a9642b937956f9adf956741229493b64c92a9a7fc91ec253291715b768f341fe08b8b5cb38ade30108785ed7d87755d678642f08384e5d0f284b648928469bcaa8368e13d8363d7d482d7866c82064d3181c0bb6f810b45937e10dfb97daeae6a7bf7f3027bf4df697bf09fc57b61f5e77349bbed72c763e17117799c6f6257d36f02bcd46eecf4856e0d20d26c3a7a65695932f269509955672936d266924ac665a36be365937d1364fd616a61b0db4e
  | 5, 3 => 0xff9eb71efa68c694f904fa61f52bc964f2af781bf20c7d48f0fb9a01eafbf0ddea47857aea157b4de8018b03e778ff23e59c5a71e52fecd3e4c0a585e308833de2a1f497e2201fdfe00e1d63dd78220ddcb10fa9dc585654d7cccd41d45dfa3ed1a6ffc1d1287ea2cfd8dc8fcbc8bb1aca57ed7fc9a800dac95f21bec3086a79c27b6ee5c268fe9dc1354cd4bfdf54babf6e98c3bed5ab77be578580be3fe4dbbe3ae6fabe028d1fbda8d40dbcb1469bb6bc4bce
  | 6, 0 => 0x54a8fd2553adca9f536603795247928d519c681a4faa48a44bbcd94549ce25c8495a244b48faa8e847e1077644c40fa441a37f50408ebacf3f6479383e30e43e3dee5dfb3de9876c3cd0a2043c55fb053983e33f38c9eb1637bc70d8372e3fdf36b68c0235136f9d3497d3753416765833ee086433c71f2e31a80ded316393e72f4aa7302f4793972e16c95f2c4877812b1ad85f29dfe903230ac7282173502b20a80f5e1f67255c1c311d641c2b91e01afd6b9b1a7060ed19e4fef415038f7c134e83c412edf1a3120929a20fd568ce0e6d31dd0e310d2b0b342cee093102920911589f090c821008d0a1a707e169e406df6c810657c9850406a34801e47fac
  | 6, 1 => 0xfd3f1260f61500dbf5a25667f3af9f79efa8af33ed100918e9763762e8c92918e6b85090e021f484dc502ae6db92a81cd6572792d0c36bd4cdeaa29bcc7e0956cb1cad39c9476eb9c7a7fedac47d16d8bc6de6cbbbf3c3d1aea3e454a55f3176a30732c0a15648f7a0b47c799fff9b0a9d1f6fec9b543f31961dd61195f4a8c59360d1918fab0a828b8e71108a0c8eb381729c498041c1c17f60166a7cb1d5ec7b0a16d1795292f67552faa8734caeea72c14cf172b8b354718d9b286d61b685696d0a1365639444641c84cb61422f3f5ffd09795fc1321f5fa23d215e119dbf5dd032dd5cf4d2525bf39d3a5af908cd5a2367df5a1c0919
  | 7, 0 => 0xe4fac21bdf9b2bafc55bddd0bb341e12a967b5099cc8eb909374a8b289a9dbc078f12a1a6ecbae43638b81de5bafac8c4638bc033d562263104786800d6ebd47059a46bb
  | 8, 0 => 0xf0260ba
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c0c0c0c0c0c00f0f00000f0f0000909090903030303c0c03030c0c0303a0a0a0a00000000f000f000f000f00c0c0c0c0c0c0c0ca0a050500000f0f
  | 0, 1 => 0x50005000f000ff0f0c0c0f0f0000303030303030000f0f0f080f0f0f00000070700000f0fc0c08080c0c08080000f0f00000f0ff0f0f000f0f0f00
  | 0, 2 => 0x30300000303f0f0f0a0f0f0f00f0f0c080f0f0c00f0a0f0a0f000f00c0c08080c0c0000c0c0c0c0c0c000050505050f0f0f0f303030303030303
  | 0, 3 => 0x101030303030303b0b0a0a00000000f0f0f0f00000000a0a05050a0a0505f030f000f030f00f0f0c0c0f0f0c0c000000f0000000fc0c00000c0c0000
  | 0, 4 => 0xc0c0c0c0c0c080840404040c0c0c0c808080800000000a0a0a0000000000e0e0a0a0c0c0000f0f0a0a0f0f0000a0a000000000000000050500000f0f
  | 0, 5 => 0xa0a0a0f0000000fb0b0b0b0303030320202020000000050505000f0f0f00b0b0a0a03030000f0e00000f0c000000000050000000ff080f080f000f00
  | 0, 6 => 0xf0f03030f0f0303005000f000f000fc0c0d0d0c0c0d0d303000003030000f0c0f000f0c0f00e0e00000c0c0000f0a00000f0000000000f0a00000f00
  | 0, 7 => 0x3000f0003000f303070703030707e0e0e0e0c0c0c0cf0e0f0a0f0c0f00303070703030f0ff0f08080f0f0000f0e0f000f0e0f00c0c0d0d0c0c0f0f
  | 0, 8 => 0xf0a0f000f000f00c0c0c080c0c0c00f050f000f0f0f008080f0f00000f0ff0e0f0e0f0c0f0cc080c080c000c00303020203030000f0e0f000f0c0f00
  | 0, 9 => 0xf0a0f000f0a0f00f000f0a0f000f00f0f08080f0f0808909090909090909b0b030303030303005000f0005000ff020f020f000f00f000f000f0f0f00
  | 0, 10 => 0x5050505050505051010101030303030070007000f000ff0c0f080f0c0f00f0f00050f0f000ff0f0f0c0f0f0f0cc0c0c000c0c0c00a0a0a0a0a0a0a0a
  | 0, 11 => 0xf0f0a0a0f0f0a0a000000000000f0ff0f0f0f00000505c0c0c080c0c0c0850505050505000000000000f0f0f0f505000005050000f050f000f050f00
  | 0, 12 => 0xa0a0a0a0f0f0f0ff0f0f0f0f0f0000e0e0e0e0e0e0e0ef0f0f0f0c0c0c0cc0c0c0c00000000a0a0a0a080808080000a0a00000000f0f0f0f03030303
  | 0, 13 => 0xf0f0a0a00000000303030303030f0ff0f0f0a0f0f0f0af0f0e0e0f0f0e0ef0f0f0f0a0a0a0aa0a0a0a0b0b0b0be0e0a0a0e0e0a0af0f0f0f05050505
  | 0, 14 => 0xf0f0f0f0505000050500000f0f0000000000f000f000f303020203030202e0e0c0c0c0c0c0c808080808080808202020202020202a0a0a0a0a0a0000
  | 0, 15 => 0xe0e0e0e1010101010101010000f0f00000000f0f0f0f0e0e0e0e00000000a0a0a0aa0a0a0a0e0e0e0ef0f0f0f0f0f0a0aa0a0a000a0a0a00
  | 1, 0 => 0xf0f000000000000f0f0f0000000000b0b0a0a0b0b0a0aa0a00000a0a0000000050500000505b0b0b0b00000000f0f0c0c0c0c0c0c00000000c0c0c0c
  | 1, 1 => 0xf0f0f0f0f0f0c0c000000003030303e0e00000e0e0000b0b0b0b0b0b0b0bf0f0f0f04040404a0a0a0a0a0a0a00f0f0e0e0f0f0c0c0000c0c00000c0c
  | 1, 2 => 0xe0e0e0e000000000000a0a00000a0ae0e0c0c0e0e0c0cf0f0f0f0f0f0f00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x60205302040330201003
  | 4, 0, 0 => 0x1a01031941606011140218031741403100941606031041514010340602131140806120340806011140603100f4080e010340602030d40c06010340201030b4020a03094080607034
  | 4, 0, 1 => 0x601032940211100940628031040602270340614012640614251041606012441a02230342202211040201212040602031f406021e1041d02011c4061b01034060212034140111094
  | 4, 0, 2 => 0x1a14180343702033440601033640602350340801033441a33010341a023203416310103401030930406012f03406022e2d40601112c40614120340801031740602012b42a1401034
  | 4, 0, 3 => 0x602232541a02181140602033e4081a3d034063c010340602033b4060103304061b03104060212114161a010340602111043a02180341a0213034063901034060238034080611104
  | 4, 0, 4 => 0x64501034081a031040201034440614012e406434203408031034406020341416010309402130309401030f0940640010343a0213034083a0103406022b1040614111040601033f4
  | 4, 0, 5 => 0x4d02180341d06024c414012509416060125406024b0340601034a40806130340649031040601250f4160646034023d25094064801034064703104061418254080646034081a01114
  | 4, 0, 6 => 0x3a02031040803100940614460345206510341622012141d02045042202132140c3a0103408063d254064f031044e0103094060111194280103094060310194060213034160613034
  | 4, 0, 7 => 0x6330111406450111406330310406022556406142e1040601035540601032c4065401034020111094081a51034065413034061413034530601034080111094
  | 5, 0, 0 => 0x1d065010195000806031041d060213505060201035e51d0601500f5220201030951d1a02180355d0602015051d08065c5051d0602015b5020157095a5081a01505a5060201035951d4d02185051d06580157506021250035
  | 5, 0, 1 => 0x1d0806571051a0201180351d0614031050806016303506026503105640263500950602010a0350e0602010351d0201620951d1401500951d160601505000806011140201030961502010325095600602010355f020103095
  | 5, 0, 2 => 0x60150195a50614010310506020a500351d064f5010506023d0111566060212035000602120346606020111506023d03105000602011141d0602016a50602690103568060250105020167095a50602650111566060203105
  | 5, 0, 3 => 0x80601510350806010325522060213035085f0601035640201030951d0850100950822060103516080601035220602012551d520651505080601575a51d0602506e56d0806010356c0602010351d0602125756b020103095
  | 5, 0, 4 => 0x60203107151d06020a5751d0212500951a020103095080601675a55f0602010351d081a51505060203211051d081a010351d0201700951d084d01505001a021803464080663505162206010351d0806016256f060250105
  | 5, 0, 5 => 0x6022e03105060201117651d060150755060201111051d0633501051d06025074506020103175060273010356b080601035060218037251d06026972500061401114080150095a51d1a0218575000614031041d060211105
  | 5, 0, 6 => 0x63301505a5061401030f564060201035020150097b51d080601705060201033450602017a5a579060201035640806010351d060103195060203105a56f06020a50502010372095020103570951d6d060178577060201575
  | 5, 0, 7 => 0x60201507f5000647010341d06021250500060273034060201037e51d1a015019500081a010345f0614010351d021850175020103097d57c0602010352206140103516061401035600602031051d080612505081a0601035
  | 5, 0, 8 => 0x80601507b50006010319408860601035060223010351d0602851051d02018483506143101035060282501051d08010309508060103575061401420350602630310502010311095810602010350602010380500060211104
  | 5, 0, 9 => 0x80601031151d0602727e5060201032651d0602621051d0633010351d06145010500064f010341a06023d0350602032510522060201115220602031051d06022750506870203105060257105a50602010320564061401035
  | 5, 0, 10 => 0x1d160601035061401180351d0602355056b0602031051d0602130351d0601030f51d1a3301505003a02010340201030988500080103094025010095a53a06020103506023201035060267105a51d0801501751a061401035
  | 5, 0, 11 => 0x60203102d5520806010351d5f02841051a0602011151a06020310500063301034890602010353706020103508060103245060201130351d370250345023d01030950602031034506431401035680201500951d140103095
  | 5, 0, 12 => 0x2010310095060250107b500140103094001606010341d0201110950602011811508063d010351d0203100950006021303406023d012556808060150506021803105000601030f406140103095060201038851d061b50105
  | 5, 0, 13 => 0x60201035651d0850103451d08060111506020310095000614012541d080603105002202012140006023d2540602031110508060103195060201112651d0601503f51a2202010358b0602015051d5f020a8451d0806018a5
  | 5, 0, 14 => 0x60218032550602012e03506028d0103506020103765370602031051d081a5010506143d01035000201110940806010310500062801034000203100941d06028c71506020111095
  | 6, 0, 0 => 0x1d020150100961d06023d0150600000602031041d060201508e6060201505a8061d060201575961d5f0602010361a060201505a61d060250721061d060250571061d220602010361d06021850106661d0806015061d060201508861d080665015060006020150115
  | 6, 0, 1 => 0x687020103500060201575a51d060263185061d06025010096641d0602010361d06025084106901d0806015061d080601501965f060201500368f1d0602015061d020150095a6001d06025710506020118505a6640602016350600060201630350000060201114
  | 6, 0, 2 => 0x1d5f0602017261d5f0602015761d080601505a61d370602501061d020163500960064060263505001d0602016251d1a060201036001d06140150500060201032551d080601507861d4d0602015061d08060150106005f060201035001d0250100950022060201035
  | 6, 0, 3 => 0x601d06020150600640602010351d5f020150096001d0806501051d060201505e65f6f0602015060602659301506006b0602010351d020150099261d060201180361d0602910150600020150095a51d06020112506640602015003606020150095a600060201675a5
  | 6, 0, 4 => 0x60201180351d060201030966b1d02015009600080601505a5001d5f0201845661d060212506001d060212505001a0602010351d020150030961d06026901506641d060201576661d060250106001d0602017051d1a0201185061d080601635061d06026550106
  | 6, 0, 5 => 0x791d0602015060006020103095001d08060103500060201031151d060201501766b1d0806015061d060250107161d080601500361d1a02015009600060201507b51d22060201506001d1a02185051d08060151506641d020150096001d0201030950006020103575
  | 6, 0, 6 => 0x1d06026501576001d064f015051d060201031060006023d010350068060201505001d061401035001d06015019500000806010341d06020150806001d081a015057c1d060201506601d0602501061d06023d010361d081a060150606020150105a60000020103094
  | 6, 0, 7 => 0x1d520806015061d1a060250106001d06330150500060201031051d370602015060000061401034001d0602031051d0602501034600060201032156b1d0602501061d02015009886001d0801500951d06025003106661d060201576
  | 7, 0, 0 => 0x1d0602015009600000602010341d060201185061d1a060201506001d0602010356b1d0602015061d060201500361d0687020150600060201505a51d06020163506001d0602501051d060201505a61d06020150106661d0602015061d06026501506001d080601505
  | 7, 0, 1 => 0x1d020150095
  | 8, 0, 0 => 0x1d060201505
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 28
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 52
  | 8 => 44
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 60 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xaad24803d48fd80fb1ffe1e8039007ae3248033c0e380aad249e293b907f
  | 0, 1 => 0x10cc31ffffcff80552db603fccff8000cc01fea8492600adc09fffc8ff80
  | 0, 2 => 0xc001ffccff80ff33fe03bccf380aa124802ab4920051cdb7fd54b6d87
  | 0, 3 => 0x510db61ffcc9200fffe480293bd919df23be03ffcfff800dc01fe8009000
  | 0, 4 => 0xaad249800300078aa124802b889200ae324803fccff80a4224000033007f
  | 0, 5 => 0xaefe49fffcfff87042000014406d80ff33fe03948f18000cc01ffbc4f380
  | 0, 6 => 0xf52ff61c4370c7faade49e55486d80ef03ce029089000e523c6002840200
  | 0, 7 => 0x10fc31fd57b6d9faef249e3bccf38055edb7fffccff80ef23ee02ab7927f
  | 0, 8 => 0xef23ce02a849200df03be02ab7927feff3cfe2a8492005521b603bc8f380
  | 0, 9 => 0xef23ee033c4e380ff33ff83ec7b6e1f52ff61c437047fcf238e033c0ef80
  | 0, 10 => 0x51cc92654436d8710ec31ffbc4f380f5eff7ffffcfff8aa024802b8cdb66
  | 0, 11 => 0xff33ff98000007ffffe4866a84926051cc92000006dff510092037c0e780
  | 0, 12 => 0xae33fffffffff80aef36dfbfff9278aad24802b8c92600a100803fffff87
  | 0, 13 => 0xff32480154b6dffff33ff9bffcfffeffff6d9ab8cffe7ae336d9bfffb699
  | 0, 14 => 0xfffeda014406d8000dc31fd5486d86aef249e2a8492600421241ab8cdb00
  | 0, 15 => 0x125f944324810adc0803fffdb7e0001259ab8cdb7effffff9ab88db00
  | 1, 0 => 0xf5224003fc89200ff33ff9a908d90000cc0067fcf9200fff249e00000078
  | 1, 1 => 0xffffffe00006d87a4236403fcfffe7fffe4862b8cdb00fff3ffe02b40278
  | 1, 2 => 0xaef248002840266aef36de3fffff80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf8c3f9e3c20fc500108060fdeffdd7063400133d2e3abf8c3f9e025203ab
  | 0, 1 => 0x30807143e30fc50073c0013ff2fffb0f7c0ebfc20fe700f7c0ebfff2fffb
  | 0, 2 => 0x73c061fffffffff8c3f9e33dfe3aff083f143e30fc50f9cbffec1cf0187
  | 0, 3 => 0x73c061c18d0004fffc0010252d8c9cf4b8eafe30fe7800340013c20fc50
  | 0, 4 => 0xf8c3f9c3e30fe78000000001800000f6b7f153dadfc540000000025203ab
  | 0, 5 => 0x63400101cf018706340013e72fffb06340013c20fc50000000033d2e3ab
  | 0, 6 => 0xf7bff75cc2d1c54f9cbfbe40000000ffcbffefc20fc50c00380003df03af
  | 0, 7 => 0x3400103df018ffef7f9f3fffffff0f7c0ebfc20fc50ffcbffefe72fffb
  | 0, 8 => 0xcf4b8eafe30fe78ffcbffec3df03afffffffff210e22806340013ff2fffb
  | 0, 9 => 0xcf4befaf3dfe3aff083f9c0042dae1073c061cc2d0414cf7f8ebf3d2fffb
  | 0, 10 => 0xf9c89264042018330b47153ff2fffbf083f143ff2fffbf8c3f9e018ddb66
  | 0, 11 => 0xf6b7fdd800003abfffc0237e30fe78f9c89040000fffbf0809043ff2e7bb
  | 0, 12 => 0x637ffffffffc54fef7fdfbffffe7cf8c0000018dda6406340013fff0187
  | 0, 13 => 0xf6b400101cf03affffffffffbdff7effff6d9818ddbe7f6b7fddbfff249d
  | 0, 14 => 0xfffc9053c20fc500034715018d0106f8c3f9e0000da600634041818dd844
  | 0, 15 => 0x3fde804200810f7c0013fffff7e00036d8818dff7efffffdd8180db62
  | 1, 0 => 0xf0800003ff2000006376d98000d840094802241cf0004f8c3f9e0000fe78
  | 1, 1 => 0xfffff9f00000183f083f1401cfdbe7fffc907018ddb66fef7f9f02100228
  | 1, 2 => 0xfef4001018d0326f8c3f9e3fffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 30 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 30 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 148 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 148 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 148 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 148 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 9 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 83
  | 5 => 252
  | 6 => 157
  | 7 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xbc928bcebc47e194bbf3c3d1b6d8d15eb1bd9495b157f85bafd8f6d4ae86ad94ad0a6b5babe8e825aa1ba1729b543f319a4dac9e98680b1897588645975346c4971514059493b64c9234812a8cc570f4893144fd887d0b02869327308633ce4882ef27eb81f434de80c4be12784d896576fb40256d0d75666d02d7616a130f8c687bb2f15f89a6965edefbe85ec29432596f8f0958cfe7cd5681e8b95576e1e94aa5faf248bfc54245bca91240e730004004e50d39bd54ea39bd2cf93641dc193629a6893513a2e134d75d493347763f2643f60d1ecc453116a53ad5164c05b915038f7c120929a20daa3ecb0c3a3d7a052c4d5504653af102145e0e016aad26
  | 4, 1 => 0xf7d48194ed100918e43b67f8e3c25fd7e2201fdfe0f08071df12995dd564c83ad410080ed27f3818d046486bcfe6ef83cc21784ec55bddd0c4554b3dc3086a79c27b6ee5c15ae563be028d1f
  | 5, 0 => 0x316393e730e8f2442d9279ac2c4756df2c12e8692aed41f62a971f512a4c79a02a3a5d1529bb400028b91c472892b2962838f37a27882bf825e28d3124466461221308b221982d671f8d2e931f0b4b241e1d6a041d65c3ba1ca35ed71a6956dc18062d4e15c7fb3815b0bf97159d9ed014bd57f91424c88413c68a391367bf11136022b012eb68dd11d5b7a911bc8f0b0f4fb97b0f350b180f0260ba0e6c7bd80dd1389b0dcc620c0daee9d90da10dea0b01684d0ab8400b0a46b3ea0a3568b7088bbeec0756f2110674ee1b064a7b960639860c059a46bb05829764054308910515212c04f366ca044b481903f3e9060364e49c0288318a021abb520059a891
  | 5, 1 => 0x68c9d51968a4bde06872c81b6825812967ab089663508bcf63279d355ff288a35cdbcc015cc79ae55bfd054d5bf39d3a5bafac8c5aff604d5ab46acc5a44942c5a20126e59cd0d1a5882feac582d90d5581f9d1357588aaf56fed278556e89b05507adcc54c8633050f6cc57508da33e4c7765ce4c39eac54c1aa7514c1250dc4b58f3424aa5faf249cd2bb549b9836348b2881f4785fc89470f278d46d2c5db465d9ffe45f1433445d9bee645ba8d1f4546648644e7bba842429cd941992a3c40599b893fb85e363e30e43e3d8a7e9e3d6f5db03c2a1a0637bc70d836dab7303660023c36592b573641dc1935214cf835136f9d34ea6a5b33e051563175edd8
  | 5, 2 => 0xb112eeeeb0e9571fb0a646faae638f30ab253e23a82ad849a4af5f78a2766ab7a1bfc329a1baec9a9e459e589cc8eb909bf6837d9a00f86e9975d774981359b39715140596b6d939967fd98b95f4a8c5944c7ddc941aae2b92949db79266482c8fab0a828f8370998c8c8ec68bd625468bd347198b34a21889ab67f7870b504f84bb214984698573820cf2fa81fc9189818db7e8803b6ea880243e667ef258dc7ea3bda27d29d88c7d1434e77cb1d5ec7a19cf0d7a08f8dc78035b8a770e9302767fa43a7625c62175c1240274ad999171bbe17471846b70718251106fea78f76fb8769c6f05921c6ecbae436e8221c56e5a87dc6b87bbeb699167cb698cb0a0
  | 5, 3 => 0xfd56f706fb64177ff6b5ee52f6b0ee45f3af9f79f39f1fb1ed100918eaf2ea2ae7f854fde6b85090e69a2a6de527d0e8e4fac21be31b1cf0e20e8e02e1d2b6a8e0ff092fe0f9c9aedd503691daf6de1edadc53c4d93a1161d9271e06d8188ba1d7a43119d34f5867d2d7c7e7d21ed165d01ddb6ace9ec887cd5af5c9cbdfaa51cba9a596cb9ab7c8ca2631ebc9bf2571c9476eb9c8b97788c7c6db0ac7a7fedac55bddd0c4b47172c47d16d8c28e538dbd2b66e5bd00a975bcb0b1f1bbf1ed24b9cdf561b98d2d9fb9137e51b8f7874ab75f35cab724f426b4e52fcdb41e1d69b3d29f66b3b99276b3751870b1591820
  | 6, 0 => 0x4370c8e142ab7d4b3e7591563e70bac73d5622633d45a29b3aeb8cb53a9ef4f8396d0f6e385ec8e5378eeb7934c5507734996d143483af6e32ea9a3730d9886e307c8cba3060454f305ed37a2da41d8f2d6c833b2d2ec19c2cc19fda2c72e1272c18e5692b7939922b11d46e2a614730249d61082476f5f6230c595e22e0944b214ab403213b33881f65d2121eda70191c2d5a561c2b97601bc5544f19c45e54170178b315ba0beb159df1fe15862d3b1550288013ccb4d5125ffa721036f8d60fed498e0f0260ba0e5af45c0c807d5d0bbb604907e99a7a06c5ef2406b7b4f006b4a15706a72c5f0620e99a04d990fb0447e24702ba013b029e0a3401ce54f0
  | 6, 1 => 0xa1d413bf9f150c9a9dae82859c1bdd46944c7ddc92cc13e392590b09912c7f73907948c58f97c61e8eece7708d47f3788cda7d408be91fc38a001e73895ee1208902944a8715e09a8114018c7eb9f2877cdff221797807e97738fc9675b96b5373f2fc8a7361c2ea6f89101b6c4a3b786b7825c168cd907767181842670c46a4640fd9c661acb0385f9e7a135f99a3845f5742815f4ab62b5f4421ba5edd3ff35ebcee5f5e63dae35d0e41fb5b7d8c7758f63c65541ee3ac53f08e0653de0391523241d6518fca9750fd74fb501b71054fe008f64ee98b7b4db527d74d0b67864c2eb4744b7aca9c4a25c1144a002b7b48d48d6a476d62594638bc0343b74938
  | 6, 2 => 0xfab971d8e7ec2142e7330584e7066a39df9b2bafddc13115dc3b20a1d9518d6cd63311b0d57ca830d579ca03d0b1d339ce10085dc6d05b76c3c051f7c1a9de74c0b515ecbf67a6ecbea01344be541c7bbe255e50bb2aee5ab5dae5b8b1cc0413b15e0708a5a38837a5240f61a4a5e337a20afa29
  | 7, 0 => 0xff8168a2ebb17d13b5f0be629113e5437a230fa4771306257407ca1a43cbfcf30f0260ba
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x1407100800083008040004980402000480c201000000608080006028804006401840200344022010018a061008000000000400000182040000000002002086010095490300c04004218040200244c02014290860180d10c9030c05224818060251140c03010b12260180d1091300c04006000c403510080e3010b18003180800c00288052a2818060200000c01026000c05180858c0028c0400091804020000000000
  | 1 => 0x4688080000100404000009a202000000e101000006088080000104404000010a2020000002101000000308080085210804008211a402000404d201000040710080085300804000001420200304c02010000060080800c00388040062018402000144020100018031008010c204804004818040200140c0201000a260100800c90308040002980402000180e2010019246100800d00088040005004402000300a201
  | 2 => 0x13040400001082020000080101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x83400c02105840c1800a0c2400808002070818284040c0820000080
  | 4, 1 => 0x4003001e000000800003043820310000000c040000e100040808083
  | 4, 2 => 0x103000e4c906221000000100020c40181
  | 5, 0 => 0x2011200b000000e1b34643182e003002a5809502000140c24486
  | 5, 1 => 0x204000008740044600b220084a8040500163e188110c5031e3a00004
  | 5, 2 => 0x4e180984c1000902012800c003000018024080000100000800000486
  | 5, 3 => 0x5200b0400a949428004803444a000001404000000002840280001000
  | 5, 4 => 0xc178008100805c2408012050094e0048608b40140000f9c58ac000
  | 5, 5 => 0x805680022409400004a05ab80140200006622403102002320c01884
  | 5, 6 => 0xca4cb0005191b4e013800c94d950cc8201680030900a00000068833
  | 5, 7 => 0x8d8094124578950540803e19ab2286820000100045c10b30
  | 6, 0 => 0x2c01e9b0001db12cf003b00e40003659d005e6c00000e401b70c5b9b
  | 6, 1 => 0x7851f386f0603800ddc006ee0d965ee0a145ee0b3f00e402f00f8d94
  | 6, 2 => 0x82c400062f203c2858a2f2c000002ce00312850a316ef003100bde1b
  | 6, 3 => 0x28000146201f946e0189b5ec4a310051e00006c0142800a2f0108031
  | 6, 4 => 0x146ebd7b16e000142cc4a166edd8b76e6cb002cbca006ebcb1b
  | 7, 0 => 0x162c58b162c58b16
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_26 roots_26 4 s ws hint
  | 1 => checkCutEntry dom_51 roots_51 7 s ws hint
  | 2 => checkCutEntry dom_43 roots_43 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 7 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_59 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_26 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_59 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)]]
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
private theorem z4_48 : ∀ i, 48 ≤ i → i < 64 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_64 : ∀ i, 64 ≤ i → i < 80 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_80 : ∀ i, 80 ≤ i → i < 96 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_96 : ∀ i, 96 ≤ i → i < 112 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_112 : ∀ i, 112 ≤ i → i < 126 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 14 112 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 126 → Z 4 i = true := (range_split (range_split (range_split z4_0 z4_16) (range_split z4_32 z4_48)) (range_split (range_split z4_64 z4_80) (range_split z4_96 z4_112)))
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
private theorem z5_224 : ∀ i, 224 ≤ i → i < 237 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 13 224 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 237 → Z 5 i = true := (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96))) (range_split (range_split (range_split z5_112 z5_128) (range_split z5_144 z5_160)) (range_split (range_split z5_176 z5_192) (range_split z5_208 z5_224))))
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
private theorem z6_112 : ∀ i, 112 ≤ i → i < 126 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 14 112 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 126 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 17 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 17 → Z 7 i = true := (range_split z7_0 z7_16)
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

namespace S_62
def pairsG : List (Nat × Nat) := [(0, 4), (0, 8), (2, 6), (2, 10), (2, 18), (38, 6), (24, 8), (46, 14), (16, 18), (16, 20), (54, 22), (24, 26), (24, 28), (62, 30), (32, 36), (32, 40), (34, 42), (34, 50), (38, 36), (56, 40), (46, 42), (46, 44), (48, 50), (48, 52), (54, 50), (54, 52), (56, 58), (56, 60), (62, 58), (62, 60)]
def r1sG : List Nat := [0, 0, 2, 2, 2, 38, 24, 46, 16, 16, 54, 24, 24, 62, 32, 32, 34, 34, 38, 56, 46, 46, 48, 48, 54, 54, 56, 56, 62, 62]
def r2sG : List Nat := [4, 8, 6, 10, 18, 6, 8, 14, 18, 20, 22, 26, 28, 30, 36, 40, 42, 50, 36, 40, 42, 44, 50, 52, 50, 52, 58, 60, 58, 60]
def mpG : Nat := 0x3fffffff
def pool6G : List Nat := [68437049345028]
def xsM : List Nat := roots_62.map (· &&& dom_62)
def goalM : Nat := goal_62 &&& dom_62
def NN : Nat → Nat
  | 3 => 2
  | 4 => 34
  | 5 => 476
  | 6 => 332
  | 7 => 31
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb3b9f1917c8f47b8
  | 4, 0 => 0xfbc7d744f7586c8ce547489bda860828d0c7c323ce5b486fbfde3ec0bb905473b6bc109bb50537f8b4b48b9db0e3cabaa8bb1664a5e40d77a1891dc3942e18986a3882a861e2da9a60b1c2155cd22358454d747e432bd6903df3aa0e3a5e68b538a73cdd30bf4108307aa66f2def6860215fc3371872d9de14516ca0119a90c5117ffd850fc43a42
  | 5, 0 => 0x1e6d2ad91d2bad621c2ba19d1c25bd071c08f5e21bd7c32c1b60efb81b30dc58190a402418f8b75e18e1198a18044fc917e873b517e788a417b655ee170f6f1a15cc2146158b223d1580eb5614ee2fe414edd5b714d47df21496122a14641e331404bb70139cdf0a1318cb02127bb169117fa3d50ef75dc40ef004990e5a442b0e311d910d3877bc0cffd4420c9190e80c2b52250c1a55ad0c18cef30bd6429b0bcf84d70baea65f0b9b72f30a29d0af09635384091cbe24091b452108a6e86507f1b140078d392106d541f1069777f8062819c2057b8d7c050115b804d4737d045981d5038ba2ac036170840333cd4f02d9d03402b3d4b30248fe220242405e
  | 5, 1 => 0x3de2994b3db166953d8dad733d675f533d35c17a3cb158343caf168b3bda1abf3bd194503b8c9aa93b3f09fb3b0dd74539b9924a39b333f439885f943967180237c792c537a8edf73666da2535eac7a0359d0d1e345554d2340b4d90324edf1b321388a831c95a6231b1c582318fcbef316304a6310c44d930d5e61330c27453300ad86e2fb6f4782f2f60832f121b252ef396962eca552c2e55158d2e0fcb1b2dd2b8ff2c6e8bd52ab13b7c2a685aec2a1beedf291c2a4a2907955328442205282dc812274b7c3026b8f1db268fce3e2687bf25255adc7524e628152322bd062297849d226651e7223c2a7a21c443822117a9082034be7f1fa7816c1eb82cc0
  | 5, 2 => 0x620733da6195853e6125490b6039a9e55fa110e65f12a5db5ebf8a145d8191e85d753edb5d3a2cd05ce287be5cbb2ffb5c1504745be37f315b12dbeb5a7316ec5a3862225a1406c759cf6c2e58954df658641b405815664757f3973656f16ead55dd46d855aae9f954df598f5423226853a34aa85372ca8a52f639ce5285f51252598077513e0fcf505d26e04feb77d74fdd750c4f08097d4de0b6f34d811bba4d553e544d19b80a4cfad8264c7b8e0b4ae1989b4a70dfc049f6028649c4cfd0496241f9495fae7c48fb79c848b25dcc472197ba467a3e5d444b92d341b1e79640b2d4184068be0d3f7531833f6de0e93f37539c3f0b3da73e88ad143e7040ab
  | 5, 3 => 0x871587e986e4553386801bf886052683858dc3fc85407ee48531e56884292f4383706a15821f8da2819668d980994f48801a738e7ed724ff7ed585a17e3bf27b7c7fee267c77e20a7c6ddea27b8748517b84c3747b56159b7b53366d7a36a44879b910d279451efa77e3e08c7780f163773a422f7731c92f772167a575dd766975a263f1750222c0745a7283738bf6827380423272f2a9ad7297ec7a725da67f724419e371fa03d8709b1c94708851866f98f40b6eea51f56e6e028b6e405c566e3ccfd56cb2fdf46c8a600a6c148a4b6b2d7a706ac8e4b76a1eef1869c6ee5e6995bba8689fea54684eeed66801e8186556dc7d64f683d66414881162c56240
  | 5, 4 => 0xa8376dffa830b03ba6d151d9a620474da59066cda4de4eb0a4c6dee2a4b8f205a4946d0da487bf4fa3610788a304c2b8a2c3edefa128e819a08bce809fc29be89ee723fd9eacabe19e7b792b9d8772069d80b4429cd9cd6e9cd978ea9bf6e2e59b4894d39b168fdd9ac5b6bf9a894a8699c4c6fa99b834e199b75aea998628349917a842977833f1971d7e7796f11b5d95edb3b795bc8101951f676895129fef93f7d3a593a9ad0a927423bb91718d9b9161057191405ae5900d60718fdc2dbb8f362cbe8f0838e88e67ac498e3a2d7a8dfad7498d9efaf68d76706f8c606f3e8b6da9498a5769638a2693c18a1c689187ed768b87e4492287bb2288871d3591
  | 5, 5 => 0xccd4134acccb5dc5cb9490fccacaea17caabccdfc9f0259cc910f1cac7eddfbdc7d06a8cc7cd29c1c5ceb85ec5aff6d5c5891970c4c41da7c4971d09c46aab2ec3abbc83c167ac32c0ef33cec075afcbc00db739bfb5a480bed2916abea9c8f6be433de0bdf76de4bdc63b2ebcd17b84bb36d92ebaf97802bae035c9b9e4e823b9021cedb8d0ea37b8b00e46b86a2146b79a767ab793b8b6b7012e61b6ec4358b560bfdeb448b408b43381eeb36d3c1db3662a52b300ffddb18cae65b1165910af25a463ae93c740ae62948aae4c185badff246dad73e9e8ac6df98dac513268ac40ea59ab7918deaa1912f9a9e7e043a97155c4a940230ea91b3d5ca87ab0bd
  | 5, 6 => 0xf091e318efe94d6cefb8f787ef57a0fcef0a9841ee3b2796edc50b49edb12dfdec5d40faebd2c93deb5b1871ea467d61e9a6cd2ae99f968de970d44ce7880092e7033ddae6f205a9e6572deae57b98a8e54f670ee498c18ce3c001d0e3b3f5d4e275f99be244c6e5e20e9909e1dac717df48019addc95840dc078f9ddc032654dba731f1db6aa935db004b1dda76c0afda458df9da43c4afda0f3190d97c4b05d96a3587d94b184fd943b64ed91d3529d8e8b522d84d829ed7a5a397d7117229d625d375d5f2fa38d44c2001d3cfd4f5d36f4d99d31bba89d27d25bad2377178d19ef803d15793a4cfff5209cfef068ccf93c8b6ce5bb87ccdde8943cdad568d
  | 5, 7 => 0xff34a6efff328e7bff312e88fe8898dcfdf6ec6cfd7b0a3dfd57097dfd25d6c7fd05c475fcb67cdefc50796dfbf97036fb7861bafb781dc9fb2b10e0fad136f5fa7bf9b1fa5119bff9d42c0bf9c9c9aaf7a53a05f5ba3665f4f6795af3c9c504f383ccc7f3293865f115450bf0e41255
  | 6, 0 => 0x35eac7a03583ffcd345db57f33f562683330c95131c95a623040c6202f0cd1ad2e1ebf902deafb612c150bc32be3d90d2bcc839029fd525229e206dc29186e5427dd5e9b2687bf2525a53f2c24708675226651e7224219ad218ad9fc2078518b1f7c0f2b1e20ac6f1ced9e7d1bd7c32c1b5608241a6ed0471a6a0aca1a38d81419b565d91964e3411836b0d818057e2217b655ee16cb00951543760312a1467010e18bce10dcc65110c692c60fcbd32f0f9f7bc20f0569e00ea96c5f0d675c530cca49c00ba50fe50b9e52210b5e997d0b281df30b1203990ad405f2096632b208d9e42a06c62254064671b605ae739b033d054703303dce022c27f101faf53b
  | 6, 1 => 0x5f63ea145dd695665cb7dc245a55580959fb86ad586bdc5858641b40582b078f581a250b55f2e82055d6a59b5520dbb95399368752d2492150936bee4fca9d954e0866dc4d54d3a94ce1e6e64cdf4d914c93db9b4c8498174bd84eaf4ad47ae34ab7b3be4a8681084a7d49104a70dfc04a5d770a4a4c78a849c4cfd04979593248e9f6c24854183d482ccf6f4822e5874806637247fdffd5473ad30845cf3fe945631431445e367d4453100342a4d7b041c788de41add2ab412a6f453f7531833f2ed2b23f1144463ee011903ea55e613e429b763db166953c605f043c2f2c4e3be735983b0dd745389af75a38289a4e3752368f36fc7e4e36c831cd364db460
  | 6, 2 => 0x93787a549373b4d792ac877d91405ae590f2090c904b06e98fe1e1618fdc2dbb8f4fdf338f3546e78f166cc68e525c5e8e4fcec28d99ad0a8d694dd08b32a04a8b03fdee8ac78e468a2693c18a016f8989f5610b8978f7f08973a603888f6ed78605268385d4c82285d3f3cd84de9fd18176b97580994f487f8396a97f573f3c7d543a757d2307bf7d1800dc7c77e20a7c4ebb707b62296b7b56159b7b4d420b7b35d1fe7a48f00477357cb2767de5ce74685c7d73c6f5fc73aa5780725c7890709df2ce6e83bc4f6e2155f26db4f8616cf0a1556c148a4b6ac1f46b6a90c1b56995bba868cf34176787a0be67852a306603dc4a650554026304fc68615a996c
  | 6, 3 => 0xb89ae6efb88e7d9fb81aee53b6cffbabb6cb362eb497dc3cb378d4a3b28a5633b26930b2b0f3a845afb786ceadf05bd0ad7f675fad54f17bad39bea2ac1fffb2ac1b3a35abab4b52ab745361aafdbb94aa01f449a9f7b89ea9ef322fa9e7e043a9ad1fc7a962e3a7a95ca7daa92b7524a7750058a76663cca6b441c8a503cea2a3a24136a292d48aa24432fda2232a1fa1bc92ada16944b89fcf63619f91547c9ec973069eacabe19e9a73329e8d53559e7b792b9dd49b8c9dd492579d54de909cef1a329c39cbf69c0957f79c0899409ac66fc39a8c29b49a82d3de99ffdb2c98b6ee84979522159739c829964b65f195bc8101951f67689409aec993dd575c
  | 6, 4 => 0xf67be79df65de482f55cbd12f53325c8f501f312f4d5c5ecf49db9d7f4116b4ff35ba9cbf18e07f4f124f1daf115197ff0e41255eff19a92eece31a2eea04230ead57825ea4e3e79e7de3c41e718df22e3fe4f6be244c6e5e1a99461e12916b5df9bec01df8881bcdeb8ba73ddb691eadd789f2ddc8f015fdc5800a5dc4a21ccdb726faad94b184fd86d9421d7c1ea25d6aa553ed62c6ff9d4191629d3df5d00d2ee1009d153ccfdd0c273b1d024d1b9cc39fa8bcb9f2fc7ca3b9792ca011d10c8a4289ec7e2cb09c7c68884c79a7315c6330426c62e3ea9c492eaf1c3fae4b7c3c15dcbc2bf5e32c2834ed7bf16e425bc3c5b91bc2edca7bb3a59e8b9d3aa78
  | 6, 5 => 0xfe83d35ffe2afe50fdf9cb9afdf6ec6cfd9eafc8fd38dddbfd25d6c7fc854a28fbc51578fa7f51c0f89ee378f70f6671
  | 7, 0 => 0xfdf9cb9afd6d7d12f9219bcdef945754e96adfead1229a47c872f5e8b9f5ec8eb88e7d9fb0c2758fa92b7524a4e5cfaca21300479e7b792b9c08994089f5610b85d3f3cd7d2307bf5f32b75e4a8681084a759e843ee011902957f7c71a3d9d911a38d81418057e220cca49c00c99170a033d054702274ca801faf53b
  | 8, 0 => 0xc99170a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaa00000000aaab5401540154015402222222222222222505050505050505088888a8088888a8155555554000000028282aa828282aa84444404044444040
  | 0, 1 => 0xa0a00a0aa0a00a0b5555540155555402aaa80002aaa800044444444040404040000aaaa0000aaab555555415555554222222a2a22222a28000050500000505
  | 0, 2 => 0xaa00aa00aa00aa44444445454545462222222020200000505050505050505222220202222202000001400000014000002a8000002a805050505000000000
  | 0, 3 => 0x2222222222222223555541415555414282aa82a80028002d050555500000505888822228888222351514141515141420202020000000000505000005050000
  | 0, 4 => 0xa0a0aaaaa0a0aaab0505050505050506aa82aa82aa82aa80505050005050500a0a0a0aaa0a0a0ab11111110000000008888000088880005050505010101010
  | 0, 5 => 0x888800008888000000000001555555560202020202020200101010101010101a2a2a2a2a2a2a2a35151515151515152aa22a802aa22a804444444411111111
  | 0, 6 => 0x22222a2a22222a2b5554000111100000280028002800280555555551111111122222222aaaaaaaa0000000155415542aaaaaaa80808080d555444455550000
  | 0, 7 => 0x22222222000000011111111111100002aaaaaaa820202025544000055440000aa88aa88aa88aa891101110111011102aaaa828000000005555555505050505
  | 0, 8 => 0xaa88aa880000000155114101551141028280000282800005555545455555454aaaa8080aaaa808155551111555511122222200222222000000000055555050
  | 0, 9 => 0x222222222222aaab5554000000000000000000000002aaad550550055505500a8a8a8a8000000015555555440404042a82aa802a82aa805555000555550005
  | 0, 10 => 0xaaaaaa88aaaaaa8800000001111111122222220222222200000000050505050000a000a000a000b5540000155400002aaaaaaa828280005554555055545550
  | 0, 11 => 0xaaaaaa00aa00aa015555555555540002aaaa8282aaa80005555444400000000aaaaaaaa00000a0b55555540000000022222222222222001010101010101010
  | 0, 12 => 0xa00aa000a00aa0001111000011112aaa2aaa2aaa2aaa5050555500005555aaaaaaaa000022220000444400004444000002a8000002ad555554055555540
  | 0, 13 => 0xaaaaaaaa000a000b5554404155544042aaaaaaaa22222220505050555555555aaaaaaaaaaaaaa015555540000000000000002a802a802a8000000500000005
  | 0, 14 => 0xaaa00000aaa155415541540154000000a8a80000a8ad555555550505050aaaaaa88000000000000000155551112aaa82802aaa82800000000011111111
  | 0, 15 => 0xaa20aa20aa20aa215554004555540046aaa00002aaa00005550555000000000002200aa002200aa10101011111111128a8a8a8888888888015001500150015
  | 1, 0 => 0xa000a00aa00aa0000000155115512aaaaaa82aaaaa804444404000000000aaaaaaaa002200235445540154455402a2a00002a2a00005554505055545050
  | 1, 1 => 0x22222222222200015555555511100002828280028282800554455405544554088888080888800011111111111110102a802aa82a802aa85555444055554440
  | 1, 2 => 0xaa880000aa880000141400015556aa02aa02aa02aa05500550055555500aaaaaaaa22220001111111111111555400000002a2a2a2a5555111155551111
  | 1, 3 => 0xa0a00000a0a15555555555115512222222222002200555555555500550000000000aaaa00015445544554455446aaaaaaaaa2a2a2a5151515100000000
  | 1, 4 => 0xaaaaaaaaaaaaa0a15555111111111110008800880088008d555555555505550080808080808080951515151111111100000000002a802ad454444454544444
  | 1, 5 => 0x1555400000002aa22aa22a802a805555555555554444
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2040330201003
  | 4, 0, 0 => 0xd061a1940615141840d0c14174020e040940d06041640d0615144020a041340204001240204001140110050b402060f0540e0d040c406040c0b4020a04094020105084070604054
  | 4, 0, 1 => 0x20d062640d06161440d25201f4021e05244021e230540e04222141e06201f40e0d0c1440d0110054060c140b40d040c174021e010540d1d04054061c04054020e041340206041b4
  | 4, 0, 2 => 0xd0604284252710054
  | 5, 0, 0 => 0x2252704055060405330b50e0d2a042250d25040532502060514085310d0604055020d0514115023006042f50a0d04052e5020d062d2c50e0410050b50d062b04225020e041f215062a04220b50d2904052251e040522175
  | 5, 0, 1 => 0x23c06041f5020e1e041f5020d3b043a50e1e3904055380d061f145020d06043750d3606042250d2904100551e0410051750e0d0405335340d041f17502270405175340d25041f5020514350b5020d0604135340d0605145
  | 5, 0, 2 => 0x20a1e45055060405082e5020d3b044150d06042f195024406040050e0d0422415020e43040550d0405112e5024206044151e060405405020e0d043e50e0d04221f5340d06043f50206043e0b53d0d06051450604221f0b5
  | 5, 0, 3 => 0x24905141850e0d052214502480d04055020e0d2a2d50e0d04101f5020e0d041f5473c06040550e390d04055060522140b502460604055023c060514502062a2d0b5020e1e051450604101f0b50206041f0b5390604050b5
  | 5, 0, 4 => 0x20d4c041f50e1e04052e50e0d1005145064b04050b5020e0d0514502041f170b5470604050b50225041f0b5061005140b5020605140b50d060405405020d1f143551e3906041f50d0604331f51e062a100554a0d06041f5
  | 5, 0, 5 => 0x20514170b5390d06041f50d040517545021e0405535020a5204055510d0605145020d5004055020a1e04005022505140b5021e061f1450e0d4b04055020d06044f54e0604054d5024306041f50e0d47040553c0604052e5
  | 5, 0, 6 => 0xe425c04055000d060c1445b0604050850e0d04052e5020645050850d0405225350e300405225020d063e1450a5a1e040550604050b2e50d06221f145020e0d04595020d062b58502570d044151e060405565020e0d04555
  | 5, 0, 7 => 0xd041005535020d04055350d4706041f5020e30040552504050b2e502040518175020a0d04005025f0d041f51e06041f2e55e4e06043e50d06101f145020d061f1455d0410051750d252a10055025d04051751e0604222f5
  | 5, 0, 8 => 0xd061a10055060405190b5020e0514185020d1f141750d0604050c5020d251f1455e4e06041f50d06043e2e50a5a0d040550a1e04052250d0604055650405170b2e50d064b041f502060409085020104050b502600d04055
  | 5, 0, 9 => 0x20d04056755106051418502040511665020d65043a5066404100550a0d0405225020604000850e0d0405195630d06040550d0405175650206042f625024204056150d2504055650d06041f2e50a1e0410055020a1e04055
  | 5, 0, 10 => 0x6d0d0422175021e0405125021e04051150a0d0410055020a0d040550d041f172e50604056c0b5380604050b50d25041f2e50d04222f1755c0d04051756b6a0d04055020d04056950d2504222f5021e04056850204050b615
  | 5, 0, 11 => 0xd0604191f5020d04056850242062f14506040522085020e1e040050d04052211502710d0514502061f14185341e06040550d0604227056f0d0604055026e06041f50e0d04056c5021e06451f5380e0d040550d060422215
  | 5, 0, 12 => 0x27604050b502060405755020405350b5340d0604055020d041f615740610050b5020604000b506041005085020604050850d0410051156f0d2504055730e0d040550d06040572502062705085024206040050d0514172e5
  | 5, 0, 13 => 0xd0679041f502250405085020d040578502041f0b1151e3906040053c060405225020d04057753d0d06040555a0e0d040550e1e04052250d06041f6c54206042f2e5380d06041f5740e0d10055760410050b5020e0d04005
  | 5, 0, 14 => 0x3c060410055060405220b5020a44040550e1e041005502430604005020e1e04055340e0d041f5027d2504055340d04051750d7c0405535020d04057b5340d2504055020405170853406041f0b50d0604057a5020d0514615
  | 5, 0, 15 => 0xd7604101f5020d76041f51e0604221f5060410050b5020e04056250d0405612e5020d041f35502800604055740d06101f5390d0604005020d7f041f50e0d0405225027e0604055021e0600145024229040550205140b115
  | 5, 1, 0 => 0x20d82041f5020e42041f5020627041f51e0604002e56f0d040553504050b112e5020d06001450d06043e2250d068104225020d05142450e0d0410055040522170b5380d0514175250405220b502253c04055021e06043e5
  | 5, 1, 1 => 0x20627051450d0604224150d2a04221751e0604008450d0604103e5020d06043e50d0604221f5020e041f0b50a0d7c04055041005170b5830d0604055250410050b5020e4204415022504050b51e0604101f5021e06041f5
  | 5, 1, 2 => 0xe0d04055450d0604101f5020d06041f5020d29041f5021e041f1751e3904051750d0604002e50d040533175021e25041f5000d06040c40604050b545340d061f1450d060405865020e4205145850d041005502850d04055
  | 5, 1, 3 => 0x20d2905145021e0514175028904050b5028806040550d06040084502430405175021e06045550d0410058750d061a04225020d0405875020d043e175340d06042250d04221f175020d25043e50d2504221f5020e05140b5
  | 5, 1, 4 => 0xe04050b2e50d0604108b5020d06048b5021e0645005020e44040550d052214175020d2a2d1750d04101f175021e06048a5390d04051750d2504101f5020d25041f50e5d0410055020e5d040550e4204052e5062704052e5
  | 5, 1, 5 => 0x855d041005502855d040550604050b565020e0d1f1450d2904052e51e0405172e50d100514175020405530b5020a040508502061f140b5020d06045950d06041f545020d0604555020a0d8d05502882504055021e8c04005
  | 5, 1, 6 => 0x6041f0b2e57c0604050b50206041f1855c0604050b55e4e0405175020d8c04005020d2504555020d06048f58e0d06042255d0604101f5025d06041f50e0d0405565420604222f50d4b0405175020d06048a5020d061a2d5
  | 5, 1, 7 => 0x257c04050b5021e8c04055020a42040555b1e0604055021e04056156d0e0d0422502604304055020d06049250d0604059150e0d041f2e56d0604220b5020405081250e0d7c04055420604102f50e5c0d0405502900604215
  | 5, 1, 8 => 0xd0604201f5020e1e8d0550d9404052e5930d06041f5021e06040950d06042f3350e0d05142e50242042f175020a04050b50d06041f565024225042f50d040522615020d041f5350605140b2e55d0604108b5025d06048b5
  | 5, 1, 9 => 0x20a1e041f5020d8c040550a1e39040550604100596502060405965020d05145350d7c06041f50d0410056155b0d0604055020d0405615020514181755c0d06041f51e0604220050405220b115021e4505175029504050b5
  | 5, 1, 10 => 0xd061f142e5020e0405085020a1e051450d257c041f5340604050b50d06222f1450d0679040550d06050c1451e060410005021e0604005020d06040950410050b115020d23040550d0405191750d060514565024306042f5
  | 5, 1, 11 => 0x20a1e04555021e0400175020d95041f5341e06041f5020604059750d0604222c5020d0405245021e25040050d04056c1750204050b775380d0405175020a0d041f50d0405532e50a390d04055340e0d040550d060422005
  | 5, 1, 12 => 0x300604222f50206041f0850d06040532539060405085021e0604135020d041f1150e0405220b50d0698041f5380e0d051450a1e04052e5020a0d051450e420405225380605140b5062704052250d060410005020d0604005
  | 5, 1, 13 => 0x425c06042f5740d1005175020a0d04555020d0400175340d06041f5021e06043750e420410055020e4204055021e290405506270410055020d2504005020d4905145
  | 6, 0, 0 => 0xd06041005500020d290405500021e0405175020d6506040560d250604052e6020d04052f176020d25520405600021e2504055020d2504052f6020d0410051765e020d06043e699020d0604056000d06040522500020e04050b56d0d0604100566d020d0604056
  | 6, 0, 1 => 0x5e020d0605146020e420d04056000d25041005500020d2504055000206041f0b5020d65250405602420604050b6020d060405706000d0405221751e0d060405226020d06040566674020d04051766d020d04051765e020d06041f6000d2504052256d020d2504056
  | 6, 0, 2 => 0x21e0d040517600020e0d05145021e0d2504056020d06040562600020605140b5020e0d04052e6000d060405545020d060405616020d9a06041f6020604050b2e6020a0e0d0405600020e0d041f502900d06041f6000d0410051751e0d060410056021e0d0604056
  | 6, 0, 3 => 0xe0d04052e50d062a0405226020d0604222f6020d06041f0b602060405140b6000604050b2e5021e062a0405600020604051859c020e0d0405602420d06041f6005d06041005500025d0604055020d0604055669c020604050b60d0604052e9b65e0d0604052e6
  | 6, 0, 4 => 0x9e020d06040560d062a0410056020d062a04056020d0605140b602441e060405600020d04055350d76060410056020d760604056021e0604051f600020d061f14502420d0605146023b3c0604056020e0d0405146020d04052d176020d06041f2e6020d0604059d6
  | 6, 0, 5 => 0x20604050b9f65d0d060410056000d7c0604055025d0d0604056000d0604222f5420d0604052e6005c0d0604055020e0d3b040566b020d0604056020d0604053a6020e4206040569c020d06041f6020d0604053e6023b0604050b60d060405221f6000d060405565
  | 6, 0, 6 => 0xd0604050b2e69c020d060514602440d0604056020d060405416006d0d0604225020d2a0405176020d06041f146020d062a052d60d060410051f6020d0604051f6020d062b041f6000d06041f2e5020e0604050b6020d252a0405600020a1e04055020d06a004056
  | 6, 0, 7 => 0xd2506041005600020d95040559c0d0604052e6020d3b06041f6020d061a0405634020d060405600020a0d04055020d04051f176020d4e0405176020d2504051f60d25060405226000d0605142e5000d257c04055020d290604056021e250604056020d2504053a6
  | 6, 0, 8 => 0x2420604052f65e021e0604056020d06042f2d6020e0d0605146020e0d040522600340d06040550d06a20410056020d06a204056000206040508502060405220b6020d060405a160d3b470604056020a1e0d04056020d3b0605146020e0d06041f602570e0d04056
  | 6, 0, 9 => 0x5e0d0604100565e020d06040560e0d0604052e600060405220b500023c060405574020604050b600020e1e04055020d0604451f66d020604050b600380d0605145021e060405086020e0d04100560d3b0604052e65e0d0604052268e020d060405602060410050b6
  | 6, 0, 10 => 0x20d0604101f65e020d0405176000e0d0410055020604050b66600020e0d04055000d062a0422502900d06040565e020d250405600060410050b5020d06040508600020604050b5020d060405536020d0604221f6000e0d040522574020e0d040566d020e0d04056
  | 6, 0, 11 => 0x20405170b5021e0604050b6420d06040522600022504050b5020a1e0604056020d25040553600020d051435500021e06041f5020d06042f1f6001e390604055a4020d0604056000d060405335021e060405006020d9a0604056021e420604056020d060514a36
  | 6, 0, 12 => 0x20d060405006420d060410056020d060405a5602420d06040560d257c060405600021e0605145a4020d2504056020d06052f1460d060405220b6020e1e0d04056000243060405500020d4c0405500020d06043e5000d0604221f574020d06041f66d020d06041f6
  | 6, 0, 13 => 0x20d0604052c6020604052d0b60d060410050b69c021e0604056020d06041f216a8020d0604056000d060522145020a0d060405600020d062a2d5000d0604101f5a7021e06040566d020d060514600020d06041f5020e0d040561600390d060405502a60d0604056
  | 6, 0, 14 => 0x21e0d06041f6000d4706040551e390d0604056020a0d2504056340d0604051f600025f0d04055001e0604052e500020d25041f502420d04051760d0604052f2e6000d06100514500020d060514502420d25040569c0d060405226020e0d04052d6020d950604056
  | 6, 0, 15 => 0x20d062b04056000d0604052e502062a04050b600020d0514175021e0d060514600020d250514502430d0604056020d0405172e6005e4e06040559c0d060410056020d0405170b66d0d0604052e6020d2504050b6000d064b04055a7020d060405600020d041f175
  | 6, 1, 0 => 0xd3b060410056020e0d04051f60e0d060405226020d040514176000d0405172e51e0d0604052e600024206042f5000d2504052e5020604051f0b66b020e0d04056020e1e06040560d3b060405226020e0d2a040569c020d2504056020d06042d1f6021e3b0604056
  | 6, 1, 1 => 0x20d062a0514600020d040561502250604050b60d0604052e566425c0d06040560da9060405226020d06041f586020d253b04056300d0604052260e0d060410056020d062a041f6000d060405195020e6a0d040560002060514185020e0d040541600021e0645055
  | 6, 1, 2 => 0xd062a04052e634020d06041f6020d060514186020d06051f14602570d060405600021e0604005000204050b115020604050baa60d062a4b04056020da90604056000d0604056c500380d0604055020d4c0604056020e0d2504056020d4e06041f602300d0604056
  | 6, 1, 3 => 0xd0604051f2e65e020604050b6020e0d048d056000d76041005500020d7604055020d0604054d6001e0604052250d060405222f66d021e060405600740d0610055025f0d0604056020d2506041f600020d0604005020d06041f3f6021e0604052f6020d060405a36
  | 6, 1, 4 => 0x21e0d0604006001e06041005500021e060405500340d06041f50d060410052f6020d04052217600020e42040550002062704055020d2506051465e020e0d040566d0d060405226020d044505176
  | 7, 0, 0 => 0x20e0d0405500020604050b55e020d0604056020d250604056020d0604051f6020d4e0604056020d062a04056020d0604052d600020d0405175021e0d060405600020d2504055000d06041005500020d0604055000d06040522574020d06040566d020d0604056
  | 7, 0, 1 => 0x21e0604055020d0604052f6020d060410056020d060405226020d060445056020e0d0604056020d3b0604056020d060405146000d0604052e59c020d060405600020d0605145020d0604052e6020d0604050b600020d06041f502420d0604056
  | 8, 0, 0 => 0x20d0604055
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 28
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 52
  | 8 => 44
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 63 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff20907fc3838c0ccdc92f333424a0ccd09283fffe4a0ccd0928333424a0
  | 0, 1 => 0xcc0f907fff83fc0ff20fd0333724bc00df02ffffc3fe0ccdf92fc003c01f
  | 0, 2 => 0xf1f1cfccc8db43ccdc9280ccbdb5f33206d00000000000c0020333424a0
  | 0, 3 => 0x33236d0fffc3fe0cfdf9eff337e4bfcc03900f33424a0ccd09280cc81b40
  | 0, 4 => 0xccdf92ffffcffe3fcf0f380cc81b40ccdf92ff33724a033206d0333424a0
  | 0, 5 => 0xcc0090000001b5fccd09280cc8db43fff3ff8f33724bcfce0f3033373fe3
  | 0, 6 => 0x332f6d7ffc8240030206103fffffe333236d7c0001840ffffff8ffff3fe0
  | 0, 7 => 0x3323000333724a0ffff92f3f083c40fcfcf3f333424a0fff09283fffffff
  | 0, 8 => 0xfcfc9283f3c3ce0cc009003fff3ffcfff0ff83fff3ffcccc092000001b40
  | 0, 9 => 0x33236d7ffc824000000007ff383cc0ccdc9283fffe4a0f3e0ef03fcbff5f
  | 0, 10 => 0xfffcfff0000001cccd092800000000030f0c7ff083c40ffffff83f3c3ce0
  | 0, 11 => 0xffe0f303fffffe0fff0ff83fff24a0ffff92ffffc24a0ccdc92800000000
  | 0, 12 => 0x31f0cfc03700bcfcfcf3f3337e4bfffff928c000c003001f00ffffc3fe0
  | 0, 13 => 0xffff9efffc83f40ffff92f0ccbdb5fffffff83ff82480001f0cfc003c01f
  | 0, 14 => 0xd00283f3c3ce0000f007ffffe4a0fffc92800001b5cff20fd000001b43
  | 0, 15 => 0xf0e0e303fc8ff43fc20f103f3c24a0031f0cfc003001cfff3ff8c0c3c31f
  | 1, 0 => 0x30f0c7c000185cfff0ff8333424a0ffff9e8fcf83bc0cc009003f3c3ce0
  | 1, 1 => 0x33236d03fffe4a0ccc09203f3c3ce0ccd0928333724a0f0f0e383ffc3fe0
  | 1, 2 => 0xdc02f0003c01ffcf0f383c383bc0ffffff8333724bf00000073fc8ff43
  | 1, 3 => 0xd00283ffffcfcccdc9283ffffce000006d03cf8fbc3ffff92f3ffce4a0
  | 1, 4 => 0xffffff83fff24bc03030c0fffffce0000c007333724bc00000c7f33724bc
  | 1, 5 => 0x37c0a0fcfcf383ffffffc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff0803bfc39b8ca554cb6f2aa476a5556eb7fbfffc000aaf7dbbd5422db4
  | 0, 1 => 0xaa66d92bffbbfdaff08fc41553091800f703bffffffff556eb7f8019804a
  | 0, 2 => 0xf191cd6aacf6e7554c244155b895aaa914804019804a00e6032aaa44000
  | 0, 3 => 0xaab3490ffe67fb5af990442abdc04a55bbb54ffe67fb5000000015420910
  | 0, 4 => 0xaaf7dbbc008a4e6faf7fbbd55b895aaa91da955530000aa004802aa45201
  | 0, 5 => 0x5508b4400003fff000092900088042aab3db9fff77fbdf5eef7695531243
  | 0, 6 => 0xaaf7492ffc22d105066212bfffd243aab3fffc0003eefffff010bfd33f10
  | 0, 7 => 0xaab300015532d10ffff2463d423d10f5eef7f94112cacff990003fffc95a
  | 0, 8 => 0xf5ee0003d623db4aa00d803ff77fbdff08fed3fd33fbc554cb6600003fb5
  | 0, 9 => 0xaab34bbffc20000000003bfeb9becaffdd0003fffd201f5eee76bfc23f10
  | 0, 10 => 0xffeefff80002dbc554cb6f000036a505080443e803e00ffff2443fffffff
  | 0, 11 => 0xffeee32bfffff10ff99fc43fd30000ffff012bfffc000554cb662aa45201
  | 0, 12 => 0x51904d401100acfffffffeabdc0efffff010c02cc04300110097ffbbffe
  | 0, 13 => 0xffff0443fe67f11ffffb6f155bbfffffffff6bffb800000111cd40000000
  | 0, 14 => 0xf703bfebdf8ca00f7012fffff6a5ffee00000003fbcff6efd680001243
  | 0, 15 => 0xfaf7eb2ffc67f11ff08fc43ebdc0000a1108955532dbcaab3490c3c64311
  | 1, 0 => 0x5081cd40003dfeffffff695420000ffff0807eb9bacaff08fc43fe67fb5
  | 1, 1 => 0xaab34803fffed10aa80da03d7bbdfe5508b4415532db4f0f7e3bffd33fbc
  | 1, 2 => 0xe603b801980eff0e6f3bbc39bfdaffff48015532dff0000fef7feeff53
  | 1, 3 => 0x910297ffffdfe554ca223ffff8ca0000fc43ebdfacbfffffef6aacc000
  | 1, 4 => 0xfffffed7fd32dbc0a110807ffffeef554c2463ff76dbc00001cd7fd33fbc
  | 1, 5 => 0x3dc000f5eee32bfffffbc
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 30 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 30 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 171 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 171 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 171 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 171 then wireAt i else 0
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
  | 4 => 15
  | 5 => 400
  | 6 => 260
  | 7 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xd8528a9ba682f6f59b168fdd8c77446d879cf78c8130397e7183c58f5a1ca89a5102b4103ee56102389b094f37a8edf736f7018824d9ae7a1e5f5a34
  | 5, 0 => 0x2f0cd1ad2e8bc3d12def36912cf741142c8ff2f92c150bc32be3d90d2be21b4d2bc7a5012ae4ba78296a242526eadf2f260b560a25b0bfea24e90188233f3a98233295612287c74a22362d75218ad9fc1f2113fa1cc98f361b2bbb231a8b381a1a6ed0471a3d9d911836b0d818057e221543dc1b148e4f07147de7cb13b4ace2130046f812eb8e8c11904abf11667fbd10fdd68910e18bce10d8c9f710b92e6110668808105256640f8642b40ea96c5f0d8044e90cca49c00c99170a0ba50fe50b9e52210a97b53a09cbfbfb09976568096632b20733be770615be2c058e26080460fb8803f30070033d054703303dce01b1090d017ac107005436fa000a20ef
  | 5, 1 => 0x55ed1f3355d155f655b6a8c75520dbb9547a83a353b36bf75399368752a73a205295a8db51f2f0be504759fb4fc7d2464fac42564f3749f64efb8ecc4c93db9b4b06acce4abed99b49e74f954965a3fa48e2ca98483da96c482ccf6f482203a648066372475d6711473ad30847125c4d468a16b84681904944f9eb1744437154432f2ebe42fc8d47428f1c544240cc8641ef34f24165e13040506d5d3f854d773df4902b3d2b0f413c9441cb3bd747f63a7938c53a66f071398d83ff39392890389b879837e0ff34378172db3750402536152b56351eac3134ef840134e4064533cc264332fafaa632ddc40b325f277031cca9f43095ab772fc57ab32f3e0463
  | 5, 2 => 0x82bd8d07829fc5f68211748781daccbf814295f180719cf37fb310ee7f8b7b1d7f0950ca7d690e7a7c4ebb707bf319a37b5ab44b7b4b188d7ad9ac807a48f00479e1942978d1950978a42ebf789a36b77794965c766569f075f683a574d67566745954d173c6ed0472a262bf7183a06670f76e13708f1a7e703c41496eca3d306e83df5d6d055c316cb72fd36ca920276ba9a4946b3239706af18b0568cfb52868b35237686eb79e67e767896711c9a36519b1426426a18a62e9eb2f62552db561efcf0e616ec170611079bd60ff5c41608d42d16084dc615e07c81c5dd695665bec82db5b3c985d596cacad5896b037588b5cca585aeabc580042b35660c462
  | 5, 3 => 0xa95ca7daa940f96fa92b7524a5f890cca528f4b8a47e3339a4384d59a3d32737a2a62f41a0f759a7a09ba6dba087f5179fcf63619f3174549efaa5bc9ec973069eb5a60b9dd492579d0bffe29cbcaaa79c2916609b586d2e9abd5c6a9aa1adff9a8c29b499bec376976afadf9739c829967c98a7964b65f1956d614394e55f0894123f9293787a54930b478791c583e29194512c91791a67915af394913017f19070b0a2902a2796901314178fe1e1618f3546e78e6c59458e525c5e8dddb6668db9a43b8cef542e8c04313389f5610b89f341f789a164cb8978f7f089216adb88c6ff3887ac1a818689eef68685cf9e85d3f3cd85b5571c84dfeca8837cebef
  | 5, 4 => 0xc721967bc6330426c562ad73c492eaf1c3fae4b7c39ee3ccc37c78a7c3363b2ac2431e04c1858649c1456b82c1414035c13531dec0a50b4dc022e4a4bf8283c6be1d3816bdd597cabd1f545abd0b8149bccf93f1ba6f9529b9749f43b9557d63b94fd1d9b94478c8b9244aadb8c15893b88e7d9fb88dadc1b717b26ab6cffbabb56092a4b55b9947b529a815b4c90ef2b4abb1b5b497dc3cb3e77137b37e3cd0b35a978fb2d798c9b2a62012b26930b2b2559c04b0e5ace5b0c478b4b0476fefafc838eaaed0d5b3ae3b0323ad54f17bac691baeac3f998eac1fffb2abab4b52ab8c1edbab3bca79aa84ff3daa35da1eaa28eb54a9f7b89ea9ef322fa97dcd9e
  | 5, 5 => 0xf7f15e8df7a60d50f63aa683f53325c8f51dbae4f501f312f4e7cfe2f49db9d7f34f8347f21f7692f0f76cd6f02b94a1f006f162effa36c5ef6f93bced988b4aeba5e14feaa59e17ea25218be9b2a30de92639b5e922f902e84dd506e8279e72e7edc4f0e7bec0efe741b66ee693da58e662a7a2e6488472e577588ae4bf2d89e43e024ee3cd3122e2a82566e20ab0fce1a99461df8eeb61deb8ba73dde5ac05ddb691eadb9138d1db309d2bdb023842d9f6e3fcd91ae0edd7d93fa2d7a932b2d70b96dfd69e49e4d60b7d9ed5cb86aad56d8428d024d1b9d0196f03cf375808cf17467acbd0627dcb9f2fc7ca324fc6ca011d10c938923dc8a769ddc8763727
  | 5, 6 => 0xffc7eafcff96b846ff911adeff830b12ff133256fee1ffa0feafc6c3fe2afe50fe037c76fdf9cb9afc854a28fa68f380fa251de4f9f6bf98f9ab0571f95a93c8
  | 6, 0 => 0x41198cc140d4c2e940b3ea864082b7d03ff088943f087e6b3be4ac673bd653143a7cbc8338eb2da834c45edf3484217c3430462c339225152d8b32a72d4f1bbe2c246c5329a42bec29892a7d2957f7c728d6cd9d26d2e27b244abdba22dd9ca420e937f120b8053b209953101ffbe6041f6f4a481e19899d1dec13431ab8ac571a3d9d911943b97d18c456a2186c5dd0175bf37813afef9c1355d8d1133c174a12de553b12ad228512461eb01218b9cb11b6feb8106662df0fda308c0df60a700de22c090d93b3c00d603d620d4f12330c99170a095110c20838bf6e07715fa304ef2b3004e11b64048e02e5040dd715040787cf02587f5e02274ca80043396a
  | 6, 1 => 0x8be7ff488b13676e8a2be4648895658687271ee186b9d3308634cdb6861b12ef85fd3e0484dfda79818ae7df818518768159b5297deca0477db42a847b8c98f47ac9c7137aa9ae6b7a9576237800731177fda36676a859d575d049fd731d2ed172ba69b97194facf714d9ca86d738d916d4e52e86cd73de568e55670686eb79e67f6157267ee39f266c729eb66a0421165eb532365007d2a62a5bcad619c0983616ad6cd5f32b75e5e5d17965e0f38715dce554d5c4358d95afa3884580ec50a55ef0eb755e2059c547c4b6f5472438a5468780952cb8b5d528e11454eddb08a4b4bde274aa6d13a4a759e844968b5bc4853ddc145093d404236b40841782dc6
  | 6, 2 => 0xcb413f36cb100c80ca0de3f7c872f5e8c7d1e885c5ea55e1c5cda1a8c56253a6c3b07b47c2a3927fc28d1a22c17fe893bea2891abe66fc16bd4a6355bcda4e93bcad567cbc7c23c6ba271f44b9f5ec8eb9d7929eb9244aadb90b1695b6ae9b28b3f8a8e6b3201203b29a675cb0c2758fb099dacbb05236c4af9bf0daaf93ea70af3f809fae1cb33dab56a11ea5170262a4e5cfaca48f84a6a403bdbda2130047a0ac58cba02e17639ef53df79ec082bf9eb9aac29e144f3c9b89bde99aa3662799f2e1fe99ac4388988dc7ea98029d5f979de8129646843c95b3f9e79560467f91ff3365915cd87790f8d48d90cb0ee890096c868cc61c418c26b56e8c218fa6
  | 6, 3 => 0xfdfd34e7fde8a0dbfd6d7d12fd4f6edffc7975edfc7971e2fc0dce55fb00be6cfafa2682fa9491ecf9219bcdf8cb3ae5f66b0519f5584717f4d7710ff4d74702f469e384f438b0cef3880138f34f8347f34d38eef31d601fefc58a0aef945754ed2bffb1ece3b276eadc9f0bea82505de99c12a0e96adfeae84d7c5fe7d44018e7c8fadae797c824e707fc9ee640298ae599655ee5223ad3e36f554fe276f2b0e18a77d5e171decde106bd8ae0f50be4e0d1f76be02c2911e00ece27dec720cedde55a01dc69a731dacb947adaa5b390da3f6721d9d1d6f1d88a11b3d7aaabc7d70f1a9dd6177c6fd54d5e5cd2d2935dd1229a47cfaf19ffcea83d2cccad6bd0
  | 6, 4 => 0xffa517e6ff96b846ff679edafeb5ff2a
  | 7, 0 => 0xf438b0ce8159b529616ad6cd20b8053b12ad2285
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x38408000308100080102000042040031040800000010008510200014204003004080000000800000036010040400300406004290100000000
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x300021200010000
  | 5, 0 => 0x404986492050a4958700044406455400
  | 5, 1 => 0x50d0c4450005004b54000a54a9094044
  | 5, 2 => 0x90590004a00000050079940d077450
  | 5, 3 => 0x4ad0050040055004b001a0ae25420000
  | 5, 4 => 0x4400029e994dec008940050060d00500
  | 5, 5 => 0x8b450605d4c5500057500400b0055995
  | 5, 6 => 0x7400b90b00d0e40c029c20050705050
  | 5, 7 => 0x440004430b000400d00000000500
  | 5, 8 => 0x40509644050875658455b6e0804501
  | 5, 9 => 0x4e2505400042d064004a040a6e90440d
  | 5, 10 => 0xa07040004046440440040400005000
  | 5, 11 => 0x640440948000494409009445200000
  | 5, 12 => 0xa900a98040504055
  | 6, 0 => 0x9454609ba998055900e996e000089009
  | 6, 1 => 0x45a905009404040e99007599a95059d0
  | 6, 2 => 0x5450045a99545906c094989454555900
  | 6, 3 => 0x70490b4b00a995905400650589474999
  | 6, 4 => 0xd0044b050e54094074540000594d9904
  | 6, 5 => 0x440950505595e9d94400094904b90090
  | 6, 6 => 0x450585994990540940074096d908905e
  | 6, 7 => 0xd550509097404090a909b04490600505
  | 6, 8 => 0x9959
  | 7, 0 => 0x99999
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_26 roots_26 4 s ws hint
  | 1 => checkCutEntry dom_46 roots_46 5 s ws hint
  | 2 => checkCutEntry dom_54 roots_54 6 s ws hint
  | 3 => checkCutEntry dom_30 roots_30 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_62 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_26 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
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
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 34 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 34 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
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
private theorem z5_464 : ∀ i, 464 ≤ i → i < 476 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 464 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 476 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96))) (range_split (range_split (range_split z5_112 z5_128) (range_split z5_144 z5_160)) (range_split (range_split z5_176 z5_192) (range_split z5_208 z5_224)))) (range_split (range_split (range_split z5_240 (range_split z5_256 z5_272)) (range_split (range_split z5_288 z5_304) (range_split z5_320 z5_336))) (range_split (range_split (range_split z5_352 z5_368) (range_split z5_384 z5_400)) (range_split (range_split z5_416 z5_432) (range_split z5_448 z5_464)))))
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
private theorem z6_320 : ∀ i, 320 ≤ i → i < 332 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 320 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 332 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144)))) (range_split (range_split (range_split z6_160 z6_176) (range_split z6_192 (range_split z6_208 z6_224))) (range_split (range_split z6_240 (range_split z6_256 z6_272)) (range_split z6_288 (range_split z6_304 z6_320)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 31 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 15 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 31 → Z 7 i = true := (range_split z7_0 z7_16)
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
  scr dom_62 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_62 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_62 roots_62 goal_62 9 := by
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

theorem low_62 : Lower dom_62 roots_62 goal_62 9 := S_62.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(0, 4), (0, 8), (1, 5), (1, 9), (1, 33), (2, 6), (2, 10), (2, 18), (3, 7), (3, 11), (3, 19), (38, 6), (39, 7), (24, 8), (25, 9), (43, 11), (46, 14), (47, 15), (16, 18), (16, 20), (17, 19), (17, 21), (51, 19), (54, 22), (55, 23), (24, 26), (24, 28), (25, 27), (25, 29), (59, 27), (62, 30), (63, 31), (32, 33), (32, 36), (32, 40), (35, 33), (49, 33), (34, 42), (34, 50), (38, 36), (39, 37), (56, 40), (43, 41), (57, 41), (43, 42), (46, 42), (46, 44), (47, 45), (48, 50), (48, 52), (49, 53), (51, 50), (54, 50), (54, 52), (55, 53), (56, 58), (56, 60), (57, 61), (59, 58), (62, 58), (62, 60), (63, 61)]
def r1sG : List Nat := [0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 3, 38, 39, 24, 25, 43, 46, 47, 16, 16, 17, 17, 51, 54, 55, 24, 24, 25, 25, 59, 62, 63, 32, 32, 32, 35, 49, 34, 34, 38, 39, 56, 43, 57, 43, 46, 46, 47, 48, 48, 49, 51, 54, 54, 55, 56, 56, 57, 59, 62, 62, 63]
def r2sG : List Nat := [4, 8, 5, 9, 33, 6, 10, 18, 7, 11, 19, 6, 7, 8, 9, 11, 14, 15, 18, 20, 19, 21, 19, 22, 23, 26, 28, 27, 29, 27, 30, 31, 33, 36, 40, 33, 33, 42, 50, 36, 37, 40, 41, 41, 42, 42, 44, 45, 50, 52, 53, 50, 50, 52, 53, 58, 60, 61, 58, 58, 60, 61]
def mpG : Nat := 0x3fffffffffffffff
def pool6G : List Nat := [69540872717316]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 5 => 13
  | 6 => 232
  | 7 => 425
  | 8 => 125
  | 9 => 13
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xe22d262adcfafcf7c457eadfc41394ddb804e153b6cde945a653c06791a3b1727e2822a2617dba632ca953e22baf86b428d7f3c0
  | 6, 0 => 0x43aebfc64274edd6424b1022421e5f374151d7db40ea28753ef5817d3ef1b10f3e962a593e7f3a0d3c6b9a2c3af3b84e385c9e5637e2f86437bf24ef379525d7377d550c37077a423701ef5a33ce333b338dc01b329081f83263438c31cb799f30ed48ba308d33182dfd06a52aee85942ae53dcb2a3bba702707fe5125ff2ba224df4e5223293976230c136422e4e37422373e3821c0800421a3de671df7572b1aa6bb6a197e5ef61522f974136a42dd12b7be2111692337114f6c78110c79010e561cc50d213aee0cc241c30b0af7db0a5af48707d73bbc07d03541079c800b064bea6c05250efe02d69f1a02c6428401c7ad5d00cc3594003e89ff0038ff17
  | 6, 1 => 0x90cca9aa8f4176b68ebc73fe8d8bf1178cf299738cd1dbd28c755d0a8c1ef68f87f00375868881578557aeba854eac1883aade46834ea4ee81c973e881295fde80a2987a7e9cc9ee7dc37c4e7d31699a7c5486697bc996417af0d6c57a388db179f1b8c177c0403276d70ce875aebed274bc8e9b749a85147286e5337020915d6da4ba486c9265d16b3050c36a2cd0e569d4070c69b22b1c698fb10a66aa702a669d2d48668aaf0d605705775ece62175dd0ee945d8514f55c08387e5a87e89759e43a03597e680b59628bb75628bcdb56010aee53792fec50826927507fc8c55058e9794f86e9bf4bcfdc944b0b17e0491e2c4d48185cbb468652ba456de36f
  | 6, 2 => 0xd9d65a8dd9afbb96d91c8519d78d2c82d6057213d59e56b2d4db5ffdd4420798d3443281d3225edfd30d0817d2ffdc7fcef6b968ce5c1ebbcdb9f30acd7b2ad2cbb1a1bccb5141a5ca50469bc8123b26c74d6610c56c9ef9c49bb5c9c3ebe547c301b091bc598c68ba6f3a8bb9c8fe22b88005dbb85c69edb810369fb5b90ca3b574b6a1b5400809b36081e0b312af53b2de5454b27f78d6adf95254aa84c811a989727fa8f42578a782a768a737ee4ca6c2b691a6b9b4bca6069ca6a5b943eca59f049ca3b737b1a23577ad9f2931ee9ea6c2f29e899ce09dc128389c1788dc99ddb92699314fd297b61b0f973a34a59602e23c956737249208525a91494ae3
  | 6, 3 => 0xfff32cb3ff245489feb86ebbfd3b5006fd03f230fc291e0ffc1d887dfba0428cfb8679fcfa313556f9bd7ce9f93f051ff91cfb98f7b45d2ef7471fbdf6fd7937f2bf5581f23f7728f14264c9ee046eafecf0c85debe74499eb84c092eb6ccfa5e80808dae75196fde5519088e4cd997be453616ce3879866e2dc1ff9e283b555e22d262ae1f00fbfe1ce3c1de1929974e0b59431df78c8a8dbd48ef3da4beb93
  | 7, 0 => 0x2bf8c3742a0b99cb290c4bfc28d7aa4728a401c6287632fc282ec36b26b85e4822fce12022e4e37422b577c8228c773d2240400d21677a51210d89bf20c2d7281ff253b41ed603e91df4fadf1dda8a961db301291d134ea11afbd1a619f84f1118d128cc18c318941867aefa17e0543f1795125817919cb613e371eb13cd1cc613bea92f135a76ff12b7be211169daa91158f64f112ec5f510c9a5761082e40b0f7def450ef2837c0e25fc200d6a41550cd4b9400cce62560bfce3aa0bd00f4f0ae4e73e0a200d4a09f9e34e09ca2bd409baeccb07a6f794075c9020065b88aa04fa6d9d044c11020297582001dfe0b301ac8f3d00983ee900868fed002f4827
  | 7, 1 => 0x4ee64b244e5a8cf94e40162e4d6d7cb44d20604a4b9c124d4b70ee334b5537cb4b4480574a3cfeaf4a058ddf49febcf249c137dd49aef55f49377c864928aaae485e935b482eacf54819470e4778a60f474a10fc46da15bd46c5dd0646bb4d2342c5d3ed42a6c56a4260b36e4258c7cf4197cdb1409f8ab43ff1e5783f014f4d3e6fe7d73e682fc53d1bc8603ca233863c4e2a8a3b1ea6523a724be139ecf847384577a03799ffed374bf4fe3700f52a36f8386a3630c0b935937adb3548c6533545db6c348e20d434886c25340feda7338dc01b3276ea7c31f3ad7631c6561f2f9ebac62f3d7c162e19b6e22e11824d2dd5e4112d4508312cc1cb2b2c60eef4
  | 7, 2 => 0x7d2a18b97bab75987b38ee6a7afe8e727aade3e4789e7b0c77f91bf4775c1d2e75aebed27571a8db75482a5074f5d340743129e873c4e757731d845a7197baf071565cc4703fc6906ee765fb6e39417e6deba20f6d7b8cdc6d4190ff6cb5b44a6c4a37d86c0ecbaf6affe7c36accd4e26aa680f36a21027068b557e7686e51d96844816966dce964667baab46625159d6594f47a658fd5736558c71d65448388643c9fe56347ee9560d48a0e5fa09a8a5f029dc15e917e035da0cdef5d0c7e285beafbbe5a0d40f4596cd66156f3747f55ca845455ba4f755466d4b053c5b5bb5394105e538571565359b3fb5350cf735206046451180ed9508168075000697a
  | 7, 3 => 0xa3f3bc78a3b74bbea3014940a2758783a26fa34ca180d633a06a0ba9a04acc1e9f37421c9ea6c2f29e626cf09e2dbe589d6f612f9d4e037f9d39d1049ce503cd9c4060a49c14133a9c13384c9b465a3b9b0590289ad9e68b9aa7bad89a5e5fd59a538d659972845b99581412987817fb977abe1e96fce5c6954c1bfa91ecb7d991d39d78906c05738f50f6778ee663538e5910f58e3d634f8d0a84aa8ce6acb38cac4f718bfbdd9a8addff2e89d3a64189934ba98945ac3a89272eaa891c2945884bebd2874a584a86888157861a858285fefde184eb872d84b1beab84366cf783ea46fa827719248236f38f80a2987a8077f719803070bd7f7fdc607d4536d9
  | 7, 4 => 0xc885a4f9c7293beec722c4afc6e329f2c48380a3c4745bfcc4669da8c3c143e6c395e637c383c5d1c2f3dd45c2c79a78c158b17ac124aa0ac1009540c0eb6cebc00f909ebff01eedbfa11cd6be16890ebbce6b82bb35131dbb1cdfc7badcba32b9f6f76eb954fedab892642bb7e923a8b7da88b1b62da85bb54a1540b4265a72b40e271cb312af53b29c2d66b28503beb27f78d6b275c1e6b246462fb176d427b1514e89b08687b5b005a8b6af81c9c5ae0e0b74adf473f8ad7136f2ad444677ac3bf529ac08012bab94a992ab857edeaabb0592aa8c8312a862bd1da7ec13cca778c454a7764cf0a715035ca6ff0d79a683dfdba5f1ecc4a5b943eca4b49252
  | 7, 5 => 0xeb9304d6eaa78c21ea40e8c9e9d0b1a2e8bab8e2e8aee088e866f3e1e8614119e72c0a9ce67d713fe617600ee50d3a86e4d6fbb7e3879866e3245969e2d0f16ee2ba2073e2a82170e287ab1be2435519e1abb9bde183f5d5e152886ee0d65099e057fc0ce01d51f1e00d90b2deec8b08dea768b3de3480bcdc82342fdb3dab48da803c01da0f077fd9ca3983d9bffc62d98d93ded94e7810d90fd24cd817ac8ad6d828a2d5b3a5bcd58aca70d588a78ad466f399d3fcff7dd3571d07d34edb00d330f30bd32f5de1d25fdb2ad17225bbcf79d8ffce44a282ce43ae61ce317d5ace1442b5ce0ebc74cd9f0afacbfd5241cb914436cb8c9300c9d81675c911cc16
  | 7, 6 => 0xffc88b52fd8afa16fd03f230fc1604f9fbadfa39fba0428cfb2abd33fa9321d7fa6aefcff9f57b6af97849c4f9208f7cf918b169f821a1bdf7fdd440f6f4507cf5d8d348f50dc04cf4b893baf49f418ef4964773f469dc77f4668ff9f41c0488f1fe0360f165d328f1382acef1338859f0e4d49bf0ba83bff07522b8f01def1df01745ffefaeb364eeb213ebee9b0dd6ed26731fecf6989eeccc2115ebc159e9eb9e1ad9
  | 8, 0 => 0x8d8425078cac4f71859d96c685776cca8547b5508077f7197dd7bdf5764401fc73e927a1739f2b3971e796956d7b8cdc6d6359866b9b78996a2f9d676874221a67108e526438425e6054853359bf3e1357ffbdab563a36375619d07f55fdc57d55da71805547c2ff533d435d51bfab724dcff4e949c137dd479295b9470ecdb24433319842de0743409f8ab43ff1a89f3bcc4b8e3b8c25f93b6da8693a4a87f9380b1a5e369a694334bd92e333833edf3263f9b830a6803d2f8bb0982f21b87a2cf45da32563fe1920321bce1c3bd1d81ab4cb98168319a4126f593f0f970d4b0f52f7e70cc8389909efeca509d69a7105a02dba0499b2c102c7e1c6002f4827
  | 8, 1 => 0xfffdfc59ffb3f673fdf4a2a0fbadfa39f5b49804f3c7c4c5f36e4cfcf26d989ff0ef3257eee8ad45ee9b0dd6ed652011ecc677f9e8f3ed30e78c552be72b167be1f93430e183f5d5dc52138adb1e2406dabcacbbd69e5019d304bc80d0c3bd27caae28b9c9d81675c629ebaac3753fb4c3101f35bfb0bb14be435d69bd4946fdbd15572db9ed7153b6e02c80b535655eb275c1e6aff87daeaf8e44b8adf473f8ad7136f2acd99b96ab8e1314aabb0592a9536d8da7de7870a70cc526a3ac4ce79e626cf09dd97e959cee05e09c4dfd449b0132a19aa7bad899f9d8c39972845b99661cd89492ddb29452b81d917f8e97902d5b0c
  | 9, 0 => 0xf9554771ee12c54de8e0e302bc1d1430b749d50ab03b1c5fa0e1879562a89ff75d017f5146d957713ef2c93019570811167ebc1d
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xccccccccccccccccffff0000ffff0000aaaaaaaabbbbbbbbff00ff00ff00ff00f0f0f0f0f0f0f0f0cccccccc33333333aaaaaaaaaaaaaaaa0000ffff0000ffff
  | 0, 1 => 0xcccccc33cccccc33ffff00000000ffffaaaaaaaaaaaaffffcccc3333cccc333300000000ffffffff33333333ccccccccffffff00ffffff00ffffff00000000ff
  | 0, 2 => 0x3333333333330000bbbbaaaabbbbaaaa003300ff003300ffffffccccffff00003333333333333333ccccccccccccffffcccccccccccc0000ffffffff00000000
  | 0, 3 => 0xffff00ffffff0000aaaaaaaaaaaaeeeeffccff00ffccff000000333300003333ccccccccffffffffaaaaaaaaeeeeeeeeaaaaaaaaffffffffffffffff33333333
  | 0, 4 => 0xcccccccc000000003333333300000000ffff0000ffff00ffffff3333ffff33333333000033330000000000ff00ff00ffffffccccffffcccc000000ff000000ff
  | 0, 5 => 0xffff00ccffff00cc00000000ccccccccffffccccffffcc00cccccccccccccc00ffffffffcccccccc33333333ffffffffffffffff33330000ffaaff00ffffff00
  | 0, 6 => 0xffffff33ffffff333333330033333300333333333333ffffffffff00ff00ff0033333333333333ffffffffffffffccccffffcccc000000000000ffff0000ff00
  | 0, 7 => 0xffff000000000000000033330000ffffffff0000ffffccccaaaaaaaaffffeeee0000000033333333ffff0000cccc0000cccc0000cccc0000ff00ff00ffffff00
  | 0, 8 => 0xaaaaaaaaaaaaaaffffffffffffffff00ffffff00000000005555555511111111ffff000033330000ccccffffccccccccff33ff00ff33ff00ffffffffffff0000
  | 0, 9 => 0xaaaaaaaaffffaaaaffccff00ffffff00aaaaaaaaffffffaaffffff00ffccff00ffffff00ffffffff00000000ffffff00ffffffccffffff00cccccc00cccccc00
  | 0, 10 => 0xffff0033ffff003333330000ffffffffccccccccccccccffaaaaaaaabbbbffff0000ffcc0000ffccaaaaaaaaeeeeaaaaaaaaaaaacccccccc000000003333ffff
  | 0, 11 => 0xaaaaaaaaaaaabbbbf0f0f0f0fcfcf0f0ffffffccffffffccffffffff33333300aaaaaaeeaaaaaaeeffffffffcccc000044445555444455550000003300000033
  | 0, 12 => 0x3333333333333300ffffff00ff33ff00bbbbaaaa00000000bbbbbbaabbbbbbaa00cc00ff00cc00ff000000000000ffffff00ff00ffccff0000000000ccccffff
  | 0, 13 => 0xffffffffcccccc00ffff0000ffffffff00000000ffff000000000000000000ff00ff00ff000000ff5555555500005555aaaaaaaaffff0000ffff3333ffff0000
  | 0, 14 => 0xffff0000000000000000ffffccccffffffffffff3333ffffffffffffffcc88888888ccccccccffff0000ffff3333000000ff00000000ffff333300000000
  | 0, 15 => 0xffff333333333333ffffffccccccccccffffffccffccffccffffcccccccccccc0000cccc000000000000000000003333aaaa0000ffff0000ffffffff0000cccc
  | 1, 0 => 0xffffffcc00000000ffffffff00003333ccccccccffffcccc000000cc000000cc000000000000cccc0000cccc0000cccccccc0000cccccccc0000ffff0000cccc
  | 1, 1 => 0xcccc0000ffff000000000000cccc0000ffffffffffccff000000333333333333
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x60403020150e0403011350e0403120150e0403110151006030f015090603010a50e0403070d504030c010b50403010a00509060302015080603070150604030205504030201005
  | 6, 0, 0 => 0x21030701200b6001004030c01510091f0307016090307011c0b610060403071e6101d0307011c6180604031b01610090603071a604031913000b6060403070d0b6180604030117606040307160b609030113000b6100604030513610060301131561009140301136
  | 6, 0, 1 => 0x2b0403012a00606040312010b606030719200b606040311010b610060403111962906040327016102103070115610090603120161006280307196060403022701610090301262361009250307016100604030117624040301230b610060301132261004030c011c6
  | 6, 0, 2 => 0x60403010a506030701150b609140307010b610141d0307016100604030135634060301130b61009060307056100906030133632093103070161009030701306102f0307012062b060403010a60906031b012e609210301130b610211d030113610092d032c016
  | 6, 0, 3 => 0x4032701003b606040302013b61804030126006323a0403270162b060327012061021040339196290604030117609060319130b6101f0307012061006380301136061d0301130b61006040302016103706030136609030719000b6290604030126606040307050b6
  | 6, 0, 4 => 0x40342270100606410307010b610040301170062b09032701006403f0403011760403071a000b610040339013e606040316130b610093d030701610060311012060403070d000b6060403012a3b6060403073c0b606030701220b606040327053b609030113230b6
  | 6, 0, 5 => 0x64e0307010b64009310307016090603074d0b62b4c06032701604031201000b64b060307014a604031101000b610490603480161009060307476464506030113609210307190b606040307440b6211d0307010b62b090603012a640430403011360604031a130b6
  | 6, 0, 6 => 0x10060403070d62b09210327016403a040327016060403122701609060327013b606040307510b618090603012661004030135006060403270150610090348011c6403f040301356100906032c016100604034f1361006380307196061d0307190b6040339011c0b6
  | 6, 0, 7 => 0x2b061d0327016000e04030701510060348015860604030702016100957030701610092103110160604030113566090603071a0b6464521030701610090307011c6100906035501606040305130b610060403075461009030701536100403191300606040307520b6
  | 6, 0, 8 => 0x464506032c016100914034801609060311010b606280307190b6100604031201610060307192065c0906030113614040339010b610090603075b610092d03070165a060403012a606040301170b6323104033901610060403591361009060301176104c060301136
  | 6, 0, 9 => 0x10060403110d63f0403070d626100903071900610060403070561009060301356100914030701606610307010b6060403011360610060403075f606045e07010b61006032c0120606410301130b65d060348010b606040311190b6323f0403110161009210301136
  | 6, 0, 10 => 0x100603075b20610090603641360604031b1a2e64c060307010b6100403070d00621040339190b610060403073c6403f0403070d606380301130b61009032c0100610090603191361006030113636100403070c016100307011c20606040301350b610060403120d6
  | 6, 0, 11 => 0x10090603016762b060403270562b091403270161021030113206100604031a1362b06040302016093d0307010b610090301131c63f040312016260e0403070162610660603011363f04031101626100403071a006100604030d13609210348010b61006040365136
  | 6, 0, 12 => 0x100e04030701610091403110161004031201006100921032c0161014030701206290604030113606040307010a6102104030c0160006040302015403f040312016400e040307016100943030113606040307690b6106804030123610092103071961006040307446
  | 6, 0, 13 => 0x60307016b0b60906032c010b610040307050060604034f130b606380307190b609030701230b6100604030751610061d032c016100301132320604031b01002e6060403270117610061d030719606030113200b63f04030113626060403076a0b610090307013e6
  | 6, 0, 14 => 0x10090603070d610090327012366f090603270166e040301136d606040327013b610092f030701645060307016c61806040301266
  | 7, 0, 0 => 0x1072060403070172104030701000b70906030748010b70604032739010b71004031b0701007461009060301137100603070120717106e040307010073206040307010b710060403074f0b71070060403011371004030113001c70604030739190b7461009030701007106806040307017181006040301137
  | 7, 0, 1 => 0x1006040311013571006040307053b70010060403011761009060327480171004030719000b72106040301130b7100604031b011371004030701003b7002b0906032701632103a0403070172b1006030701207106e060403011371009030701000b700060403071a0b6100921060301137100604030113177
  | 7, 0, 2 => 0x2b06040327390170604030719000b71406040307010b70604030719730b70010090603110161021240403070171037090603070174009060307270170046450603070161009140603070171006040319130b73231060403070170010140403390161006040301133b71009060301130b7100603070113207
  | 7, 0, 3 => 0x604031b39010b72b100906030113746100921030701710094506030113710090307011300706040301130b2e72b04030701000b71004034207010072b10090307010070006040311010b600100641030113674100906030701700105d06034801604030701000b2e710090603072c01706040307190b6d7
  | 7, 0, 4 => 0x1004032701130077810060403070170403072701007770010040307190060010060403013562406040307010b706040307010b6271810090603070172b10040327010072b06040301130b71006040307017677510060403011370403070113000b71009240603070171009060307016270604030113230b7
  | 7, 0, 5 => 0x4609060307010b71810060403270172b060403270100710060403012a13729100604030113700100604031913640103f040311017100906030113367102404030701237401004031101007103d060403070172b104c0603070171806040307010b710090603070126710040307012a0071009210307010b7
  | 7, 0, 6 => 0x1004030701007b71009213103070171006040307017a710061d0307010b72106040307190b718100403011300710060403070150746100906032c0170921060307010b7100604030719797100906031b070171024040301130070021040339010b64006040307010b740100604030719710096e060307017
  | 7, 0, 7 => 0x10140403273901706040307010b3b7106806040301137107c060403011372b18060403070171024040307011c72b10092103070175a10060403110171004030113260071009452103070171006040312070171009060307190b7100604030711017005a060403270160010092103480161009060307013b7
  | 7, 0, 8 => 0x1009210307011c709060307010b2e71034060307011370604031b07012e71006040327013b7107e090603070171810060403012672b10340603070176e06040307012e740310604030701740103f040301137107d340603070171006030727012071009210307011374010040301130074006040307012e7
  | 7, 0, 9 => 0x2b10090603270171009030727010070906030701130b71006040301136d710060403071a0b72b21060403270172b06040307190b74010060403011775a100604030113710061d0307011372b09060307010b70945060307010b732060403072701706040307190b2e72b10061d0307017100604030113777
  | 7, 0, 10 => 0x104b090603070174010090603110173210092103070171009060307012a71009060327011371006040307011c74010060307012070010090603071961009030701132370403072701000b70604030719130b7102124040301137100604030701807107f06040307017103709060301137001006030113206
  | 7, 0, 11 => 0x1006040307391971006040311010b778100403070100710092406030113710060403011382704030701000b627100604031b013b710060403071613700100906032c0164006040311010b70006380307010b610060403071a2e70604030781010b71021060403110170604032701130b7461045060307017
  | 7, 0, 12 => 0x10060403071a64004030701000b70010090307011c64010060403013571024040301132372b063a0403270171806040301130b77c06040307010b71009060301132670004030113000b62b04030727010070010060403070d63210060403070172406040301130b7181009060301137001009030113006
  | 7, 0, 13 => 0x2b10060403110171004030711010071009210307270172906040307011374006040301130b704031b0701000b7403f040307110170010240403012361021060403011370604030727016276e04030701000b70010210307012062b06040307012a72b06040327011374010090603011370604030113260b7
  | 7, 0, 14 => 0x1006040307196d706040301130b3b71021040307018271006040339012675a06040307010b72b18060403011374006040307270171021040339010b71006040307190071014060403070171006040307197374609060307270171006040311011371004030739011c70604031b01130b76e06040301130b7
  | 7, 0, 15 => 0x1006040301132e71004030113007771009060301132075a100604032701710060403070183710061d030727017103104030701007402b3f0403070170006030701200b6001006040312016001006040311016003f04030701626105d06030701207106e040307016271009060307016c71004030701002e7
  | 7, 1, 0 => 0x40180604030701710063a040301137000604031b012e600060403074f0b62b10060403011374010092103070170604030727013b7100906030701847103106040301137100604031b39017322b060403270171806040307012672b1006040307057403f040307011370010092103011360906030727010b7
  | 7, 1, 1 => 0x9030701000b600100604030705606040307010b767001006030701156001009140307016181006040307017105d090307010070604030701820b71004030701008072b1021040339017104909060307017006e040307016d6001034060301136102406040307017100604030701627102131040339017
  | 7, 1, 2 => 0x2b14060403270174009060307010b70006040319130b61006040307011773d06040307010b71006040301131c70009060301130b62b09060307270171806040307013b7105d090603011370004030719000b60010061d0301136107f060403011371021040339011373210060403110171004030701001c7
  | 7, 1, 3 => 0x1006430403011370604030719790b73210040307010070906031b07010b710060403070d6274006040307190b710092103070120732403f040307017001006030701226096e060307010b7101404030739017102106040307197100403011300827060403012a130b71021040339011c7001009030113236
  | 7, 1, 4 => 0x1009060348011374010060403070d71006040307013e70604038507010b74006040311270171014060403110170604030711010b73210060403011371006410307011371006380307010b7105d060307480170010060403161360604033901130b76f10090603070171006040307013b7100906030711017
  | 7, 1, 5 => 0x403070100770b71006040307192e70906030701200b71006030701208471087090603070170010211d0307016100931060307017100906030701587002b040327010061006040311270171009060307012e71009060307017178610060403070173210210403390171021040301130071006040339012a7
  | 7, 1, 6 => 0x402b0604032701710060403070188710060403120162710060403110162700403f0403110162b06040307010b74004030727010072b10060403071977510060403070171014040307010071006040342070171006040307013570604030701230b7002b060403012a60009210307010b61004030113000b7
  | 7, 1, 7 => 0x63f040301130b706040301130b6d710063a0403270171009140307270170604030113000b74006040307012a78910061d03070174006040327011371014060403011371006040307191371006040327012370010040311010060034060307010b6002906040301136060403270113267063a040307010b7
  | 7, 1, 8 => 0x2b10040301130070009060307190b64010060403120172b06040307012e7403f040307016272b06040327013b75d09060307010b710210603070120710060403078101700061d0307010b610060403270113706040307010b8a72104030739010b71009060307011c74610060307012070010040339011c6
  | 7, 1, 9 => 0x401806040301137060403071a0b2e718100403070100709060307010b4a70403070100820b71006030701200b7103f040307016274b09060307010b75a06040307270171806040301132671024040307010071009210307480172b310604030701710210403273901710040307010062706040307011c0b7
  | 7, 1, 10 => 0x3210090603070171004030701260070006040327013b610060403012623710240604030113700180604030126610060403011362700403f040301136060403078b010b7
  | 8, 0, 0 => 0x100604030701827000604030727010b700100906030727017102106040307010b800001006030701206005a100604030701710063f0403070113810060403070113008001006040307017772b10063f0403070182b100604030701008004010060403011370040103f040307017001006040301132670040100403070100700181006040301137
  | 8, 0, 1 => 0x6e06040307010b7102106040307011c8004006040307010b7100604030701130b8000006040301130b6002b0604030727017004010090603070172b1006040307010b81021060403070113800001009060301136000004030701000b61006040307010b2e82b102106040307018100604030727390180000100903070100610213106040307018
  | 8, 0, 2 => 0x10063f04030113700100604030113007000010340603070160010310604030701700001009210307016001006040307012e72b100604030701138001004030701007773210210604030701800100906030701207100604030701132382b10063a0403070181006040307270100800100604030711017000604031b07010b700100604033901137
  | 8, 0, 3 => 0x1004030701000b70010210604030113700102104030701007001009060307480170010060403273901700321006040307017000604030739010b710210604030727018322b100604030701800100403070100827000006040307190b6001006040307011c7000009060307010b600105d09060307017000010061d030701600102104030739017
  | 8, 0, 4 => 0x10060403011323710240604030701138002b10040307010070000100604031101600063f040307010b70006040307010b6d740100604030711018000604030701000b7004006040307270171006040307270113800101406040307017401006040307010b8001006040301130b72b1006040307270184010210604030701800002b06040327016
  | 8, 0, 5 => 0x106e06040307017001009210603070172b1006040307013b8000010210403390160046100906030701700100604030701267401006040307011380018100604030701710060403070113268402b100604030701800102406040307017001006040307016270000403f04030701618100604030701138002b100604030113700100403070113007
  | 8, 0, 6 => 0x2b100604032701700100403072701007000604030701130b700100906030701137002b06040307010b7002b1009060307017001009450603070170006040307010b2e7100604030739010b83240100604030701810140604030727018001006040307190b7001006040307013b7001009060307010b7002106040307010b700100604031b07017
  | 8, 0, 7 => 0x4010060403070162800107c0604030701700001004030113006001024060403011371006040307010b6d8100604030701000b8401006040307270181006040307390113800401006040311017001006040307012a700100604032701137000010060403071962b100604030739018
  | 9, 0, 0 => 0x1006040307390170006040307010b60010090603070164010060403070170010060403011360010040307010061006040307270171006040307011372b10060403070171006040307010b710210604030701710063f040307017100604030701007
  | 10, 0, 0 => 0x1006040307016
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xf1e3d7a3870e7f83fff0a10fffc600099327462fdfbdc7ff80fe00fe03e000e1c38603060c6003c78f5e8fffff81f99327462e5cb5c70000f5ef00039fff
  | 0, 1 => 0xf1e3d01f870e007ffff0a10e1c007ff99327462e5cb5fffc780007e1c0001f0000000078f19ffc3870a17000007e0fffff843ffff8003ffffe10e1c387ff
  | 0, 2 => 0xe1c285c78f180027cf9f18bf7ef71c001c07fc00f07fffffffff8fffff8000e1c285c78f1807fc78f5e8e1c39ffff1e3d7a3870e6003fffffffe1c39800
  | 0, 3 => 0xfffc2ffffff1e00264c9d18b972d7fcffe3f803ff0f800000000070000001ff1e3d7a3fffffffe64c9d18b972d7fc99327462fdfbdfffffffffffffff81f
  | 0, 4 => 0xf1e3d7a3870e60003870a1700000000fffc2843fff19ffffff0a17fffc601f0e1c284078f1800000001ef003c1fffffffffe3ffffff8000001ef00001fff
  | 0, 5 => 0xfffc2fe3fff1ff800000000000007e0ffffffe3ffffe003c78f5e8e1c39800ffffffff870e7f803870a171e3c67ffffffffffffffe003fccfe10ff7fe000
  | 0, 6 => 0xfffff85fffff807c3870a101e3c60000e1c285c78f19fffffffe10ffc3e0000e1c285c78f19ffffffffffffffffe0ffffffe3870e6000000f5ef00039800
  | 0, 7 => 0xfffc2843870000000000007000007fffffc2843fff19f8264c9d18bf7ef7fc0000000078f1807ffff0a10e1c00000f1e0000387000003f80fe00fe3fe000
  | 0, 8 => 0x99327462e5cb5fffffffffffffff800fffff843870e00019b362e7468d2803fffc2843fff18003c78f5efe1c39fe0fe1ff843f8ff8003ffffffffffff800
  | 0, 9 => 0x99327462fdfbdc73ff8fe00ffffe00099327462fdfbdc73ffffe10ffc3e000fffff843ffff9ffc00000001e3c6000ffffffe3ffffe003c78f400e1c38000
  | 0, 10 => 0xfffc285ffff1807c3870a101e3c67fff1e3d7a3870e7ffe64c9d18bf7ef7ff0003d7a0000e7f8264c9d18b972d71c99327462850a5f8000000001e3c67ff
  | 0, 11 => 0x99327462e5cb5c7f870e180c1831800ffffffe3ffffff83ffffffffffff800993277e2e5cb7ff3fffffffe1c3980060c1839d0204238c00000070000001f
  | 0, 12 => 0xe1c285c78f18003ffffe10ffffe0009f3e7c62850a40027cf9f18bf7ef71c01e007bc07007ffc0000000000007fffe03f803f80f80000000000000007ff
  | 0, 13 => 0xffffffff870e6003fff0a10fffc67ff0000000078f180000000000000007ff01fc07fc07007ffd9b362e7408108e399327462fdfbc003fff0a17fffc6000
  | 0, 14 => 0x3d7bc000e600000000001e3c67e0ffffffffffffe07ffffffffffffffe091225422850a5f83fff0a10fffc601f000007bc00006003fff0a17e1c00000
  | 0, 15 => 0xfffc285ffff1807fffffff8e1c39fe0ffffffe3ff0fff83ffffff8e1c39fe00003d7a0000e600000000000000001f99302042fdf18003fffffffe1c39fe0
  | 1, 0 => 0xffffffe3870e6003fffffffe1c3981ff1e3d7a3ffffff8000001e800001fe00000000000001f80000f5e800039fe0f1e0000387001f80000f5ef00039fe0
  | 1, 1 => 0xf1e00003fff18000000000000000000ffffffffff0fe00000000071e3c601f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3264c183af5e7f83fff0040fffc048089123466f5ebdc7ff80fe24fe03e24acd9b060b56ac6494c9930601428600f89123466e5cb5c70000ffbf0003fb7f
  | 0, 1 => 0x3264c7efaf5e1b57fff00400003fb6f89123466e5cffdfcc99cfdfebd4649f00000003ffffffbf366cf9febd79ff0fffff993ffff9b2bffffe6400001925
  | 0, 2 => 0xcd9b3e7c50a000433668d19bd7ad71c0198066c00a064d7fff3060fffc0480cd9b3e7c50a1807cc993060ebd7ffef3264c183af501203fffffff00000010
  | 0, 3 => 0xfffc076ffff012422448d19b973df7cfe67f993ff5f9b28000cf9f0000601f3264c183ffffffbe2448d19fbf7dffc89123467fffffffffffffff1428601f
  | 0, 4 => 0x3264c18000000003366cf9f00000010fffc0103fff07697fffcfdffffc649fcd98000050a00000000019b01fc1db5fffcc183fffe7f80000019b00001935
  | 0, 5 => 0xfffc0103fff076800000000ebd79fe0fffcc183fffe1b00c993060ebd786c0ffffffffaf5e7fc3366cf9ffffffffffffffffc50a00043fc4fe24ffffe6ca
  | 0, 6 => 0xffffffffffff9b7f366ce041428600acd9b3e7c50afedffffffe64fe03e24acd9b3e7c50a1e4fffffffffffff9ff0fffcc18000000000000ffbf0003e25a
  | 0, 7 => 0xfffc010000000000000cf9f0003fb7ffffc0103fffe7f822448d19ffffdffc0000000050a1803ffff0040ebd4048032640103af501203f80fe24ffffe6ca
  | 0, 8 => 0x89123466e5cb7cf7fffffffffffe6dafffff99000000001dbb72e604082003fffc010050a00000c99ffffebd79ff0ff9bf893f8af892bffffffffffc0490
  | 0, 9 => 0x89123467fffb5e73f99fe64ffffe6ca89123467ffffdf7bffffe64ffd7e6cafffff993ffffffbc0000000ffffe6cafffff993ffff9b28c993060ebd786c0
  | 0, 10 => 0xfffc076ffff012573660000ffffffef3264c183af5e7f962448d19bd7bff7f0003f890000fedaa2448d19fbf6d79c89123467af5e7fc00000000142bfb6f
  | 0, 11 => 0x89123466e5cbdc7f366c182ffff1da5fffff993ffffffabfffffff1428601a89123466e5cb7cf3fffffffebd404903265cb990a14a38c000019b00000015
  | 0, 12 => 0xcd9b3e7c50a1806bffffe64fe2be24acd9a346400000043366cf1dbd7af71e0064076c075076d400000000003fb6ffe03f893ff5f9b280000000ebd7ffef
  | 0, 13 => 0xffffffffaf5e1b43fff0040ffffffef00000003fff0120000000000000192501fc076c000064d5dbb72e60001286389123467fff01243fffcfdffffc0490
  | 0, 14 => 0x3fefc000000400000000ffff9fe0fffffffffff1927fffffffffffffffa00000003af5e7f83fff0040fffc648f0000066c00000043fffcfdf00000010
  | 0, 15 => 0xffff3f7c50a1807fffffe64ebd79fe0fffff993ff5fffabfff3060ebd79fe00000c0800000000000000000000600f89100003fff01203fffffff00039b70
  | 1, 0 => 0xfffff99000000003fffffff0000601f3264c183fffe7f8000000000000192000000000000e6d80000302000039b6032640103af5e7f80000ffbf00039b70
  | 1, 1 => 0x32640103fff012000000000ebd40480ffffffffff5f9b68000cf9f1428601f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 62 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 62 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 140 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 140 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 140 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 140 then wireAt i else 0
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
  | 5 => 33
  | 6 => 706
  | 7 => 1855
  | 8 => 621
  | 9 => 35
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xf9ebae8cebb6b2fbe23a9641e1e2ea60da256517d281a981c4035024b6eed59cb171b910afe74f36a2278ce299a7360698cb03878a7674978261436d77cb72c46eb3214264032628601a5a795805294f5462d1f84d0bc2944cd75e00377d550c352645b532dec1332d11148b2a72fb7827d1d8631bc771ce16aac7bf0c3f047e06c1e7f2
  | 6, 0 => 0x18b8434a18923fa3183460f6179fe4111795125816597d23163ee168162fb6b414d1e6ea14260f0314230f8814022c5413396c6d133966cb1309fb1f12e1699e12d4578812a81fd7129a3c611294c36412348d0411d8fa6610637bc2104b856f1046c7490efd143c0e79d4980e4eb23d0e0784800d587b960d3c50b30d2893920cce62560ca4c09b0c732b090c3740ec0be6965e0bcf5b4c0bae7bf60b8b83b60b10de740a40b3cd09e179f209d61b670950fac8092aead50925ac23090ca4c608d7f62e084f6f8d06fd30e4068d7f01060bcede0600ce2805defc290529cf5d050e4922041caea8040225c9030c417802cd120902c8ff11027ae95000eda6d0
  | 6, 1 => 0x2c8fa81e2c6e70452c3f04992bc9ccde2b95a4c12b81c94d2b7329a92b2cbe0a2af46d6f2ae868082ad613172ab3b9702a4b54ac2a3265fc29d1482d29186f1d28f3c2a8281bf6a62766229027445091273c9641273c8dfa2703085a25c7179d25a4e4292512f4be24ce7c8c2432667123e2437223540d99233c9c0122c3f92422935b7e225ab59d220d095f21d5b45621bc1703211e9f291efc3c2b1ef671cc1ed08b041eb85ef21eae9cbc1e9895701e70a4d11df92bf81dc91dab1dbce7291db301291d7e52911d2f3b941d29b0ac1d2118ed1ca3d20b1c414af21b84fd981ad6e6c81ab4cb981a2c019b1a2504d819e38dda196ca7cb192ae4a319077c16
  | 6, 2 => 0x43f8afe6433c1b4c428e7610423a275042371c4f421f6e05420e6eda41aef53b41826078409ef5b4401a07074013f1243f98aa6b3f0af5c63f082ffe3ebbd6c93e973a643e471fb43ddadb9f3d3078db3d30014b3d174cec3ca7ec6c3c07c4dd3bcc4b8e3b1ea6523a0378b63996024c3974304d38d4e1af38ac4d61381aa4aa380b79f638065a1136bc847336b72ec836a78a17369a69433682093a3680b7f1355ce18134bd92e334a4d948340feda733569b0d3284b4c832124cbd31891f7d314ff547312da04731151d0a30ae6cde3042d70d2ff128e72fbaea182f9918192f8bb0982f697ada2f2aaf512ed25dfe2eb1aa0b2e6b86c72e401e0d2cd8103b
  | 6, 3 => 0x60bee98b605485335fc781e15f7bf6625e9555b35e35231c5e10bf4a5e0a55ed5e0741245dfe18655d9bac825d0d9ada5d0a37a15c331dad5be262a45b4a30c95b4376635af5d6f45a61dda6595c4bc15956d68658c2d53058834d59583bbf0157ffbdab5776d3995738c896564852af554eb64e54b6b72553e71e495338823052c109575243d0e05206e64b512d06564ffd11bb4fb7725c4f99b7914f81338d4e9962174e31d03c4da7fe7a4d8c41624d0c75174c55f1934c2717ee4b4de67a4b215a824a706e444a4ad3f74a09d9c249aef55f48deb89248bdade648adc88447e7e091472c6c0546d75a76468430ed45fdbc6c457710384555d85f45185f43
  | 6, 4 => 0x765dd7ca75de02ff756875fc74a3cbe273f9691e73f8f18e736872647331e6aa73241c627319db9a72ef6dca728802cd71f7deaa71e796957193359e70f71bd1700d937e6e39d3fc6e31b4d56dc8d1d56da6ffd66d9966296d8574b66d6359866d242e6e6cf483566cb5b44a6c8a11456aeeaf126aba7bd46a8e31e36a51b8976a2f9d676a23024e6a1cc26069f5bbea69904ec96960455e693e83d9693b9ec068eb0da368e640fb68abccff6896ef8a67ae2a06664a7a626603422965b0ddac659cada76566ae07653d59ad65190e98645dcebf63c81e3463b5172d635e23ba634f199a6338bc9362d82c9f62a5a04f627900b961a85c2560fc4df660c1bd49
  | 6, 5 => 0x8ce6acb38caad31a8c8ce4ec8c7bbc128c59ea138c00a5f58a508e8b89d2ccf98989ed488984dd2688cfd68e885d38ff884bebd288263da487d203758746b3308741284887191cef87090d3286f1917686cec3aa868e67f08686dfa68676a069864dc51d8529ee46844379378411d5ad83db0476837b60a282cfbae6823f4a2e81f368df808bd29e80661efe805659047f869e297f384ba37ed1b7217ea3830f7e71ae7c7e43cc007da04ab97d61f5f77c1e2e7c7c13c33d7be0d6677bdfa1327b85c71b7b0b651c7acc2fde7aa683977a7af35e7a28271b79e3b61079d474d5797ed1357915ed6978ab430c78a06f29782415f177789a2c76ece65776ad48e9
  | 6, 6 => 0xa5298aa6a505cf40a41b0d70a3998022a36732aaa2d98715a19a29eaa1693c21a02e89e09f64b6dd9f5e08839f3db9399eba257d9eabe3759e628ecb9e626cf09e4182a09e37f7f19e2dbe589e21a12f9de151d89d533dd29d3596249ce633969ca814ea9be92ce99bda02359b03e3769a93ac4f9a5e9fab9a17b51c99545d6e985795a996e5a69196da5abb96b01c90967039849644852795ce122595ad1c5d958ad70e95526d4594f1f4c294b1cd8f9492e3c09490ed3c941b6ae793d91333935d3312915f1ab6911b552d90f5a18d90ba9fbe9059c2f5902d5b0c90120e288fde8f398f8bc5738efb46498eb6f0478e17c5dd8d8f1b4a8d5faf9e8cea77e3
  | 6, 7 => 0xbfd15f45bfb47d19bfa11cd6be157cabbd97b3edbd575833bd15572dbcd5b388bc821387bc51d598bc0e908fbc0905a7bbf2f7e6b9cee9f8b9c4a930b998ab29b98f6240b924700fb892642bb84947d8b7979845b74d6c78b749d50ab68197d4b66d692fb4592d35b3ea698eb3e1b45cb352403ab334208fb2f6302eb2400c26b21b8a2db143e3a1b0f242d4aff5a02daff381c2af9e4e05af74334faf6ade8caf42d0bdaf191f6fae39d55fae102782ad7913a2acd99b96ac420587ac28f214ab99d814ab71631eaaa838cdaa2e95c8a9e38a29a950f310a9506de5a8c0ceeda83da6ffa8304fc3a7ebf9c1a7b74b29a6cd14ffa61cbb88a5c8de28a5b84c07
  | 6, 8 => 0xd57038afd52b7f0ed4fbf187d4c18b3fd4b794a2d41c2e15d3dc1bbdd39bb805d31889afd26466d0d1c5a1a2d1a7ff53d16c6fb8d0e0a55fd061f1fed03d3ed5cf54d149cef2fe1bceea4bcace890413ce513842ce1dc8c9cd5b0785cd393586cd1f7308ccb836f9cc864e2ccc488516ca8636ebca74f9bcc939b27fc8ff8998c889fe93c885b61fc829253ac7e44570c7a4a16ac710ec94c6f8c983c655972ac6463d77c61a0731c5771c1bc4a66c98c4175e0bc373c35dc315fde2c294ff55c28ba3fdc22cd556c193de48c17b45e8c176fd74c172b079c142eff5c0eb6cebc0e861eac0d361dbc095e8bfc092ad33c05fca4bc02c18b1c013bb33bfea10d8
  | 6, 9 => 0xed92d83eed68b77fed652e33ed652011ed587587ed293047ed2150faed112537ec56c1caec3d6977ebf4c5e3eb9e1ad9eb4cd050eb35468eeb10f5a1ea1b307de9f95e7ee98ab153e9465b51e911acb9e8e47a70e8b81c6ae8063eb6e7ef6eafe7796d93e6567588e60bc100e608d619e5e20fb2e59a4bdce556b10be50d3a86e502c5a2e458c67ce43f9eb7e40903ede3fe0b68e2d804e1e2d45c6be29335cee28950cce1a9ab54e18cae25e061b573e058f6a8dff26226dfdfcc3edfd626dadf069742dedcb18fdec2822bde3480bcdc3f46c5db450b5dd9efdb45d98ece4dd86ff027d7d91963d7ca9b14d75fec20d6f77a23d634f077d5ace93ed59eea22
  | 6, 10 => 0xff4fd2a1ff4ea662ff413474ff240698ff0316fafef2157dfed0437efe93f13efe8dc91dfe7e9e69fdf4a2a0fd68f21ffd636737fd22e5adfbe3a87afbc5b612fbbbc485fa65b826fa210c8bfa1cc417f9deee25f92fd154f8f1f9d5f8f1a7a2f8af1b5df88fd77bf8524f71f83ba0bcf7a692e6f79d106af79c521ef790e489f777273af75d2aaef756787bf7560a7bf701ef7ff67897f3f527a7aaf4b8d90af480a10ff47dde17f38bc2eff2f623a8f274b09bf26a6fd3f2304c74f19fe27df15b8c7bf1575841f1382acef132b92df126dde3f0c5b3ccf09d324df073a5fef0585283f021555eefd09278efb35c0cef2b2a72ef0b047aee96c757ee4a047b
  | 6, 11 => 0xffd2729cffa945d1
  | 7, 0 => 0x8485be90835910107f9458e07d895a107cfa02807cb813407c8d1c207c676f307983db6078c5152077e2f71073f3580073325e00728868106fd30e406ee627e06d79cfb06d41df806d1977a06c9089806c6272f06a947f1068d4b1305c0e5f605ab6a77056ee1710560aa720551f2ae0537870a0532d23704ee2aff04ddb57304d15fb40499b2c10498498904715e160470d3b1045b3bb6044d600a041cbc310414247203f28e3f03ddb4b703d6b1e303d42f3f037feef90303aeb602a36d9d02999ee9026a256f02428f4701c41ae101b60d1501b3c5c5018e690b0185196501387c5e0118105d00fb7f9100ed938300bcc889008f03ab006a567d00252651
  | 7, 1 => 0xf29ba8b0f27162b0f20ffba0f05699e0ee2931f0e61175a0e5b61820e5a0b6a0e592e150e56b56b0e5684bd0e4dee2b0e4468b30e41de8b0e375c160e2706c50e233f920df40d960de050250dde4b6f0dcca99c0d7319f90d42f2870d3c50b30d39b4950d16ec7b0cfdf2310cf20c9c0cdf0e9d0c95bf850c8fcf4b0c732b090c516e970c3025590c2d1daa0bfab2b30b5c18b50b2837460b2284d00b094eef0afaed940aeb10c50ad0b8df0a94a9750a86ba110a8238c00a5db90d0a5222730a1e717b0a12676109f7460b09d94c0b09d41c9d09b8d4f809a2b5fc098a34cd097f4255094b711c093d834409274bca090ca4c608f2644d08cb9ce10883b66b
  | 7, 2 => 0x172babbb171e0abb16c7550716c4ecbb16b0e23816a0d74d168319a41682538b167ebc1d166e5f3f1635ced6161dea5716093ec015cf740115c5698315b881701585b98815653d6815613a2614e20fca14bc04d614b7c4bd142e49d6142c65ed1425a5261419704e13fda56313eef65413ce3c3e13602742134a1b2e133bd65512a9da9f1299e3c21288b04612848f601236eff11231c29f122fef11122391de11f9c97011cdb068119572bc11930a701185825a115a8b5e11514c771150714011466a2f1121d881110dda0b108dfb0010869f25104dd56b102f57db102d5d29101cf310101b3e7b100e76b80fe4caca0fb89c5c0fa21c940f52f7e70f4449ac
  | 7, 3 => 0x20814bc4206d00e3202b40b2200ca6751ffbcd6c1ff8840e1fcadddc1fbc4f8e1f865e5b1f7674491f25c4b81eff32671eb906901e9a33da1e82e74f1e6e6ef41db188931daf8ff81da748441d48e0fa1d3c317c1d2a12ce1d1ff9bc1cd136001cb356241c62a87f1c54452b1c3e9a191c0377111bff6b811bd07d241b8240731b3b1e981b0cee2b1b01564c1aeeab4a1ac4e12f1a90886e1a8dde0a1a812e9f1a528cec1a51c6da1a0fd8341a0a201f1a08755d19f656af19f1274919729319195e48381957081119324a89192783c2191c880718f4e10a18dc84b818ad96e3189eabce186b8f5c184e84e3181b6ec817bee38a1783d36c176707ad175f8857
  | 7, 4 => 0x2afbe5a92af1bccb2ae868082ae3339f2abf74ef2ab0e0152a5f79ad2a5af2ea2a09727129e3d32f29bfe79b29bba89f297400f8293c0fd528ed953f28e07b21289b69732898a3ce2817f98f27fd7f9d27f8177827c9fb3927bf8f0327872db9273601eb272f0ca9272db5f02706fca926eeec9a263b31e12602126725f87f7325c7bf3b25c353c425a09b1c257d279f253426f524ce7c8c24cde72424c9c37e24b658dd24a4de902497a929245dbecd243e586924236ae323fef35123efb98523cb2a42237b121b231f6da0230e242c22b12ef022670883222a6a2d2222da9321da3c2021c8f19c21ae4fdd218a64562156469b2118d8ca210940e420b6d828
  | 7, 5 => 0x3558608f352d7e57351634a5350939373502d30834d143a234b3dda73487b4ef34824e4b347d1560346473883434cfff34083a2233d7db9133cc8351336938d9335f1dd832fac72432f5b1f632caf5f43270438c32176792320f04dc31ed32dd316e3c8730f40e0b30d4238030b5147d308a8d7e307c57413033c9c6303247ff2ff39f242fb4080e2fa75c792fa0d4092f81fb5c2f33f4072e80ed852e2765982e1f778a2dffefc02dfd8d012dba570b2db5cc462d930dd02d8a2b0a2cf45da32cdd22912cc16d1d2c67e4362c5a83292c53bad92c2a2fcf2c20cee52be0a9502bd14d9c2bc22bc02b93415e2b77bbc92b6d142c2b411ce62b18b8892b08aee7
  | 7, 6 => 0x3e4191e33e3948983e2a98cc3e256bce3da79b853d9d8ddb3d35d18c3d2708023d1f58a03cf37ed13ce794db3ca073003c771e663c65eb663c08061b3bfbc27a3bed0cbb3bd320b83bd23dc43bb3e5603b9777a23b62a3043b4f8eac3b22fa393b0b4b273ac40a993a8916763a8574b63a7a6f103a48df3c3a37bb343a2436063a15bb343a046aa139f7320a39cc9ba6397efc373977cb6c39628f2c395f96ae39153d6938f9f1d03893beba38879a07387cf5323861051337e7191037dc1a36379e351a37635109374100aa37223166371be02136fb12e036c9e02f367dea74362ed30d36202af7360aaffd35d968a535c4726635b6ff9a3572de9c3564cd08
  | 7, 7 => 0x45c85bdc45bd00e645bcb31e459c46564599525b458efd944566e491455f94b3455b926b4555d85f452aa6e04516de6e4515b2ca450d58f644f7353a44f53a8844d2e44d447e12ba44737894445d29924433319843fd432643e851e243cdfde943858c5c436bb9d5436627984361ceec433c1b4c43327a6c432efcf843174d5442fd434042f9159c423d3c4e422508f841e1ccd041e0677f41cae48541942d6141842d454121a3f6411de7c540eb068640db57a440afe27d405e3f9c405d280b405d22dc40557fc24023f614400633023ff414543fe4fc233fe0c39e3fcfecc43f9217ce3efbbcfe3ef2c9303ef14cd93eb782c13e9af0b63e4fe5173e471fb4
  | 7, 8 => 0x4ea719c44e42b01a4e3b44e64e2ff7f04e2926384dabd0274d5415874d46f6c24d121f5c4ced57874cb2d9fd4ca36c064c8b75b34c87034d4c76a3c74c6a110a4c5e2edb4c36b62c4c2e2dab4b6fa6144b5a26174b50da444b2460544b1336884aee95694adda6ee4ac781234abcd3704a97e4d44a97a0934a7942af4a7087974a5fa1184a2917854a13c16a4a07ce474a04c69849f19482499b5245495a2b5d48d8910148c2b9b348b208bf486b9cc54860daab485e62ff4859eb6047ef597b47ea9e3847ccdcce47c2ddf347ae1c504798a982479295b9474faf68470ecdb246fc4b6046f8474e46e4f07d46d957714691e89a468eb98e465ec409462101e5
  | 7, 9 => 0x575ecd33574a3c07573423d15714359756f73cc156884bea56853fd1565e118d56468bb9563a363755fdc57d55e3586255c101515586c77d558258035557dfda5547c2ff553eb09b5539a68b550d954954efd2d154ba88d2548cc5b55478803b539e250653642033534ac4ae532867b252bc8da352b8d9aa52ad15fe52996d675291c6375275039f524b30b652368d01521c231652040edb51e1ba9751d54e5151750ba6515e990d51004d2d50edc22b50d632f750d022c950a9088a50985a8350841c1b5073a0255062e442502eaa454ffb3acc4fbc89ff4f99b7914f961a4d4f7da1224f47ef4c4f469df04f43c6bd4f25ad804f1775264ed052bc4eabf50f
  | 7, 10 => 0x5ed1d7c75ed14fd05ebaaa545e4e7aea5e3ee8a25dd4c4bc5dd010335db7dcdd5d2de73a5d0385705d017f515ceeb28c5cd337745ccfb9fc5cb2738c5c9580285c90af7e5c8c99095c74d5a15c5b81815c510dc15c4617e25c2c90b25beffbf05bb9c0fe5b996a2d5b96d7675b6d297d5b26af105af33ad65aef23a75ab8a9c85a9fbe915a96d7c95a8420be5a60bf715a5f46385a391c3c5a36e6485a32776b5a24f22f5a0964c25a06035559d7146f59cb464e59bf3e1359af078759adaf265992e51b594545ac58fc930758fc5c9c58a0143c58994d455896b7bc58304ff0581980fa580fa51b580f57e757c41e7d57b0cc4c5792d24c578258d0576511a9
  | 7, 11 => 0x67f8c41b67d6a2c86793ee46674b1edf6742a7d366af1a9a6673126166704cbc6658320f66531f0b662141df6602e2d76598b9f96584b43264ef0a7e647c4de6646203ec6438425e63ae758a63a5592a6388fa426383c832636314566348cae4633cbe4b6338bc936306cec262e981ad62a89ff7629b960b624c17726245d47962415fa3623c19ec623567bb622d0e0961c7627361a87c9561a5907461894a7c616dfee361670805615f992e61413016613e6a7160fd5a8260fba71a60d6c195608f820d6088d7de60804f1e603fd0125fc9161a5fc3c3085faa9ff55f87524e5f71edf25f6459b65f6173f35f165cf25f0fe0325f0d19ab5ee0e9d25ee0352e
  | 7, 12 => 0x6fc2e2136fc1a6c46f9d17036f9628c06f93c2616f6efb416f696a4a6f508a4a6f43ea976eec8df16ee652c66e9840396e89117c6e66b58a6e3d60666e3433cd6e2c414c6e09f0ed6dc1dc046dc1cf2f6da3d86c6d8340c86d7663b46d72199c6cee2f236cdf4af96cca26066cba08316bd5dbff6ba70ca76b9b78996b8cbb396b8007ba6b78b4ba6b6c1e076b2864856b160a2f6ad97ffd6ac103f16aab1d2a6aa9d6126a61a2966a5e2e496a4b76f66a14032a6a08220869de120469c794506993e63769904ec9697c392f69548d2469506ea2691de153691370b868e6a22a68e6746468e057d568badc8d68a3fc9b689eda76688509b668832f49687c6037
  | 7, 13 => 0x78a5dbaa786dfc59786a6656785d1da4784d1d8877d84c04771e7005771e3820770519ad76f81d5176ece65776d0c1e376883f0f767b2076765f42f575f2f8a175e8794b75cbf02175c01453759c7fcf759c38a77579e848756ff5b175651cdf75603d34755f4484755c77a17525056a74ce106174963ae57480d2477445e3d37412504373b92a3873b59d9373b11193739f2b39736b23c97366785c7331e6aa732b86d673241c627319db9a72fae8f172f0dfcd72b6cac7729b2e077292923471fdaeeb71faf6d871ebea7c71e7969571da6b0e71afb552714ceead7127286070cd5ae470cc7a70709a1b2370767187707543f1704a65907047ec7a70261a7b
  | 7, 14 => 0x819b4b088186b7d4817e57a48147aab0813977da812d517a810ac0a180de33ee8081de63805199b48043030780231ba08023194e7fed7d2e7fbd14e37fa181447f7faf457f7cb5047f7196ed7f348d087f18940b7f0de8937f048aac7eeda02d7ee672bb7ede64a67e770c937e68d9d87e5f5e497e3df9a07e151cff7dfad4907df4c6537de629e77dd8b2167dc1594a7d752d6f7d5b202e7d28b80a7d02a2e17d00d2c87ca027e27c85f1297c6b304c7c2dd0197ba6e0cb7b6ea85d7b2108ee7ad078527acc2fde7acc1eb87ac2d0767a7531077a6f9ef97a5716df79ff987879fd2fbd79eb1b2979d6185279c1cd1d795d7669793f434278f708f978d8d13c
  | 7, 15 => 0x8b37c86b8b33bd8c8afc3e2f8afb4c068adc53a48ad418d18a7a9db88a32fdbe8a22a43e8a0183ea89f3be1789dea0d689dd480289c707b289c21aea89bf6807894e9e1a891966c889148cd38901afb588ddb23a88d605128856635b8838fbc38833f55187d4a50f87c93d7087b6b26e87614ac68751bbb28737715887276c6e86bda16086b039ef869ca762868e67f08670145a865196ca864f9c18864345b385e703ee85c3ca758574e552856552d8855f036e85037efe84f0c1f384e761098428a1a98428386083b647ca83a64b198394a9d48303224582b6236a82b0af5c82a6847e828b485b828ac9e3826bebfa823c15fd8232e664821db3a2821875ff
  | 7, 16 => 0x933c9e6c931bfd9993050cdb92fb6e8992e53e3792ddd80692dc81ee9281b4d39276841a926dcf8d92646ea3925aa1b3923619c0922628d291f2bc1391d7069f91b813ea91b3d82e917a50eb9145dadf91355c89911fadd990f916c99098b994908d554b90830544907751c8902ab44c900e35ef8fa4fb548f69047f8f4ddcde8f295bc48f2723978f171ff98f00f99b8ed142218ec56b198eb6f0478eaf20c58ea38c208e8545848e4b49138e2e01ec8e29d7d78dc02d048db99b488d9225708d8425078d4289378d328c588ccad26d8cb5433f8c839dfd8c5216ac8c39f18b8c096b588bd6858c8ba664528ba1dbf28b8379158b6254468b61a7168b55b5f8
  | 7, 17 => 0x9b543ad39b1ee4639b0f88e99b0132a19aeb9b1c9ae77c9a9ab8455a9a8bb5449a35e86e9a07ed3d99b6e7dd994d8b1e9944d26b993548b0991ca95b990e95b298f5fe4c98c6cc9598a79c4a987f2aae9874b75a986e80b79850b2c2984f4fd898455cd79836ef269832fbc7981060a6980a205997d1cea797c4975d97bc239597a5bdff979e95799791bdef9781008d972c512397173fd7970db1d89677bd2a965c95899635dc429603f29e95d3addd95cf505695cdd5a6956ad32895522fc394d6643a94a5263e949db4ff949a11839492ddb29490db3e94726a86941f7fc4941c1f2f93df37d293d56e6b93cc75b393a98caf9398aa3f938d5b47935e706b
  | 7, 18 => 0xa4a32c74a48abf72a4626ff5a43147a9a42629e7a40cf6bca39dd200a381a8eba33c0575a33be304a30914bca2fc112ca2e3ac0ca2ca453da2ba1fbda2a98b24a241a4fda21667e8a1b60c82a19ac5dda17d8c32a14a8c27a144a119a11e2498a1146739a0e1b3dea0e18795a0cfbfc5a0b0d0eba0a63845a0907e3aa08c16d2a05b89aba02bb160a0195ee59ff515579fcd5d299fbed9729faba7f29f67cab99f5e08839e99c5e79e8fb9389e68ddc59e672afb9e48f74f9e3b61bc9e1c6a839dc5ba499db8c0519d533dd29d2bd9599d0fc2b29cee05e09cdc8e519cba57689c3461a49c02ad709bf290959be284ee9bd8f2ff9bab3d6d9ba8ca2e9b7956e8
  | 7, 19 => 0xae49084eae448bcfae43e66cae40f7faae023e44adf95653adcd7a96adcca9ffadbb5be8ad74bff1ad483ea5ad35d9b8acebc603acb85d9eac9defa9ac7a8dfcac6a27a0ac44f1dcac0c3effac08d977abf9e0bdabee24d7ab96a670ab49c28aab387394aacb7f58aa79c440aa524e68aa41f4aaa9f47719a9b19c58a99fc019a97fbb0aa9536d8da938cf61a93355c2a9208db7a8f6e508a8e3976ba8b7101aa8757e8da842dda6a8214de1a7ebf9c1a7de7870a7db6d6fa7cd0718a74ed718a7352dc1a734afd7a71603c1a7147ac5a6ff52c9a6964205a67792b1a6768364a668d366a65cb2a4a6365dcfa617e03fa5ae4bb6a4f94880a4d4300ea4c294ce
  | 7, 20 => 0xb74b5560b749d50ab7401fceb73161e9b6fac3c3b6eca848b6e02c80b6bae3a2b6967739b67f66fab67e6f01b6632867b645a547b63e8ff7b62871f1b6108d99b5e1844eb5902909b528e0d8b5138bc8b4ddd1dfb4db8dc7b46b6fb3b4449263b41a7aaab3fa7eaeb3c9c30bb364a28cb358107bb334208fb3116d36b2fcdd82b2e14a9ab2dcfa5eb2ab2f47b299699db2908128b23ccd8fb22ad550b1f47cb3b1e9f931b1b90588b1a60c98b1680541b165918ab1526c2bb1200722b113c2fcb10bd7a2b0f242d4b0da6afdb0c888bbb086c2b3b085131bb03b1c5fb0053e6bafdfd378afbb9781af7e5c2daf7b1c44af600ffeaf1c30bfaedd696eae97e0c0
  | 7, 21 => 0xc08a7c9fc074ac67c069b951c0178e5dbff1fad5bfdab30ebfb0bb14bf293368bf1f539ebeb9a4c8be83199abe657899be1aabf5bdb59ca2bdb4a5cbbd575833bd569d44bd16353ebcf03cf9bcbc62cebc91f5a7bc878051bc689002bc5e90babc4e049dbc1d1430bbff4eb7bbecc5edbbdaac58bbcc6f41bb6d41a5bb151e4fbb02ac10bafff6cfbae6efd6bad421dfba73ea1aba606b29ba5a9b2dba2c99ccba09adddb9ed7153b9aff4dbb9a82248b985498cb98369edb97a58bbb954afd2b954389eb8e5f47eb8db78a7b8d3c4d2b8b4c543b88ec8b7b85f7b3db84747e7b8388016b82ebfcdb82575e8b7d4d1fdb7d3b0e4b7d1f5f6b793cbc6b77e00c9
  | 7, 22 => 0xcb5be57acb50d9e6cb113012cafebd09cac188fccac05273caae28b9ca8da38eca7b84e0c9f3d846c9c45eccc93a47e5c93615f1c90b667ac90933c3c900893ec8f15faac8c4803ec8bbac56c899da57c87fb9aac85246a6c8122111c80ecb22c80802e0c7e93d08c7ccea3ac7b58e37c7a338ecc6fe3e7cc69ee3fec6984ac4c67da7dcc65f61ebc64c00a3c637ec13c629ebaac5c85d73c5b0e1c9c4e0b620c4db0f03c4d7be61c4cb891dc4aa4648c4927c81c4828b8bc46975e9c45d83d5c45b15b3c3fb7c9bc3d9842fc3aa5cb7c376fe24c35cbd48c339f945c3101f35c2a9f581c25a785bc1438dfbc0e46e0dc0dd1e2fc0c7c07cc0a7fd53c09467ea
  | 7, 23 => 0xd4144138d3eac63ed3c51035d3a57e94d39cc05ad394c8cad37116a4d361a346d3276528d31e59f0d2d4b27bd2b6b026d2b65212d24db787d21d77dcd2197bbdd205d566d1e29601d1d8792cd1c41535d1bac628d16ca0bed15fd15ad11415f4d0f5167bd0d31777d0d0dd80d0b92cb0d0818527d07b5dd5d06fa9abd05d451ad05b5b2bd02ba3b1d008a737d0001855cfe93710cfd785f5cfb3787bcf601d72cef7f5b3cee27a34cee2179cce739c49ce5aae32cdc38fa7cd6d5593cd58f545cd2585cccd177afeccfecc85ccf29522cca696e1cc99ac06cc6e980bcc4f5352cc223a60cc10b5f6cbf282e6cbcb0d0ecba1352ccb72a75dcb69ce5ecb676701
  | 7, 24 => 0xde498400de49630fde41b497de29c0e1de165839ddf7daf6ddb9a368dd9f0f23dd4d1724dd29ad5edcb6f972dc91ce6bdb11496ddabcacbbdaba5342daa45531da61dd2cda53f26ada0009fed9c6cb2fd9bc721ed9758668d973ee07d95b6233d95402cdd9487087d94804e8d93cbd2cd8f56457d8efac19d8ed43cdd896b651d882a03bd8681368d84a88e5d840d4dbd825c4b2d80d915cd7f5b952d7ad4458d7903dd2d7899138d7806269d77f99d2d73f0427d71460e3d687bc3ad64732f5d645b06fd61b5029d611a401d5fe0fffd558a97bd54ef1afd54e59b6d52da7d2d4f171c4d4f0f799d4e45749d4d9d53dd475a5e5d46231ead41c3bccd41890d1
  | 7, 25 => 0xe6734139e6711f6ae661228be645392be63e8d6de638b0efe62acb36e5e52102e5dba05be5c34f03e59a4bdce5996144e5918ca6e58ba939e50cd6afe4c24696e4a7b0d7e4966ad9e48f5f95e4844c2be458c67ce45672bce446398ce42ad462e41a242ee414a759e3b83e5ce398d376e388d697e3764d97e371f8d8e3267a97e31177c2e3106e12e2f59de5e2d1c9bae2c0314fe29557f5e283c095e23a18e3e22ca416e2145968e1f93430e1712910e1697aeae143b5aee12ddecce0e4ad7be0dc51f5e0991546e07d4492e04b75d7dfe4b327dfdaf464dfd0a4c9dfb96348dfa56efcdf76cc13df64888edf3d309cdf130c3cdeef912dde9849e3de4dbcd2
  | 7, 26 => 0xee5cbc09ee4a0ad4ee2cc9b6ee12c54dee091011edfa522ceddd9e8feddbee4dedc90ab4edb3dddeeda5e1e9eda0da63ed652011ed27dc13ed068994ec6ba3e6ec337206ec20b13cec027d90ebcd9563eba52384eb9e1840eb82c101eb538ed2eb4b89a9eb44c916eb3f3040eb222eefeb0d82a6ead8cca8eaa527b1ea9c66b5ea4bd33bea15c9b5e9e08265e9c5cdc5e964c3aee9465b51e92ad9bee902fe32e8e0e302e8d96715e8bd6cf6e89b9af7e881f5cbe8537937e847af82e7e58adae7d1f441e7c7a543e7c4b653e7bc1e00e79d407be78bfd3de75621b1e7464db5e731742de72b167be6eecef1e6cd35a2e6c57e21e6b4013ee69211a6e67a02c0
  | 7, 27 => 0xf67e2edef66671a5f6142bc5f60add94f5fc63e7f5cf5284f5afd511f59ef3f3f586dc29f57b5f99f55b511cf517e2e5f4fa9005f4fa1d32f4f3cb40f4ee3618f4a423e9f4a1f9dcf4782ca3f4375beef3e6b4a2f3a77070f396896af367d1f7f32a4c71f30b8800f2efbf72f2c266d1f27d7a01f276b0dbf21bf636f205c88bf1dfb028f1b6377df1656cbdf15b8c7bf14b850af1348f5af115e1fcf0ef3257f0d29e20f0be3d76f0b4a34cf083cb7ef047ce9cf02831def021a4a0f021555ef0197ddbf00879caeff20803eff1ed26efe7256befc36d4fef7db586ef76f29aef767b0aef57b8faef2c4c96ef19bf5feef4425aeee8ad45ee903b48ee894606
  | 7, 28 => 0xffff0634ffd2bb21ffd1f151ffb3f673ffa77b3eff5580edff52eed6ff3d1588ff366950fef2921bfe92ef96fe7e7e7afe6d91adfe24198cfdeaed64fdb4251dfd90ee05fd6ada13fd59b047fd28522efd00dc56fc914db6fc7614e9fc646424fc4c8d18fbdaf3cdfba0a2cafb9c1d90fb8ae63efb5cedf7fb50f6a5fb2e4632fb0427a5fafd96fafad797fbfad792e2facd23e9fa78bf28fa546e3bfa2b1dc8fa25ad8bfa0187f4f9f4960ff9cd2037f97762a1f964d1c6f9554771f94c9c2ff935f608f91dd435f90dde8cf8d86259f8c203cbf8723a16f8552553f82e5cddf8249aa7f7bd89f7f79c521ef7568747f75095bbf6da13f8f6a56c72
  | 8, 0 => 0x186b8f5c180f157b179ba56816c885cc167ebc1d167506e114c25be7147be17a147387c814445611140ddc3213ec0a3313b478a21387a9d5134220d9133606d9131d3b5412fd05a512d88d1712c7ac7e12b53745128177ed126ac74e11f546a611afac1a1106cdc710bcd6ce101b3e7b0f49ff2f0f1633bb0edbf9e70e62c7b30de1f81f0db3a33c0d359d660d2e3d660cda57470cd4669f0c11c00d0b8bbf6b0b15b6280af1fed60ae68dfb0a42f49509c8d28f09ab8b68093db680080127790790ca2a07852a5a075d3abb07540f080701029106d33f7406940e5503e572760346c6ec03343bea02ded442022dc36b01c0cf2f01737d8800f26ece009cec3f
  | 8, 1 => 0x35db239334d1c21a34bca48e33e83ed833c4d16333ac494933513a6032c96d1e31c32ec3315f0dca307f0a6530797d6f2ff1212a2f474c872f1583e82eb1aa0b2ea7d59d2d6782ad2cbbaac62c9d909e2c4612372b7a0cc62b384c952a5066c52900b4f728f2496d28a5bcb427928aca26c74c062639e6112572009524fd448624ba3ed623fc0e4423937e852358f6eb22e094e22238b79e220a9a9b2205790021f40ce021da3c2021d460ea212bd532200848ee1fbe639e1f505e561dbf2e791d43fbd41d42c60e1c91f0b51b9b06e31b96e8611ae554351a52295d1a51558f1a44266019edd2a919e4b47719959b0d194eea6e1917953718ed5c0818b98c20
  | 8, 2 => 0x4d2e4be94cfebf194c50a0f34c4e66fc4be20cd84bba97004b8b4c2a4b550f714b0d46544a0c99e049d837ae4937a4af48be36e948a30f48487c56014749554c46e757da46d9577145c57163458b61604541e848452bb7f644aae8624488eff6443935d243fdcee443cfd02243cc4196438c549e438a011541a234a6412582f0411da5b7410be4d8400015073fd89f2f3fc0243e3f7906173f521ef63eca17bc3e0800243da3a9703da141243d41059b3ce7d84a3cc117773c79d3023c05e1c63b9517d93a9cdd1a3a97ffb83998357138f6b3ae38d4e1af3889bf72387f886f386dc6753860df7e37fc88ca376a4f693749f8bd372ddac836209e1535e8537e
  | 8, 3 => 0x6a75398c6a314b076a0e5a8069da45856999900369904ec96986998d6977dba8690b8184679e3ab867360e8c6722ad00668b0c226640f86d655e0be1655be55d6543574164ede015643af67263ff7f4763ce023662a89ff76162aa7e611f665760f5b642608a602b604bbc7e603fd0126013f4556001d5a75e4f53365e4e7aea5e471a635db7a25f5c5597f65b7badac5a24f22f58bcfd2358652e3d56cff38d56cdce4e564fc8785514da2a5400b90d53fb90b353e9ff7853e3298153ad13b6538b1ad852fd234e51a482425123e0195111b38450d632f750ba5f8b50a840dd506e3a1a5062e442505960924fed6a864f2308104ef5be6c4def43ed4d5602a8
  | 8, 4 => 0x836a9b7e83490ab08319913682fc96368260f229824f20f682469214816c4ed8813e6f728129707a8128f3f37e2a903d7de7aeeb7db0481d7c40e7c27c3a52057c1b05047bdc910e7b7c8fb07ab727867a98c0657a7938dc7a5bb7ea79fc07f67985c09778a5dbaa787e65d2780ed73276cf8eee76b73a4776abcfae7673e45e7651891875b7bbb075a337077584e273745985b3740279ad73f742fa73793d2472f58c2c71e3fb2171801e44712a2db970e422b0706ffaba705b213270519bba6fef2b266f36b6b86ee55b736d97aec66d42739e6d16df326ce0bd3b6cd46e566c50279c6c322cc86bf5ec266bee9c076be3cd786b3d020a6afb3f026ad54276
  | 8, 5 => 0x9bed4a379bea8a5f9bce994c9a7af97c99d276fc999e3acc98b9baf898a79c4a97a2ad88979476b89790a9e0977c745d97181da9967edfc8960bbbd995feb81b95cf505695b97c50958aec4594dbd1b492e1305c92a935379291ef969244de839242763791ffdd0791ebe8bb91bd45d29150519691360aec90dec3a2909436918faa1b9f8f9730f68f95124e8ef8c9ee8ea1b5b78e5c135a8e3118c78d4f66ca8d29a2818c0b847c8b9a7c8c8b659dc48b3625d88ac1d32889d6b7918969c355895dd9a18911bc2488f2ca4188a3b6dc881c49d687a8462486bb2776867440dc85db428985823cea85203f7884fccbd18402ce3784013fe783b31a7d838f9fac
  | 8, 6 => 0xb9046fc8b7acf0edb7794bf6b750509fb5c668b8b5a1bf82b536f93db4e018a8b41a71fab3ef6d88b399a266b35ff266b19f34c8b1838f47b0316723affa9edcaf7aafbbaf1d0a4eae5dd3faadb8d1c0ad8c8e58ad70b361ad1f9a1cac719787ab858806ab7128a0aaea7c7eaa70fe3daa6b1466a99d0106a92e1f67a91c00b9a8f48ae1a8aceb64a7e56db2a79e5861a7787976a7697e48a6ea9da8a6bea662a648124ca643b4c5a61c3eeda5dd0329a5c5513da558841ea4c9dd97a451de4ea3d3d878a37b0919a304b735a184c90da12b7e51a0bdc985a05927dda022680c9df24a1a9deb9d439de491ff9d717a869d3b975e9cf9c3bc9c6b500d9c26fc24
  | 8, 7 => 0xcff609b7cf7791e2ceb7c1d8ce904c00ce16f6e3cdc8ba32cd819857cd52d7cdcccd458fcb884e68cb78c448cb694c08cb5da1a9ca94fea2ca5896e9c9ad816cc972257ac92fe007c90dcec6c87c4895c7fd48dcc7abb727c76b3ee8c74aa3c2c6dc9e7ac66c1ee5c6579413c6457565c638f60bc5a6a101c58557c3c5825014c5547d17c492f2f4c47d69b0c440432fc3dbec7bc33bcbb0c2d474bfc1ad5ec7c18ac36bc0d361dbc09467eac08ae272c088584ac026c9e4c02126d4c016ba9bbfa320febeb9a4c8be769f18bda29274bd880469bd541193bc58e120bc41653bbb553d6fba7a062eba53eca2ba11faf3b9fc0058b9c4a930b9c192a0b940c30c
  | 8, 8 => 0xeccf062fec9f0221ec4ae460ebe13684ebc575f6eb6b0ca8eb5bd121eb5881baeb406b8feace13c6eac36ef1e9f6ba3be9a9cac8e9877a69e95ac8b5e8a9e5dbe892c0b4e6c3db03e5563db7e5116fb3e45de151e4386609e3cc9162e286305de27df1c3e2182b15e1f09bdde1edd638e1c02f6ee03fa7b4df0b1436de6748a4de2570bcddf5fcc6ddb2f137dd44ebefdc06615adbe0235adb747efcdae1e332da5e734ed9e2caf7d963f390d9356659d80e38fad7cf11d9d7c3a15ed71460e3d6a4388cd676da41d6363344d58f793dd5549debd4b4a79ed45050ead3f99519d3f12e28d35f5289d2c7c583d2b37aa2d271ba71d202c94dd118e234d0bc3a17
  | 8, 9 => 0xff33d146ff123350fe5a0e72fdf7bd66fddc089cfcb70156fc4e4806fba0a51cfb8cf931fb1f7172fb1f0ac0fab21684f9f4960ff98cef47f8437cc5f8037aa5f7fa7a3ef7e5a0b6f7af6be0f79c521ef779aaaaf6b22f67f6b00b97f6a010b9f4ed8e48f4b6683ef452118af3daa720f3caa704f29bf981f26a6fd3f24622c7f2084b3af1de1c4af1dccc71f198da04f179c596f0715766f071128bef2e9b0feecba126eeb98278ee18b783ed6973f8ed070007
  | 9, 0 => 0xfe971ab2f92dd199f61649e1eab44034e5f2c308d43a869fc708d5a6c68acfd0c43bc065c0a94172c02871debc896e54ba47a138b4743d2ab40748eeb158ad0fa42346309437159c8ff96af68f8b65ae8302b3d677cbd1827319db9a69904ec959e4d2204e31041e44efaef6448b58423e51fe3b3d084ce73ba45360358f846f242a74e0196926bf17a485a0
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x32a821886000043016434c00000d280869808000005012201002000b2026020006416414c00006480c0918000101324023010022a8a00460200054c9048c000086a18011808010103812301003288680c60000264c4018c00008002c64980800d5350123000021a01024603d943016435003b08282c82201f650005901401649a880004803d93101631500fb28202c82a01f64c4058c5400eca180b21a8020000000000013b28202c82a000000000000002ec20a0b208801d94301643500fb26002c60a00f610105900401
  | 1 => 0x20820800304c0048c04002a8a8091800001915012303003088682460000264d4018c0000ca20a0718180189531013010002a030246000051544324c00008aa2860980800c5058c93000018a6480c6000000000000014008c9a801180800060381230300034a4a186000032544434c000000000090820011935500301000320b21a60600064d4048c00000000c07101800c9350063000020a8201c600000540e048c00008080409180800000000e10400034648246000000000018410002c82c8698000115450c9300
  | 2 => 0x192628246000032501304c040064a808698080000350122010000062024406000000000000c004a98a621800001a5110d3000020a64a086000006454048c00008aa28649808011900812301001b2801806020032416400c04000c9a803180001154340230100192070246000032500008c04008aa0060180800c1500c9301001aa64a08600003250d304c040064a2a011808019443402301000000000000200068c9048c0400c221a07180000d5350063030020264a00602006250c018c00000d12a62180000c94000e301
  | 3 => 0x2326481c60200324c1400c04000c82c8298180002058c9301001928082460200354d4048c0c00000040910080115410c430000132620246000025501300c04002a8a809181800193501230300192010246020031016314c00000101c091808000003812201001928682460200000c503880c00c4a1809180001494050c301001920702460200464d4018c00008a82c649808010c5110d300003008682460200264d4008c0400a0a8064980800590590d3030032a821886060043016434c0c008282c821800011905901301
  | 4 => 0x31880a00602006250c048c04006082c64980801014000e30100230609806020031544324c00000000000003000c9058c13010021a0b2006020043500008c04008c9828018080006058c9300000326a00c60600460c1008c040064982091808010143500301000040a0246020043500038c04004aa0060180800c90080e301002306081c6020003814048c04000a80c0918180180454c9301001326a02460200464c9008c04008202c8298000115450063000021a8600c600000000e04880c000a81c091818018043500301
  | 5 => 0x312860046020005414048c04008c9920918080000350022010021a80a1860200304c9008c04006202c6298180101454023010032a6480460200324d4008c0400caa0060180801844340e303000320b21a60000464d4018c0c008628886981801015010d30100000648244020043515008c04008282c821818009930012301001828a99260200464d5008c040064a2a6098080184454c9300001326a0246000040416400c040080a0001180800190590d3010020a8201c6060043016434c04006ca0862180000d535002301
  | 6 => 0x1b2821886060063501400c0400c022a011808019443406303000328a01c6020065500008c0400649aa80180800c9058c530000034a4a186020035100008c040064a0280180801190080e30100232a021a60200000c531080c006480c0718000099300023010019286a0060200314c4048c000060a026018080118504c9301001928a1826020041016414c0c008aa28031818001a254c0301001aa64a00602004350c018c0c000ca2801180800c905012301002320b18260200354d4048c04006002c801808000005901201
  | 7 => 0x1aa6a00c6000045504310c0c000d0280918080101450c13010022a6480460200464c1300c04006298809181801010080e30100232a0992602006050d008c040086a28609808010d0080e3010021a0a0246020040140324c0400c6a02071808000035006203001800b1826020006944434c0c008c92a60180801814350c301002320a024602000180e048c00008022801180801193501230100282a021a602006110d048c0c008c9800118080095304c0301003008681c6020046414038c04008628086980800c1400c0301
  | 8 => 0x6000440200000c9038800000020a8210180000324022010000064824400000001641080c000022803100000000500e201000008a80c40000000150488000000228629000000041504200000006a80c40000000c9434804000002c86900000001500e203002326082460200000164348040064a020718080101400c03010019286804602004340e048c04008ca806498080000310062030032a010246020040416324c04000d20007180801000080e30100232600246020043416324c0400ca182091808011932500301
  | 9 => 0x820244000000000000000000018260100800005050c201000006498a4000000144434800000021a861000000043012200000006298840000000c9304804000002a091018000035012200000000101c4020000016324800000022a6210000000000c4103000008a00c406000010d048804000001c0910000000354122030000086a0840000000d5008804000020a0310000000454c9200000008a00440200000c941080000001920710080000355042000000086982402000010d43080c000002c64900800004350c201
  | 10 => 0x8680c40000000d4018800000002c8210000000410062000000082188406000010d03880c000020060100800005250c201000008a01c40200000060488000000280869008000031412200000004a9884000000105038800000021801100800000181220300000809824020000055048800000022a601008000043500201000006081c402000011531480c000000086081800004340e201000000301c400000010d0388000000208071000000040500201000006a82440000001143048040000192031000000045402201
  | 11 => 0x8602440600000c940080400001a80910180000325052000000060a00402000011432480000001aa8210180000504c9201000002a02440000000c504880c000021a091018000043501201000002a824406000010501880c0000288869018000031406200000002a01c400000001504880400002080910180000254c0201000008281c406000010c048804000018a031018000043504203000006a824402000010c01880c000022807101800003140e200000008082440200000164148000000182011008000043402201
  | 12 => 0x8a01c400000010504880c000021803100000000590520300000a2192400000010401880c00000000908080000454c120100000a6a02402000011431480c000020001100800005150c200000008201c406000005404880c00002828690080000058c1201000008a80c40600000c104880400001aa031018000030012201000000b21a40600000c4018800000002c6290180000450c920100000a4a184000000101008804000021a09100000005310120100000828244000000145324800000019286900000000000e103
  | 13 => 0x208200000000041440c000000060880800000010c10000000000042020000000310400000000080880800000010d100000000001c20000000003004040000000030800000000006103000000001c2020000101430804000020260100800000010d103000008a9884060000100048804000019280900800004340620300000821884000000016400804000022a6290000000355002010000062024400000000031440c000022a64900800004000e201000000b18a400000014543080c00002020710080000500c9201
  | 14 => 0x8288000000001001010000000218202000000041040c0000000090818000000012100000000018a2000000000324400000000064880800000010d101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x6038020e02834180c0580c14070180c1009038201007030140805030140803010040000
  | 5, 1 => 0xe
  | 6, 0 => 0xe0a85222030a04e2612890462210818401f0f074381b0d06430170b054281309044200f
  | 6, 1 => 0x211047e401f8f87a2a1e0704404020ec74391c0886e361a8d06632188c05e06170b4582b
  | 6, 2 => 0x91548e541394ca4512813c9c3226930381a1f8b4824b2512490471a1182006229107e43
  | 6, 3 => 0x3419ccc65140b46e642a98c5a621b8884e6130098be5e11974b8191916cb4592c15c4c56
  | 6, 4 => 0x3a114662d289cce46a169c4d070021bc442e13984dc0424914da6c358106e2d239a85e69
  | 6, 5 => 0x2ca090222168c9007f139347e7e3e9345a04391c044423e074f67a389e4f0773b11cc275
  | 6, 6 => 0x26235188b429148e6d421a914833c9a112221f22060871f9850c224297c52843820cf281
  | 6, 7 => 0x4fa78ac324e8e8089c4d890269a0b2642c984ba58ae774aa5126924891ce2724823d1c4d
  | 6, 8 => 0x562ac5a572388954a919098082e42a11501353a9906a51fa9040a351180444750a807e16
  | 6, 9 => 0x5b8ec0c2d3691948b65a91d44293e1c168b359091623b580e8be461b0b55eae112b54259
  | 6, 10 => 0x2d05902be5ea210eaf2c2f104135d8fc0c043c0c88e325d15c44060206852565c9595eb8
  | 6, 11 => 0x113419ece669c598cb652a0d62e0e32510c863b184c0446314b0b56230d84c1600817ea1
  | 6, 12 => 0x6b8fdacd5503500cb61934c5a223c33934064eb49a230178fc36983988c421f1b8ec7436
  | 6, 13 => 0x700c9be260d10444de09011badc1328c84672b1605adb2d3680c223c0f4549f6cb60523c
  | 6, 14 => 0x68a45b4371939d04e65d0a5cae4532899c064e0646ee36a209c446092916aa270a706e32
  | 6, 15 => 0x76854f2ec35bac7c041914590c716b8ce09e19888e0315fba9d2b3709e05e9a4a3a14c51
  | 6, 16 => 0x3cbd9a24f44a04f24b0e3d450735bab1e8f3033c8b27078b414ef0169e502a877a9ddc70
  | 6, 17 => 0x751b4cc281a3f4d4b34a1b8363f6c2082efc0a865f6617d3e5d4f86bbadee1b692d8643f
  | 6, 18 => 0x8181886316a390ba047d85c2c9c5429dff023bc0486040b159a5001f921fe163bbf85a22
  | 6, 19 => 0x2a89a0e1c42889d43129889082259b84d023830843e1e27b48ced124415230441019463f
  | 6, 20 => 0x33010962d328f5de22030d168562eabc5a210f8895ed80f21c66942f81a12856d361c708
  | 6, 21 => 0x343cb4068713e1a221e8a8e24125959030c858415ea98509084cb0eabc44ac33b5038ff
  | 6, 22 => 0xae53
  | 7, 0 => 0x9449c7e2d930124b2491c880d219047e3d1d8e46e35198c0122f168a81a29133844a2310
  | 7, 1 => 0x24b66f369a9e654069a34a6606414c8391698968e0af9801a5f2e96c5e592b954a40cd2
  | 7, 2 => 0xa451e8d2e8e51409328a47a894392d08b72290d04b5199cd027f3e384f6793b9d11e7338
  | 7, 3 => 0x901c26539aa8127c47aa54ea422a8d429f2893d38f3229ed340d4c8cd2e9432a4cea2829
  | 7, 4 => 0xa1cdabd5dae018086ea0d6e39418c01a3b1ead566367993512255896d626eaf3801aaf56
  | 7, 5 => 0xab018f35616d900d2d38550f363a74705b3f024a65d27b149da525b081a8e5a8b580455f
  | 7, 6 => 0x8e4e4f3589d5b5a56a9f0b66e82b601a7b6b385aad3684159eaf2589972cd11b2ce66744
  | 7, 7 => 0xb91e6a14d9a96a291cb8d967d35a591eab462d5c22d6f578b62f628ed16dc2d16c7a3e29
  | 7, 8 => 0xb0de2ef5f8a168456c025da5147908b66d338bcde4341b5dd67d74030c809198bd428b73
  | 7, 9 => 0xe602e333ab91eff4390c76e57ebece6773e99d92b8af9ad826e82be08ad17ba081af579
  | 7, 10 => 0xa82f2e0229291e843faa4ea454ebbe122718a0cdb0782ac01aad14a76067b3b16cb68752
  | 7, 11 => 0x8b4d6b14ea1c4ce143b160de006934530f3a9dcd8dd47a2ca6ad8696e163779be810096b
  | 7, 12 => 0x9d5a7175dae4dd5f2292ccedc29ab5be9d35a362ae58996812f918b6622b2290301a6e5a
  | 7, 13 => 0x8eb4aac3fa98127b30030c8dd369c818b5838a4eaa38723812b1472391e8945c6e322d56
  | 7, 14 => 0x34b720afaece7135cc54da64048dc862d788b47e39440201a20d20363f1d6c8b5568070
  | 7, 15 => 0xbd0a66d32c8d4eef16909e6d82da25aa2558c0cd677350245a7526024525f1e4111e8847
  | 7, 16 => 0x8b4ba2b56c2e4da58aa3c6e80298c2be623fc92bc0c22030126e22be018087089ddc0d3d
  | 7, 17 => 0x89cd2aa701fd180d16904226f41194e6e2322d4b30796168ff1f17c74d68995ca01a7f41
  | 7, 18 => 0xa4d4d05459babc4556bb81335470316b0f1f9cd233398bb65c8f738cc5e77819bdfed933
  | 7, 19 => 0x9b67a6b81cee655f9c9a872ae47a34965482909e73029cdd7e8f548a0caab173834b298c
  | 7, 20 => 0x9f686a62da5e833f255e5640d1b3c8124d96aed72aa0499ce6dd18cce0a2c47c6c66c19d
  | 7, 21 => 0x2e4867c06cc88b471b0350581161957e411cc768b4006a06168982874e85a2996c668e70
  | 7, 22 => 0xa245aac293ce3f0d36b0cc7011c9ddbed222a3e788e06a60706557a21c0b4062d4fa7f22
  | 7, 23 => 0xb38a69c04c9010f3548981acb4c9960289658f4cef9148e5543942d25007f373cc9f3e70
  | 7, 24 => 0xb588a43449345f254223d5729958d81ab1169691e6279b34c80c5a2d60cf206a381b39a5
  | 7, 25 => 0x3846e6755115c698828cc46f1169a8cb2fa8d3e7af3339f01809469ec67251e9d91f4d14
  | 7, 26 => 0xc9db2af508c0134806845548f55d08a6d50e9ec825b999d1726429bb6a6a3558ece67f44
  | 7, 27 => 0x98686813fd3dbf1847c856d5e0696012a1a60366e8832d5c7465aa9081a9178a20cabf16
  | 7, 28 => 0x8f4887f3eb8c563116b82f10560785b2359a2391c0daacac7a8f86cfcd6ef3aaae65a520
  | 7, 29 => 0x906a2835a8dcc4525a8a4e64ba78b5bf572dd0e1b0482148fc0d2095ce45b3b190ca6736
  | 7, 30 => 0xc3d58b9868a606b1501f968e19b995040d5603620b606a855654829b4ce27160343a2006
  | 7, 31 => 0xcfd1e57589367c5204026628004abc923150cec4a7a320201b5939c6c82db2dc64728144
  | 7, 32 => 0x9ed2e87a0acd5a75a5034525d38604e04547384d28204c79e66ba2a02080927c2abee92d
  | 7, 33 => 0xd681a6d47a85decf4da701aac224148b153d96e62411cc04bc0d539be4e296c9f810e15a
  | 7, 34 => 0x25bf3406a1cc8e079d6586280692e900822b64e85a823cb4ace06374e8091b3861750af
  | 7, 35 => 0xac466527057d24f34e8f62a899ba850581474155a93409bd8e2da49d63abd3d57dbaec06
  | 7, 36 => 0xb8ccafe1caa81b552dcab004514ab44c087988dc68004030b72b3ab9a0b017eb2e36a135
  | 7, 37 => 0x8a9c0534cc7cac0d352d52b5fa89dc5e640616cfa7a04c3e7e8377d767f5c0603168b5a5
  | 7, 38 => 0x414cc097797e7f5736b7c734155110b6ab4ed0c667cbc034f8b9569d8b62981a801afb30
  | 7, 39 => 0xa3c830d3c8908a663f111e6f5a196c567535af01afc290247b5b85c3d2449329416c7f44
  | 7, 40 => 0x34ce6d2d9453ad79db6e2a90bc9a4765badac5000d63a7514e143c44c83832c9d1e873b
  | 7, 41 => 0x191e667478761e4f1c8a60a3720b188a8955410a6bb53024da758690d5aa94e9bcb86541
  | 7, 42 => 0x8b562d944b255c0d62ceec26b56a1e1e216c385eabc5ab04cf471ba255b5b55410a6b92a
  | 7, 43 => 0xb9e8e4f38994d4091ebae02df3b57d100d6399dbaa006115880935d243a80798b46e6f39
  | 7, 44 => 0x9b08a4141578a6ab16b64aa75328f0b62b5596c6e83aad2e562c049dcb505778b54f3e06
  | 7, 45 => 0xd4cdeef87904773321124ce5b6799d5aab3592c5b4fb18b5423aaf025226c29c011e7b6f
  | 7, 46 => 0xcdeae671cc94b55f35b051e2d7eb6ca00d91baceb1d77be5ba20af196947f45a0deaac04
  | 7, 47 => 0x23e408fae9f42352c0aecde417199d067d3bcce7f0735ced1c445abf55b4f2cb2572553b
  | 7, 48 => 0xa94b643abd1c6e3b40b852241563801a7b71c16962fa316c840d71c5d0065539e4ec4573
  | 7, 49 => 0x925bc09478a3c22c06994cf0f168a0734d1d9016a3606cc8187f27a3c524193b8cce8f64
  | 7, 50 => 0x9f4f40882c94cecb50020723916accea4544ac46a5b9aa16b67d47b855a4b5d78572c079
  | 7, 51 => 0x8e0b44596c9502e32dd6e840d428dcaec62dc41c2b42d0349038040355ea22d1159c0914
  | 7, 52 => 0x8945aa11bc6cea4d3b57dc671b2d3d30b41c9a6bc0d3d9dd5b531d021e6826e8a486a719
  | 7, 53 => 0x9fc5a6470384b40969d454e3b2bccc5277241955a26043ceb239309853637a9b1d1229ae
  | 7, 54 => 0xc7dbe6d3a90c7349559c0a4f317b25f33606036530fab9a45a5d87909c03955bd012a422
  | 7, 55 => 0x991e665938e50643299cdc70e5a9d34afd191148a8f470334acd50114d40d5ea2510532c
  | 7, 56 => 0x3ce94095e8a496ab3aafebb136ca9cde3b8cc0440b555898cb551196e567399b848a5f52
  | 7, 57 => 0x1c273770367e4399ab54c09a4414d6a53394c831f1716c6d05940351ee316024967598
  | 8, 0 => 0xdae036e06dcf008fbfdf6f767b523ef379bbdd6677380dc6df61b02d6df6db5da6676606
  | 8, 1 => 0x36e373c0d9ecf69c4c06d73247def074db0036d733b6dc6ef87bbdfef76806e16e383b4
  | 8, 2 => 0xdbedb7a06e3f1377c6da81b325ad9eeb6c06dfeec8f99a4edf87c4da6f67db0e2ee33399
  | 8, 3 => 0xe291f7730e16d4b5c7dce037fc9d9f0f7247ddf1b91b7dce678bb8dc91f8bbcdc0126180
  | 8, 4 => 0x987100db7de70b8f99daeef6bb0dbe0367c59f6c38dc1e211f8bb8da72773bbe17136bbf
  | 8, 5 => 0xe1e676bba036e38bb7e26db8dc4ccec37bbbdae678fb6dbf1789b5dd71f6930e0f1373b3
  | 8, 6 => 0xc06d381c8037137bb4986eb89b6dcd2791b7e16d791b8c001b9004986640dbae4718b5c9
  | 8, 7 => 0xe26c38fbfde91f67b7036d767bbdccfb69c3e16f779baa4eef6f49c06e73206d981b0006
  | 8, 8 => 0xde6eb91a6dff1f01b7e46ef33b3dad240dc7de7176980e26df9199de6ef81c40372781b3
  | 8, 9 => 0xe4eef89b9db6cf83c5e071b6e04e17137fb3ddf236780e2cc29380d301b845aa4f0377b9
  | 8, 10 => 0xdeeef7130e2eeb81bbd86ef6fbad9ed787a6dded775bbe06e74dc8987237fb3036f36fba
  | 8, 11 => 0xe1eef7b49e26f78206c06fb33b8e06ef4dc7036f387b3dbed78dbbdaedf87c4e2eff8199
  | 8, 12 => 0xde66793b5df4c00d3e0301b6f49ccf0f7dc5e27070199dff00085ae2e64b5c4da0134dc5
  | 8, 13 => 0xde6e793c3db6d661c1df6db93bb0371367c9036ff79b9daef769b8dbed393b4e470f6c06
  | 8, 14 => 0xdb6037fc2e0f1333a6e26ec0c47e2e6769a6dae036fc1e06ef8406e1efb9199e4ecf69b5
  | 8, 15 => 0xe1ef80dc3db60383b5dd7234db6a496b71b3e271f3399e2f2693bfe46f76606df7036bb8
  | 8, 16 => 0xdf6db6bbb2d7138db39f01b93c223f267c06dbf1367c0e16eb6dc3e3f177d99e2f0767bb
  | 8, 17 => 0xde7274c06dff1f79c6d9e0389b7dd6fb33c6d9f038fb79f6ef69b8d9f03773ed9e036bc4
  | 8, 18 => 0xdeedf01c6026d733bfccec009c5de71f7fba23f076bc9dbed391b3d871369bd0371f6fa6
  | 8, 19 => 0x5ada71b8fbfe17127dc8d9edf0006
  | 9, 0 => 0x2d4fa7c5a9f11cb53e9f11e7c5a2d1688f3e2391e7c4723cf88f3e2391e7c472391c8e5a
  | 9, 1 => 0x4fa7c5a
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_59 roots_59 9 s ws hint
  | 1 => checkCutEntry dom_62 roots_62 9 s ws hint
  | 2 => checkCutEntry dom_30 roots_30 5 s ws hint
  | 3 => checkCutEntry dom_55 roots_55 9 s ws hint
  | 4 => checkCutEntry dom_47 roots_47 7 s ws hint
  | 5 => checkCutEntry dom_39 roots_39 5 s ws hint
  | 6 => checkCutEntry dom_46 roots_46 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 9 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 13 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 13 0 = true)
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
private theorem z6_224 : ∀ i, 224 ≤ i → i < 232 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 8 224 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 232 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split (range_split z6_112 z6_128) (range_split z6_144 z6_160)) (range_split (range_split z6_176 z6_192) (range_split z6_208 z6_224))))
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
private theorem z7_416 : ∀ i, 416 ≤ i → i < 425 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 9 416 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 425 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)))) (range_split (range_split (range_split z7_208 (range_split z7_224 z7_240)) (range_split (range_split z7_256 z7_272) (range_split z7_288 z7_304))) (range_split (range_split z7_320 (range_split z7_336 z7_352)) (range_split (range_split z7_368 z7_384) (range_split z7_400 z7_416)))))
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
private theorem z8_96 : ∀ i, 96 ≤ i → i < 112 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_112 : ∀ i, 112 ≤ i → i < 125 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 13 112 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 125 → Z 8 i = true := (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 z8_112)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 13 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 13 0 = true)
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

def target (x : Fin 6 → Bool) : Bool := (3761692280893538288 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 0]⟩, ⟨.and, [1, 4]⟩, ⟨.and, [5, 6]⟩, ⟨.not, [4]⟩, ⟨.or, [3, 8]⟩, ⟨.and, [10, 9]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [1, 8]⟩, ⟨.not, [13]⟩, ⟨.or, [12, 11]⟩, ⟨.and, [15, 14]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_128221__k11_aux

theorem PEqualNP.Outside.V_meta_128221__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3761692280893538288 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3761692280893538288 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128221__k11_aux.upper, PEqualNP.Outside.V_meta_128221__k11_aux.lower⟩

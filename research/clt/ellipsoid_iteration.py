#!/usr/bin/env python3
# -*- coding: utf-8 -*-

import numpy as np
from scipy.linalg import schur, solve_sylvester
from math import pi
from concurrent.futures import ProcessPoolExecutor, as_completed

def is_pd(K):
    try:
        np.linalg.cholesky(K)
        return 1
    except np.linalg.LinAlgError as err:
        return 0

def F(M):
    """
    Basis-invariant map for real symmetric M, sending each eigenvalue λ
    to max(2λ, 0). Equivalently, 2 * (positive semidefinite part of M).
    """
    M = np.asarray(M, dtype=float)
    if M.shape[0] != M.shape[1]:
        raise ValueError("M must be square")
    # Symmetrize defensively against tiny asymmetry from upstream arithmetic
    M = 0.5 * (M + M.T)

    eigvals, Q = np.linalg.eigh(M)
    #new_eigvals = np.maximum(2.0 * eigvals, 0.0)
    new_eigvals = np.maximum(eigvals, 0.0)
    # (Q * new_eigvals) @ Q.T  ==  Q @ diag(new_eigvals) @ Q.T, but cheaper
    out = (Q * new_eigvals) @ Q.T
    return (out + out.T) / 2.0 # numerically symmetrize


C_F = 8.0 / (3.0 * pi)

# pi(M) in my topic proposal
def pi(M, points):
    n = len(points)
    d = len(points[0])
    N = M.copy()
    G = np.zeros([n,n])
    for i in range(n):
        for j in range(n):
            G[i][j] = (points[i] @ points[j])**2
    epsilon = np.ones(n)
    for i in range(n):
        epsilon[i] -= (M @points[i]) @ points[i]
    #delta = np.linalg.inv(m) @ epsilon
    delta = np.linalg.solve(G, epsilon)
    
    for i in range(n):
        N += delta[i] * np.atleast_2d(points[i]).T @ np.atleast_2d(points[i])
    return (N + N.T)/2.0 # numerically symmetrize

d = 60
alpha = 0.24
n = int(alpha * d ** 2)
trials = 100

mean = np.zeros(d)
cov = 1/d*np.identity(d)
points = np.random.multivariate_normal(mean, cov, n*trials)


def run_trial(h):
    sample = points[n*h:n*(h+1)]

    R = pi(np.identity(d), sample)
    patience = 10000
    while not is_pd(R) and patience != 0:
        R = pi( F(R), sample )
        patience -= 1
    if patience == 0:
        return h, None  # signal failure
    min_eig = np.min(np.linalg.eigh(R)[0])
    return h, min_eig


successes = 0
with ProcessPoolExecutor() as executor:
    futures = {executor.submit(run_trial, h): h for h in range(trials)}
    results = {}
    for future in as_completed(futures):
        h, min_eig = future.result()
        if min_eig is None:
            successes += 1
            #print(f"Trial {h}: failure!")
        else:
            results[h] = min_eig

print("success rate:", successes/trials)
for h in sorted(results):
    print(results[h])
